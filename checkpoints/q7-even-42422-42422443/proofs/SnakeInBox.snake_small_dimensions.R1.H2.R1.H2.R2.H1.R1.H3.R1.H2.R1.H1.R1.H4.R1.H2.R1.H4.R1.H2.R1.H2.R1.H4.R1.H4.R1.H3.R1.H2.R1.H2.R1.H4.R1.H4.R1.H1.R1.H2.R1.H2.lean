import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s9007 : Store4 := (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1376272) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 516155) (lf 1116987273641852972) (lf 516155) (lf 516155)) (node (lf 2023543) (lf 828743702276407316) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 3244363) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020201997) (lf 105560632983568) (lf 3020201997) (lf 3020201997)) (node (lf 12175328519691862294538) (lf 16912449648) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2072701) (lf 97863783481394) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 3277173) (lf 1677910035) (lf 1677910035)) (node (lf 63225878470707) (lf 9297933715856727310360) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 7247855624) (lf 876647) (lf 876647)) (lf 8657969249)) (node (node (lf 1237135) (lf 1116987273641295907) (lf 1237135) (lf 1237135)) (node (lf 66524816023577) (lf 138549740404848) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742763) (lf 81370839941132) (lf 7315742763) (lf 7315742763)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 819749693805658128) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 864791191529979958) (lf 1564855) (lf 1564855)) (node (lf 8121147447) (lf 81371109064724) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417386) (lf 16643981328) (lf 1417386) (lf 1417386)) (node (lf 66526963769369) (lf 6375915532) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227553884) (lf 6980075594) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 3449251) (lf 14429905047) (lf 14429905047)) (node (lf 2007219) (lf 774711505353801756) (lf 2007219) (lf 2007219)) (node (lf 7315726437) (lf 101158828146696) (lf 7315726437) (lf 7315726437)) (lf 3260675)) (node (node (lf 2214797329) (lf 837753097467133968) (lf 2214797329) (lf 2214797329)) (node (lf 12416524441) (lf 819749697698054188) (lf 12416524441) (lf 12416524441)) (node (lf 13429788193594314407980) (lf 93465736462348) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 1507497) (lf 94564442800144) (lf 1507497) (lf 1507497)) (node (lf 1153027620231119008) (lf 12885819456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528306077785) (lf 101160975794212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 7583686701) (lf 1135043453861691408) (lf 7583686701) (lf 7583686701)) (node (lf 778331) (lf 6375915556) (lf 778331) (lf 778331)) (lf 2023663)) (node (node (lf 3959660571) (lf 3391869) (lf 3959660571) (lf 3959660571)) (node (lf 93696104730989123407855638) (lf 11544100908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 101161244229640) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 6510092321) (lf 83570400100368) (lf 6510092321) (lf 6510092321)) (node (lf 1581243) (lf 864785692898099244) (lf 1581243) (lf 1581243)) (node (lf 7449927727) (lf 7248478220) (lf 7449927727) (lf 7449927727)) (lf 3309861))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3020251173) (lf 864791188308672528) (lf 3020251173) (lf 3020251173)) (node (lf 12027664488512300269574) (lf 9298276011418640646208) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 113643749955258445950812216) (lf 7248478244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944596496389) (lf 3178861) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583834157) (lf 7895981166252251250712) (lf 7583834157) (lf 7583834157)) (node (lf 106390194929471084095537184) (lf 6980100170) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067521)) (node (node (lf 86441664369572614215221262) (lf 94560953065488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1515577) (lf 12886278208) (lf 1515577) (lf 1515577)) (node (lf 66528037642341) (lf 7248510984) (lf 66528037642341) (lf 66528037642341)) (lf 3277077)) (node (node (lf 417827) (lf 94569274638352) (lf 417827) (lf 417827)) (node (lf 2072769) (lf 9150548925446248644652) (lf 2072769) (lf 2072769)) (node (lf 7852679219) (lf 134148204101644) (lf 7852679219) (lf 7852679219)) (lf 3260715)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 11275075600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516151) (lf 9298276000423524368428) (lf 516151) (lf 516151)) (node (lf 8121147507) (lf 828743702544842772) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315234853) (lf 1116998268757737488) (lf 7315234853) (lf 7315234853)) (node (lf 66526963769431) (lf 1135043453861691504) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 101160975908920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 3252619) (lf 1677910023) (lf 1677910023)) (node (lf 11289920813158002606098) (lf 105563317338136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942183) (lf 828743699054886920) (lf 942183) (lf 942183)) (lf 8657838145)) (node (node (lf 2214830105) (lf 1116987273641484332) (lf 2214830105) (lf 2214830105)) (node (lf 12416639145) (lf 95669054717996) (lf 12416639145) (lf 12416639145)) (node (lf 68727060930667) (lf 1098959680723648524) (lf 68727060930667) (lf 68727060930667)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 12349415590) (lf 837764092583575568) (lf 12349415590) (lf 12349415590)) (node (lf 1564847) (lf 12214730806) (lf 1564847) (lf 1564847)) (node (lf 7986798647) (lf 1098959680724336660) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997286160605188) (lf 3440993) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 16912449552) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 6375948300) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 7248511050) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 3506553) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515669) (lf 92369446633500) (lf 1515669) (lf 1515669)) (node (lf 7852597349) (lf 97863783038984) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 4362346521) (lf 864774695634010128) (lf 4362346521) (lf 4362346521)) (node (lf 16711622825) (lf 9297978762848117375020) (lf 16711622825) (lf 16711622825)) (node (lf 13429788191944845590572) (lf 101160975794188) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1116987273641295888) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 66528306077753) (lf 101162049536036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140957193) (lf 3162467) (lf 1140957193) (lf 1140957193)) (node (lf 4362461201) (lf 6715389545532692463640) (lf 4362461201) (lf 4362461201)) (node (lf 778327) (lf 6375948358) (lf 778327) (lf 778327)) (lf 8658067577)) (node (node (lf 51129237020685) (lf 3416479) (lf 51129237020685) (lf 51129237020685)) (node (lf 93696104730989123407757334) (lf 1135001675372658732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 101162317971464) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 303139) (lf 1134990677302771728) (lf 303139) (lf 303139)) (node (lf 1532077) (lf 9150449846254446313516) (lf 1532077) (lf 1532077)) (node (lf 62129856946281) (lf 6980075532) (lf 62129856946281) (lf 62129856946281)) (lf 3326245))) (node (node (node (lf 1188963496839159812) (lf 3227975) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3020251149) (lf 100063074762768) (lf 3020251149) (lf 3020251149)) (node (lf 12027736550504384708614) (lf 7516979278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 113643749955258445145505848) (lf 134148203937828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243006692703223812) (lf 3244397) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7583670289) (lf 774702705234247704) (lf 7583670289) (lf 7583670289)) (node (lf 12987084341976450695200) (lf 7248535626) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034801)) (node (node (lf 1319063) (lf 94562496643088) (lf 1319063) (lf 1319063)) (node (lf 35737953558553) (lf 105564391473216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1621357445551800420) (lf 7248609288) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293461)) (node (node (lf 1315075282931302404) (lf 95668786282512) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1417373) (lf 94565516967980) (lf 1417373) (lf 1417373)) (node (lf 68727597867123) (lf 828743699055018004) (lf 68727597867123) (lf 68727597867123)) (lf 3309867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 11275206672) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 105564793733166) (lf 516143) (lf 516143)) (node (lf 8121147495) (lf 81371108818964) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234829) (lf 786448) (lf 7315234829) (lf 7315234829)) (node (lf 53332287348761) (lf 6375915528) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 101162049798200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 11289920815357025861650) (lf 864774698855563288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942187) (lf 81371108376584) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 4362346525) (lf 702645106632753168) (lf 4362346525) (lf 4362346525)) (node (lf 106115288719529) (lf 7084369473998944649260) (lf 106115288719529) (lf 106115288719529)) (node (lf 68727060930661) (lf 93461307228172) (lf 68727060930661) (lf 68727060930661)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1384614) (lf 864785690750451728) (lf 1384614) (lf 1384614)) (node (lf 1581121) (lf 1135007169977909302) (lf 1581121) (lf 1581121)) (node (lf 16577650871) (lf 1098959680724369428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 3490145) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 136347495825424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 6980100108) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 134148204101706) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2007225) (lf 94568469331996) (lf 2007225) (lf 2007225)) (node (lf 7047258149) (lf 101160036270088) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 6509830169) (lf 10200743952) (lf 6509830169) (lf 6509830169)) (node (lf 11585104751532957909018) (lf 9150422824656682041388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13429788193594314358828) (lf 134148203823116) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 1135001672419213328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 1116998268758130752) (lf 614467) (lf 614467)) (node (lf 66528305946681) (lf 1098979471933243428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 7583686673) (lf 6862963498122637312024) (lf 7583686673) (lf 7583686673)) (node (lf 778319) (lf 6980100166) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 10478164982626875818004) (lf 3359103) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9076653869361651925142) (lf 95668786823214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 6174736392) (lf 7047274567) (lf 7047274567)) (lf 3293453)) (node (node (lf 319523) (lf 92369445945360) (lf 319523) (lf 319523)) (node (lf 1581229) (lf 11543642156) (lf 1581229) (lf 1581229)) (node (lf 70926084186217) (lf 7248609292) (lf 70926084186217) (lf 70926084186217)) (lf 3260711))) (node (node (node (lf 2885787659) (lf 3162443) (lf 2885787659) (lf 2885787659)) (node (lf 7315234859) (lf 102262098051088) (lf 7315234859) (lf 7315234859)) (node (lf 12175328519692063694914) (lf 917600) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389615731) (lf 6980075556) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243008891726479364) (lf 3342701) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7583834129) (lf 774702706307989528) (lf 7583834129) (lf 7583834129)) (node (lf 12987084341976450662432) (lf 101158827950088) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658034785)) (node (node (lf 1319055) (lf 11275206691) (lf 1319055) (lf 1319055)) (node (lf 66524816023607) (lf 1376368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1621361843598311524) (lf 134148204068872) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424537)) (node (node (lf 1315106069726666786) (lf 102265856147472) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 2072749) (lf 1116987273641721900) (lf 2072749) (lf 2072749)) (node (lf 1675405039932162148) (lf 828743699994705940) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3162419)))) (node (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 138549740404752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581247) (lf 11677859886) (lf 1581247) (lf 1581247)) (node (lf 8121147479) (lf 1098959680724090900) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997286160605194) (lf 3375457) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 917520) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426882073) (lf 6980100104) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227619420) (lf 101162318233656) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 1134990677303492632) (lf 1515699) (lf 1515699)) (node (lf 106994141370981130044981282) (lf 1098959680723648520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 6509830173) (lf 774702701744422928) (lf 6509830173) (lf 6509830173)) (node (lf 12953526441) (lf 819749696624312364) (lf 12953526441) (lf 12953526441)) (node (lf 13429734148749317144620) (lf 7248052236) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 12349415590) (lf 11543085072) (lf 12349415590) (lf 12349415590)) (node (lf 11806492703664705568800) (lf 12885688384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528440393785) (lf 93465736462372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3154255887) (lf 3514795) (lf 3154255887) (lf 3154255887)) (node (lf 3154485265) (lf 138546787516432) (lf 3154485265) (lf 3154485265)) (node (lf 794719) (lf 7248535564) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 7248609372) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2007189) (lf 10469900316) (lf 2007189) (lf 2007189)) (node (lf 7852630117) (lf 101160975794184) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 6509830161) (lf 83569326358544) (lf 6509830161) (lf 6509830161)) (node (lf 11585104751532957843482) (lf 105564659515436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584210991) (lf 6174736396) (lf 7584210991) (lf 7584210991)) (lf 3260709))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 11677319184) (lf 1417261) (lf 1417261)) (node (lf 12027736550504854511682) (lf 1135012667536048192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500640313) (lf 6980042788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496403) (lf 3309929) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362444817) (lf 7084324427007554584600) (lf 4362444817) (lf 4362444817)) (node (lf 12986944728738600517664) (lf 7248535622) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 8658067553)) (node (node (lf 10478164982626875817996) (lf 3383707) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9076653869361651826838) (lf 102265856589882) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 6980075528) (lf 7047274535) (lf 7047274535)) (lf 3326221)) (node (node (lf 352291) (lf 85769423388688) (lf 352291) (lf 352291)) (node (lf 1581213) (lf 963864884700430380) (lf 1581213) (lf 1581213)) (node (lf 7584194665) (lf 134148204068876) (lf 7584194665) (lf 7584194665)) (lf 3162411))) (node (node (node (lf 5033271307) (lf 3195211) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 12885426192) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 16643981424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389615675) (lf 134148204068900) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9150359763266782461976) (lf 1466419) (lf 1466419)) (node (lf 876645) (lf 6979420168) (lf 876645) (lf 876645)) (lf 8658034753)) (node (node (lf 1564833) (lf 11275206723) (lf 1564833) (lf 1564833)) (node (lf 66524279136281) (lf 11275206752) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 828743699054886924) (lf 7315742795) (lf 7315742795)) (lf 3490073)) (node (node (lf 10773348923200854310916) (lf 105564391079952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 1135001672419639340) (lf 532543) (lf 532543)) (node (lf 1675407238955417700) (lf 828743701202665492) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3277107)))))
set_option maxRecDepth 524288 in
private def p9007 : Prog := (q (q (ReplayFast.packedGroup 6 0x2dc09e80ee816f0a6405d830880d702dc05c806a8237046c05c81ac823709ac05d82c480d701ac14d409f82a6027a050c00f0142003c0ae4027814e009a08bc15f024102b60cf80ac80fb054403e404d83d6071c0264073801601ca077c2a5016e0c3a004c10b0011017602b806a8093033402440098012017206dc1a5027d010e033804280f3019c08b4043836e010a020c0790081018e031811a80d7036c03540bf83160a0202fc0ef017e017a027c129008a037c027409d872e064c1cd402b824606a404e802a831702f416c4143828605f20aac39303220e5200bc007002d04c60a6807c804f020c007802703e1005e0198016820f05340b0818b02a902b6096806701590326033810680930324024411d8432044a08ac1350262045208cc1350262057c08e4113826a04cc0894115803e0452069c1c501a5034600a811880e301c4068412581d60242058c125016206c605e80b705e90496092829e83530ab405b8300824b0a9c05c828e81630bbc058831082470bcc04e8314802f00540bb8149002d028e0af80a3030d01d606f8074808301140204065824a0194091415782a2087209cc31302720b0a0a7c0ef041608b40ab405580aa055a08dc1b30252046a059c14f062202cc183417183520062021c12d008504e6094830e81af04e416540c385c202ec1434061837a030a02dc0e500c2022402d40c38186035a09bc0e9012103860368045026d010e021811e813703840b840998132026a09bc249026d06be17e80df05cd045e0f18116835b09c405b82c480eb011403a40d1838606e4068413d837a035e03680d7025204f200bc0170099066e0c480df0335068e0d181aa824f039c0484065824e049202fc06500bd000600780a1000104860d88120827309d405d82c881bb0c7c18880dd061502c605c80bb053d027605c80bb0545026e04e809a815f02bc05d80b104f5043e0d68138814b0e5c0bb839881370e3c04d8366813b029404e836480d706fc035810e815f0a1405782d4827306bc14241238576048c15c41278252049c17b4125857e0bf409282f8821f035c09c810e82e301ac0b841cf856e02f413341718252070c0b880d0802f074400b402b817a0a4a013c1d502b900060158001004d06be05b82da835b02e405d827e82cf09140cc4047824e011a04fc011043901de04f807682c3002c0d6415780ce059a068c1c3041901de00e816100ed01d60c480d08027055c0098074835b053403f416b801e01fa050c1d503e201fa00dc007006602840d4801a82bb007c012415582aa057206ac16b043901760258018809b05540ad4047808e035402e804c829f02f405a83048103053c040413d827a0812039c14d03ee01ca0d4c1cf00fd00a600f802882270554089402983e2075401441878292085a01ec0530079034e0aa801501a505b6008803b02da08720a7c1e503dd04e60f3820e823f067c0d440ad836e02b2076c051033e03b2083c1df0271035e06f80450312021a027c06d009d03560c38198817f081c10840ad8272053c0d3406181ca041c0d681af00c100fe0808201039203b401f80bf01a9018604480ad00c2035a002c00503f5030e042808e8087053c09c40418086010406181ff023d075e0eb823c83ef05740c5c1c703d505c6109813d845a04f20b3c12d036e045a077c051033e03ba02bc085011901560cf8051020204b40db8067025e089c11482010222082407780ed00aa015c0d481a701fe00740b08179006a059c11c81f703fa051c03b80c3031605c40d54215812602a20f0c151014e020c0b5c23502d5077e0f08056837308bc08b416980a2015a0a7c209045104ee0db811b825a04e207fc1a7029e06a204ac00b0475003600681688103053c0ef405f81fe06e202dc05f00b501ce039808080f701cc03d407780ee025208bc12f0275044e089811681a7044c08d40878206034a03ac075010d01f6039807c818b01e4062420d81fe0ec2087c0ff021d0466089811880b3085402c41f3841a07ca0ebc20d03ad0016112800483ab08940ea420984a60942103c253041106ae12b81aa8393095c0e4420184ae081a0f3c2570401079611f8240839b090c1104147849a051a0d5c2550355051e119814680b3079c02c41c983ca0162002c1cd0009047e0e4800481db040407640ef820203ba08ac115023d048608a8120823b045408e4139825e04e209bc12f026d0426037824a8107054404140d78212035a06ac10901a9012608480488493013411581dd84920772101c2490405091e028805483c7019c1188055042a078a09ec12f027908de1248246818701e406141d1846e042e11281d0815b042c056424f836a069a0edc22503b506e60dc810e849704bc0e0813a83fb09340fe40d1820603420f0c2290223094c0f04107820e0442117c213045b08bc1164081829a020211dc07f002e073e0f5824f039d08d60e581ec843b01cc040421782ee059a0efc1a502fd020e039800f010507660af81668397090c11d418d839609040bf4083814e020a024c18d009203520d8c21d049a07a20b6c1ef047e07620b4c053005501760ef822f0495016e02e805b015a06c406b413f82da04fc0b441c5838a085a0fbc24d03ed071e0e3823483ff072c0ff4219838e086204cc0a3014202641b4407f80e601fa1d8c071021d) (ReplayFast.packedGroup 6 0x8a403380c902ca04440c08185031e091c01f801d0072074c0124001801a003c03580f90002000c07380148007011c035800f01f2000401a801b002200c400a8061016a0024019400180ae003c03580f101ee016400880050002033c003804f0092002c001812900a5002e035800f008e03dc02c80f1002e008c01e800b025a004a003c007008d0006035800f01e203dc02c8011000200160358047004e00a40168019000a00ba00ac01505a5015e00a8056808b00540224059802a0b32029c015021d013e00a8064809b005412d404b802a0962020c015052900f600a82b2807700541484035802a0bfa019c01505d500c600a8302805f005415f402d802a0bb2015c015052500a600a8262804f00541304023802a0ad2010c0150515006e00a82c08033005417e40178576005607a800f801e0046044809100a9003e0068047000e011c09c80bd0161003609b8054801702ac00b4001800200a2004c05b00fd001e00080a48007003c00a400180aa0244065806b0002000c1ad813103e2076c1a28011005e0d2c01a8341007a0d62001c00100060cfc066835d00420d5a001c06b00fa07ac0e381ed03960544026400180d6002c03d81f103b600bc001800100620e82000c0cd029a000c035800b00f607bc0f2800100760064025801b06f10006066814d000601ac0038033000202841d6400786e2000e001800706e600cc0134007819a000c035800b00f607c40ea8007001a00241bb4007819a039c1b08007005600cc0d280fd0555000e066806b001601ec0f781e50006039c0168177011a02a4079809301ae008a016c0cd00d6002c03d81ed039607c40ea8041001a02340bb80cd01c603a407580e701fa00b40d280a306d9010604080068007002c001803b8076001a018c38906ea00d401e83ae805f01540638090804b00bc018802480770644039402381b203f407d8022802f00ec07a808b003e02d403f400f802e012c007403b81ea01a201bc06f00da007a011c277053a0abc02f82a08003054c00080a10756014c1c2400580a206d40968004803f008c00f80fd04e5007e137803704ca03cc00f8268806f01ac07d8266804701ac1334005800a00dc03c4013821208a41048111044e080403781c1033e05a408f8247029e03b407f824f004600d403b80c103f607e40ed81e5007605f4009813c800b0424114811100de001401c82468027062408181090452082411582370406077411381c10252037c03a804f01c2023c0cd8179006a056400981f503ca07fc0bf80c5010e047a004c1a5002200240a28070805b0c5c05b82c700ba0c32010c1a50105003e1a98349067a0d340078350800b04b40848229041204441138201046206dc080811f01da01440b4819f029e00840d3817900820164042802d00090226075805481070544041808903c101a605780e9012202ba02ac05500d202fa02cc105005e0162040c06b02ee036a00ec1630101001600e800500ed01ce0a6814300e501a607a80ae808f0154045804701ea0c42023c047024a01a2023c04701fa0c82023c1a1063a0c8404a8047059d025607b8311054e03ec0d8408f8312037c05c4069821a01a2001c1510096000c0ab40558116015407d82ca80ab022c04b808f05c20b7c12f825d012a015416b409581e6022a047c0fd015d02360bb808b80d60bd2043c175010d0206040814680af02bc073802b815e015c075802a80af022c05780e901c6023404780570279023e03580c30511023603581cf0579022e03580ba8033012c00c4017869e0e941d383a3002e0daa040c183033a05ec0d9806702cd01a606e82dd01b201a405982a68013020404f400382da07c40018008809b05dc026815a802b0e0c1a1837b06be029c0a8838106fa0dfc00a8191020d00660a58018801b01ac006404585260a240228290811307bc0a2818c810f0224077403f811200fa042c08903910166044805880cf02240d5404584ce04a404580450456019c07c829480cf019c07b82cc808b022c0c480df008a080c0438085011a09e2045c09b051902260478089066e0ccc19a8325022a088c0f9808b0661022609a812f0636022410d81cd022a0ce40bb833a8113044c0448326811f0cbc1958329065a046408e821e8117029c0b04089826a04cc068407f80fe0c1418380bd052d01fe03580f505c501c60a880d4801b00cc00640698112022a023c12d00e100a608d809d07210066008809f02da00640f8400f82a2003a00fc215029d001e0038346801f007c041811702be029c007812b03c1001e1b1838b071a05dc0a48033000e01ac0478386802b0054005810b00fe0254083802900d207a40dd804701a501360a08098805305340268160801f003c014816a823705540cb8195073d043e0d782ba8217002c0b8402786e60e741d78027075103be0b981a281af0d54019836e8033042c001801881870ba405e82e481770a4417d80bd05e102e60de8198816f0c8c18c80bd056102be03582d0813301ac0c3406780ce04ea047c15d03ae0762046c0e7011d01ae046806b024e02ba035c099016e024c03580f701e203e404b80d7018602e40a7827d01760b5a05cc28301760b7a05bc06b021d02c613682a902520a92035c09101ce01aa046c097016101ae04880eb011a024404b802b01120214074811b00d6)) (q (ReplayFast.packedGroup 1 0x154007804700d600040088045001205bc08280e5003e00ec0158129006e0704025804d01ee03e4078805900820084031812d033e014402180ad044e) (ReplayFast.packedGroup 0 0x1a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9007 : (runProg 5 (evenMask 217) (s9007,get4 s9007 0) p9007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h94 h98 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u108 := (R u104 (R u100 (R u98 Z1855 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u98 Z1951 98) 102) 104)
  have u110 := (R u104 (R u102 (R u98 Z1961 98) 102) 104)
  have u118 := (R u104 (R u102 (R u98 Z1962 98) 102) 104)
  have u70 := (R u104 (R u102 (R u98 Z1963 98) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s9007 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R (R Z4777 u20 20) u42 42) u72 72) u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5415 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3018,(R Z7115 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z249,Z3665,Z249,Z249⟩,⟨(R u24 Z1088 24),(R (R Z4856 u72 72) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1896 u38 38),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3177,(R (R Z7630 u116 116) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),Z3847,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1248,Z4951,Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z751 79),Z4305,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1413,(R (R Z5311 u20 20) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2707 49),(R (R Z6898 u70 70) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R Z4786 u72 72),Z948,Z948⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5605 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3025 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R Z4887 u42 42) u72 72) u106 106),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2261,(R (R Z6067 u70 70) u99 99),Z2261,Z2261⟩,⟨(R Z3201 u30 30),(R (R (R Z7812 u101 101) u110 110) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z3861,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5057 u20 20),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3323⟩,⟨⟨(R u15 Z763 15),(R Z4739 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u90 Z1434 90),(R Z5349 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2777 u38 38),(R (R Z6944 u70 70) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z4795 u72 72) u112 112),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1657 u88 88),(R (R (R Z5735 u42 42) u106 106) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z3085,(R (R Z7233 u82 82) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1186 24),(R Z4903 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6199 u82 82) u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),Z3874,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1364,(R (R (R Z5201 u20 20) u42 42) u106 106),Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R (R Z6825 u68 68) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨(R u15 Z768 15),(R (R Z4748 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5369 u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u63 Z2824 63),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3644,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u24 Z1077 24),(R Z4827 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1787 u36 36),Z5752,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3094,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z470,Z3810,Z470,Z470⟩,⟨(R u24 Z1197 24),Z4946,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2477,(R (R Z6619 u101 101) u116 116),Z2477,Z2477⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z741 15),(R Z3985 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1394,(R (R (R Z5261 u20 20) u42 42) u106 106),Z1394,Z1394⟩,⟨Z2658,(R (R (R Z6879 u68 68) u110 110) u118 118),Z2658,Z2658⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4768 u20 20) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5406,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2921 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z889 u26 26),(R (R (R Z4780 u20 20) u72 72) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5417,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3019 63),(R Z7116 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,⟨(R u24 Z1089 24),(R Z4857 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2248,(R Z5872 u120 120),Z2248,Z2248⟩,⟨Z3182,(R (R Z7655 u99 99) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),Z3854,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1259 u26 26),(R (R Z5005 u42 42) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2515 49),(R Z6736 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z759 15),Z4307,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 Z1422 90),(R (R Z5320 u42 42) u106 106),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2755,(R Z6900 u70 70),Z2755,Z2755⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4787 u72 72),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3036 63),(R Z7171 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3760,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1129,Z1129⟩,⟨Z2358,(R (R Z6071 u70 70) u101 101),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z7813 u101 101) u110 110) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5070 u20 20) u120 120),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2543 49),(R (R Z6816 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨(R u15 Z764 15),(R Z4740 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u90 Z1435 90),Z5351,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2778 u38 38),(R (R Z6977 u70 70) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z4797 u72 72),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5736 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3086,(R (R Z7235 u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u24 Z365 24),Z3765,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1190 24),Z4939,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6571 u99 99) u101 101),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z689,Z3875,Z689,Z689⟩,⟨Z1366,(R Z5207 u20 20),Z1366,Z1366⟩,⟨(R u49 Z2550 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4750 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5371,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2860,(R (R (R Z7031 u70 70) u110 110) u116 116),Z2860,Z2860⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3645,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u24 Z1079 24),(R (R Z4835 u72 72) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1789 u36 36),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3096,(R (R Z7286 u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3813,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u24 Z1198 24),(R Z4948 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2478 u40 40),(R (R Z6623 u101 101) u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z743 79),(R Z3987 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1400,(R (R Z5265 u20 20) u120 120),Z1400,Z1400⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z6881 u68 68) u116 116) u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3418⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4769 u20 20) u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5412 u112 112) u120 120),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2966,(R Z7041 u82 82),Z2966,Z2966⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z4781 u20 20) u72 72) u120 120),Z917,Z917⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5457 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3023 63),(R (R Z7150 u101 101) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1092 24),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2249,(R (R Z5995 u68 68) u99 99),Z2249,Z2249⟩,⟨Z3194,(R (R Z7679 u108 108) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z3858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1260 u26 26),(R Z5009 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨(R u15 Z761 15),(R Z4733 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1425,Z5341,Z1425,Z1425⟩,⟨Z2764,(R (R Z6902 u70 70) u82 82),Z2764,Z2764⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4788 u72 72),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1606,(R Z5651 u120 120),Z1606,Z1606⟩,⟨(R u127 Z3063 127),(R Z7172 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3762,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R Z4901 u72 72) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2364,(R (R Z6091 u70 70) u116 116),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R (R Z7817 u101 101) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,Z3866,Z588,Z588⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5081 u42 42) u106 106),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2545 49),(R (R Z6821 u68 68) u101 101),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3325⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1470 u30 30),Z5361,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2779 u38 38),(R (R Z7015 u70 70) u101 101),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R Z4798 u72 72),Z1046,Z1046⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5750 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3087,(R Z7237 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1192 24),Z4940,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6591 u99 99) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z694 u30 30),Z3880,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1390,(R (R Z5219 u20 20) u120 120),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R (R (R Z6874 u68 68) u108 108) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4751 u20 20) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R (R Z5400 u42 42) u106 106) u120 120),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨Z2870,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2870,Z2870⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),(R (R Z4846 u72 72) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z1892 u38 38),(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3125 63),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3817,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u24 Z1202 24),(R Z4949 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2479 u40 40),(R (R Z6719 u68 68) u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z4241 u20 20) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1401,(R (R (R (R Z5295 u20 20) u42 42) u106 106) u120 120),Z1401,Z1401⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6882 u68 68) u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3434⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z4772 u20 20) u72 72),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5413 u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7109 u99 99),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4783 u20 20) u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5491 u42 42) u106 106) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z3024 63),(R Z7151 u101 101),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3758,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1095,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1095,Z1095⟩,⟨Z2252,(R (R Z6019 u68 68) u116 116),Z2252,Z2252⟩,⟨(R Z3200 u30 30),(R (R Z7680 u108 108) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5055 u120 120),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2524 49),(R Z6747 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨(R u15 Z762 15),(R Z4735 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u90 Z1431 90),(R Z5348 u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2776 u38 38),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z4792 u42 42) u72 72) u106 106),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z1629 u30 30),(R (R (R Z5734 u42 42) u106 106) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z3075,(R (R Z7200 u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z4902 u72 72) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6095 u70 70) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R (R Z7849 u110 110) u116 116) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2546 49),(R (R Z6824 u68 68) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨(R u15 Z767 15),(R (R Z4747 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1471 u30 30),(R (R Z5366 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 Z2815 63),(R (R (R Z7027 u70 70) u108 108) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3642,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1076,(R (R (R Z4806 u42 42) u72 72) u106 106),Z1076,Z1076⟩,⟨(R Z1786 u36 36),(R Z5751 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3091,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z460,Z3799,Z460,Z460⟩,⟨(R u24 Z1196 24),Z4941,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2476 u40 40),(R (R Z6595 u99 99) u118 118),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z695 u30 30),Z3881,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1392,(R (R Z5255 u20 20) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4765 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5404 u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u24 Z2872 24),(R (R Z7035 u70 70) u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,(R (R (R Z4852 u42 42) u72 72) u106 106),Z1086,Z1086⟩,⟨(R Z1893 u38 38),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨(R u49 Z2510 49),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z4243 u20 20) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1404,(R (R (R Z5307 u20 20) u112 112) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2706 49),(R Z6889 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3437⟩,⟨⟨(R Z887 u20 20),(R (R Z4773 u20 20) u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5414 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7113 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3559⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9007 ok9007)
