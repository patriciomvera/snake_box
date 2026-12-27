import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s15648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135023662652194900) (lf 90117) (lf 90117)) (node (lf 1089973376620322962) (lf 9003074038853966594068) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16443613413) (lf 107213926793240)) (node (node (lf 24740957921293) (lf 1004411579695415334) (lf 24740957921293) (lf 24740957921293)) (lf 16980091053) (lf 7718199347) (lf 1135026961187029008)) (node (node (lf 8117288054694580748428) (lf 1004423676470984774) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 15906611341) (lf 2072701) (lf 1117012562409111576)) (node (node (lf 1400875) (lf 8707754990291166740488) (lf 1400875) (lf 1400875)) (lf 991319) (lf 3211559) (lf 7084333445201925619756))) (node (node (node (lf 4630585349) (lf 1004410478170505224) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220161174) (lf 891816085010481208) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577781927) (lf 100059182202896)) (node (node (lf 2214731785) (lf 1098983323848310826) (lf 2214731785) (lf 2214731785)) (lf 140750441922748) (lf 13724936101522781798484) (lf 864783491727163416)) (node (node (lf 1826967) (lf 1062977070374420584) (lf 1826967) (lf 1826967)) (lf 6241820755) (lf 115457138689183988937637950) (lf 774704904257503260)) (node (node (lf 1417261) (lf 891789696731381772) (lf 1417261) (lf 1417261)) (lf 9224371956933029609626) (lf 3178821) (lf 954857685445673004))) (node (node (node (lf 4765048839) (lf 882810539720867852) (lf 4765048839) (lf 4765048839)) (node (lf 67623924949035) (lf 1098999263142838328) (lf 67623924949035) (lf 67623924949035)) (lf 16846250155) (lf 981877083783626768)) (node (node (lf 3691192343) (lf 127556167467064) (lf 3691192343) (lf 3691192343)) (lf 117661100425350) (lf 16712130775) (lf 864786790262095896)) (node (node (lf 1876137) (lf 8707529810309797806088) (lf 1876137) (lf 1876137)) (lf 64327672045637) (lf 8658067577) (lf 963856088607408156)) (node (node (lf 12684992653) (lf 9003074034455920082956) (lf 12684992653) (lf 12684992653)) (lf 139103053717661) (lf 3514795) (lf 7896071250339426730030))) (node (node (node (lf 79790579942186610048679940) (lf 1004410478975811604) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 68723570860077) (lf 8707854098070271393852) (lf 68723570860077) (lf 68723570860077)) (lf 1957999) (lf 100062001020944)) (node (node (lf 14698111115) (lf 1099000917242314812) (lf 14698111115) (lf 14698111115)) (lf 1053962173196812426) (lf 1153058410315284712) (lf 963875879145439256)) (node (node (lf 1035927981531660455) (lf 945830694041878536) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1098995421161226388) (lf 3195149) (lf 9150368779262130241576)) (node (node (lf 3154452497) (lf 7305757411287486660628) (lf 3154452497) (lf 3154452497)) (lf 1925351) (lf 3178869) (lf 9150449853951027707962)))) (node (node (node (node (lf 155659) (lf 1135024762163822678) (lf 155659) (lf 155659)) (node (lf 2007219) (lf 8707709970787567370278) (lf 2007219) (lf 2007219)) (lf 1876165) (lf 774711497837576227)) (node (node (lf 9887652997285959254020) (lf 1062954526560845862) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 532543) (lf 16577880275) (lf 774704900767711256)) (node (node (lf 8117414157133615890572) (lf 1099000917913403462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 50033618214931) (lf 68727329235005) (lf 1135043453861691416)) (node (node (lf 102816082665643) (lf 6936642381429482881036) (lf 102816082665643) (lf 102816082665643)) (lf 8120967253) (lf 3211569) (lf 9297942734051098345516))) (node (node (node (lf 9463472261) (lf 1004418174752014344) (lf 9463472261) (lf 9463472261)) (node (lf 35737953558553) (lf 1098981670956531768) (lf 35737953558553) (lf 35737953558553)) (lf 16712016103) (lf 136347495104528)) (node (node (lf 5570453523) (lf 1004410480989077554) (lf 5570453523) (lf 5570453523)) (lf 581699) (lf 16443662549) (lf 1116985074618007576)) (node (node (lf 4362346525) (lf 5460866824533992112136) (lf 4362346525) (lf 4362346525)) (lf 51132995625029) (lf 2105567) (lf 783712103512260636)) (node (node (lf 33538124898317) (lf 1098955282677432332) (lf 33538124898317) (lf 33538124898317)) (lf 68725987057755) (lf 3342661) (lf 981879283209945132))) (node (node (node (lf 13355786375) (lf 1004423672578670604) (lf 13355786375) (lf 13355786375)) (node (lf 103916399648939) (lf 7305793462074738245692) (lf 103916399648939) (lf 103916399648939)) (lf 1639370194860933164) (lf 783720896249823248)) (node (node (lf 14429642887) (lf 882810542942093372) (lf 14429642887) (lf 14429642887)) (lf 7047012421) (lf 16577781975) (lf 1135002771930857496)) (node (node (lf 1368103) (lf 8560036922513145774088) (lf 1368103) (lf 1368103)) (lf 121510330785989) (lf 17249050817) (lf 6420241649148895789096)) (node (node (lf 3154468903) (lf 6936741465019331723284) (lf 3154468903) (lf 3154468903)) (lf 778319) (lf 3260771) (lf 95663954706478))) (node (node (node (lf 11275411588) (lf 1004423673115541524) (lf 11275411588) (lf 11275411588)) (node (lf 68723839311901) (lf 8560181070686570725444) (lf 68723839311901) (lf 68723839311901)) (lf 1958063) (lf 1116994970222805008)) (node (node (lf 18143888187405) (lf 1004413780731969604) (lf 18143888187405) (lf 18143888187405)) (lf 1663117) (lf 140754200461544) (lf 1135012667535654936)) (node (node (lf 1384489) (lf 1098953083654176776) (lf 1384489) (lf 1384489)) (lf 135804116164807) (lf 3326221) (lf 9297978760649094119464)) (node (node (lf 4362444817) (lf 8560136008302017871892) (lf 4362444817) (lf 4362444817)) (lf 1925315) (lf 3187075) (lf 8043735284817523802176)))) (node (node (node (node (lf 1204357) (lf 860264503768612872) (lf 1204357) (lf 1204357)) (node (lf 2007189) (lf 8560136020396645777450) (lf 2007189) (lf 2007189)) (lf 6912794663) (lf 1116987273641484332)) (node (node (lf 11611119757) (lf 105014769418282) (lf 11611119757) (lf 11611119757)) (lf 1581247) (lf 16309182643) (lf 954848888546885656)) (node (node (lf 1319055) (lf 1004423677276291154) (lf 1319055) (lf 1319055)) (lf 133605092925651) (lf 139104664527037) (lf 7084306414808068325404)) (node (node (lf 102816082649227) (lf 6936741460621285212172) (lf 102816082649227) (lf 102816082649227)) (lf 8120868889) (lf 3211577) (lf 7084387488397454164012))) (node (node (node (lf 10000375941) (lf 860268902083624972) (lf 10000375941) (lf 10000375941)) (node (lf 66524279136281) (lf 1044942872669356088) (lf 66524279136281) (lf 66524279136281)) (lf 16712016041) (lf 85768349646864)) (node (node (lf 10182728842672787832836) (lf 1062954527366152242) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1630403) (lf 16980549861) (lf 864785690750451736)) (node (node (lf 6509830169) (lf 7231754255613330292744) (lf 6509830169) (lf 6509830169)) (lf 46734814781461) (lf 2056415) (lf 9150404801462079504412)) (node (node (lf 7315365933) (lf 8707709956493916209164) (lf 7315365933) (lf 7315365933)) (lf 68725718605853) (lf 3227987) (lf 9298276000423524368428))) (node (node (node (lf 13355901063) (lf 1098983321835044876) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150620029082) (lf 8560181066288524214332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941739) (lf 1116987273641295888)) (node (node (lf 3825410069) (lf 945860937725395004) (lf 3825410069) (lf 3825410069)) (lf 7047012361) (lf 2039929) (lf 100062001020952)) (node (node (lf 88859811120682653817520134) (lf 7305676339897124077576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 117112149942421) (lf 3162371) (lf 9150359772062875484200)) (node (node (lf 855780147877691534) (lf 891794094777892884) (lf 855780147877691534) (lf 855780147877691534)) (lf 876645) (lf 3178861) (lf 1135002771931267118))) (node (node (node (lf 9597722763) (lf 1099000914557960212) (lf 9597722763) (lf 9597722763)) (node (lf 106115557187741) (lf 9003074065242245660740) (lf 106115557187741) (lf 106115557187741)) (lf 1958121) (lf 981890277923356688)) (node (node (lf 51131384569869) (lf 1044942878508122180) (lf 51131384569869) (lf 51131384569869)) (lf 1941701) (lf 16980599027) (lf 981901273039798296)) (node (node (lf 31338833174537) (lf 8117414143935113560072) (lf 31338833174537) (lf 31338833174537)) (lf 1108007568553853078) (lf 3227925) (lf 864783493874843688)) (node (node (lf 11289920813158002606098) (lf 8117450179329202356244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852597349) (lf 3416479) (lf 981890278326222912)))) (node (node (node (node (lf 1597579) (lf 1004393985495842824) (lf 1597579) (lf 1597579)) (node (lf 65424767508531) (lf 8560181056392919564330) (lf 65424767508531) (lf 65424767508531)) (lf 15638257831) (lf 85763786211344)) (node (node (lf 5301985295) (lf 945860936517435434) (lf 5301985295) (lf 5301985295)) (lf 1581121) (lf 112434676557187077582389332) (lf 1134992876326060056)) (node (node (lf 1269903) (lf 1044957723861254236) (lf 1269903) (lf 1269903)) (lf 8043744303020015894674) (lf 9445872513900345000124) (lf 6715389547731715719196)) (node (node (lf 1053944579064430763) (lf 8707628891700623392780) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 991257) (lf 3522875) (lf 9150449846254446313516))) (node (node (node (lf 1613957) (lf 105012756152332) (lf 1613957) (lf 1613957)) (node (lf 66524279021593) (lf 1062958370958917688) (lf 66524279021593) (lf 66524279021593)) (lf 7315742763) (lf 783718697226534928)) (node (node (lf 10182981046451145187332) (lf 122608834625592) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11953940565910645915652) (lf 8121147447) (lf 1116987273641295896)) (node (node (lf 352291) (lf 8707493781512778776584) (lf 352291) (lf 352291)) (lf 6241820693) (lf 2023615) (lf 9150449837458353291292)) (node (node (lf 11611234445) (lf 8560181039900245147660) (lf 11611234445) (lf 11611234445)) (lf 68725718556701) (lf 3375457) (lf 7084387489496965791790))) (node (node (node (lf 1140924423) (lf 122605479067668) (lf 1140924423) (lf 1140924423)) (node (lf 35738222026797) (lf 8707773033276978577468) (lf 35738222026797) (lf 35738222026797)) (lf 2072813) (lf 95663954444304)) (node (node (lf 10537361547) (lf 1044957721713770556) (lf 10537361547) (lf 10537361547)) (lf 860169) (lf 8121032761) (lf 963872580610506776)) (node (node (lf 100617059360903) (lf 846751500763332616) (lf 100617059360903) (lf 100617059360903)) (lf 134705007206549) (lf 3293443) (lf 7084333443002902364200)) (node (node (lf 3154485289) (lf 1044916484390191124) (lf 3154485289) (lf 3154485289)) (lf 106994141370981130044981282) (lf 3309933) (lf 9150449851752004452406))) (node (node (node (lf 11476885643) (lf 122606687027238) (lf 11476885643) (lf 11476885643)) (lf 12953559197) (lf 140753462198504) (lf 6443089936)) (node (node (lf 103914386137229) (lf 1098986074036666436) (lf 103914386137229) (lf 103914386137229)) (lf 1941645) (lf 16846250203) (lf 117654187327512)) (node (node (lf 11342766217) (lf 7305793433487435923464) (lf 11342766217) (lf 11342766217)) (lf 5839167513) (lf 3391773) (lf 963862685677174824)) (node (node (lf 16308953267) (lf 8117513229723985657876) (lf 16308953267) (lf 16308953267)) (lf 7852564549) (lf 3506559) (lf 981901273442500692))))) (node (node (node (node (node (lf 155653) (lf 981902372954128470) (lf 155653) (lf 155653)) (node (lf 1548467) (lf 882796790993584166) (lf 1548467) (lf 1548467)) (lf 1941733) (lf 117660831105048)) (node (node (lf 9887580933094851559428) (lf 1004423674323501094) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 16980091037) (lf 16577896691) (lf 136347495694352)) (node (node (lf 8117414157133615939732) (lf 1044943978019749958) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1062970471896088716) (lf 70926889558125) (lf 1135026961187029016)) (node (node (lf 32438747504683) (lf 8707908112678497615880) (lf 32438747504683) (lf 32438747504683)) (lf 712729) (lf 3162411) (lf 7822203208151649861676))) (node (node (node (lf 1409392645) (lf 891817738707189768) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220062870) (lf 990895278289027128) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15503777959) (lf 102258473893904)) (node (node (lf 10035172900632860393480) (lf 860290894866645042) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 1153027620231151776) (lf 13724936103172250566740) (lf 954855485616750616)) (node (node (lf 8191210140627507527822) (lf 1099005865245966440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5704933445) (lf 2105595) (lf 9150359765465805717532)) (node (node (lf 4094009387) (lf 990868890009927692) (lf 4094009387) (lf 4094009387)) (lf 9224371956382669815962) (lf 3227973) (lf 9150539918246993887276))) (node (node (node (lf 9597689991) (lf 1004410478438940684) (lf 9597689991) (lf 9597689991)) (node (lf 94902964506261946789871642) (lf 1062977062656868408) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 15772246187) (lf 92365419511824)) (node (node (lf 12282159251) (lf 127558314950712) (lf 12282159251) (lf 12282159251)) (lf 126457193447558) (lf 16712130743) (lf 963865983540641816)) (node (node (lf 1417349) (lf 9002677715489687502856) (lf 1417349) (lf 1417349)) (lf 51132995510293) (lf 8658067553) (lf 981870487116922908)) (node (node (lf 15906349229) (lf 747678905762365460) (lf 15906349229) (lf 15906349229)) (lf 16980353181) (lf 3539297) (lf 864786792409727022))) (node (node (node (lf 92368171745412) (lf 1004411578487455764) (lf 92368171745412) (lf 92368171745412)) (node (lf 68723570860061) (lf 8707908141265799938108) (lf 68723570860061) (lf 68723570860061)) (lf 7449927727) (lf 1116992771199516688)) (node (node (lf 14698373275) (lf 891820491177246788) (lf 14698373275) (lf 14698373275)) (lf 1663173) (lf 140754200477940) (lf 981890277923356696)) (node (node (lf 1035923583082487942) (lf 990866690986672136) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9003002017000365523092) (lf 3244301) (lf 9297942731852075089960)) (node (node (lf 4362461201) (lf 7453331363877431509012) (lf 4362461201) (lf 4362461201)) (lf 1990887) (lf 3277173) (lf 954865382027067450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409160794) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443138197) (lf 8707908129171172032550) (lf 16443138197) (lf 16443138197)) (lf 1892455) (lf 774711499381112872)) (node (node (lf 9887652997286160605188) (lf 1098983323579875366) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 516155) (lf 16577880243) (lf 783712100156669976)) (node (node (lf 86441664369572614215221262) (lf 1004423676739420234) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 102158438002440724053245970) (lf 68726792364093) (lf 6346436651858344083484)) (node (node (lf 96218878664843) (lf 8707529812508821061644) (lf 96218878664843) (lf 96218878664843)) (lf 6510256153) (lf 3162419) (lf 7084369473998944649260))) (node (node (node (lf 10000343173) (lf 1004423672310235144) (lf 10000343173) (lf 10000343173)) (node (lf 66524816023607) (lf 891820483057057848) (lf 66524816023607) (lf 66524816023607)) (lf 15638257833) (lf 138546786795536)) (node (node (lf 14161191059) (lf 1004423675128807474) (lf 14161191059) (lf 14161191059)) (lf 614467) (lf 16980582645) (lf 1134999473395925016)) (node (node (lf 6509830173) (lf 6272523563778688778248) (lf 6509830173) (lf 6509830173)) (lf 64327672045651) (lf 2105535) (lf 9150368772665060474908)) (node (node (lf 59927477723179) (lf 7231970430594467725324) (lf 59927477723179) (lf 59927477723179)) (lf 53332555816989) (lf 3162443) (lf 9298140892434703007788))) (node (node (node (lf 11208351879) (lf 1044940126306500620) (lf 11208351879) (lf 11208351879)) (node (lf 138001394393259) (lf 8560172059089269456956) (lf 138001394393259) (lf 138001394393259)) (lf 1639378441399517228) (lf 819749693805658128)) (node (node (lf 14429905047) (lf 1004410481660166204) (lf 14429905047) (lf 14429905047)) (lf 4765294601) (lf 16577781943) (lf 837769590141796376)) (node (node (lf 30239724216359) (lf 765686707202113544) (lf 30239724216359) (lf 30239724216359)) (lf 134705007206611) (lf 2105593) (lf 6862963506918730334248)) (node (node (lf 3154468879) (lf 9002776801278559600660) (lf 3154468879) (lf 3154468879)) (lf 1827035) (lf 3309923) (lf 963865984212058158))) (node (node (node (lf 2885787659) (lf 1044940126843371540) (lf 2885787659) (lf 2885787659)) (node (lf 68723570745373) (lf 8707755023276515573828) (lf 68723570745373) (lf 68723570745373)) (lf 16040943791) (lf 105558351282192)) (node (node (lf 33537050976269) (lf 945863686705791044) (lf 33537050976269) (lf 33537050976269)) (lf 14832722117) (lf 2056315) (lf 6443089944)) (node (node (lf 3825541159) (lf 7231970428395444469768) (lf 3825541159) (lf 3825541159)) (lf 1108007568553951430) (lf 3457297) (lf 7084387486198430908456)) (node (node (lf 4362412049) (lf 8707709960891962720276) (lf 4362412049) (lf 4362412049)) (lf 1990851) (lf 3219847) (lf 954868680561950784)))) (node (node (node (node (lf 1138823) (lf 1004379691844468744) (lf 1138823) (lf 1138823)) (node (lf 134153036513428) (lf 8707709972986590625834) (lf 134153036513428) (lf 134153036513428)) (lf 16040927463) (lf 117660831187030)) (node (node (lf 774704907278172292) (lf 860290894329774122) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564859) (lf 2007157) (lf 981870486713761816)) (node (node (lf 1564833) (lf 1044957723190165586) (lf 1564833) (lf 1564833)) (lf 118211795902611) (lf 139104664395965) (lf 9150341751067296202780)) (node (node (lf 129205167055019) (lf 7231889365801174908940) (lf 129205167055019) (lf 129205167055019)) (lf 991329) (lf 3359035) (lf 837764095133827116))) (node (node (node (lf 1155205) (lf 860278797688422412) (lf 1155205) (lf 1155205)) (node (lf 35737953443865) (lf 1062957271447273528) (lf 35737953443865) (lf 35737953443865)) (lf 1117020816129425576) (lf 1116978477548142608)) (node (node (lf 10182981046451145187346) (lf 105015977410616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1663171) (lf 16980549845) (lf 954857684640038936)) (node (node (lf 6510092321) (lf 7305541231908302716936) (lf 6510092321) (lf 6510092321)) (lf 64327135158293) (lf 2056383) (lf 837755299040804892)) (node (node (lf 7315234829) (lf 7305793435686459179020) (lf 7315234829) (lf 7315234829)) (lf 68725987057749) (lf 3277139) (lf 6863008546213539004462))) (node (node (node (lf 13356032135) (lf 860278798225293332) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150619963546) (lf 8707755018878469062716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906726061) (lf 837765192095219728)) (node (node (lf 3825410057) (lf 1004418178241675324) (lf 3825410057) (lf 3825410057)) (lf 860229) (lf 8121131113) (lf 1116992771199516696)) (node (node (lf 100617059377319) (lf 8560054936911655288840) (lf 100617059377319) (lf 100617059377319)) (lf 134704470319253) (lf 3219847) (lf 9297933724652820332584)) (node (node (lf 1071961176664260774) (lf 909808493555810324) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 942181) (lf 3195245) (lf 9298276001523035996206))) (node (node (node (lf 10403029131) (lf 860280998456541222) (lf 10403029131) (lf 10403029131)) (node (lf 12685107357) (lf 8707908146763358076998) (lf 12685107357) (lf 12685107357)) (lf 1941737) (lf 105559559241744)) (node (node (lf 85837127663781805736280084) (lf 1044957722250641476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1613965) (lf 16980599019) (lf 116554675683352)) (node (node (lf 3825541129) (lf 8560136001704948105224) (lf 3825541129) (lf 3825541129)) (lf 9076798001593970114710) (lf 3277077) (lf 9150449844055423057960)) (node (node (lf 11289920815357025861650) (lf 9002893894868871446548) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047258181) (lf 3359103) (lf 9298140903429819285568)))) (node (node (node (node (lf 873778601320824964) (lf 860280996443275272) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772698647) (lf 8560136024794692288562) (lf 31339772698647) (lf 31339772698647)) (lf 16040911047) (lf 92361661284368)) (node (node (lf 11745222795) (lf 1004423674591936554) (lf 11745222795) (lf 11745222795)) (lf 4362575929) (lf 13724936103172250681444) (lf 774711497837576216)) (node (node (lf 1564827) (lf 1062972122370768988) (lf 1564827) (lf 1564827)) (lf 8929206032956583854226) (lf 9445872513899808129212) (lf 6862963500321660567580)) (node (node (lf 1053937981860438154) (lf 9002776796880513089548) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1794139) (lf 3350935) (lf 9298023798844391161900))) (node (node (node (lf 1105927) (lf 846753699987947532) (lf 1105927) (lf 1105927)) (node (lf 11511308765289750265880) (lf 1098987168514752568) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7181262891) (lf 819747494782369808)) (node (node (lf 10537312403) (lf 111063492804664) (lf 10537312403) (lf 10537312403)) (lf 1026937276495052932) (lf 7986798647) (lf 1135001672419213336)) (node (node (lf 417827) (lf 666607515399782408) (lf 417827) (lf 417827)) (lf 7852433477) (lf 1958111) (lf 8043735265026314502172)) (node (node (lf 15906218155) (lf 8707754992490189996044) (lf 15906218155) (lf 15906218155)) (lf 14832853205) (lf 3408225) (lf 837765194645454894))) (node (node (node (lf 1677860873) (lf 860290892853379092) (lf 1677860873) (lf 1677860873)) (node (lf 35738222026781) (lf 8560235109484052758588) (lf 35738222026781) (lf 35738222026781)) (lf 16980484269) (lf 1116988373152940048)) (node (node (lf 12550643867) (lf 1062954528037240892) (lf 12550643867) (lf 12550643867)) (lf 58829979639883) (lf 136905775554793) (lf 981886979388424216)) (node (node (lf 127005875364007) (lf 882780298319167496) (lf 127005875364007) (lf 127005875364007)) (lf 134704470204565) (lf 3326211) (lf 783718699374067752)) (node (node (lf 4362461229) (lf 1062930883168108564) (lf 4362461229) (lf 4362461229)) (lf 1892581) (lf 3342701) (lf 9298023804341949300790))) (node (node (node (lf 13624500363) (lf 860290894061338662) (lf 13624500363) (lf 13624500363)) (lf 16980123837) (lf 1990771) (lf 981901273039798288)) (node (node (lf 121508719730837) (lf 1099000917779185732) (lf 121508719730837) (lf 121508719730837)) (lf 15906611397) (lf 16846250171) (lf 1117010363385823256)) (node (node (lf 15637749927) (lf 8560172030501967134728) (lf 15637749927) (lf 15637749927)) (lf 794711) (lf 3490077) (lf 1116985074618466344)) (node (node (lf 12550824083) (lf 9003001981259928535060) (lf 12550824083) (lf 12550824083)) (lf 16443580645) (lf 13087014928) (lf 9150566961834990714964))))) (node (node (node (node (node (lf 286725) (lf 9150566962934502342742) (lf 286725) (lf 286725)) (node (lf 16443220147) (lf 1044926379994841126) (lf 16443220147) (lf 16443220147)) (lf 16443547845) (lf 13087014936)) (node (node (lf 9887652990688889487364) (lf 1044940128051331110) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 9298023808194401632412) (lf 16846332147) (lf 138546787385360)) (node (node (lf 8117414157133615939724) (lf 1044957722384859206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 50033618231379) (lf 68727329366109) (lf 136347495694360)) (node (node (lf 90068884478223274941366282) (lf 6272559594774731063308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120885273) (lf 3195179) (lf 783720899605282860))) (node (node (node (lf 4630618117) (lf 1004411577682149384) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 1044938474622779448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908841) (lf 105557411430416)) (node (node (lf 3422724115) (lf 1004406082942500914) (lf 3422724115) (lf 3422724115)) (lf 140750441922720) (lf 16712114419) (lf 963862685005709336)) (node (node (lf 1318945) (lf 1099005867393450088) (lf 1318945) (lf 1318945)) (lf 7852433491) (lf 2105591) (lf 9297933718055750565916)) (node (node (lf 3020251149) (lf 1044912086343680012) (lf 3020251149) (lf 3020251149)) (lf 1810525) (lf 3260741) (lf 9298113870836938735660))) (node (node (node (lf 10134560903) (lf 1004411577950584844) (lf 10134560903) (lf 10134560903)) (node (lf 94905178124558541550665754) (lf 1099005860212703288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9224444023324234301610) (lf 1116985074618007568)) (node (node (lf 14429642899) (lf 129755190755384) (lf 14429642899) (lf 14429642899)) (lf 1035945575395639430) (lf 16577880279) (lf 95663954444312)) (node (node (lf 1876141) (lf 747672308692598792) (lf 1876141) (lf 1876141)) (lf 64327672045589) (lf 8658067521) (lf 9298140883638609985564)) (node (node (lf 15906218125) (lf 6936723450620822208532) (lf 15906218125) (lf 15906218125)) (lf 1135028616763703452) (lf 3162467) (lf 9150449847353957941294))) (node (node (node (lf 9195012228) (lf 1004413777510744084) (lf 9195012228) (lf 9195012228)) (node (lf 35738221912093) (lf 9003056046445689634876) (lf 35738221912093) (lf 35738221912093)) (lf 1958123) (lf 864793387331960848)) (node (node (lf 1286173) (lf 1004411581708681284) (lf 1286173) (lf 1286173)) (lf 1810635) (lf 136905708437736) (lf 105559559241752)) (node (node (lf 1035927981128999046) (lf 1044909887320424456) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1098999269653250196) (lf 3260685) (lf 7084369471799921393704)) (node (node (lf 4362444841) (lf 7748479269057321205780) (lf 4362444841) (lf 4362444841)) (lf 1892547) (lf 3309941) (lf 9150566947541339553850)))) (node (node (node (node (lf 1106053) (lf 1135026961187078234) (lf 1106053) (lf 1106053)) (node (lf 1548437) (lf 7231970447087142141994) (lf 1548437) (lf 1548437)) (lf 7047274567) (lf 107213927219244)) (node (node (lf 11610988683) (lf 1099000915765919782) (lf 11610988683) (lf 11610988683)) (lf 516151) (lf 16846315731) (lf 819740897712504856)) (node (node (lf 1319067) (lf 1044957722653294666) (lf 1319067) (lf 1319067)) (lf 102158438020455122562727954) (lf 114852675792889672658288700) (lf 6420223628153316507676)) (node (node (lf 129204361732267) (lf 9002677717688710758412) (lf 129204361732267) (lf 129204361732267)) (lf 991317) (lf 3309875) (lf 819749696624312364))) (node (node (node (lf 1122437) (lf 1044940126038065160) (lf 1122437) (lf 1122437)) (node (lf 31339772715033) (lf 945863679390810168) (lf 31339772715033) (lf 31339772715033)) (lf 16712016101) (lf 783712100156669968)) (node (node (lf 14161436819) (lf 1044940128856637490) (lf 14161436819) (lf 14161436819)) (lf 680003) (lf 16712114405) (lf 783720896249823256)) (node (node (lf 2214797329) (lf 630578718380752904) (lf 2214797329) (lf 2214797329)) (lf 51132995624981) (lf 2056439) (lf 7084369465202851627036)) (node (node (lf 59926403964941) (lf 7305757406889440149516) (lf 59926403964941) (lf 59926403964941)) (lf 68725718605909) (lf 3244363) (lf 1116987273641721900))) (node (node (node (lf 13355835527) (lf 1044957718492545036) (lf 13355835527) (lf 13355835527)) (node (lf 7010609527555859234970) (lf 8707746011679214305340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13429788191944845590572) (lf 864785690750451728)) (node (node (lf 31337759285257) (lf 909832140706365500) (lf 31337759285257) (lf 31337759285257)) (lf 860231) (lf 16577650871) (lf 864791188308672536)) (node (node (lf 56628540203047) (lf 6936741458422261956616) (lf 56628540203047) (lf 56628540203047)) (lf 121510330785941) (lf 17249018049) (lf 7084324435803647606824)) (node (node (lf 7449468971) (lf 846758097833099284) (lf 7449468971) (lf 7449468971)) (lf 1827031) (lf 3342691) (lf 9150566940944269787182))) (node (node (node (lf 5033271307) (lf 1044957719029415956) (lf 5033271307) (lf 5033271307)) (node (lf 12953559227) (lf 8117513256112264724548) (lf 12953559227) (lf 12953559227)) (lf 16040911023) (lf 954868679756480528)) (node (node (lf 51129237020685) (lf 1004418178778546244) (lf 51129237020685) (lf 51129237020685)) (lf 15906463885) (lf 8389615707) (lf 136347495546904)) (node (node (lf 2751782921) (lf 7305757404690416893960) (lf 2751782921) (lf 2751782921)) (lf 999917328870719638) (lf 3178773) (lf 9297996775047603634216)) (node (node (lf 1369119578441187344) (lf 9002857866071852417044) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 1089999768121016514) (lf 3375485) (lf 9298113881832055013440)))) (node (node (node (node (lf 1204359) (lf 1004384089891045384) (lf 1204359) (lf 1204359)) (node (lf 31339772796967) (lf 7305793452179133595690) (lf 31339772796967) (lf 31339772796967)) (lf 16577798375) (lf 136352529055840)) (node (node (lf 1171471) (lf 882810541734133802) (lf 1171471) (lf 1171471)) (lf 1564855) (lf 68727597867123) (lf 85768349646872)) (node (node (lf 1826977) (lf 1062972121699680338) (lf 1826977) (lf 1826977)) (lf 120410819158163) (lf 9445872513900345131228) (lf 9297915703657241051164)) (node (node (lf 129205167022219) (lf 7305676342096147333132) (lf 129205167022219) (lf 129205167022219)) (lf 794649) (lf 3391803) (lf 9150422824656682041388))) (node (node (node (lf 1220741) (lf 860280996711710732) (lf 1220741) (lf 1220741)) (node (lf 66524816023593) (lf 1098986069003108408) (lf 66524816023593) (lf 66524816023593)) (lf 1925227) (lf 1134992876326060048)) (node (node (lf 10182981044251920580612) (lf 107764957872184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1728707) (lf 16443547861) (lf 963864884028997656)) (node (node (lf 12953329821) (lf 8117197971152999383048) (lf 12953329821) (lf 12953329821)) (lf 6241820741) (lf 2023663) (lf 9150422815860589019164)) (node (node (lf 59927477723149) (lf 8560172032700990390284) (lf 59927477723149) (lf 59927477723149)) (lf 53332555767837) (lf 3342675) (lf 819750796135940142))) (node (node (node (lf 7305658333200028598407) (lf 860280997248581652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224227823600260169882) (lf 9002902924058358759484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1941733) (lf 864786790262095888)) (node (node (lf 3959660571) (lf 1004423675799896124) (lf 3959660571) (lf 3959660571)) (lf 565257) (lf 66528306077753) (lf 1135007169977434136)) (node (node (lf 96218610196615) (lf 801715504221143048) (lf 96218610196615) (lf 96218610196615)) (lf 134705007206597) (lf 3227907) (lf 6715398561528040243240)) (node (node (lf 1071961176664260750) (lf 945837291111645204) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 942183) (lf 3244397) (lf 7084387493895012302902))) (node (node (node (lf 11476770955) (lf 860285396503117862) (lf 11476770955) (lf 11476770955)) (node (lf 16980091067) (lf 9003074066341757288518) (lf 16980091067) (lf 16980091067)) (lf 2105581) (lf 1116998268757737488)) (node (node (lf 85837127663781805736280076) (lf 1062957277017636932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1941725) (lf 16846315739) (lf 1117009263874179096)) (node (node (lf 7046897705) (lf 8707709954294892953608) (lf 7046897705) (lf 7046897705)) (lf 6510272597) (lf 3293461) (lf 9298023796645367906344)) (node (node (lf 12550856883) (lf 9002902902068126203924) (lf 12550856883) (lf 12550856883)) (lf 7852630117) (lf 3383707) (lf 1117010363385823310)))) (node (node (node (node (lf 872488965) (lf 860290892048072712) (lf 872488965) (lf 872488965)) (node (lf 855784546461073558) (lf 8707709977384637136946) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040911015) (lf 94560952975376)) (node (node (lf 11745222791) (lf 1044940128319766570) (lf 11745222791) (lf 11745222791)) (lf 96718788228421268288241696) (lf 13724936103172250681428) (lf 783718697226534936)) (node (node (lf 1826971) (lf 1099000919389798492) (lf 1826971) (lf 1826971)) (lf 8929206034056095482002) (lf 9335178535360133824700) (lf 7084324429206577840156)) (node (node (lf 1053944578930204810) (lf 846753699786588172) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 51133398278219) (lf 3506497) (lf 94564443078700))) (node (node (node (lf 2617319431) (lf 860290892316508172) (lf 2617319431) (lf 2617319431)) (node (lf 11511308769138242289688) (lf 1098993765584617528) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15906726059) (lf 864783491727163408)) (node (node (lf 10537312389) (lf 115461539381304) (lf 10537312389) (lf 10537312389)) (lf 5839118407) (lf 16712130803) (lf 819750793317302296)) (node (node (lf 1417385) (lf 6936642379230459625480) (lf 1417385) (lf 1417385)) (lf 5704818709) (lf 1958079) (lf 954848889352650780)) (node (node (lf 103915460059277) (lf 8560280119092047478796) (lf 103915460059277) (lf 103915460059277)) (lf 16980353237) (lf 3473761) (lf 9150422825756193669166))) (node (node (node (lf 2751602697) (lf 1004406080929234964) (lf 2751602697) (lf 2751602697)) (node (lf 68723839311931) (lf 8707809062073997606972) (lf 68723839311931) (lf 68723839311931)) (lf 1941677) (lf 1135002771930857488)) (node (node (lf 12550627475) (lf 1062972120223285308) (lf 12550627475) (lf 12550627475)) (lf 12175328519691862294538) (lf 141303956283625) (lf 102261024309272)) (node (node (lf 127005338427527) (lf 891787497708126216) (lf 127005338427527) (lf 127005338427527)) (lf 1098999269653364932) (lf 3227913) (lf 7822203205952626606120)) (node (node (lf 3154485265) (lf 1098959680723943444) (lf 3154485265) (lf 3154485265)) (lf 1925349) (lf 3285391) (lf 7896161326730020814902))) (node (node (node (lf 7453250302387237781643) (lf 882810541465698342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106115557073053) (lf 7852679251) (lf 116554675683344)) (node (node (lf 121508719730829) (lf 1004413780866187334) (lf 121508719730829) (lf 121508719730829)) (lf 14832672909) (lf 16846119099) (lf 1135024762163740696)) (node (node (lf 15637749897) (lf 8707745983091911983112) (lf 15637749897) (lf 15637749897)) (lf 8120967255) (lf 3490079) (lf 6715398563727063498796)) (node (node (lf 16308986035) (lf 8707908119275567382548) (lf 16308986035) (lf 16308986035)) (lf 15638241477) (lf 85764256006168) (lf 9298140914424935563348))))) (node (node (node (node (node (lf 155655) (lf 1117010363385905238) (lf 155655) (lf 155655)) (node (lf 1466517) (lf 8560136018197622521894) (lf 1466517) (lf 1466517)) (lf 2007269) (lf 136352529055768)) (node (node (lf 9887652997286160605194) (lf 1044957720237375526) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1564735) (lf 16443662547) (lf 1135043453861691408)) (node (node (lf 8117414155484147122316) (lf 1062972120894373958) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 63228026216531) (lf 68727329366077) (lf 138546787385368)) (node (node (lf 90068884532266470469812234) (lf 666609714423037964) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 794709) (lf 3309867) (lf 9150368781461153497132))) (node (node (node (lf 4630683653) (lf 1004413776705437704) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558569) (lf 1062952873400696888) (lf 35737953558569) (lf 35737953558569)) (lf 13282196222757368004648) (lf 6442647568)) (node (node (lf 5570207763) (lf 882810542271004722) (lf 5570207763) (lf 5570207763)) (lf 565315) (lf 16980549875) (lf 92365419511832)) (node (node (lf 2214830105) (lf 1099008064269221996) (lf 2214830105) (lf 2214830105)) (lf 5704933397) (lf 2105583) (lf 7084333436405832597532)) (node (node (lf 7315234859) (lf 1062926485121597452) (lf 7315234859) (lf 7315234859)) (lf 53332555817045) (lf 3293509) (lf 963864884700430380))) (node (node (node (lf 11208302727) (lf 945860934504169484) (lf 11208302727) (lf 11208302727)) (node (lf 94905178124558541550600218) (lf 1099008059235991608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941613) (lf 1134999473395925008)) (node (node (lf 12282159239) (lf 134153237332024) (lf 12282159239) (lf 12282159239)) (lf 581701) (lf 16577880247) (lf 1116988373152940056)) (node (node (lf 125355869667460) (lf 6936723444023752441864) (lf 125355869667460) (lf 125355869667460)) (lf 64327135043605) (lf 2105597) (lf 1134992876326617116)) (node (node (lf 1062952877763674252) (lf 9002758786880050085908) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 794719) (lf 3228003) (lf 9298023799943902789678))) (node (node (node (lf 11275411590) (lf 1004418175557320724) (lf 11275411590) (lf 11275411590)) (node (lf 68723839311917) (lf 9003074060844199149628) (lf 68723839311917) (lf 68723839311917)) (lf 1958119) (lf 102261024309264)) (node (node (lf 15944730714125) (lf 909834889686761540) (lf 15944730714125) (lf 15944730714125)) (lf 1941707) (lf 140754200477928) (lf 1116998268757737496)) (node (node (lf 1035927981531652230) (lf 1062924286098341896) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5839151175) (lf 3293453) (lf 9150404808059149271080)) (node (node (lf 3020234769) (lf 8117414150532183326740) (lf 3020234769) (lf 3020234769)) (lf 1990891) (lf 3252619) (lf 7896161332227578953792)))) (node (node (node (node (lf 1138821) (lf 105014501302310) (lf 1138821) (lf 1138821)) (node (lf 2007229) (lf 7305757423382114566186) (lf 2007229) (lf 2007229)) (lf 7047274535) (lf 1116987273641295907)) (node (node (lf 11610988677) (lf 860285396771553322) (lf 11610988677) (lf 11610988677)) (lf 516143) (lf 16846315699) (lf 864776894657298456)) (node (node (lf 1319063) (lf 1062972121162809418) (lf 1319063) (lf 1319063)) (lf 120410953392339) (lf 114852675792889672121417788) (lf 6862945485923151052828)) (node (node (lf 102815948431499) (lf 6936723446222775697420) (lf 102815948431499) (lf 102815948431499)) (lf 696345) (lf 3178809) (lf 9150404810258172526636))) (node (node (node (lf 13221568645) (lf 1044957718224109576) (lf 13221568645) (lf 13221568645)) (node (lf 66524279136297) (lf 990899676335603768) (lf 66524279136297) (lf 66524279136297)) (lf 15638241449) (lf 864776894657298448)) (node (node (lf 1220629) (lf 1044957721042681906) (lf 1220629) (lf 1220629)) (lf 1614019) (lf 16712114389) (lf 819749693805658136)) (node (node (lf 4362346521) (lf 6936606350433440595976) (lf 4362346521) (lf 4362346521)) (lf 64327135158341) (lf 2056431) (lf 819740900531290140)) (node (node (lf 4094009357) (lf 8560136003903971360780) (lf 4094009357) (lf 4094009357)) (lf 51133398294557) (lf 3162451) (lf 1135001672419639340))) (node (node (node (lf 11208417415) (lf 1062954524816015372) (lf 11208417415) (lf 11208417415)) (node (lf 9224227824150620029098) (lf 9002893916859104002108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1639378441399468076) (lf 94564442800144)) (node (node (lf 1677893641) (lf 1004413780195098684) (lf 1677893641) (lf 1677893641)) (lf 581641) (lf 9150697582724241866934) (lf 981884780365135896)) (node (node (lf 88859811084653856798556166) (lf 7231889363602151653384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 134704470319301) (lf 2105537) (lf 774711501327269928)) (node (node (lf 96218744414351) (lf 882786895388934164) (lf 96218744414351) (lf 96218744414351)) (lf 12987084341976450695200) (lf 3211625) (lf 1116988373153349678))) (node (node (node (lf 5033517067) (lf 1062954525352886292) (lf 5033517067) (lf 5033517067)) (node (lf 106115557187757) (lf 8707908145663846449220) (lf 106115557187757) (lf 106115557187757)) (lf 1958125) (lf 963875879145439248)) (node (node (lf 51131384569877) (lf 1004423676336767044) (lf 51131384569877) (lf 51131384569877)) (lf 1810629) (lf 8389615675) (lf 963886874261880856)) (node (node (lf 7046766631) (lf 7453331357280361742344) (lf 7046766631) (lf 7046766631)) (lf 1108007568553951382) (lf 3195157) (lf 7822284270745919422504)) (node (node (lf 1369129474045837328) (lf 7748515297854340235284) (lf 1369129474045837328) (lf 1369129474045837328)) (lf 7315726437) (lf 3391869) (lf 963875879816708160)))) (node (node (node (node (lf 1204363) (lf 860278797419986952) (lf 1204363) (lf 1204363)) (node (lf 31339772796951) (lf 8560172049193664806954) (lf 31339772796951) (lf 31339772796951)) (lf 15638257863) (lf 1135043453861691459)) (node (node (lf 5301739535) (lf 1004410480452206634) (lf 5301739535) (lf 5301739535)) (lf 1564847) (lf 68727597867109) (lf 1116978477548142616)) (node (node (lf 1269911) (lf 1099000918718709842) (lf 1269911) (lf 1269911)) (lf 8929206034056162730178) (lf 9445872513900345131196) (lf 6420241642551826022428)) (node (node (lf 837765199746654346) (lf 8560054939110678544396) (lf 837765199746654346) (lf 837765199746654346)) (lf 8120967193) (lf 3506491) (lf 864785692898099244))) (node (node (node (lf 13221666949) (lf 860285394758287372) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023577) (lf 1044943972181000248) (lf 66524816023577) (lf 66524816023577)) (lf 7315742795) (lf 774711497837576208)) (node (node (lf 10182981046450943836164) (lf 122608700391480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1613893) (lf 9298276040563618513108) (lf 94564442800152)) (node (node (lf 319523) (lf 8559919828922833928200) (lf 319523) (lf 319523)) (lf 7852499029) (lf 2023647) (lf 864776896805077020)) (node (node (lf 12684992683) (lf 8707745985290935238668) (lf 12684992683) (lf 12684992683)) (lf 68725987057693) (lf 3318163) (lf 9150404811357684154414))) (node (node (node (lf 1122313) (lf 105013293023252) (lf 1122313) (lf 1122313)) (node (lf 1548349) (lf 8560199080687033729084) (lf 1548349) (lf 1548349)) (lf 15906676909) (lf 954858784151683088)) (node (node (lf 10537361555) (lf 1044940129527726140) (lf 10537361555) (lf 10537361555)) (lf 7046995977) (lf 8121131065) (lf 864793387331960856)) (node (node (lf 127005338443943) (lf 6936777487219280986120) (lf 127005338443943) (lf 127005338443943)) (lf 121510330671253) (lf 3285391) (lf 6862972514117985091624)) (node (node (lf 1071961176664227982) (lf 990873288056438804) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 942187) (lf 3260781) (lf 9150422830154240180278))) (node (node (node (lf 11476787339) (lf 105014500982822) (lf 11476787339) (lf 11476787339)) (node (lf 12953559213) (lf 9003074085033454960744) (lf 12953559213) (lf 12953559213)) (lf 2105577) (lf 1135012667535654928)) (node (node (lf 121506840682637) (lf 1062972120760156228) (lf 121506840682637) (lf 121506840682637)) (lf 1810573) (lf 16846315707) (lf 1135023662652096536)) (node (node (lf 7046766601) (lf 9002857859474782650376) (lf 7046766601) (lf 7046766601)) (lf 8120885333) (lf 3326229) (lf 954855486422417448)) (node (node (lf 12282388627) (lf 9002920916466635718676) (lf 12282388627) (lf 12282388627)) (lf 7315693637) (lf 3408255) (lf 136347495694414)))) (node (node (node (node (lf 1409359877) (lf 882810539452432392) (lf 1409359877) (lf 1409359877)) (node (lf 1107989974220161190) (lf 882808885621522488) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577781959) (lf 95660598820880)) (node (node (lf 1140957193) (lf 1062954526829281322) (lf 1140957193) (lf 1140957193)) (lf 106115624304800) (lf 13724918087124272316500) (lf 819747494782369816)) (node (node (lf 1237135) (lf 1062977068226936936) (lf 1237135) (lf 1237135)) (lf 1744981) (lf 9445872510601273245884) (lf 8043555121041219354652)) (node (node (lf 1053944579064422538) (lf 882782497342423052) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 8191345281055680184474) (lf 3547567) (lf 8043735273822407524396))) (node (node (node (lf 4764803079) (lf 846753702135431180) (lf 4764803079) (lf 4764803079)) (node (lf 33539064487979) (lf 1062970465587003448) (lf 33539064487979) (lf 33539064487979)) (lf 16040943787) (lf 954855485616750608)) (node (node (lf 14295474325) (lf 122610311200824) (lf 14295474325) (lf 14295474325)) (lf 126458200121538) (lf 16712130791) (lf 837765192095219736)) (node (node (lf 1384581) (lf 8117233999950018412552) (lf 1384581) (lf 1384581)) (lf 7852433429) (lf 9445859000902036996286) (lf 9298113862040845713436)) (node (node (lf 130304812884139) (lf 8707908114877520871436) (lf 130304812884139) (lf 130304812884139)) (lf 14832803997) (lf 3490145) (lf 7822284274044454305838))) (node (node (node (lf 2751668233) (lf 882810540257738772) (lf 2751668233) (lf 2751668233)) (node (lf 33539064438813) (lf 8560280145480326545468) (lf 33539064438813) (lf 33539064438813)) (lf 16980484269) (lf 864791188308672528)) (node (node (lf 12550627467) (lf 1098983325056270396) (lf 12550627467) (lf 12550627467)) (lf 14698504331) (lf 1153058410315284712) (lf 1116994970222805016)) (node (node (lf 819750800968704134) (lf 909801896486043656) (lf 819750800968704134) (lf 819750800968704134)) (lf 990909030104334484) (lf 3178765) (lf 783718700582027304)) (node (node (lf 4362461225) (lf 7231970434992514236436) (lf 4362461225) (lf 4362461225)) (lf 1876163) (lf 3482023) (lf 864793389479493690))) (node (node (node (lf 1155085) (lf 1004410480183771174) (lf 1155085) (lf 1155085)) (lf 12684992669) (lf 7852679219) (lf 1135023662652096528)) (node (node (lf 6936696433977169445004) (lf 1004418178912763974) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 15906414733) (lf 9298289549712696230074) (lf 119853210615832)) (node (node (lf 127554691580040) (lf 8560181037701221892104) (lf 127554691580040) (lf 127554691580040)) (lf 6510272537) (lf 3162407) (lf 6862972516317008347180)) (node (node (lf 133603213598867) (lf 9003056024455457079316) (lf 133603213598867) (lf 133603213598867)) (lf 1908965) (lf 85766403489816) (lf 1117009263874277460))))))
set_option maxRecDepth 524288 in
private def p15648 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0437c4aed87060e644034aeb8f5a0e6435b4ae9872a0e4c1c386f48e3f1c7c3d583ab0e491c7e1d483b70e3d2b8e1ca8ae28d4b0dec3524ae787521a62572c4ed0be12b8e1c986fb86f61bea570c0d701fd2b7e2a785be95bb00cc0494adb84f60a82091c29301b6048a56cc0db04a52b5e38483a90e012ade21e819a86bf02740ac81d6862b0c541af4aaf88820672554c0cb06e117c62a185f0953b2aac0eb47e589de13b43f2426f8062024a0c5c18b03a90626137818893f315a42d445558b5a155225dc02b07f611ae1ad85de831312ec0c482a3021a0444235424781aa091a06cc0d701b2006a123c263048d1b4e2b485da8917122c29f45e7809201922e4c42f08f10f3e1db8543079d12ee0c485230a4e094c08c86d288d71b4c231c52f04a5115e06a824789de091a1e3c43d03310a2e0e881d708d60672122c45707d903ce27780d505160edc2a1812b078e16e42dd85930af21774123824501e603d4287850d0bce01ac21c847f014a11242e88a830b1617140c281f10976118c2e441ff89ee03740ff82548da706240ea45f18be20f3a34fc0e309fa0e822fcc0d501e917de23481d48beb0ff420b84328be70ffc49a45f18a1e17742dd455b8b4e156a2f7c1350b7d01160218045024515662ac855a8bd7042c2e545e980d2024c04d81d08b8711a40e945998b32170a2f3c50d07ea143a2f1c37713f1170614b8ab68b6f0fd454e429d8d3e1b4a144c2890539167e1538aae8b3710ec55441878272061a0c2c13903090f3e1e383ce82a304dc0a8414f826e053a0f9c13b03e50ae615382b886170ab418545998b3e1662085c5c1021515ee2e0857a8017166c00545698b3615a22acc5b70ab1159e2db85668bbb17c42f745958be216522e4c5f50b91164e2fa85928b9b17742f145ad8bce16b22b1c5e70ac516462f585908b1317ac2c445c58bd217122a8c5e90aa116be2f485ae8a4317dc29045cb8bf214822e4c5f30a410f662e483d88b8f171c1ec45c58b8a0f622bec5cd07b1156e2e583d8821715f4085400b8ab6002a2acc559001515562aa800a8aa3154400542438516090a122c28b0489091e145824685bb0aac16e430d855a0c3219ac33d066924fe0bd893e85770abc15d4ac582f2018a553c2b515892a2e2488aa6889f0a9c54542e1852e113a0e9c29703a50ace15982e0843f0a5410f4223852a088a112c29504490c5e15a831684ab0a4c12a424f8526093a126c29304990c7615a831c86330ad418c4373879a0dca1b8c3cd06e10dbe1e6836e843b0a5410e4221852a0882138c29304e10b1615882c485870ac416142bf85620afa160c2b105810c6e15a831a86d70f341b5436d879a0db2150c29105410a7e148829e87470f2c1d1439f87960e7a1d0c3cb07412b2e1588aca8ecf100c3b34ac1856a2b02543c3cd150d2a3e14a8a8e95a72b4c24f4ad588d211e2569c5a70bc92b4609a82a2959f15d42f24acd884210642704acb80a6108c1624aab813a026c00d493f88322a940068164857700bc15d4935883210ca1bbc39107120ddc37c446788ce11941f6469f926a24fc350822b0d3d24fe11b82310ec924d611c822f046a1b3239cc739126a03bc0788928926b24fc07589348e7324f449780ed12e11cc62048aaa8da71cc436947358fb21ce439a82590e452b262a3845b0a2d2b1e37386df04b21ae255ec2b308860fb23eccabd0f32096c3ca4767806607140a3425185260942031c02d008e018a398c731046608a43b347318ee608b43ec47138d2e1c4c11687308da71b4c35482270dcd27e61ba89f9060a201a562c0ab06352b0e00a806295830f2c1e68316957f108420e853e83e304ec0f84abd84be09943f04abb8562105c1614ab988320582129c29304a5075e14b81d693330a4409a829e932326644c881a7136126660d881a31331284e0d78a12956f074c236c46d08d60fb255ac6970c52020435c4ab381a6033c4c34ab1804a2abe1fb82b88b4f16dc2d345758b6e15d2556c239093d15de2cd8576955700e40a34a7b87c20f8c27f4545884629ea14ec5450539173e1fa85ce955301bc0c2458b8bd2162a553c0ad06392a961ff814695470ffc550c1b9153f00cc0a34a9b8b7615e62f8857889e713cc27883ec854b0a442a682a48b7f0a4415241098b8216fa083c107021a0422274c3d915361132272c4e90a4a139254ec50508992a6e2e885e90b892a6621b8448952f10e40d68448952b00b40324a938b4617562f385d49523141c25045578aae178c2504a8f899a032c1104a8d8026003c0324a8b87f2009c1a382b895130ccc05380b6950f1334065836e8ae717742b94a8589b6137429f444f88d2075a034c0750125019e034800d00cd112e027816487a3113c1e8844a94ff10dc226451f939a083c4ee4005800a000c53f41d5852e075228ec51d0a46147a53fc47f03e1160e53f85828b5717a42d54a838bd2160a2e7c507089916ce2ab85b28aa7154c2e74a818b5a179c2d84a7f8bd217422c0c5eb0b01074614b81d08aff17a42bf45df855e0aea2b5c5df0ad5031606280c9003529f606380c300350a8e14882a294f7014c0b2427184e204d415145ed8b2617d42f64a1383660694509437587160e241ba86fa94f3043c08b810493f327e41c48377100527e6405837510090cd6191833513f1) (q (ReplayFast.packedGroup 6 0x210447a874d038a225410188c910ef22d440bc005052e0a4440b4873800a0a5c148887307f20fd442088f504061d340e288c9116a205c44a487390e60fdc1048875800a0a5c1488851124e080c3a681c511be231c45088178346205a439c20911f1214e21c844890670ae45498448905b169c2274061807a03340304823866611f4548481783920a6c3c0481189aa127a407c4390b6d1f5e036839d05b91e4600b82008e5b1cb4010801d10811cb640f802510210016002853d0a56203c23c40478e5a1762002c047101e001417888f0800b0bc43eb80048e5b159c39643c78a7a14ac23c4047800a011c002880f078e205c3c8882c902f203c00283c705ae0b2c481480f800a0a5414b817b15711f862828a7e8e3b01ac03688950e3a239a3ebc3c711c6011c168881e8fab08c411b878a8f230b2416b88228e9b06ec0e5404782f2011a3a4c74903c61d323c7c5cd093d1cb603580848e3b0a4c14b819f888601ec0cf4621872e200a2b2c37f101502661e48099021510ee310822b0c490f1e14a82970846014c0b3406f80de10ec16e428780da0222120c5a7057108be24384b683530a4c14a80e9815a124410040b18fb608c4374400585260a4405881a9006608644398005154a05f4074822f10a6081c106887510f608fc0d1879081d300140d4803301622a940be881710ee0a6c43d8203041a083c120887510a6222c00f83c701d1001605881a9043221cc43b82930a560a5429c8291110a00144298211040e083444584e110ea21ec26a823f0fae1f841148ac6800b21dc1438005041e0a6c43d4005850e221443b852b0a72222c27083f109aa1c740a081a9006621dc05882970aca0a6c43d820310ea11fc074849f0bc2162c00286c784521ae40ed86c68e3b222c05881a9043221cc43b85330a561cc43b3887d1112009c1a380e910ea080c43d85170356141c3d84287816206a410c887303060a1c05881a9043221cc43b82930a560a5429c82910f221e2c118879909c208241078b0910e9163617c8478850f221405881a9043221cc43b852b0a720a5c14881a310f6083c44584e109aa19d40ee87c483070a4c14b8291030508be05881a9043221cc43b8293052e0a4440b80cd03071b5c36081830d610866149829715fd06a643b80b1052614ac29c8297052220cc0d4820f11160864143822f110a138426a87e10f8a060c43981cb03662222117c287106606a410688530046083c445820310ea21dc0588291048216343988aa510fa00b41fc8817045e0334350458d850e06a41068853106621dc148817d102e033404f8624850f086441981a9041a214c011820f1116080c43a887701620a1c442824101d20fd444481cb034a21ca120c3ff041e0902143c833035208344298023041e222c10188750e3a21da10cc833035208344298023041e222c101887510ee0a1c2c68219110a1c761f880e9063e0d1c43e871b80721c6620485de843306a4143858d106608344298023041e222c101887510ee0ffc1e3821901d1163643b80b1052a0a44281c7990f1608c43584287906606a410688530046080c43a80a5041e222c23f8877016214ac29c829109a2138414383c7093e03a411785e50e9a15d40be80b5019a205a1e3c20f11160fe41fa887d05e22222143c20f0a5614e427083ff0483222c106885304330c7c1a3887d039b00e42ef41a9906621dc05882930226046c14a829110f606a40e6821110a603fc07587190e361c74115825d0e6a12ac39241cd816220cc43d81a910ee044c08d8291039a214c07f80eb05361c720e6c88b016220cc0d488770a5614e401a8219110a138426a81cc843302c441981a910ee0a44552817d102e0a6c04f864c839b086435c41a9836a06a40e64219852a0a4410bc79904521e3a0e6c88910e6072e1498297078d02c643b80b1038221ec0a2813d154221cc3b38293052e0a4414d81cb041221d411f87b90ed6078433241cb90f60a6c44485330a560a5c148888b0a2e141c3e3877503c219da058c143028a04f40d088330faa214c0118877161621ec1408203041e070c0db827f10ea222c444887307ea02c42b280e988fe029407381f10b1a162c2ba85e1016a08dc24f40e7845608a439640b187ea02944198023101e0a4c1438295052e0a4405880e701d21594117876b0eca1d643ba8241042e08640e681cb0a0617aa117c47f014a08bc0f8858d0b1615d42f08aad016908be116822f0e5b02d4567849e8acb0c7c58240b180460a541488b010e221cb42b2822d0ae602c2585c87710a620cc089811b052e0a4412b80eb053603fc388872703c218ba3eac20d10f6081c43a887704220a4c14a829105362c2c58681bb10e608fc3ea822d0dad2c3643d8877111614cc29582950522222428b85070fb608b43744b0b841a21ec10388750422222c09e8533052614ac148876b047e21cc0dd88890a2e141c3ba4b09847e21ea583c3ef08912c161a385df10f92c0e3698088960301ac044446b806e11aa57fc075032d11ae202846a95fb00dc2ef4afb880a0aea57cc47f093d2a9e2438aa6808f0a5414b804702bd123e2a5843108f1122e247848a8a1f13bc287418b80362aac0c54af78a4a14d423c445784d6060c22b4af594fa006c0fb822095e72bcc52184d714ed2bce26984d9148d2bc6576870515df) (ReplayFast.packedGroup 6 0x102c16b881485b700ec16c82cd102a102c43141cd839a1b8c16d8565070200ec294853709be0c241bf839d05b20b34414840b11fd0e0637181cd05b61594184803b09a60f341e58917073a0e4c1c088028acb00ec16c82cd104e102c47e4499879a103c206887f1596239216dc6e3039a00ec294853709be126447488fb09a6159443f82db06ff0f341e5880510160dfc38042db881e04dc269833707e20aac1ce88ed01560b6c23d87d88acb0f3456582cd11c91266169803a86bb00941f983cb07aa103c20686d10aca0d041ae82b90ff61ffc2d283a9093115960128319063e1592368c3cd111a2b2c48442db879a0b6c3fb87f506fe1b42055c3cd079602aa371c03b05b21a4a36dc40b12011a4e415840b059a2402310c2071155155e1e6840f081a14464418acb120107362ab8211106a01fc08a811d079621a4432810110ce0e740e683210e7507364328869106a219c1ce807f079603c442e86210ff20edc3fe8511060610140e64621906a178e19088668aaf01fc01d8115023a084443481010aae12bc0908537041e082442e8859044203c426c8713027a1c8a2abc211041e06bc42e4349873a172a183c1ad160227e42cf403b80760c1c479403b85e60d242ab834f122600ec1ad886d019e20bc205890506ce0d5448c83cd022a0474426810101da0e543a043498aae0c1c479840506920c1c479855700762bec41780cd118516c61e181028aaf0c1c47985570b620b8c48645b18b620bbc48c45b180760e74489830910da0344461456595a60ae22abc03b0a520f3429b83cb09be155c2b288048aaf0f341e583850c41144e21b85b10b6616b42d282dd0002167a221c34f1069102e1e688308757155c2d243078db60c1a1a4cafd10d90c261a88318860f0b1c48242fd835a203a17dc3cb0e7e1ff41d5880085db2a4c2e742b3879601ee03d844305650bae28983c4855f009c3cd844e807700ec157883d0a6e14a401d84e70bc50abe01d85290a6e1b8c26f886d0bc60c64489403b85da1be41e686eb055e0d5c1aa834905fa0bec175886d124a1a4c489884d1242243418382ad06120d9c011806d086e0fd44828acb057e0b04443840b007604dc2ac46eb8df20dec3754307879a0f2c183847f12262a2c45746eb8dd614dc29484df0df20e0438246eb91e60bb437c834b12260d9c48286db879a0b541608049105d12662e684988bc71be41e683cb0bc61b6a371c9250df214a429b84df067e1b6e37a837d0de51b46375837d0dd91a4e1e586ff0df214a429b84df0d251b3e1e683cb10651aee1e683cb057e0b041f0801305651a4e1be87008d232b3c25042ed8a520bb4348853108b21452348c9190a5214dc17684e1124a230c348869309ae1c12349c3cb0d26045408e83a9074e1bdc05f81010206024413c86bb0c5607a43744691879614a429b82ed09c2249446184d70e010bb648c83cb05da1a44349c6930d9e1bfc1db87028d9f0eac1d887068d230f2c25984a71582244c19086f10de60eac34842ed9186246429881210a52045408e853707961b3c46c82a3020a040c05f820b0632088412889130da2146c176890d06420e7437846d187961b4437186db04ba1c0a367c1210a6e0f2c141820504f2088436886ff0d9e1b8c381822b07661c0425786f08da30f2c42787070dca1b441d6822b0de612bc382484f87520e9c37486d50dee08ac2578ad68df30f3437c85290a6e139c571479b8f3616a2423c45908f120f641a89128abb020c2b1855c815702ac18e4319879a0f2c18c48139026213241ac48715810c66055831890670ad4545483180920b02409c3cd0592211416b82c10092204a416c3a90e75208e27e80e304a5207621b83f710651a4e3498ae70d290aee1a782ba9037152c273414f8082053a40bc3d706190926124819c8bcb01b40424575904603ac2f2857515111f663c783d88f3715dc05a42198962145a0dec1bd0431172e05484810619026604c85ca8f07086444a41f3801207ca38bc439089915ce2e685d6848300a42f341a9816e15cc2d282b8830709042f240e78306081c43981a904061e0c07388b510ae22f440b88b281cf1e0c10181830412081c43981a901ce2104464871707822252073c0e71062216c38b83c110a9039e29584470a66145c3ec80e7102e20f2073c00505221c5c07388930a0e05ac14d81b10f361b1e09e877481cf029c23e8347004e001414b829102d6069c0e4881b01ce1b1c3c0481b852a0a5c3aa813d0ef9205e411882d0bc91f6642388d10e2e0f0444c47838406082442888df118e1c5c1e088a08307082443a887b0306213c462820311b61c5c1e0889e8e2f06e410c43c1853600140b58297052207243638816830721cc0c1883904061d3441a8005052e0a4441e83c102d6072414d86c7827a1d621e0c74d102e20d20c1c74d092606a4149852b0a720a443b381c5040e080c0c18855113222444498027068e029c1e08a89016a033440d817d09c2227426a87d8878315cc2d2844e83070714249800505260a5c148818310ae22cc1a381a303921e0c3c0877f06c6097412d878907821c5a0c1c1c50ece21f442d88d1004e0d1c23e80a710b6001414a829703921b1c40e80cd0306039c35e46c7892614ac14a8539052e0a440be84e111ae13543e286c70f6d21f60e2881690f7))) (q (q (ReplayFast.packedGroup 6 0x187c146852715b61b2414787f70d150a3e04083b70aca16ec2bc85f900321afa146c64903ba07a4360409788d20a3c04b809906de077414687f70c650a361468469051e025c04c836f03ba0df4343438984d6115c2f6850e86fb026405181dd0d0615942dc859308ae0064334436f88d20a3414780970cb611a405187d301321f3c1b787f70e550dbe04083b70aca16ec00c85790bf21ef2147c09904860a3c0ee81db072e19ca147c099048615ac04c81e90f8602641cb8242851b11a404c836f04860a340f483970e150a3604c846906de090c1cb864c8487090c32d81e90f89090e0ee81db0ce9042e08585970485025e1b7809708d20e5c04c81dd051e028c29384610a6a1a142fd86790a82119c1e485ef003218c42df8667021e115c27787510b2a198425c8520812f149c56d8469012e0e5c3fb8728812f0df40518461024e00641cb86590fa21f243da87bb0a8213bc1e48097051a17aa1bec5270a6a16fc150810f0ded0dbe2938ada8623004c04e828a80d300cc0344253942626420b1c27303fa1b4204cc09902c610c40cdc5270a6a139a0b1c4690d6211a41ca869a825b1df40f1864a818f088410f80c702c502662348099018203ce07983970c1503ce31c861c818319443cc409988d2028c29380990c22183c35c87ad0b7e0a8409a82570e46006413d87950f6203cc2de409988d2028c29384610a6a066c32787850c1a1adc096828f08ce1e741e485bf0542043c09a8721003209ec3c987af01aa150427787510f1a030425c809883370e2405185270a6a16fc08783970c02119c1be86b506220dba00cc52704da006408682a280331194297825104a607f40cd801908cd0e261c486b907161eb21c4c3890ea61e8234dc7a30d350efe1df81068feb10fc1a547d9895e138a3eac1fd04a11e1e0a981f9043d1d6e15a82b106d5085e3ea82168ea70e241c586b28ea307e4110474f8a4e14d425284e08e970e543d04391818a0dc21c4c39107121ada3a4c26d0541194632881e30f0d182e305864e8e1719340ee87c28d631f643a745eb81aa17aa326c67303b61962324c61f03b6189231cc6ad03c61ac2305c7970c13078c3c240a38282028a2dec3970f62159439140a388d2028c112c2250b7a18240f281d90ca9182632681df0c9116f611286370c72076c31e4225844a079c0f581e10f0108963a481e903ba1d62051c4690c12028c11281d90c3e11a4305865b0ad70e5c32c42258146186c3058645072e190a051c7f70c1211a40ee81e70d3a1d6c386812d00b6025c04080a30ad616f423487f70e1a11543fd87f50aca1d7a065c0cb04491826234860b0ea211543fd860907321e8a305c42d100518263a987f70e16182c30485270e9e1594150825704da03cc3a54803895a1e6a3fdc27b04311fde13c89988feb1d8c0ee86468fb3193c0f087848f4718740f086ac8ea31d4432881e10f0d1e6e293853509c117e6095825f0bf10e2e1c583970f451d06285850714811cfe07180dd06351cee06582228e2724ac4ca82d1132d1c0e16589ba8dff26fc49c82d113751bee4c18a6f059629ca0a7c411029d1be61368198851304a413482888def080c11046f5935206cc52346bb8d7606cc378c92d134a0b5c4cf46ed8dda25940b789448ddb05dc0b68a048d771aec52146eb80a6058a1bcc3790ffd17ae25c80c10bd51abe549859e81fb08ac357408b81fa0d92043c2d105ae29aa000c08b0002021a2adc55b089d1b8e0248aba8da3036c12846bb94660b5c4b346178eea09ac388460385ae26da1f8c0a503e108662978527043105c61f8881080c305c4030457587ea15d21bbc3a915c90dd61bb83748b37009415c4185835a061219fc31f067d0aee20282ba8acb04ac1e74557854e2ac209cc1390b35137e01684de86a70d4c553418580d610e40c2453b899a2aa2209c413082a14fa038c07500e2075226fc17d1549014602882c08933106c161447b8c060fb21bcc4d115da2bba1bac3750e0a0dd41bc8806833b01d40ce440d895e139219fc327067e0cf447d883511d903d609580f483e311fc0f8437f873a205c3eb426f881a0b641bf40f981f209ba206c40b158a22021aec425039a1034207835d01a214dc212852909ce136438283cd0df50dfe1e68825159620621aec3cd11722b2c43c43598272068c0e4859a869701d40cd42fd921e0e7448a41cd86b202ac17c881305e2210a055c1cd05ce00ec05581cd06fe0b8c43042ad869620d2055c53b039a0b94171803b056602ac169889681570b8c01d82fd08f602ac156856485fb1aec171803b07de14c429485370422145426f849905fa0d742ab42fd854e10e409c82fd0b8a24742d0833b1561126621c81ad02720fbc24c88ef11f6141430b84e885fb00941538439035a04e42e385c509d2158c2d08b0107722ac2156c43902720fbc15682a705fa155c488832f08fa156c55842ad887206b409c83ef11da126415688ee8d770b8c35d42ad855a141423e84e88d7700ec26986ba85fb0a9c1a082fd15262ac235dc03b0acb084416988fa8a7700ec0e686bb059a241a1bfc37f0592218a1acc53b0a5211e20e6c1cd00760d642b282d305de23da2b2c2f503990e0615c89f901110d6629d8529088e11e207dc0fb07960d64175434d887a067216dc34d063107360e682da86ff) (ReplayFast.packedGroup 6 0x13a409e814d0ed108ae14b8293033e239c09d88f50396210421b812d0342217c01185e50ad2176c224403d825a06dc46481cb108204ec47a811302360a441fa83ef11f223c410488a7007a05f4108885f01fe22d4075829b0e2100f614b8293033e239c09d88f50396210438e82ab025a06840028137103e1cb401e85e50abe16ac2a88661015202941cd88eb06a6217a0e5c1b9025b04ec47a812d0366069c3c18840825b22d4115813b039614f4247812c845700141498295052e0a443c0878b01fa08540cc8197114e0f9c3c8412d852a0a5c328822b0259072e14b8291044904ee09d8299039621dc44a42998276095c089811b052e0a440dd81c5112a03f44208299114e081c42f80ff01d61c9c14d88b4853300141498295052e06fe11f87b3042a22d209dc8c9038604ec40f88c9037e03f444a8005052a0a5c14c81a501ce229c106885f116a033410a86bc85330a5414b88c9037e03f43be829105321e0209dc8c90276070c26f4299916a08a4356413b9192070c46481bf01fa22540028295052e0a640d2877d116a080c09d429981ce229c47880050a560a5429c8297041e22d427088f9042a13543db41bf837e072a09dc215114d03f600281c9112900fe14c80fc8017002c477803f00761a6c288882a807f002c4778309061604ec48582b305d2226c424806b05ce246c1fb8557035a10e401f85a310d21754108820d089a247428388d48277002c477830b06120bb4424806d007e21a4108891d117e0fe4347859b0b4a173426b849e807f0c2c153868d007e24741fc868f089e16842d485a50b1615dc2e680b5016e127c07588d5040622ac45f823103e100fe3468209041e22ac46a813b01d602dc2b685710aa2158c01f808910560c760d084de86170c7c19d891d042220d4434833112210bb600588ef061621a4176831d063e0cc441a8910863b0c2400588ef0d62002c47784df0342071440e891a85db0c2400588ef05da070426f86b085db002c17688ee86170c2400588ef04220834176c91d11aa0fe419d82f9123610dc0d882ed05710c2600588ef004220ac0e6c17d00cd002e29483cd0a6e0bcc17182f11092242c48d82ab00da10dc0e6803b00160074011882b097601062718378801700e438c831f0bce24042048309123a110c1ad891110d21a34005888302f612bc49a400b86ce04dc020800b0b6a120418543098bce24041fa868f063a220c208826f0d1a21a418489110152188218ec3f500721c6418f840902f624d40a384d10342127c2b98448839b0734349426f826e12c20e6c2f3109210940e680230d1a0bc448d83ef06ba0b8c485843700da0aac1e683cb007e0b44480826f026e0afc160800b07c600542be831d0d1e244448e84818902082445545e7879a179a358c69b1055144616486da897721a425d80aa807f0f3401e803f0a211a6e1e682d7059600ec2f389008d1b029c052868c8d1f11fc23e868d91561b3c488468b85e211e2186c47d06191a162a784788cf3043c2df45e7882e0afa25bc487069e12da13ec27d053d13f6107820904a1038e07184fd04a1177e2e8885289eb13d427c83ec898b105426283ec806f00dc1a885de805700ac2f3466780ea006a331c1bb156d198621b82dc8c9b0a54261853e848b114c12245ed80a617b2325ca15142e0b444a745ed88460b0a264c4c906e10ad615a8313155515061258aae891b0f841ee843289131234244853e8a1b131429f848d06e513be55d8417009a014c17044858a8213bc12385ed0a19120e24284830a7d02f605d80bd1555192625f84bd07d900061e886d3000118e61398ad88c63107c29f44b9897228ea297c3e3009913ce297852308f112ce25983bd877a147205cc42d085213ca059c42b085e13ca001c0b9000602ca311cadf02220b82308c25d0e1d15d6388877504c61daa030c01f00c113c6011857486eb13c41ba45498a922b6a307c4c70f0d058e27b81628c1b133439d460b88461baa008c0111585180601685588bf71d2c35945978eae1c3412d87588ab3100c0a3441d883a0582097c597025d04ce099812b0e21149e49982c9126d12c60208558865f273c4ee832f13a90cce1998347066228f2199ca35066628b2253c4b1094d086629785270a2e0864253c4a708cd14862908393072a1aa2290c6a707321dea248c4910a41085e53182d7149904be10b8736824f04bc09342178fbe097c3cb4131827e006a07ec21701fa1ae2093c131024d0e3657480970de60e3438245eb859626e22cbc5970e66096439045bd819e27322ccc3950d71165e132825b0f2516561c98aea825f04c409781290d2915ee2b28599048d15ae05f83be8a6b0dbc1bc4521815a0c6a25cc969059628d2230c2770541115e01480648877115c21d82370462197a22bc6750c5208a433140978732025a1e4c68f04561a321c8c6d704561b2a1c5c13d003104c6099812b02621a3a1c4c38905a60b644b5438994960b544b9437d8a760de65718af086eb0a042538ac886df1d6c1c841278dca049c39b428f86ea2ba41bc404d809a0b0a04bc395071e1ffa00cc4690132149c04b828d15b60a3c04b809903ba11a4146862b0fee1864313809701320a3c0ee86290a82028c234828d06de0064311436f876e115c1c48597036615ec2fc428f88d2025c36280a30132)) (q (ReplayFast.packedGroup 6 0x40e0fb8271106a040c19c85e28207040c13c8283020a0f2c18282fd0ff21fa40f48542860b040c13c8283020a144c33f42fd820609e408283a90cfa07a43f542718a520f3429b84e3051d07de1068102820b040c08281f704e20eb413f82830f5d09c60fb8103079609fc3d441f7820a040c1e5827f05060bf2082c1030796041413f879e820b040c08281f704fe1e920fbc2830205041608183a904fe1e82081c3a5022a04741e58105012207dc138810305fa1e941d4879e85fb0ecc1d387aa820707dc13885290796040c1d983a70a862b440f487f2820704741d28115020a040c0fb827105fa0c141d4867f0a522b44289c1e90fd90c1629483cb0ffa099c2f787e885fb0c641e588d305e60ba417c88cb119e2374194839d0a261ff42e58505114a082c4704271823a0e9408a810501220f2c17e830504e20bcc17488cb0a36233a182c3cd07961e9c3d483050f4109c60fb82fd0a9214c413382610aa20e741d682710fc60acc31c45518a520f2c2a842fd83ee0e9408a811d02060c64082809111a6156c17982e905f223b417e850b10020d0410889168ab714a41e587a9101a099c2a8c5ef0fe109c608e83a5022a041404887a10a52233c13082670fc609c43f54549879a0f2c404880d060a20022a1c67b07661a020fbc3a5022a047408285310a5207da28dc39d06521fe2288c47d08fe23b436788a88a1f1294271450382a6183c09f8141018611b426844ad88a2115410f44a5895a129410f45018522153c24444f583c607ac3af43ab87f20d0428283ab0b3d13c619a89f089d30c3c1b641ed926a0b820c2c1a503da061226ec79b08f1106e20c83fb09ba2a142418441043d0dd620d863085630dd4158433186ea0cc2268c3751539091e1ba824683e70dd40f944c586ea13d225dc375098903f61ba80fc81b30dd406c40b386ea02ca05cc375017112c61ba8648817b0dd405e44a786ea129a10cc375043104c61ba813083170dd40c5449f86ea2bd2236c37508d9119e1ba846689330dd42e043ed86ea29f2062c3750189006e1ba801a843f0dd41f6413589a21652096c3f90269030e061812c843b087c10e85250cf1125e128824d08820d2a24ac46f08ea120a137c41104dd0ebe1d783b9076a2032245c48b12d60b44525448b85960b244b9448185a228aa23dc06502fd0fae4ae82c912c90fa616582d7146d0d762a5835c85431534150820306650f9616b8a1887bf125c24a855a864f0c9c5364321864227ba1bac3e506f60f941ba83de87cb0dd4240861286eb0dd41f28395073218521f2c3750c0a0e4c30343df87d60f7c1f483e5072a11ea240c3830c0908ae0fa821f043a14b411544618a5a148c271445b841e0844083444d8a9a1182221cadf022217da1bac4c10eb50d7621884e086a7278c4f3839d13c90cce2618221021e0a92198c3db07c610a407e40d781ae02ec081432f84ee06fa099c13306ed0c6e24c81d68617122418d412b876e04ac2f84309841e071a176c2650c690ac623683ed087a075209cc8530b0604e2045c20f01150a7e10784e48053012415880290ccd0a6654185de84c7098c0f081df0cd9098e3df81eb0cad01de21e807683e70f9c1314187847e07cc0c34077869a066403b81d684fb15145478aca819713340654263831a17020f6c5850b1207b2123c42d0c9109160b28ab9009607520c4c1c9030904d61a0859a81eb03d437381350d7207a431440f58a9203d209ac0f50a8e116c56a813508320514122413581ea0a0409a86a905c20624314424581ea04d42a3845b08662b520c4c1eb02220a7c373413581ea181c234854708b62b54215827d031a0dd412240f581ea1b9c31481eb0d5207a409e86b881eb1c2438285430532062436f82ed0b7216ec2c985790bba04d434b83b704c60354123850f01ea0604223807f04ee071a176c2990e0a0bb409a869685db159438442998e0a0a643fb869685331c24072856515361c2435c8697076e2ad42a785f90e921b7a100c48b040109f60bd81d2848b0fb412285c88457045c12841f785f2146a0e5c54d054106fe2a782a0829f13dc3ea4135826a09f20a6c333065d052e4df84d5138100fe01f8502827714ec305860c825b07dc10e40fd88ce11e201ec00505260a5414b812d007a225407e813b1082039c45381c1037e232209dc005029600f444a813b11ea03f40c285850b0200140a788e3007a225409d88f501fa061454185d1025a10e40d08b0711e21b8c01e8895027623d407e81850b0e159c38e807f025a068440f872d010b027c042403d825a04ec47a85330a560a5c0e5803d029a06dc464822b042223e428b8507027a1d8a115c2570526044c08d8297052203fc09e8596829b00140a5c16b116900f60028295052200f40f081df0296197a01ec13b11ea072c420871d025a0684299852b052200f40f1809f103e06dc464814d0bb2159c044885f042223e428b85070d8d022601180eb0111053609d88f5039604b40d082970526067c4738437036e2324089811b0522173c58383d111f223c4280821102fa03fc2ba403d827623d40e58841025a06dc464814d007a229a0a6c293052a03a4104820711d623e4278885e807b00f409681b711920a5c149819f11ce04ec47a84370556068400281370a6614ac14a822b042223e428b847f0a0e) (ReplayFast.packedGroup 6 0xbe410c826703b6058c06d846701fa125c24785230412081c0fd81f504862b640bf834b005210d412c8a6f146613545384259854e09645218a73141629dc4fe829b082204dc1ef80b084b30b2453a84d51471076e1ba826103b6096432940b78d2202da176c1b102f20be417981558bda021e37d808712fa0b244c0409d8c9602741f28950813b0b2416589528107020c0d0814105da075c04e813f08f5035e06b833e8107020c0aa817906020d241d683af80c206cc16c89ae875b020c0aa817906020e9e1a482b9842e06cc15c89ae8603020c0aa8179036206bc2f686fe84030b5c4db856b0e35064e49c8603137d055604181a102820bb409f8071091e11e4292815481af0bdc06b41558bda14d2041c1a102820bb409f808303ae0274032817f01070684180817902ae020c2fb804d02aa0bc416d4155834606bc389408382ae050421e815305e2020a0a9c54b094a02fe25884e0810705040ab81cf056206840aa81930106054c18082ed052e02fc0bc812f8bda0b6a05fc01708ea09bc1008121042604bc05f82f50bda29e41b6828e825f06fc0d08735072604ba16dc48b05b62922180c13f05fa0e9c0eb84d106020cfa1d3c071027e055c0aa819302620754049830182220c0406b4195834e284205dc195017613421d0c4d90486066e0cd848e873b276c067896686ff28a42698a2484c31994130867686eb07a40ee87b904c21f1a0cac1d709a20444570414f832a053a1b3ca11034e298a1abc975034e25321aaca0d034e29321a4c975036624ba19fc0330bd10cce4c781b314110c9603a8497032d0c8e0398092863325340d2892e85f706c40d7898b019a24e2040c1e903ce0204388426b8366027c4ba42198a8e086423c408381060374098426784ce07a40ee87c704d61c9a0c9c1930261099e13382fa829706c40d7814a860b0c140d881af134d064e1a680dd81ba064a186c0d112790c2e2de8958860b26740d98a2685fb028c176c0190e9e11b212fc2310792097c1c841938326053e0a0814e84cb09940f281e705f5099e13382ec85f718bc135867684cb185c13282670e290b7e52a84d514410b6e52882d712d90ae616b89aa85672a041a442ad9036139420084b0855706840df822485532a3404942a38cb2077c3394045808a019213cc50b07a108f626283a08477029c0768023057215b405b42058dca1a9c0ef86c483e30e0c1ca87cb0ef2077c3f7419187ea10dc155839d08fa171c1ec85ad0b6609e20b8c2df073d021600e808481bf10c41ae879b097e12f4256848e81530ccc10282a28107064406f846303a90186513871b063e0684398806113d60844103835106ae299c50e8a5d14c211fc054808314c605c42f082e30b5e0d2452c408389ae05a426f817b12ea28240698215047607c42c5858e80c30684398808314c6137c0bd89751412007c17982e305de26c452c8a61013e01b4076855d00c1020e068871b063e0684398816905520b8c17982ef14b226c4530806d004603b400185710ade158c2c8808303d208f2154c4d9144d0a8e26184e08017002c28042838016106a138c00b06e909be00584948417002c185420180160802091c00b0a1904860058488823b002c241411580161932081c00b082503ee0058122808b002c02240ab80162afa048c00b150901ae005853e8083077c0f0866e8077155c2d185d507ee1122005c03b058e0bec01d80410206002c3718091061a211417282f511fa241c0358556812300ec15b810300160acc19182da80d700ec1fb80410b46175426f81a1153100ee18c830d108601ac020840b11ca0aa401d88fb0a22040c0058ac505ca0bd443f88e911ee04dc20883f5086e17142e88a99034206d426f88cb0156080c01188a9014a09ba01dc3cd06f20c1401d88430082040c00585290a6e0f2c25784e709560f1404884de80770bf418283cd00762184055828f060a040c00582ad11da010437188e506ce03ec46588b70a520454081800b01f60a8c29883cd023a04841c786e1041612ac12886fd04ba1b62090c529022a040c00580fb054604841e685370fce1bbc105822904421f7201dc3050206002c15688ed00820f3419f803b0dc623941b388b701a21bba01dc305050600ea035c06d00d609c2182c10300160c1402042db855a23fa159c10300160cfc15988fb10e20c8c16d891685670cfc081800b06760c9443082db11d901061598529079a14dc02042b386aa1c6c15943558206002c1aa82b2829f053c10f430d82060bdc00542b385660c32154c2a70552239218cc10305de002a186c2830076179c41282d511c90a0e1698282860b0d5457d42fd895e0f341bc42fb8a520f3429b84e706f10ae62d585af06fd0abe22785a10b16029423f83f107f2113c15785a504621e3a081c3cd06f214a408185370fb10ace16782c710410a0e16683cd11ca0b64418882084f31984004830c84e323a4159889683ef12841eb85ce820b0fcc01382b88207040c1e6828e820704142558102820b14a429883a5020607dc28a4103820609c408282fa84e30f2c1d78271074e0eb43a3427187960ebc3a283b30e8507de0fb828304e20c6419b8871068609e2141c32b065209e617888fa84e3245c1a082f111d907de081810508b20bea082c10307960414416873c820b0f2c1db83b10ff1)))) (q (q (ReplayFast.packedGroup 6 0xe32043c24b033101e622a817f05f20bc42378475029200140058029034211442f6804d156e0664009824b015601ac039816680a7152c26e400b8016019c02985c30bda002c0d080790e621d9c026c09d034a013203cc053001606842f6873101b9012e025816480a7002c033809b00f200a40d08053017a153405440538136014c03c800b005206840658731019e021c026c04d0a4e0b5c2f540cf8a8a09b418882a502220c6a065c1a1017b0064342409b8016019c23480bd06be01e401481a1019e17b416182c103ae0f84065809b0491033e56a854b06f902f6005807915aa152c02981a1053a1cc435d4053801606840148069153e09cc0294087834206cc3988086814311a414b854b096201aa040c2290ed101e621e844700160a5c01482570342100c39887670ab218040078541069a09b413a827308d20bd417384750d3e01ac03984b1024e0a74378808101420794323864302661902026c9b3136a0b44498400b809a002c221404d8016068406b800b0bee068401480cf00f22b542a38285017a11a424785c3041e013417985ed01b901e622c800b0bee068401480cf050a02f4088811905f201e2067c00b0bee04640678ad50a4609541018028819f002c2e181570bee012c04d81190052100c10180d5026102c63f285f0814319dc33883770ce5002e005817908d200b4050400b805202c42348685041a100c2a7829705e20bd456f8623021e04440ab85ed0562002c137812306c6037c14740b1805202c4234848f080610f4258820f06b902c6014817f0a06083c106810115aa14942f6810b016210ec06781e9036602ec07a83930dc9042e09f846900e214d2080c403005208342348297041e05fc0ab81cf056211d417882f502420d8c1c640fd85ea0d9207dc675072e189206ec09d034e021a06bc17905fa074a026c0b1019e06cc0d38985133624ac026899681ab07fc12a84fb043d033e2728af301ea030e06980d1128102ee55980d1125102c605880f5016702cc0d9839c81672acc49640b18dea02c40d98af28163134c4d240a189a2005600a8a94812b02541a183451469025651783471481020e1a089d680f30bd4080407584e20b0a039c4cb098e087a031c6330cd21a0c2bd868680a70f740ce404d89a6033c07a40358d0e1a0c0958632805300a41558035034200a4398804d07fe137c5528a9f001a2aec029807901ae0d22029c1a1005201341ff8a9f006a2a940068abb09be1cc40d881af136e1c0c49c404d834200a4029809500e600d439883a7034200a4029809500e61cc454f83db0146075c02682da80a700a40318073006a06840148731032a0b6c0298545159613341d3803300ea127a039c1a10052020c0398095805a051c0518ac309a101ce04181b1006a0684014873100e6021c54f83db014601340eb40838052018c01a81b1034200a43988154806b11cc0df802903421804398838908b206840148559006a1d9c13282f5020d01ce0d881af032500a60d0802909be05ec0398431037e10ac0588095048602841a4828d0342094c18282370462016c32f860d045619bc0cb8013058a020c15e866a81430254014807301620c14129842b037e068426f81410166076c133816301b6087c2208251040e0282059c02900e606fc0d080b1012a137c23b83050166145c10880a185f60a3204ac0730162094c0c08029060a06842188019085606fc0bd84df027e0b8426880bb012a030c06e843b03d203ec1a4833304d6016c050883f107603d436683c90722085410d80d5021503ee0f481a1036206bc39a825f1272016c36640b1805210c40df81a1027e05ec00c80b101ef090c1cc828c816302c417040d78596020a058c4d10222035a049c0d30619020e52981b3135901e652681b3135501ce239802880c3256450f82cb14410116496899f05962682014c0830052011403981bf060a01e403081b3074226ba03cc0790366298c1698a4c80f326bc16989aa80e700a40228305010605040df821904ce076c06d816301fa148c2a584fd0296090a022c079005202c407b807305e2024c16480d9008903de01480790162068c0d7899705e2264c164899501b3012454a40b180f2020c5468662812f0dfc26c84d714c901e6014808300f206fc04b8349075e0ae204bc219036206bc1338939040226fa03cc0290106025c06c866300f202c206cc31900e60b5c17880928163025c04181a10cc610f40cc814f05e2096416d40978052020c0d181af0162198c03c8096816324ac4cb82d705e2264a04bc083037e00a40d08663087a06640a7845904ce15ac17a847508b60a340bf8acd012d024e4d581a5141901ce4d781a5142101164d681a5141d00a6041813f034200a417c821705e60114086811702320c8c03980d901f601240cb81f4808b0be409f8217078e011417c81a1027e085c1798029151a115c049804901ee02c40fac36706aa07d416481a714a502c610b84570092020c0d0813f04c20a3454682f905e608640bc80290fea065c192848f0456082412180b1054e287c26a8a4e816328945318a5f14ca08dc28280b0854f0b2416f42618fee0aa210bc02905e60e220cac35706aa085c16b819484b3108c0bf41fb83f6292c1668a4883f70b1c1698a5083eb284450682c9141d00a60418141034206c417681bf05e6) (q (ReplayFast.packedGroup 6 0x19120aac643072e186a079c257053606fc31e40c18182002c079415385aa0b1c4bf414f829e0ed41d98724829f1ebc1dc8720822f1c7c08b414b8c12193a060c00b018105062fb804b03a504fe0f087c48277078c3aa41218656064208bc7af0f520ec439040738b9a0482014c02900e501f608b811f00f903c609c80f101de261a09cc9cd144603b44ce40c787c6131c063413382ba062a062c60b0bda126429781d080fb01f4062412b81d626f204dc8230922026a093c17302d6251a088c6af07a102b605683e907d50206040812a81931d045238509147d01c625f807080b7191c02d86aa817f0a640c440b388ba018a04ac2b506e5020e04a89cf01062772056ca310902256a014c11f0051010602080ad015702cc0318453015502ce0318453055902b602080b3015a11cc0bf40ad815a018a059c0bf02fe02ca05fc473008301040bf804f8862002c09e80448083010457b881b017e018c1bc838d021a046423483130bda0dc40278143031502fe0208af71036018c05f80ad86f2183405640bf80822bdc40d80b38dda1482056c32f0539006e00d861a8103020411980be8103189411a86288083018c00980750082052400284710102048c26d81270286082400b80c68103152c23084e3022a091c099816080ab0444059895a8083018c00980ab01ba11342a5804100aa130427184af015a1ddc1ca86a28083004c2a580ab00c60374031844d015a02f425784e3098207c4102837b00821b0a00dc6a103c61a72009c063065e004c14e83790be61832009c063091a0e34290837907fe050c2198935002612ec20b860d022e047c06480c506d60204179834f06a20b8c03e81b70036084a040c111010104d63b981e30ec1005e234835f002d04ce0c68126802f127c00b818a81eb11a4268408192b605b45014019803203d404040518bda014203cc2d912f101c629684bd00f1018e005806300e2011426084af0263152c27140518c1a0afc028841f044504ae30d8645046e18f2093c4190489015602a839507061de2091c123094904960638ab880430084013893a824710fc22080908243128c1e9849c82332a1c2a2836b06da1084225411185aa0b1c4ae410f85e2259a086c13b02be182c0b080c90991042e4b1850512cd040619a810106720c82080c335064e13c207ec28108be12ca07cc5390a56138207bc3bb062903d611982270da90206040801881d30d1c15740e38986127a000c50b01e20002070c19f01c601ea04dc09b0e7e0932056c387071e081200dc0ad01d2063c00d40df83d607843e287c1070a1b0206ec3dd03e5035e012830681ab002c58340cf801607ba04dc4f7013501a60dc8068819703840b840c387ee04e204cc00b013102fe11c8674817b098c3b7863f03c61d7205dc3ed044101ce039822281670b3c51540b18bca1b4c54c40ab8852152c123850e814728940bb8958813b028c04e401980321ba2040c0810d55028e2ba826904b61db204ec7150c221c4204dc1fd049d022e0e4818480f3119c03c40758a960cc2035c4690839018603085070971018e031806b0d6d01c62fd8387071e1ada035c06307061e9a031c37b072a1ad2023c047152d011609a859915d500d6196823a8053045c03e83ec80331dd411687da80270de404d8432801f152c1988af708f21384006c4650949002e0068013001600a40d08045003200d42a68aa50b7e09b4150800f022224fc14540558d4a1a9a01ac019008a004c00583ff15be04440f64019802600d402a8018808b01540098019008a079c0ec861e80ab004c055800a808b1a740ee861a806b00d40f481e70d4100d631281e50c35006600580290342137c01a401380160c740058019002605ec31140198032004c00584310052011401ac20d0069011607a83930dca07a43134019801610c400982f303420064038802915ba03e4045838c8027068400584df0026018c014820d0fee00d41464013801610c4014842f041a02c456f810d024a018c215803500260bbc171826d04f608f403a80be806b028c05940138052083c005820d086202f41d28029001610bc10680b102f6080c10e820f04f609b4218854f15be0444087810d024a0a44031842b05ca004c03e803500aa04c41bc80bb071900d60d08019057e01141e2836106d201ac2758035073201d61c9862703ba1b12022c4c507460da4035401383420064005802904ae060403a8199032e01ac1f38013099e2aec02280a3071a13a405f839309ae1b743838485013902fe01a870909da1c02058c00b086203da03cc445043d018e005843105e600a4107820d05ee02f201ac02904ae00d40ee80790fa61f340d387cf075202c201ac02904ae00d40d38062817b0d941c640bb86260db2055c1a101530ffc54f40a3817606cc061409d8d2a08c4397409b882e1322022c045036601365198967059628e2006c47300170034033809b0336002c026409b8052083c14f820d071a0bc407e40878a8e211a03cc7cf0e561f4c2bd87bc80eb1104043400d801a068403a854b066211e4051846502a501d6005800d009b068400c868501ed003622c8029041e002c0d08079044a00342a7845508a202fa006c00b034201e4112854f0052114417c82e705e20bd437c804d0ab2003413685bf021a0a44161807505820f8c27f839f061e) (ReplayFast.packedGroup 6 0x1c6c49d80850abe15a42d585db0fae16dc05f89d4807f0b8c4e989db0016276403b83ef007e24ea037c2f1008f273c037804712760b5c23989d880df273c048893b139e0b2c03789d0812302440418987084a0b5c04cc08f1275020e17989cf010627640e682d51275020e17982d3139d011e178806702d2273c0418047012307344ec404780160be44c382e713a601b417a83f302ce011c0e180628107002c20182f513ae0be44e7831f0652020c4ea820f139a041c023815708be06ec117809b03960272047c077139e0b4c4ec407793b2276c1f782e305de274c4eb843700ce05a40bc89c301aa103c2e885d30b56154c3eb842700ee2752046c4a9096a119a038c0e90546190a029c13d01310036038800d00a6013c054405385ee0bcc07382f90a96023c046807500a6013c23880710206001426d809101b213e41b780dd095e113418b82090062047c0208011020202f206ec07501ba038c0a0407180a60ba4098842d009e0be4551807081c70564071405385f2014c006c2f900ea152c006847881cf17b41208040818b039c06240c1827a030208ec3d70755046e09a81eb027d02e605c8114822f0734009c04f0025044e005808482070fec06c821e81ff05ec49a409187f611dc04880d3086503a627a877103c21f0a03cc07905a6054a03cc079059e0b344bd407980f229a2002c0050245039e002828281b7001410540d9800a0472069c0050205024600280908187036c27e40bb814a059202bc16900ce015c05d894902d61bb205dc1750dd9015e0b986ec807b06d42e7400180ae277c05d89e9039a24f4005803d13d60bcc177898905c61c6c4f3809f003a278c21b80d30bca00042af834f0b561f5c4f240bf869e000205dc05713be02ec1798988817702ec49e803d13d60fbc005805713be0074171803313c502ee01e89eb07de002c02b89df05c62b1417982ef13c627144c48437153201b40b7840f0ba2174c2d5855305ba109c1a980778576134c000405780ae24f403b89e9059203644f0407780ae073449e405780ae0b2c4f0806f8bda010201fc01d006500f617a82f108ba116404c89df13ce002c23982f905ce27a44c4810713c60fcc1648117029e166c4f0839b0d3e16842f685ab00ee01bc4e44005807a14f42958005039a1a2a002c16d000a05240b8817e807b00fc169803c807f00fc0b8889d0a7a14ac3a68478807f02ec01f80050526044c08d82970522002c0e480bf01861dfc3c0825b04ba055c2d88788818702fc061845d0782231205fc0c3007e235c46d845d01cd02ee01f82070176235c451812b116502ee002803f0392002c29982930a560a5c14880e904221dfc05f87810a320f0c05d40e9800a00fc0e48207030a060414982970522071c23988ad047e1ee414d88c08187060401f85330a56111c0618185038e002c1088517017f00fc0028293052e0a440e487810efe1e2412e80be8187111c0c0803f000a072407480050392002c01e80c305d223341e088ba81d3002c01f82930226046c14b8291038e03fc3c0877f02ae096c05fc0e711ad00fe01e8005007e0834005812501ce070c0db8203027204ec10780e907ee02fa09dc837025620e209cc88f02562242074c86f118a249c07488b081cf0a5c14880e68257001414a8297052205ac10a804f0eca04ec31d4125807e0a5c14881c101cf013c112403f841a21ac01e80e7000a00fc0e181b7123e22740c485870b4e113c1078922807f002c14a82911182083c01f40e78016001414a829701ce212c45681bd113a07040e4877d042a230208fc419024904161c58684819f033c24d4089836a10dc03685cf0da60222077c10501de03b44d741058256297a03dc07b060503e60f087c507261f0a05ec0f5017903ce28383f503ed03c628383f508721c5c2e88a830b1611fc0c340d3886e17942b485db0b6e0bbc4f340cf87aa109a04ec13d013902ee12d815681170d0c082404980a214ea023c0f10272268c07589d68067027c05840018092250c0698a01001600cc4c6801d013e00044ff83ef05ae27cc17180b113ed00060698a01001600cc4c680491286007404f800113e6011c4e5804f011618dc0db89ed01e62772045c049128605cc4ee404787ee011a000c0f90092250c019898d013e007400580d314020bbc17189fb13ee17b4277800100da10dc2f289c713da02ec2af85610ad2022c2d585890bb6272c16e80cf07a206dc1d4814a81f301244a182cf13e902ee0b9851e80670bcc05d83ff01a6280417489f70066002c024894313e6013c1fb8a99028e2a842e881c113962a0c16589ed13ea0d642f689c6817701244a180bb13fd034e069898d0092250c17f89f308e60b5c4ff40d388ba01244a1809f13ba002c024894301a61872024c1cd13fe2a5402482cd13e902ee16b82f313e5012e08f8221009500c603181b9038a08440a2803105d2152c03884e2806304f40a281c1040e071403381bf006202340ae827d126a2bdc17980bb053a02b201fc0f9007d061629e852b0b1a05c6027816d800a05240ae40c9819228a45118505144d059e012838082cb0d0c0b1c0270351058654c806d1605031e0fc80c68147028c0ba817312e501ce22780730b49057e49a804082bb019c02040b9817213ca0abc689072a1c8205bc47f014a02da0aac155001e))) (q (q (ReplayFast.packedGroup 6 0xc6003895b08120bbc4b1803d12d20cdc21b8031125a00dc4b082b30fad00f6003846b12b500ee179892c804b001c171895a80430bbc4b14007800e02cc4b34007800e0084005803b12c60d0401e892d004a00ec4b1859f0b46175408e85b6807b00c4003403b807625a419d82f7007625a449680070aae168c17285d512be10dc01e820d000100ee1088006804308444b44007856e0084003803b000206dc0314021856e008201dc01112b60fdc496803b0aae03ac0da85a302ce1754036895f04f20132010c01112b600844b48347089e16942d185cd0baa00fc00081c100c500fe00580f28043256c010801105ee083c4b180010686002c2858110807702bc021895a800f256c496894b035a0fdc2ef894b125a2a0c003896900aa00fc0c48944800f252c01d8007002100ee496894b087206b44ad83470075001e103820d12aa001c000404d85ca258a01fc5ed015900ce203892d12c6111c2128211090e0044076803312b60d0c04c8303157a108c0564033925a084400880ed00460fbc0058161005500b638d82ef063e24b4016801107de258c171895f006625a41a7803512c100ce4b180ed0046111c0858089016e0004017c20312a900b6207813705de258c38d835b06a225a44b0812100570b8c4af4027880a12da00fc14300c5006e059807a802b18ac02e86aa8007006c00181e10029000e00a800300e2000c002801b03be03ea001c003037d006e00d80030166007c10c865d09e6001432d8015037e195411a80670146027412e82690a0e194c31680c3148a05dc4b4401f800a006c32d8015000606fc32a82350166024432e800f003a182c20c809b009a020c030401d801e010200dc003037e00540f5800501f10056002852080070014290806304ee0014001811b072601c2001c00300c60a0413f80050c5a195432e865b046a0a24094859d02120f3c038400383be07840018071000a0e5c33a40058066018c050800d08e200140e6854b08c204540474005816601d40028308800718940f086c0800300744b5800105e225d2000c0150006002c1f7801d12d6006c49782ef05c625c44b7895901462a642ec85d70ba6159c2e68553003e25dc1088000803f0fbc26a8505019d0006000873900de0a1a00ec015056e0e2200dc01b003a253421c8015000600c400082f705e625c44b5808b0b46175406a401d92b200c4000801500060bcc03482f705f225ac072897112ea0fcc05d8957041225dc26a850500a5006e17c8974802b00541ff804101fe013c01f8461010900564ac82090422019402781bf007e006c0938015021a020200ac093023d00260598af6800f06ac0784003944a0054003800914ca000c1c44015800e000400a80091496009c19e859f0b5215dc06880b5014a082450d40158166298a004c007000200bc4b980cd003e0bc453182f30e3626bc17782e3077e297c0778a570bfa17fc30c843700b2002452d834f14ca14742828698801301b405385550fad001e00a802b000e298c4b98031135e00740bf800b013e002452f802d14ae0b8c097402d806226bc21b85e50ad2176c10885b714c9002600482ef1495002615b812e800f00544b98007006226bc1788a4b05ce295c03681130ad216a40968008805700540518031135e02cc00a8973013e055200ac02f005607ea004c21114c9001e17a8a5e800700040178a4b089e16842bf85a9068e0fe4013802d14be005400480ed14c6000c0b183ab0a0a001c1ea8053158a08e41188151140d00b60178a4b002a00b40008009015100b60178a4b002a00940168097040e286a04bc493012e0cec0c18af88153298c005802f14960d1c00a802505ca207452b4009868e00b40558009001601fc0548166815701fc0b180a985ea03ba016c3f907ea292c1788a62802b26bc018800107f2113c2d185d500160bdc17482f914be295c3f08a62801f019c02780b3001e02cc033804f020a019c0168ac5002a03d406040a18166003a022c81b008902664b3895b013224b204eca4302ee259a04dc3fd01fd020606f80808133035c4a540558132015402783fb082e012c23880c50081026617782e312c6257c23582f3002224b419c846b00221c6c1a7823b12c1024e2618ab88123045c23984710a8e013c05c8033039a023e55c8040810b24d455c854b018e119c08a4073808217b403c40038aee0cf4001406581260c2a029c34700e5010e19e8010805f1c6c0e6840d005e014c021806480a7019c0df80c1158a014c0eb408387f6012a03bc3e107ba012a037c023003e24ba025c04f0865011e17983fd008e013c2fa804b086600e438d847705de034c20a8535077a071c0c78a7b01960c3c1bc404b88ba011e0278730807f013c03383ff02be00ce0198429009e00fc2618131000a17dc2e18209009500fe019842d0852013c2348141000a1184050818d00c500ce2a580ab15a9004601f801105de273a008c03f00220bd44ed4011807e004417b89868023111c0088099008e0046019802507ee0adc01f804f08e211dc00582e513a601b40588a99103a027c2e885d9063e24ec2d5856700221984143839b01ca036c175814c808f0b5c4ec4033939a06d401283f7007e0b944e98047006624ea023c44700ce05f4047403f8106261c4eb800b008e01bc4ed82e313a601b421b803f039a) (ReplayFast.packedGroup 3 0x106400e4011800a001c008800f041e082410884070026005404684a900c6007c00c80270036046402b8520803700141bc40198032002c05983030082006c0708abd01ee04ca00cc00b0166071c0314015800a0e32009c2ef00e500462538086801b001c00c800100be0052002c0070009002e0038067001a004c1798072800f013c004800b027a0112000c00712b6043c003895b007600ac008800712b600944af800112c200d40104001800e256c03f800112d201544b2802d128a0bbc0194001804a257c01580110046111c003895b07ea022400082ef12c6042c0768345016e00ba015c00712b600ac018820712a9)) (q (ReplayFast.packedGroup 2 0xe42048077008e026c0db8028801b003c0208007000a000414e80510006018c0ad8145009601e2000c00506f201240318007003a01ac2f6800506f20e3400780010022002c0598143028a03f407f8009001a02b417782e3019206dc00181d500fa0252006c007001a016a009c32f00c5004600280110106) (ReplayFast.packedGroup 0 0x4c00880050016001c000829d001a1cc401c82e3001e002400b8002801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15648 : (runProg 6 (evenMask 217) (s15648,get4 s15648 0) p15648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h88 h90 h92 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s15648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5849 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1287 u81 81),Z7172,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2572 113),(R Z4060 u76 76)⟩,⟨⟨Z261,Z6260,Z261,Z261⟩,(R u90 Z1544 90),(R u49 Z2932 49),(R Z4897 u72 72)⟩,⟨⟨Z719,Z6588,Z719,Z719⟩,(R u102 Z1970 102),Z3177,(R Z5049 u76 76)⟩,⟨⟨Z1023,Z6854,Z1023,Z1023⟩,(R u44 (R u36 Z2250 36) 44),Z3500,Z5316⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1390 u92 92),(R Z7634 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2635 113),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u24 Z370 24),Z6346,(R u24 Z370 24),(R u24 Z370 24)⟩,(R (R Z1654 u88 88) u92 92),(R Z2990 u26 26),(R Z4926 u76 76)⟩,⟨⟨(R u79 Z753 79),Z6704,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u44 Z2137 44),(R u63 Z3247 63),(R Z5084 u112 112)⟩,⟨⟨Z1076,(R Z6973 u92 92),Z1076,Z1076⟩,Z2345,Z3632,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1465,(R Z7684 u92 92),Z1465,Z1465⟩,(R u113 Z2744 113),(R Z4779 u72 72)⟩,⟨⟨(R u15 Z518 15),(R Z6482 u92 92),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1813 u100 100) u103 103),(R u127 Z3050 127),(R Z4955 u76 76)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z6746,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,Z2153,(R u63 Z3265 63),(R Z5179 u112 112)⟩,⟨⟨(R u82 Z1119 82),Z7036,(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z2393,Z3763,Z5458⟩⟩,⟨⟨⟨Z162,Z6132,Z162,Z162⟩,⟨Z1509,Z7728,Z1509,Z1509⟩,Z2806,(R (R Z4834 u72 72) u112 112)⟩,⟨⟨(R u79 Z659 79),Z6532,(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1923 u103 103),(R Z3119 u92 92),(R Z5006 u76 76)⟩,⟨⟨(R Z965 u81 81),(R Z6823 u92 92),(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2186 u108 108),Z3373,Z5220⟩,⟨⟨(R u24 Z1188 24),Z7119,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u113 Z2530 113),Z3842,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5859 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z7351,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u113 (R u82 Z2577 82) 113),Z4189⟩,⟨⟨(R Z272 u38 38),Z6286,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2952 113),(R Z4905 u76 76)⟩,⟨⟨Z723,Z6600,Z723,Z723⟩,Z2096,Z3196,(R Z5056 u76 76)⟩,⟨⟨Z1051,Z6890,Z1051,Z1051⟩,(R u44 Z2254 44),Z3546,Z5326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6008,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1400,(R Z7642 u92 92),Z1400,Z1400⟩,(R u120 Z2678 120),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u1 Z426 1),Z6412,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u90 Z3001 90),(R Z4935 u76 76)⟩,⟨⟨(R u15 Z761 15),Z6713,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2141,(R u127 Z3251 127),(R Z5098 u112 112)⟩,⟨⟨Z1084,(R Z6981 u92 92),Z1084,Z1084⟩,Z2351,Z3641,(R Z5408 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1478,Z7688,Z1478,Z1478⟩,(R (R Z2776 u38 38) u56 56),(R Z4784 u72 72)⟩,⟨⟨(R u79 Z556 79),Z6494,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1821 36),(R u127 Z3061 127),(R Z4965 u76 76)⟩,⟨⟨Z917,Z6776,Z917,Z917⟩,Z2167,(R u127 Z3294 127),Z5193⟩,⟨⟨(R u24 Z1130 24),Z7071,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3771,(R (R Z5484 u103 103) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z6156,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1516,Z7738,Z1516,Z1516⟩,(R u127 (R u120 Z2841 120) 127),(R Z4847 u72 72)⟩,⟨⟨Z682,Z6540,Z682,Z682⟩,(R u104 (R u102 Z1954 102) 104),(R (R Z3123 u92 92) u108 108),(R Z5011 u76 76)⟩,⟨⟨Z970,(R Z6828 u92 92),Z970,Z970⟩,Z2229,Z3380,Z5246⟩,⟨⟨(R u24 Z1196 24),Z7125,(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u113 Z2535 113),Z3866,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5954,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z7441,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u49 Z2610 49),Z4307⟩,⟨⟨(R u102 Z293 102),(R Z6302 u92 92),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2958 113),(R Z4914 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6660,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2112,Z3221,Z5062⟩,⟨⟨Z1063,Z6935,Z1063,Z1063⟩,(R u44 Z2258 44),Z3582,Z5352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1404,(R Z7649 u92 92),Z1404,Z1404⟩,(R u120 Z2691 120),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R Z480 u26 26),Z6442,(R Z480 u26 26),(R Z480 u26 26)⟩,(R u113 (R u65 Z1701 65) 113),(R u90 Z3009 90),(R Z4941 u76 76)⟩,⟨⟨(R u15 Z765 15),Z6721,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2145,(R u127 Z3255 127),Z5125⟩,⟨⟨(R u24 Z1091 24),Z6990,(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2358,Z3701,Z5417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1496,Z7702,Z1496,Z1496⟩,(R u120 (R u102 Z2782 102) 120),(R Z4797 u72 72)⟩,⟨⟨(R u44 Z581 44),Z6510,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u36 Z1828 36),Z3071,(R (R Z4987 u76 76) u112 112)⟩,⟨⟨Z941,Z6784,Z941,Z941⟩,Z2171,Z3317,Z5206⟩,⟨⟨(R Z1176 u88 88),(R Z7109 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2510 49),Z3810,(R Z5505 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6168,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1529,Z7768,Z1529,Z1529⟩,(R u120 (R u104 Z2891 104) 120),(R Z4854 u72 72)⟩,⟨⟨Z691,Z6558,Z691,Z691⟩,(R u104 (R u102 Z1962 102) 104),(R u127 Z3151 127),(R Z5037 u76 76)⟩,⟨⟨Z978,Z6835,Z978,Z978⟩,(R Z2240 u108 108),Z3415,(R Z5264 u112 112)⟩,⟨⟨(R Z1259 u26 26),Z7133,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2543 49),Z3875,(R Z5743 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5968,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1345,Z7458,Z1345,Z1345⟩,(R u113 Z2624 113),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z320 15),Z6326,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1606,Z2986,(R Z4920 u76 76)⟩,⟨⟨(R u79 Z748 79),Z6692,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2131,Z3226,Z5075⟩,⟨⟨(R Z1071 u81 81),Z6944,(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u44 (R u36 Z2262 36) 44),Z3596,Z5371⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6054 u92 92),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1414,(R Z7658 u92 92),Z1414,Z1414⟩,(R u49 Z2707 49),(R Z4769 u72 72)⟩,⟨⟨(R Z485 u26 26),(R Z6460 u92 92),(R Z485 u26 26),(R Z485 u26 26)⟩,(R Z1737 u38 38),(R u63 Z3025 63),(R Z4950 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6729,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u44 Z2149 44),(R u127 Z3259 127),Z5146⟩,⟨⟨(R u82 Z1108 82),Z7006,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2367,Z3758,Z5443⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z6124 u92 92),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1502,Z7710,Z1502,Z1502⟩,(R u120 (R u102 Z2793 102) 120),(R (R Z4809 u72 72) u112 112)⟩,⟨⟨(R u79 Z646 79),Z6524,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u44 (R u36 Z1838 36) 44),(R u44 Z3091 44),(R Z4996 u76 76)⟩,⟨⟨Z960,(R Z6818 u92 92),Z960,Z960⟩,Z2181,Z3325,Z5211⟩,⟨⟨(R u24 Z1183 24),(R Z7115 u92 92),(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u49 Z2524 49),Z3816,Z5606⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6248 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 Z1538 90),(R u120 (R Z2907 u88 88) 120),(R (R (R Z4879 u72 72) u103 103) u112 112)⟩,⟨⟨Z714,Z6566,Z714,Z714⟩,(R u104 (R u102 Z1966 102) 104),(R u127 Z3164 127),(R (R Z5043 u76 76) u112 112)⟩,⟨⟨(R u82 Z999 82),Z6839,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u44 Z2246 44),Z3452,(R Z5299 u112 112)⟩,⟨⟨(R u90 Z1265 90),Z7159,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2549 49),Z3885,(R Z5843 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5853 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z7333 u92 92),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u113 (R u82 Z2574 82) 113),(R Z4100 u76 76)⟩,⟨⟨(R Z269 u38 38),Z6280,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u90 Z1545 90),(R u113 Z2940 113),(R (R Z4899 u72 72) u112 112)⟩,⟨⟨Z720,Z6590,Z720,Z720⟩,(R u102 Z1975 102),Z3188,(R Z5050 u76 76)⟩,⟨⟨Z1025,Z6881,Z1025,Z1025⟩,(R u44 (R u36 Z2251 36) 44),Z3517,Z5320⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1392 u92 92),(R Z7639 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2636 113),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R Z375 u40 40),Z6406,(R Z375 u40 40),(R Z375 u40 40)⟩,(R Z1656 u88 88),(R Z2991 u26 26),(R Z4930 u76 76)⟩,⟨⟨(R u79 Z757 79),Z6706,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 Z2138 44),(R u127 Z3248 127),Z5086⟩,⟨⟨(R u24 Z1078 24),(R Z6978 u92 92),(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2347,Z3635,Z5401⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6064,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1468,(R Z7685 u92 92),Z1468,Z1468⟩,(R u113 Z2745 113),(R (R Z4780 u72 72) u112 112)⟩,⟨⟨(R u79 Z550 79),(R Z6484 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1814 u100 100) u103 103),(R u127 Z3051 127),(R Z4960 u76 76)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6747,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2154,(R u63 Z3267 63),(R Z5183 u112 112)⟩,⟨⟨(R u82 Z1120 82),(R Z7056 u92 92),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u102 Z2394 102),Z3764,(R Z5460 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z6136,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1510,Z7730,Z1510,Z1510⟩,(R u63 Z2824 63),(R Z4836 u72 72)⟩,⟨⟨(R u79 Z660 79),Z6534,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u104 (R u102 Z1951 102) 104),(R (R Z3120 u92 92) u108 108),(R Z5007 u76 76)⟩,⟨⟨(R Z966 u81 81),(R Z6825 u92 92),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2187,Z3375,Z5221⟩,⟨⟨(R u24 Z1190 24),Z7120,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u113 Z2531 113),Z3847,(R Z5689 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5864 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1324 90),Z7395,(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2594,Z4191⟩,⟨⟨(R Z273 u38 38),Z6290,(R Z273 u38 38),(R Z273 u38 38)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2953 113),(R Z4906 u76 76)⟩,⟨⟨(R u15 Z741 15),Z6616,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2107,Z3197,Z5057⟩,⟨⟨Z1052,Z6899,Z1052,Z1052⟩,(R u44 Z2255 44),Z3553,Z5341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1401,(R Z7643 u92 92),Z1401,Z1401⟩,(R u120 Z2680 120),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u65 Z441 65),Z6436,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u90 Z3004 90),(R Z4936 u76 76)⟩,⟨⟨(R u15 Z762 15),Z6716,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2142,(R u127 Z3252 127),Z5100⟩,⟨⟨Z1085,Z6982,Z1085,Z1085⟩,Z2352,Z3661,Z5411⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6090,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1482,Z7694,Z1482,Z1482⟩,(R (R Z2777 u38 38) u56 56),(R Z4786 u72 72)⟩,⟨⟨(R u79 Z557 79),Z6496,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1822 36),(R u127 Z3062 127),(R Z4979 u76 76)⟩,⟨⟨Z922,(R Z6781 u92 92),Z922,Z922⟩,Z2168,(R u127 (R u120 Z3295 120) 127),Z5196⟩,⟨⟨(R u24 Z1132 24),Z7081,(R u24 Z1132 24),(R u24 Z1132 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3773,(R Z5495 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6158,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1520,Z7739,Z1520,Z1520⟩,(R u127 Z2847 127),(R (R Z4851 u72 72) u103 103)⟩,⟨⟨Z688,Z6546,Z688,Z688⟩,(R u102 Z1955 102),Z3124,(R (R (R Z5032 u76 76) u103 103) u112 112)⟩,⟨⟨(R u24 Z975 24),Z6829,(R u24 Z975 24),(R u24 Z975 24)⟩,(R Z2236 u108 108),Z3395,Z5247⟩,⟨⟨(R u24 Z1199 24),Z7126,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u113 Z2537 113),Z3868,(R Z5734 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5956,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z7442,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,(R u113 Z2621 113),(R Z4680 u112 112)⟩,⟨⟨(R Z294 u72 72),Z6306,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u127 (R u79 Z1595 79) 127),Z2965,(R Z4916 u76 76)⟩,⟨⟨(R u79 Z745 79),Z6664,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2113,Z3222,Z5071⟩,⟨⟨Z1064,Z6936,Z1064,Z1064⟩,(R u44 (R u36 Z2259 36) 44),Z3589,(R Z5359 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6038,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1411,(R Z7650 u92 92),Z1411,Z1411⟩,(R Z2697 u100 100),(R Z4766 u72 72)⟩,⟨⟨(R Z482 u26 26),(R Z6450 u92 92),(R Z482 u26 26),(R Z482 u26 26)⟩,(R u113 (R u65 Z1704 65) 113),(R u90 Z3010 90),(R Z4945 u76 76)⟩,⟨⟨(R u15 Z768 15),Z6722,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2146,(R u127 Z3256 127),(R Z5134 u112 112)⟩,⟨⟨(R u24 Z1092 24),Z6992,(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2360,Z3703,Z5431⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6106,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1497,Z7703,Z1497,Z1497⟩,(R u120 Z2783 120),(R Z4801 u72 72)⟩,⟨⟨(R u44 Z585 44),Z6512,(R u44 Z585 44),(R u44 Z585 44)⟩,(R u44 (R u36 Z1832 36) 44),(R u44 Z3085 44),(R Z4989 u76 76)⟩,⟨⟨Z948,Z6790,Z948,Z948⟩,Z2172,Z3320,Z5207⟩,⟨⟨(R Z1177 u88 88),(R Z7110 u92 92),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2511 49),Z3811,Z5508⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6234,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1532 90),Z7794,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u120 (R u104 Z2897 104) 120),(R (R Z4855 u72 72) u112 112)⟩,⟨⟨Z694,Z6560,Z694,Z694⟩,(R u104 (R u102 Z1963 102) 104),(R u127 Z3152 127),(R (R Z5038 u76 76) u112 112)⟩,⟨⟨(R u24 Z987 24),Z6836,(R u24 Z987 24),(R u24 Z987 24)⟩,Z2241,Z3417,Z5266⟩,⟨⟨(R Z1260 u26 26),Z7136,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2544 49),Z3880,Z5746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5970,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1349,Z7585,Z1349,Z1349⟩,(R u113 Z2632 113),(R (R Z4734 u72 72) u76 76)⟩,⟨⟨(R u79 Z340 79),Z6336,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u24 Z1617 24),(R Z2987 u26 26),(R Z4921 u76 76)⟩,⟨⟨(R u79 Z749 79),Z6696,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2134,Z3227,Z5076⟩,⟨⟨(R Z1072 u81 81),Z6945,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2295,Z3613,Z5372⟩⟩,⟨⟨⟨Z88,Z6057,Z88,Z88⟩,⟨(R Z1418 u26 26),(R Z7659 u92 92),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u49 Z2719 49),(R Z4771 u72 72)⟩,⟨⟨(R u90 Z491 90),(R Z6462 u92 92),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z1762 u100 100),(R u63 Z3036 63),(R Z4951 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6736 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u44 Z2150 44),(R u127 Z3260 127),Z5173⟩,⟨⟨(R u82 Z1109 82),Z7007,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u102 Z2379 102),Z3759,(R Z5450 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6126,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1503,Z7720,Z1503,Z1503⟩,(R u120 Z2794 120),(R Z4811 u72 72)⟩,⟨⟨(R u79 Z647 79),Z6526,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1885,Z3099,(R Z4997 u76 76)⟩,⟨⟨Z961,(R Z6819 u92 92),Z961,Z961⟩,Z2182,Z3327,(R Z5214 u103 103)⟩,⟨⟨(R u24 Z1184 24),(R Z7116 u92 92),(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R u113 Z2525 113),Z3817,Z5607⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6250,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 Z1539 90),Z2912,(R Z4884 u72 72)⟩,⟨⟨Z716,Z6568,Z716,Z716⟩,(R u102 Z1967 102),(R u127 Z3165 127),(R Z5045 u76 76)⟩,⟨⟨(R u82 Z1000 82),Z6845,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u44 (R u36 Z2247 36) 44),Z3456,(R Z5308 u112 112)⟩,⟨⟨(R u90 Z1267 90),Z7169,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2569 113),(R (R Z4036 u72 72) u112 112),Z5845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5855,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z1321 90),(R Z7340 u92 92),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2575 113),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R Z270 u38 38),Z6282,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1550,(R u113 Z2943 113),(R (R Z4900 u72 72) u112 112)⟩,⟨⟨Z721,Z6592,Z721,Z721⟩,Z2084,Z3194,(R (R Z5052 u76 76) u112 112)⟩,⟨⟨Z1046,Z6886,Z1046,Z1046⟩,(R u44 Z2252 44),Z3519,(R Z5323 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R Z7640 u92 92),Z1393,Z1393⟩,Z2647,(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R u1 Z414 1),Z6408,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1657 u88 88) u92 92),(R u90 Z2995 90),(R Z4931 u76 76)⟩,⟨⟨Z758,Z6708,Z758,Z758⟩,(R u44 Z2139 44),(R u127 Z3249 127),Z5087⟩,⟨⟨(R u24 Z1079 24),(R Z6979 u92 92),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2348,Z3637,Z5402⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6068,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1470,(R Z7686 u92 92),Z1470,Z1470⟩,Z2750,(R Z4782 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z6486 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1817 u103 103),(R u127 Z3056 127),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z6767 u92 92),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2155,(R u63 Z3268 63),Z5186⟩,⟨⟨(R u82 Z1121 82),Z7057,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R Z2397 u112 112),Z3765,Z5462⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z6140,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1514,Z7731,Z1514,Z1514⟩,(R u127 (R u120 Z2834 120) 127),(R Z4838 u72 72)⟩,⟨⟨Z671,Z6536,Z671,Z671⟩,(R u104 (R u102 Z1952 102) 104),(R (R Z3121 u92 92) u108 108),(R (R Z5008 u76 76) u112 112)⟩,⟨⟨(R Z967 u81 81),(R Z6826 u92 92),(R Z967 u81 81),(R Z967 u81 81)⟩,(R Z2188 u108 108),Z3376,Z5236⟩,⟨⟨(R u24 Z1193 24),Z7122,(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R u113 Z2532 113),Z3848,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5865 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z7434,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,(R u49 Z2597 49),(R Z4300 u112 112)⟩,⟨⟨(R u102 Z283 102),Z6292,(R u102 Z283 102),(R u102 Z283 102)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2955 113),(R Z4908 u76 76)⟩,⟨⟨(R u79 Z742 79),Z6620,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2108,Z3200,Z5058⟩,⟨⟨Z1053,Z6900,Z1053,Z1053⟩,(R u44 (R u36 Z2256 36) 44),Z3560,(R Z5348 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6018,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1402,(R Z7646 u92 92),Z1402,Z1402⟩,(R u120 Z2684 120),(R Z4753 u72 72)⟩,⟨⟨(R u65 Z452 65),Z6438,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u90 Z3006 90),(R Z4937 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z6719 u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2143,(R u127 Z3253 127),Z5116⟩,⟨⟨Z1086,Z6983,Z1086,Z1086⟩,Z2354,Z3665,(R Z5413 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6092,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1494,Z7695,Z1494,Z1494⟩,(R Z2778 u38 38),(R Z4788 u72 72)⟩,⟨⟨Z579,Z6502,Z579,Z579⟩,(R u44 (R u36 Z1826 36) 44),(R u127 Z3063 127),(R Z4980 u76 76)⟩,⟨⟨Z935,Z6782,Z935,Z935⟩,Z2169,(R u127 Z3297 127),Z5197⟩,⟨⟨(R u24 Z1133 24),(R Z7107 u92 92),(R u24 Z1133 24),(R u24 Z1133 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3774,Z5501⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6160,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1527 90),Z7755,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u127 Z2850 127),(R Z4852 u72 72)⟩,⟨⟨Z689,Z6548,Z689,Z689⟩,(R u102 Z1960 102),(R u63 Z3127 63),(R (R Z5034 u76 76) u103 103)⟩,⟨⟨(R u24 Z976 24),Z6830,(R u24 Z976 24),(R u24 Z976 24)⟩,(R Z2237 u108 108),Z3412,Z5257⟩,⟨⟨(R (R u24 Z1205 24) u56 56),Z7127,(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,(R u113 (R Z2540 u81 81) 113),Z3873,Z5737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5960,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1343,Z7444,Z1343,Z1343⟩,(R u113 Z2622 113),(R Z4716 u112 112)⟩,⟨⟨Z300,Z6310,Z300,Z300⟩,(R u127 (R u79 Z1598 79) 127),Z2966,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u79 Z746 79),Z6668,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2116,Z3224,Z5072⟩,⟨⟨Z1069,Z6937,Z1069,Z1069⟩,(R u44 (R u36 Z2260 36) 44),Z3591,Z5361⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6042,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1412,(R Z7651 u92 92),Z1412,Z1412⟩,Z2700,(R Z4767 u72 72)⟩,⟨⟨(R Z483 u26 26),(R Z6454 u92 92),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u113 (R u65 Z1705 65) 113),(R u90 Z3011 90),(R Z4946 u76 76)⟩,⟨⟨(R u79 Z787 79),Z6727,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u44 Z2147 44),(R u127 Z3257 127),Z5136⟩,⟨⟨Z1096,Z6998,Z1096,Z1096⟩,Z2361,Z3706,(R Z5439 u112 112)⟩⟩,⟨⟨⟨Z139,Z6110,Z139,Z139⟩,⟨Z1499,Z7704,Z1499,Z1499⟩,(R u120 (R u102 Z2791 102) 120),(R Z4802 u72 72)⟩,⟨⟨(R u15 Z621 15),Z6520,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u44 (R u36 Z1833 36) 44),Z3086,(R Z4990 u76 76)⟩,⟨⟨Z949,(R Z6806 u92 92),Z949,Z949⟩,Z2179,Z3321,Z5209⟩,⟨⟨(R Z1179 u88 88),(R Z7112 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2515 49),Z3813,Z5587⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6242,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1533 90),Z7796,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u120 (R u104 Z2899 104) 120),(R Z4857 u72 72)⟩,⟨⟨Z695,Z6562,Z695,Z695⟩,(R u104 (R u102 Z1964 102) 104),(R u127 Z3162 127),(R Z5040 u76 76)⟩,⟨⟨(R u24 Z988 24),Z6837,(R u24 Z988 24),(R u24 Z988 24)⟩,(R u44 Z2243 44),Z3418,Z5267⟩,⟨⟨(R u90 Z1262 90),Z7144,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2546 49),Z3881,(R Z5826 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u92 92),Z7586,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2633 113),(R (R Z4735 u72 72) u76 76)⟩,⟨⟨(R u79 Z343 79),Z6338,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1629,(R Z2988 u26 26),(R Z4922 u76 76)⟩,⟨⟨(R u79 Z750 79),Z6700,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2135,Z3228,Z5077⟩,⟨⟨(R Z1074 u81 81),(R Z6971 u92 92),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2300,Z3618,(R (R Z5393 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6058,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1420 u26 26),(R Z7677 u92 92),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u113 Z2733 113),(R Z4773 u72 72)⟩,⟨⟨(R u90 Z502 90),(R Z6470 u92 92),(R u90 Z502 90),(R u90 Z502 90)⟩,(R u36 Z1770 36),(R u127 Z3045 127),(R Z4953 u76 76)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z6737,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,(R u44 Z2151 44),(R u127 Z3261 127),(R Z5174 u112 112)⟩,⟨⟨Z1110,Z7031,Z1110,Z1110⟩,(R u102 Z2391 102),Z3761,Z5452⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6128,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1504,Z7721,Z1504,Z1504⟩,(R u120 (R u102 Z2795 102) 120),(R Z4812 u72 72)⟩,⟨⟨(R u79 Z656 79),Z6528,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1896 u38 38),Z3108,(R (R Z4998 u76 76) u112 112)⟩,⟨⟨Z962,(R Z6820 u92 92),Z962,Z962⟩,(R Z2183 u108 108),Z3353,Z5215⟩,⟨⟨(R u24 Z1185 24),(R Z7117 u92 92),(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u113 Z2526 113),Z3823,Z5632⟩⟩,⟨⟨⟨Z244,Z6254,Z244,Z244⟩,Z1540,(R u49 Z2920 49),(R (R Z4885 u72 72) u112 112)⟩,⟨⟨Z717,Z6572,Z717,Z717⟩,(R u102 Z1968 102),(R u127 Z3166 127),(R Z5046 u76 76)⟩,⟨⟨(R u82 Z1012 82),Z6846,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u44 Z2248 44),Z3465,Z5314⟩,⟨⟨(R u90 Z1268 90),Z7170,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2570 113),(R Z4049 u76 76),Z5846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5858 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z7350,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u113 (R u82 Z2576 82) 113),(R Z4116 u76 76)⟩,⟨⟨(R Z271 u38 38),Z6284,(R Z271 u38 38),(R Z271 u38 38)⟩,Z1553,(R u113 Z2946 113),(R Z4903 u72 72)⟩,⟨⟨Z722,Z6596,Z722,Z722⟩,Z2095,Z3195,(R (R Z5053 u76 76) u112 112)⟩,⟨⟨Z1048,(R Z6889 u92 92),Z1048,Z1048⟩,(R u44 (R u36 Z2253 36) 44),Z3524,Z5325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6000,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1399,(R Z7641 u92 92),Z1399,Z1399⟩,(R Z2669 u56 56),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩,⟨⟨(R u1 Z415 1),Z6410,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u90 Z2998 90),(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R u15 Z759 15),Z6710,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u44 Z2140 44),(R u127 Z3250 127),Z5091⟩,⟨⟨(R u24 Z1080 24),(R Z6980 u92 92),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2349,Z3639,(R Z5404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6078,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1471,(R Z7687 u92 92),Z1471,Z1471⟩,Z2753,(R Z4783 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z6490 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u44 (R u36 Z1820 36) 44),(R u127 Z3057 127),(R Z4964 u76 76)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z6768,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,Z2156,(R u127 (R u120 Z3292 120) 127),(R Z5189 u112 112)⟩,⟨⟨(R Z1126 u88 88),Z7067,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3769,Z5463⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z6148,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1515,Z7732,Z1515,Z1515⟩,(R u127 (R u120 Z2837 120) 127),(R (R Z4845 u72 72) u112 112)⟩,⟨⟨Z676,Z6538,Z676,Z676⟩,(R u104 (R u102 Z1953 102) 104),(R (R Z3122 u92 92) u108 108),(R Z5010 u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z6827 u92 92),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u44 Z2191 44),Z3378,Z5245⟩,⟨⟨(R u24 Z1194 24),Z7124,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u113 Z2534 113),Z3854,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5891,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z7435,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,(R u49 Z2598 49),Z4305⟩,⟨⟨(R u102 Z292 102),Z6298,(R u102 Z292 102),(R u102 Z292 102)⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2956 113),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z743 79),Z6624,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2110,Z3201,Z5061⟩,⟨⟨Z1057,Z6921,Z1057,Z1057⟩,(R u44 (R u36 Z2257 36) 44),Z3581,Z5350⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1403,(R Z7648 u92 92),Z1403,Z1403⟩,(R u120 Z2686 120),(R Z4757 u72 72)⟩,⟨⟨Z459,Z6440,Z459,Z459⟩,(R u113 (R u65 Z1695 65) 113),(R u90 Z3007 90),(R Z4939 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6720,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2144,(R u127 Z3254 127),(R Z5123 u112 112)⟩,⟨⟨(R u24 Z1090 24),Z6989,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2355,Z3697,(R Z5414 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6094,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1495,Z7696,Z1495,Z1495⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4795 u72 72) u112 112)⟩,⟨⟨(R u44 Z580 44),Z6504,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u44 (R u36 Z1827 36) 44),Z3068,(R Z4986 u76 76)⟩,⟨⟨Z940,Z6783,Z940,Z940⟩,Z2170,(R u127 (R u120 Z3299 120) 127),(R Z5204 u112 112)⟩,⟨⟨Z1167,(R Z7108 u92 92),Z1167,Z1167⟩,(R Z2478 u40 40),Z3794,(R Z5504 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6162,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1528,Z7766,Z1528,Z1528⟩,(R u120 (R u104 Z2888 104) 120),(R Z4853 u72 72)⟩,⟨⟨Z690,Z6556,Z690,Z690⟩,(R u104 (R u102 Z1961 102) 104),(R u63 Z3128 63),(R Z5036 u76 76)⟩,⟨⟨(R u24 Z977 24),Z6831,(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2238 u108 108),Z3413,Z5261⟩,⟨⟨(R (R u24 Z1208 24) u56 56),Z7131,(R (R u24 Z1208 24) u56 56),(R (R u24 Z1208 24) u56 56)⟩,(R u49 Z2542 49),Z3874,(R Z5739 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1344,Z7450,Z1344,Z1344⟩,(R u113 Z2623 113),Z4731⟩,⟨⟨(R u15 Z309 15),Z6312,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u127 (R u79 Z1599 79) 127),Z2976,(R Z4919 u76 76)⟩,⟨⟨(R u79 Z747 79),Z6672,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2130,Z3225,Z5073⟩,⟨⟨(R Z1070 u81 81),Z6943,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u44 Z2261 44),Z3595,(R Z5369 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6050,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1413,(R Z7657 u92 92),Z1413,Z1413⟩,(R u49 Z2706 49),(R Z4768 u72 72)⟩,⟨⟨(R Z484 u26 26),(R Z6456 u92 92),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1712,Z3012,(R (R Z4948 u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 Z2148 44),(R u127 Z3258 127),(R Z5144 u112 112)⟩,⟨⟨(R u82 Z1107 82),Z6999,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z2364,Z3756,Z5441⟩⟩,⟨⟨⟨Z141,(R Z6122 u92 92),Z141,Z141⟩,⟨Z1500,Z7709,Z1500,Z1500⟩,(R u120 Z2792 120),(R Z4806 u72 72)⟩,⟨⟨(R u79 Z645 79),Z6522,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u36 Z1834 36),(R u44 Z3087 44),(R Z4991 u76 76)⟩,⟨⟨Z950,Z6807,Z950,Z950⟩,Z2180,Z3324,Z5210⟩,⟨⟨(R Z1180 u88 88),(R Z7114 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2518 49),Z3814,Z5596⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6246 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1537 90),Z7852,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u120 (R u104 Z2902 104) 120),(R Z4858 u72 72)⟩,⟨⟨Z712,Z6564,Z712,Z712⟩,(R u104 (R u102 Z1965 102) 104),(R u127 Z3163 127),(R Z5041 u76 76)⟩,⟨⟨(R u24 Z989 24),Z6838,(R u24 Z989 24),(R u24 Z989 24)⟩,(R u44 Z2245 44),Z3420,(R Z5294 u112 112)⟩,⟨⟨(R u90 Z1264 90),Z7151,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2547 49),Z3882,(R (R Z5833 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u92 92),(R Z7633 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2634 113),(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R u24 Z365 24),Z6342,(R u24 Z365 24),(R u24 Z365 24)⟩,(R (R Z1653 u88 88) u92 92),(R Z2989 u26 26),(R Z4924 u76 76)⟩,⟨⟨(R u79 Z751 79),Z6702,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2136,Z3229,Z5083⟩,⟨⟨(R Z1075 u81 81),(R Z6972 u92 92),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2343,Z3620,Z5398⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6059,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1452,(R Z7683 u92 92),Z1452,Z1452⟩,(R u113 Z2739 113),(R Z4777 u72 72)⟩,⟨⟨(R u90 Z504 90),(R Z6480 u92 92),(R u90 Z504 90),(R u90 Z504 90)⟩,(R (R Z1812 u100 100) u103 103),(R u127 Z3049 127),(R Z4954 u76 76)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z6744,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,(R u44 Z2152 44),(R u127 Z3263 127),Z5177⟩,⟨⟨Z1111,Z7034,Z1111,Z1111⟩,(R u102 Z2392 102),Z3762,Z5457⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6130,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1508,Z7727,Z1508,Z1508⟩,(R u102 Z2799 102),(R Z4827 u72 72)⟩,⟨⟨(R u79 Z658 79),Z6530,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z1906 102),(R Z3118 u108 108),(R Z5000 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z6821 u92 92),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2184 u108 108),Z3372,(R Z5218 u112 112)⟩,⟨⟨(R u24 Z1187 24),Z7118,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u113 Z2528 113),Z3830,(R Z5659 u112 112)⟩⟩,⟨⟨⟨Z247,Z6256,Z247,Z247⟩,(R u90 Z1543 90),(R u49 Z2921 49),(R Z4888 u72 72)⟩,⟨⟨Z718,Z6580,Z718,Z718⟩,(R u102 Z1969 102),Z3175,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z6853,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u44 Z2249 44),Z3498,Z5315⟩,⟨⟨Z1280,Z7171,Z1280,Z1280⟩,(R u113 (R u82 Z2571 82) 113),(R Z4051 u76 76),(R Z5848 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15648 ok15648)
