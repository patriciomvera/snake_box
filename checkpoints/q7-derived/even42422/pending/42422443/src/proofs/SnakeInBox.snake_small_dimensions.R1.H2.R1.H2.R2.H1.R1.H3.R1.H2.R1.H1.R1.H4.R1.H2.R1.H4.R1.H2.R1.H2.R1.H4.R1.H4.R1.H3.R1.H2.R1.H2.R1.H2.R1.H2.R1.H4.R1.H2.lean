import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s14886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004410480183771174) (lf 57349) (lf 57349)) (lf 1531963) (lf 16040943791) (lf 116557896908816)) (node (node (lf 1187981) (lf 1044946177043005514) (lf 1187981) (lf 1187981)) (lf 14027366541) (lf 16846119099) (lf 7895990175650529263644)) (node (node (lf 10537361555) (lf 4026941460) (lf 10537361555) (lf 10537361555)) (lf 9076798002144061472918) (lf 3326229) (lf 131953073193006)) (node (node (lf 100067236438150) (lf 7969930299621600002122) (lf 100067236438150) (lf 100067236438150)) (lf 106994141370981130044981282) (lf 3375481) (lf 127558314950719))) (node (node (node (lf 1409359877) (lf 14965768242) (lf 1409359877) (lf 1409359877)) (lf 1564855) (lf 1153054011731837160) (lf 7822122132363240767512)) (node (node (lf 5435957257) (lf 127558314950748) (lf 5435957257) (lf 5435957257)) (lf 8781650092566125297806) (lf 2056431) (lf 123155772080156)) (node (node (lf 87971467575436) (lf 972892974139195412) (lf 87971467575436) (lf 87971467575436)) (lf 136903762026649) (lf 3506491) (lf 9298167921729048674362)) (node (lf 12550791339) (lf 16577798375) (lf 13087506460) (lf 909832137216704520))) (node (node (node (lf 13356032135) (lf 127556167467064) (lf 13356032135) (lf 13356032135)) (lf 1728707) (lf 16980582613) (lf 7084369463003828371480)) (node (node (lf 115459056910483) (lf 74772965163016) (lf 115459056910483) (lf 115459056910483)) (lf 1728595) (lf 8657838145) (lf 819750793317302312)) (node (node (lf 1564823) (lf 936842186350592042) (lf 1564823) (lf 1564823)) (lf 68725987057755) (lf 3162443) (lf 119860592590926)) (node (lf 4362461225) (lf 16644907238) (lf 16913031292) (lf 909832137485139980))) (node (node (node (lf 11476770955) (lf 1044942878508122180) (lf 11476770955) (lf 11476770955)) (lf 8486466157489704943750) (lf 66527500640313) (lf 8043735262827291246616)) (node (node (lf 14429905047) (lf 1044912086343680012) (lf 14429905047) (lf 14429905047)) (lf 46734814781461) (lf 3318163) (lf 13825065000)) (node (node (lf 10805813393) (lf 1062963868517138488) (lf 10805813393) (lf 10805813393)) (lf 1827031) (lf 3490145) (lf 136354475212896)) (node (lf 93696104730989123407757334) (lf 1639378441600868458) (lf 783705503087001616) (lf 122608834625556)))) (node (node (node (node (lf 548869) (lf 1004418176765280294) (lf 548869) (lf 548869)) (lf 137451705688234) (lf 70926084186217) (lf 136349106503696)) (node (node (lf 9731956875) (lf 1004421478118785104) (lf 9731956875) (lf 9731956875)) (lf 114362766885004) (lf 68726792364093) (lf 102265050841116)) (node (node (lf 14698111123) (lf 111055640920084) (lf 14698111123) (lf 14698111123)) (lf 48934106603545) (lf 3408159) (lf 105565330604086)) (node (node (lf 1035927981531652230) (lf 972888576361168970) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1990891) (lf 3219847) (lf 860278797419986952))) (node (node (node (lf 4630683653) (lf 122609640030258) (lf 4630683653) (lf 4630683653)) (lf 96718788228421268288241696) (lf 1153054011597586640) (lf 9297861658262689251352)) (node (node (lf 720655664502898824) (lf 630578718380752904) (lf 720655664502898824) (lf 720655664502898824)) (lf 62128917192783) (lf 2023647) (lf 8043735265026314502172)) (node (node (lf 10738704524) (lf 91263492096038) (lf 10738704524) (lf 10738704524)) (lf 9150593986187843240088) (lf 3506497) (lf 117660629778496)) (node (lf 1053944579064422538) (lf 16040911015) (lf 107215269134376) (lf 105012488011784))) (node (node (node (lf 9740061028098481635332) (lf 114362027737148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1459221259480481796) (lf 138555110080724) (lf 105563317338136)) (node (node (lf 10182981046450943836164) (lf 747674506507747340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 120410953392339) (lf 17249018097) (lf 864791188308672552)) (node (node (lf 8191210140627507527822) (lf 111056849027122) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 68725718605853) (lf 3293515) (lf 119860995244116)) (node (lf 7583834159) (lf 7315742763) (lf 1080987068958376032) (lf 122604942491660))) (node (node (node (lf 7453250302387237781643) (lf 936857586962661446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12175328513094792527882) (lf 16712130793) (lf 9298122867041077215256)) (node (node (lf 48932092846101) (lf 7969903243938975268876) (lf 48932092846101) (lf 48932092846101)) (lf 14564368595) (lf 3260681) (lf 16107044904)) (node (node (lf 15100813465) (lf 1044953867785797688) (lf 15100813465) (lf 15100813465)) (lf 106390194929471084095537184) (lf 3342691) (lf 8855401038958056620110)) (node (lf 1107989974220062870) (lf 16175177963) (lf 1080943082922639376) (lf 122610042732564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 882810541734133802) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 68723839311931) (lf 7584161873) (lf 9150548910053085855760)) (node (node (lf 11745222795) (lf 1044957723055947856) (lf 11745222795) (lf 11745222795)) (lf 129756332327052) (lf 1007727) (lf 105563585773596)) (node (node (lf 8043618171440365453450) (lf 6174474260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66526963769429) (lf 3162411) (lf 105565599039546)) (node (node (lf 57727112241161) (lf 8560262142076933308496) (lf 57727112241161) (lf 57727112241161)) (lf 7315726437) (lf 3359103) (lf 105012487716872))) (node (node (node (lf 4765048839) (lf 129757338239026) (lf 4765048839) (lf 4765048839)) (lf 140750441922720) (lf 2056435) (lf 864774695634141208)) (node (node (lf 936836693155233928) (lf 747672308692598792) (lf 936836693155233928) (lf 936836693155233928)) (lf 1513271052884099088) (lf 1827007) (lf 8265105201110486532124)) (node (node (lf 1319055) (lf 972868784883171366) (lf 1319055) (lf 1319055)) (lf 51133398278219) (lf 3227973) (lf 136352327729216)) (node (lf 1941645) (lf 9076870068535266164902) (lf 136352529055784) (lf 105012755857420))) (node (node (node (lf 9664798854) (lf 129757338239036) (lf 9664798854) (lf 9664798854)) (lf 1630279) (lf 16712130775) (lf 113259898847256)) (node (node (lf 10268893331) (lf 7969741114352389636108) (lf 10268893331) (lf 10268893331)) (lf 120410953375891) (lf 17248952513) (lf 864793387331960872)) (node (node (lf 6509830173) (lf 6174507064) (lf 6509830173) (lf 6509830173)) (lf 68725718556701) (lf 3277139) (lf 123159664394326)) (node (lf 7583637521) (lf 16040943819) (lf 83572547584016) (lf 105014500835348))) (node (node (node (lf 1206980094170578948) (lf 1044943978019749958) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 8634058124478159274122) (lf 17249018073) (lf 783712100156768284)) (node (node (lf 87971199107208) (lf 972854491500707852) (lf 87971199107208) (lf 87971199107208)) (lf 1761367) (lf 3195149) (lf 1080987063388209192)) (node (node (lf 319523) (lf 936859778536783932) (lf 319523) (lf 319523)) (lf 1013431976446263456) (lf 3178861) (lf 9298167936022699835476)) (node (lf 66524816023607) (lf 1974509) (lf 7084387473004291375120) (lf 129757338238996)))) (node (node (node (node (lf 1204363) (lf 1044940128319766570) (lf 1204363) (lf 1204363)) (lf 516155) (lf 132507192074449) (lf 702645107438092312)) (node (node (lf 1140957193) (lf 1044957723190165586) (lf 1140957193) (lf 1140957193)) (lf 61028197556295) (lf 2105583) (lf 9150449837458353291292)) (node (node (lf 51129237020685) (lf 945866977925742612) (lf 51129237020685) (lf 51129237020685)) (lf 136903762043093) (lf 3309875) (lf 9150449853951027707962)) (node (lf 57728185999369) (lf 7047274567) (lf 107212584583192) (lf 882810539452432392))) (node (node (node (lf 13355786375) (lf 122608834625592) (lf 13355786375) (lf 13355786375)) (lf 680003) (lf 16712098005) (lf 1134990677302902808)) (node (node (lf 5570207763) (lf 882780298319167496) (lf 5570207763) (lf 5570207763)) (lf 16175079633) (lf 8658067521) (lf 9298140883638609985564)) (node (node (lf 1269903) (lf 91265639612454) (lf 1269903) (lf 1269903)) (lf 999919527894007962) (lf 3162439) (lf 9298167925027583557696)) (node (lf 855780147877691534) (lf 13282196222757368004648) (lf 13087801408) (lf 122604942147596))) (node (node (node (lf 5033271307) (lf 936856487451033668) (lf 5033271307) (lf 5033271307)) (lf 1035945575865442498) (lf 16577781975) (lf 123155503644696)) (node (node (lf 12282159251) (lf 891789696731381772) (lf 12282159251) (lf 12282159251)) (lf 1744981) (lf 3187075) (lf 12885426216)) (node (node (lf 4362346513) (lf 108857825738808) (lf 4362346513) (lf 4362346513)) (lf 794719) (lf 3318163) (lf 123159932829786)) (node (lf 11289920813158002606098) (lf 15772246187) (lf 702640709391581200) (lf 14965735444))) (node (node (node (lf 10537246859) (lf 1004417079669555274) (lf 10537246859) (lf 10537246859)) (lf 15906463941) (lf 8389615675) (lf 1080949679992406044)) (node (node (lf 972865490711134344) (lf 945847186716147732) (lf 972865490711134344) (lf 972865490711134344)) (lf 47834326425623) (lf 3178773) (lf 105564793733166)) (node (node (lf 88859811084653856798556166) (lf 972891874627551292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 876645) (lf 3285391) (lf 8855446081551400173658)) (node (lf 35737953443865) (lf 16175194347) (lf 7896071233846752313360) (lf 122606686978086))))) (node (node (node (node (node (lf 90117) (lf 1004411579695415334) (lf 90117) (lf 90117)) (lf 33539064487979) (lf 16040911023) (lf 117657408552976)) (node (node (lf 1286285) (lf 1044957722653294666) (lf 1286285) (lf 1286285)) (lf 15906513037) (lf 9298289549712696230074) (lf 8855220867485170778140)) (node (node (lf 10537361547) (lf 4026990612) (lf 10537361547) (lf 10537361547)) (lf 9076798001593970114710) (lf 3424537) (lf 8265105211006091182126)) (node (node (lf 126456052433063) (lf 7969939306820854759498) (lf 126456052433063) (lf 126456052433063)) (lf 1925351) (lf 3424633) (lf 860264503768612872))) (node (node (node (lf 4630585349) (lf 107764957872178) (lf 4630585349) (lf 4630585349)) (lf 1564847) (lf 1085498367919587536) (lf 8043483061248158040088)) (node (node (lf 114908697059465) (lf 129757338239068) (lf 114908697059465) (lf 114908697059465)) (lf 8781650092566125265038) (lf 2056415) (lf 131951865233436)) (node (node (lf 87971467575436) (lf 1062964968028782612) (lf 87971467575436) (lf 87971467575436)) (lf 136904298930329) (lf 3522875) (lf 9298239979323086733370)) (node (lf 11745452171) (lf 15638257863) (lf 981891931620196380) (lf 936853734980976648))) (node (node (node (lf 1122313) (lf 127558314950712) (lf 1122313) (lf 1122313)) (lf 1613893) (lf 2072825) (lf 100065759117336)) (node (node (lf 83418980732527781374738436) (lf 1044909887320424456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102157552558725185994768402) (lf 17249050865) (lf 11677319208)) (node (node (lf 1826967) (lf 972870983906426922) (lf 1826967) (lf 1826967)) (lf 53332555816989) (lf 3195211) (lf 123159127523406)) (node (lf 3154452497) (lf 16644964585) (lf 1008919579315667022) (lf 936853735249412108))) (node (node (node (lf 11476885643) (lf 1044957722250641476) (lf 11476885643) (lf 11476885643)) (lf 1663051) (lf 13872528070710259417176) (lf 8265096191712208519192)) (node (node (lf 1253401) (lf 972854491232043020) (lf 1253401) (lf 1253401)) (lf 48933972254741) (lf 3326211) (lf 14227767336)) (node (node (lf 12953329821) (lf 972892974139195448) (lf 12953329821) (lf 12953329821)) (lf 1827023) (lf 3514795) (lf 138553498501216)) (node (lf 104465886920854) (lf 1639378441399517284) (lf 864770297587630096) (lf 122609103093780)))) (node (node (node (node (lf 90119) (lf 1004421475300212774) (lf 90119) (lf 90119)) (lf 137451705688218) (lf 62129722695761) (lf 138548129792016)) (node (node (lf 9731956871) (lf 114362027835472) (lf 9731956871) (lf 9731956871)) (lf 1062963874826322060) (lf 14020102025499227422780) (lf 8264979100320919928860)) (node (node (lf 12550627467) (lf 114354578456596) (lf 12550627467) (lf 12550627467)) (lf 66526963769431) (lf 3490079) (lf 9150449851752004452406)) (node (node (lf 3825541159) (lf 8707836091368343273546) (lf 3825541159) (lf 3825541159)) (lf 1925315) (lf 3375485) (lf 1004393985495842824))) (node (node (node (lf 1105927) (lf 14966030386) (lf 1105927) (lf 1105927)) (lf 12953567392) (lf 8255332435) (lf 783709901133512728)) (node (node (lf 7674566190327676371080) (lf 7969624018563054534664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 53331750412305) (lf 2023615) (lf 8265096193911231774748)) (node (node (lf 86441664369572614215221262) (lf 882796790993584166) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1117015867454570648) (lf 3547567) (lf 119859653066816)) (node (lf 1400973) (lf 16577781959) (lf 1597480) (lf 122604674056200))) (node (node (node (lf 84122371432583) (lf 122609640030268) (lf 84122371432583) (lf 84122371432583)) (lf 11953940565910645915652) (lf 8121147479) (lf 8265006119719660945432)) (node (node (lf 10182981046451145187332) (lf 76969572204556) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 133605092925651) (lf 17249018081) (lf 12214255656)) (node (node (lf 2214830105) (lf 972891874627551282) (lf 2214830105) (lf 2214830105)) (lf 68725987057749) (lf 3211601) (lf 123159530176596)) (node (lf 7583686673) (lf 7181262891) (lf 1135039060579942512) (lf 1044940126306500620))) (node (node (node (lf 1155085) (lf 1004418178912763974) (lf 1155085) (lf 1155085)) (lf 12175328519691862294538) (lf 16712130777) (lf 8265123213309972791320)) (node (node (lf 84628054252200188107210760) (lf 909804096717406220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14295916741) (lf 3293449) (lf 16643981352)) (node (node (lf 12953329809) (lf 1062968266563715128) (lf 12953329809) (lf 12953329809)) (lf 106390194929471084095471648) (lf 3178857) (lf 8265123246295321624660)) (node (lf 1107989974220062870) (lf 1941739) (lf 1116971880478474256) (lf 14966030356)))) (node (node (node (node (lf 1138823) (lf 891817740988891178) (lf 1138823) (lf 1138823)) (lf 68723570860061) (lf 111225898279995991999184976) (lf 8265123208911926280208)) (node (node (lf 11745222791) (lf 1062963874087403600) (lf 11745222791) (lf 11745222791)) (lf 1695823) (lf 115457138689183988937637950) (lf 7600923335263932383260)) (node (node (lf 1286173) (lf 127550328602644) (lf 1286173) (lf 1286173)) (lf 53332287332377) (lf 3309867) (lf 7600923351756606799930)) (node (node (lf 3825541129) (lf 8707836094666878156880) (lf 3825541129) (lf 3825541129)) (lf 7047258181) (lf 3383707) (lf 122604673761288))) (node (node (node (lf 9597689991) (lf 14965768248) (lf 9597689991) (lf 9597689991)) (lf 565315) (lf 1990867) (lf 10200875032)) (node (node (lf 936836693155217544) (lf 8560036922513145774088) (lf 936836693155217544) (lf 936836693155217544)) (lf 16174948559) (lf 9445859000902036996286) (lf 9298122869240100470812)) (node (node (lf 1564833) (lf 91265639579686) (lf 1564833) (lf 1564833)) (lf 104575551798932480008470554) (lf 3260741) (lf 138551351017536)) (node (lf 15839084684) (lf 1908841) (lf 138551552344104) (lf 122604941901836))) (node (node (node (lf 10201669766) (lf 891820491177246788) (lf 10201669766) (lf 10201669766)) (lf 47834057990151) (lf 16712130743) (lf 116558433779736)) (node (node (lf 10268893319) (lf 747674510131773452) (lf 10268893319) (lf 10268893319)) (lf 8929206034056162730178) (lf 17248821441) (lf 12482723880)) (node (node (lf 2214797329) (lf 127550328635448) (lf 2214797329) (lf 2214797329)) (lf 12839492374438441861204) (lf 3342675) (lf 131955757547606)) (node (lf 7583834129) (lf 16040943787) (lf 7895891089861657165840) (lf 122606686879764))) (node (node (node (lf 1206980094371930116) (lf 1044957722384859206) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 14027415749) (lf 16712016089) (lf 837755296490520604)) (node (node (lf 972865490711134344) (lf 8707836057283482812428) (lf 972865490711134344) (lf 972865490711134344)) (lf 48934106587207) (lf 3244301) (lf 1135039055815114792)) (node (node (lf 352291) (lf 945866977925742652) (lf 352291) (lf 352291)) (lf 1153045214564909216) (lf 3195245) (lf 8265123247394833252438)) (node (lf 31339772715033) (lf 2072813) (lf 102264245534736) (lf 860280998456541222)))) (node (node (node (node (lf 1597579) (lf 1044957720505810986) (lf 1597579) (lf 1597579)) (lf 516151) (lf 132507057856721) (lf 6862891440528599253016)) (node (node (lf 44531361882121) (lf 1062972121699680338) (lf 44531361882121) (lf 44531361882121)) (lf 43435743043599) (lf 2105567) (lf 113260167282716)) (node (node (lf 51131384569877) (lf 972888576092618772) (lf 51131384569877) (lf 51131384569877)) (lf 119311441764505) (lf 3424567) (lf 123157785346106)) (node (lf 1400875) (lf 7047274535) (lf 878307490654584856) (lf 1004410478170505224))) (node (node (node (lf 11208351879) (lf 122609640030264) (lf 11208351879) (lf 11208351879)) (lf 1614019) (lf 2040051) (lf 7084333434206809341976)) (node (node (lf 5570453523) (lf 909801896486043656) (lf 5570453523) (lf 5570453523)) (lf 15101206673) (lf 8658034785) (lf 9298167905236374257692)) (node (node (lf 1564827) (lf 1044926379994873894) (lf 1564827) (lf 1564827)) (lf 1126021967331868826) (lf 3211591) (lf 9298239982621621616704)) (node (lf 1071961176664260774) (lf 136905372803303) (lf 1116999922857476160) (lf 122604942196748))) (node (node (node (lf 5033385995) (lf 1004418178778546244) (lf 5033385995) (lf 5033385995)) (lf 963883583311200390) (lf 16577781943) (lf 131951596797976)) (node (node (lf 14429642899) (lf 936825693676175372) (lf 14429642899) (lf 14429642899)) (lf 51133264076883) (lf 3195139) (lf 1080969471201902632)) (node (node (lf 6509830161) (lf 972888576092618808) (lf 6509830161) (lf 6509830161)) (lf 778331) (lf 3408225) (lf 136354072559706)) (node (lf 11289920815357025861650) (lf 1941613) (lf 7084252365015470014480) (lf 14965768212))) (node (node (node (lf 1155211) (lf 1004418179181199434) (lf 1155211) (lf 1155211)) (lf 13624713357) (lf 16980598971) (lf 1116978477548240924)) (node (node (lf 118757994471560) (lf 91265639432212) (lf 118757994471560) (lf 118757994471560)) (lf 9076798002144061571270) (lf 3195157) (lf 7896071250339426730030)) (node (node (lf 100617059360903) (lf 114355383959612) (lf 100617059360903) (lf 100617059360903)) (lf 942181) (lf 3457393) (lf 9298167939321234718810)) (node (lf 66524816023593) (lf 16175194343) (lf 8265006115321614434320) (lf 105014500982822))))) (node (node (node (node (node (lf 155653) (lf 1004413778718703654) (lf 155653) (lf 155653)) (lf 94905178124558541550600218) (lf 16040714415) (lf 123154966773776)) (node (node (lf 5301723147) (lf 1062960575552520266) (lf 5301723147) (lf 5301723147)) (lf 15906414733) (lf 2072701) (lf 9297942725255005323292)) (node (node (lf 12550643867) (lf 107756703383572) (lf 12550643867) (lf 12550643867)) (lf 1777753) (lf 3391773) (lf 8265123225404600696878)) (node (node (lf 126455515504774) (lf 945866978596896842) (lf 126455515504774) (lf 126455515504774)) (lf 1990887) (lf 3449251) (lf 1004379691844468744))) (node (node (node (lf 1409392645) (lf 122608834625586) (lf 1409392645) (lf 1409392645)) (lf 1581121) (lf 1153054011731837136) (lf 8264843990133075312664)) (node (node (lf 114908697043081) (lf 1062977068226936936) (lf 114908697043081) (lf 114908697043081)) (lf 8781650092016033906830) (lf 2056383) (lf 138548935098396)) (node (node (lf 10738704538) (lf 1062968266563715092) (lf 10738704538) (lf 10738704538)) (lf 1117015867454570708) (lf 3350935) (lf 9298276008120105762874)) (node (lf 15772016811) (lf 15638257831) (lf 1008913529384468508) (lf 1004418174752014344))) (node (node (node (lf 22541666230281) (lf 107764957872188) (lf 22541666230281) (lf 22541666230281)) (lf 1459221260487139394) (lf 2040021) (lf 9150404799263056248856)) (node (node (lf 10182981046451145187346) (lf 1062924286098341896) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 102158438002440724053245970) (lf 17249050849) (lf 1008901980485435432)) (node (node (lf 1564815) (lf 93464662835242) (lf 1564815) (lf 1564815)) (lf 68725718605909) (lf 3244363) (lf 131955220676686)) (node (lf 7583686697) (lf 1925227) (lf 1080977173353726030) (lf 1004418175020449804))) (node (node (node (lf 13624369291) (lf 1062957277017636932) (lf 13624369291) (lf 13624369291)) (lf 50033081278475) (lf 113643749955258445145505848) (lf 8043744270026546003992)) (node (node (lf 31337759285257) (lf 7453376395475658784780) (lf 31337759285257) (lf 31337759285257)) (lf 51132995510293) (lf 3178761) (lf 14362001448)) (node (node (lf 10805780625) (lf 115454895603768) (lf 10805780625) (lf 10805780625)) (lf 1843297) (lf 3539297) (lf 138554572243056)) (node (lf 135252682399910) (lf 1639378441600868452) (lf 9664004112) (lf 122609505796116)))) (node (node (node (node (lf 155655) (lf 122606687322150) (lf 155655) (lf 155655)) (lf 1126004372998013082) (lf 7584194665) (lf 8855364976076177129488)) (node (node (lf 11745239183) (lf 122609505894480) (lf 11745239183) (lf 11745239183)) (lf 129756332376204) (lf 114852675792889672121417788) (lf 8855274910680699322396)) (node (node (lf 14698111115) (lf 115454224302100) (lf 14698111115) (lf 14698111115)) (lf 53332287348761) (lf 3162407) (lf 9298023804341949300790)) (node (node (lf 2751782921) (lf 7969939310119389642832) (lf 2751782921) (lf 2751782921)) (lf 1990851) (lf 3391869) (lf 860280996443275272))) (node (node (node (lf 2617319431) (lf 127556167467058) (lf 2617319431) (lf 2617319431)) (lf 17181450430) (lf 7718199347) (lf 819738698689347608)) (node (node (lf 936828446616682632) (lf 747672307484491784) (lf 936828446616682632) (lf 936828446616682632)) (lf 62127843434513) (lf 1958111) (lf 9298113862040845713436)) (node (node (lf 1319067) (lf 909818389160460326) (lf 1319067) (lf 1319067)) (lf 1117015867454554264) (lf 3178821) (lf 123158187999296)) (node (lf 1941675) (lf 16577781927) (lf 123158389325864) (lf 1044940126038065160))) (node (node (node (lf 83572548509830) (lf 14966030396) (lf 83572548509830) (lf 83572548509830)) (lf 11953940565910645915652) (lf 8121147447) (lf 8855301930079440338968)) (node (node (lf 3691192343) (lf 972854491231715340) (lf 3691192343) (lf 3691192343)) (lf 118211795902611) (lf 17249018049) (lf 1080963973643681832)) (node (node (lf 2214830097) (lf 114354578489400) (lf 2214830097) (lf 2214830097)) (lf 53332555767837) (lf 3244369) (lf 136353669906516)) (node (lf 4362412049) (lf 15906726091) (lf 684626310882066448) (lf 1044957718492545036))) (node (node (node (lf 1206973497100812292) (lf 1004421477447696454) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 15772377291) (lf 136905775456473) (lf 9298140881439586730008)) (node (node (lf 119307280507017) (lf 7969930265536739541004) (lf 119307280507017) (lf 119307280507017)) (lf 14564368581) (lf 3326217) (lf 16912449576)) (node (node (lf 15100813457) (lf 127550328897592) (lf 15100813457) (lf 15100813457)) (lf 106390194929471083827036192) (lf 3211625) (lf 9298140914424935563348)) (node (lf 35737953558569) (lf 16980517101) (lf 1134986279256391696) (lf 127556167467028)))) (node (node (node (node (lf 1204359) (lf 936853737262678058) (lf 1204359) (lf 1204359)) (lf 68723839311901) (lf 132507192107241) (lf 9150593946049359642640)) (node (node (lf 13892706439) (lf 1004421478253002834) (lf 13892706439) (lf 13892706439)) (lf 44535523139655) (lf 2105595) (lf 8265006121918684200988)) (node (node (lf 51129505521685) (lf 129749620293652) (lf 51129505521685) (lf 51129505521685)) (lf 66526426865689) (lf 3211569) (lf 8265006138411358617658)) (node (node (lf 7046897705) (lf 8707908156658962727000) (lf 7046897705) (lf 7046897705)) (lf 7315693637) (lf 3506559) (lf 105012487749640))) (node (node (node (lf 10134560903) (lf 107764957872184) (lf 10134560903) (lf 10134560903)) (lf 581699) (lf 16577880275) (lf 1080947480969150488)) (node (node (lf 1204243) (lf 765686707202113544) (lf 1204243) (lf 1204243)) (lf 14027448465) (lf 8658067569) (lf 8265123215508996046876)) (node (node (lf 1826977) (lf 1044926379994841126) (lf 1826977) (lf 1826977)) (lf 138003407790235) (lf 3293509) (lf 9298086860234290741312)) (node (lf 1433647) (lf 66528037642281) (lf 13087653934) (lf 860278797688422412))) (node (node (node (lf 10201727113) (lf 1004411581708681284) (lf 10201727113) (lf 10201727113)) (lf 12027736546106338197510) (lf 16577880279) (lf 117657945423896)) (node (node (lf 12282175639) (lf 972854491231961100) (lf 12282175639) (lf 12282175639)) (lf 8929206032956583854226) (lf 9482761497348356702400) (lf 1080966172666970152)) (node (node (lf 4362346521) (lf 972885277557686328) (lf 4362346521) (lf 4362346521)) (lf 12839366271999406669852) (lf 3391835) (lf 136353804124246)) (node (lf 1369155862459121680) (lf 16846250187) (lf 8264825971336519286800) (lf 122606955347988))) (node (node (node (lf 9731940491) (lf 1062958376529264710) (lf 9731940491) (lf 9731940491)) (lf 15906513099) (lf 141303956185305) (lf 864776894657396764)) (node (node (lf 118757994471574) (lf 91263223513108) (lf 118757994471574) (lf 118757994471574)) (lf 48934106488855) (lf 3260685) (lf 7084387489496965791790)) (node (node (lf 417827) (lf 972888576092618812) (lf 417827) (lf 417827)) (lf 1153045214564843680) (lf 3244397) (lf 9298140915524447191126)) (node (lf 66524279136297) (lf 1957999) (lf 8855274904083629555728) (lf 1004396186532397094)))) (node (node (node (node (lf 106662426919046) (lf 1062954526829281322) (lf 106662426919046) (lf 106662426919046)) (lf 1581247) (lf 141303419314385) (lf 7084252369413516525592)) (node (node (lf 5435957261) (lf 122610042765400) (lf 5435957261) (lf 5435957261)) (lf 8781650092566125297862) (lf 2105535) (lf 117658213859356)) (node (node (lf 51131384569869) (lf 111056849027092) (lf 51131384569869) (lf 51131384569869)) (lf 136903762043033) (lf 3359035) (lf 131953878499386)) (node (lf 10994736874783047434250) (lf 6912794663) (lf 10200834072) (lf 891817738707189768))) (node (node (node (lf 13355835527) (lf 122610042732600) (lf 13355835527) (lf 13355835527)) (lf 1630403) (lf 2072819) (lf 8855220865286147522584)) (node (node (lf 14161207443) (lf 936823494652919816) (lf 14161207443) (lf 14161207443)) (lf 16174948497) (lf 8658034753) (lf 9298239962830412316700)) (node (node (lf 1826971) (lf 936839988132839462) (lf 1826971) (lf 1826971)) (lf 1126021967331803290) (lf 3227975) (lf 9298276011418640646208)) (node (lf 1071961176664260750) (lf 136355549880550) (lf 16107724912) (lf 882810539720867852))) (node (node (node (lf 5033517067) (lf 1004421477313478724) (lf 5033517067) (lf 5033517067)) (lf 1035941177349128326) (lf 16577650871) (lf 136349643374616)) (node (node (lf 12282159239) (lf 972854491232010252) (lf 12282159239) (lf 12282159239)) (lf 48933972369429) (lf 3219847) (lf 1116998268757737512)) (node (node (lf 6510092321) (lf 972891874627551288) (lf 6510092321) (lf 6510092321)) (lf 1843423) (lf 3440993) (lf 138553095848026)) (node (lf 1499191) (lf 13429788193594314408036) (lf 85771570872336) (lf 107764957872148))) (node (node (node (lf 10537279629) (lf 1004421477716131914) (lf 10537279629) (lf 10537279629)) (lf 15906463885) (lf 16846315739) (lf 1134992876326158364)) (node (node (lf 3959660571) (lf 93462246801428) (lf 3959660571) (lf 3959660571)) (lf 8191327264458147414166) (lf 3227925) (lf 9298023799943902789678)) (node (node (lf 127005875364007) (lf 909835982554611782) (lf 127005875364007) (lf 127005875364007)) (lf 876647) (lf 3482023) (lf 122606687084582)) (node (lf 66524816023577) (lf 16175194319) (lf 9150449830861283524624) (lf 122606687027238))))) (node (node (node (node (node (lf 286725) (lf 1004417077253636134) (lf 286725) (lf 286725)) (lf 104466155389082) (lf 1974385) (lf 131951059927056)) (node (node (lf 5301723143) (lf 1004418179583852624) (lf 5301723143) (lf 5301723143)) (lf 129756332376260) (lf 70926889492573) (lf 9150404801462079504412)) (node (node (lf 12550627475) (lf 108856349229076) (lf 12550627475) (lf 12550627475)) (lf 53332287348821) (lf 3490077) (lf 9298239972726016966702)) (node (node (lf 126456052375686) (lf 8707809069770579001418) (lf 126456052375686) (lf 126456052375686)) (lf 1892547) (lf 3187075) (lf 105012487421960))) (node (node (node (lf 4630618117) (lf 114362027737138) (lf 4630618117) (lf 4630618117)) (lf 4362575929) (lf 1153054011731804368) (lf 9150287705672744402968)) (node (node (lf 114909770817673) (lf 1062977070374420584) (lf 114909770817673) (lf 114909770817673)) (lf 1712209) (lf 2023663) (lf 8043708243428550230044)) (node (node (lf 10537353356) (lf 91265639530534) (lf 10537353356) (lf 10537353356)) (lf 1008925627905638552) (lf 3408193) (lf 116561118134336)) (node (lf 12550758539) (lf 16040911047) (lf 107214866432040) (lf 1004421473286946824))) (node (node (node (lf 9740061023700435124228) (lf 122608834625596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1459212463387459588) (lf 2072789) (lf 7084387477402337886232)) (node (node (lf 10182981044251920580612) (lf 7969930263337716285448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 102158438020455122562727954) (lf 17249050817) (lf 1135002771930857512)) (node (node (lf 1826959) (lf 111055640952882) (lf 1826959) (lf 1826959)) (lf 51133398294557) (lf 3260747) (lf 117661971955796)) (node (lf 4362461201) (lf 7315742795) (lf 1008926176385433690) (lf 1004421473555382284))) (node (node (node (lf 13624500363) (lf 909835989198389318) (lf 13624500363) (lf 13624500363)) (lf 12175328519692063694914) (lf 13872528070709319761976) (lf 8265105198911463276568)) (node (node (lf 48929945329673) (lf 7748542315054057996300) (lf 48929945329673) (lf 48929945329673)) (lf 119311307530437) (lf 3211529) (lf 15033172008)) (node (node (lf 12953329817) (lf 118753430536248) (lf 12953329817) (lf 12953329817)) (lf 53332555800657) (lf 3162467) (lf 138555109113976)) (node (lf 135252682399894) (lf 16175177963) (lf 1008885487810969616) (lf 122609640030228)))) (node (node (node (node (lf 155659) (lf 1062972118746890278) (lf 155659) (lf 155659)) (lf 35738222026781) (lf 7584194641) (lf 8265105194513416765456)) (node (node (lf 13892722831) (lf 1044949475577888848) (lf 13892722831) (lf 13892722831)) (lf 129755929673868) (lf 140754468946156) (lf 9150422815860589019164)) (node (node (lf 14698373275) (lf 118753161838612) (lf 14698373275) (lf 14698373275)) (lf 66526426882073) (lf 3309863) (lf 136351656640566)) (node (node (lf 7046766631) (lf 972891874896052304) (lf 7046766631) (lf 7046766631)) (lf 133056612319426) (lf 3416479) (lf 105012487667720))) (node (node (node (lf 4764803079) (lf 127558314950706) (lf 4764803079) (lf 4764803079)) (lf 140750441922720) (lf 2023667) (lf 837753097467265048)) (node (node (lf 936836693155233932) (lf 74770548949000) (lf 936836693155233932) (lf 936836693155233932)) (lf 62128917192721) (lf 1958079) (lf 8043744272225569259548)) (node (node (lf 1319063) (lf 936839987327336486) (lf 1319063) (lf 1319063)) (lf 1794139) (lf 3195205) (lf 131954281152576)) (node (lf 15906201741) (lf 15503777959) (lf 131954482479144) (lf 1062954524547579912))) (node (node (node (lf 83572548509830) (lf 127556167467068) (lf 83572548509830) (lf 83572548509830)) (lf 14228693186) (lf 16712130791) (lf 9150449835259330035736)) (node (node (lf 5838675991) (lf 747674507715854348) (lf 5838675991) (lf 5838675991)) (lf 133605361361107) (lf 17248952545) (lf 1116992771199516712)) (node (node (lf 4362346525) (lf 118753161871416) (lf 4362346525) (lf 4362346525)) (lf 68725987057693) (lf 3162451) (lf 119861129461846)) (node (lf 7583834153) (lf 15906726059) (lf 7084234350616960499728) (lf 1062954524816015372))) (node (node (node (lf 1206980094371930122) (lf 122608834805830) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 14698504331) (lf 17249018089) (lf 9298167903037351002136)) (node (node (lf 119307817394313) (lf 8707809035685718540300) (lf 119307817394313) (lf 119307817394313)) (lf 118761551708356) (lf 3178765) (lf 1080981565829988392)) (node (node (lf 15101075617) (lf 909835981346619452) (lf 15101075617) (lf 15101075617)) (lf 1153045214564909264) (lf 3309929) (lf 8855446078252865290324)) (node (lf 35737953558553) (lf 16980517101) (lf 95667175669776) (lf 127558314950676)))) (node (node (node (node (lf 1597575) (lf 122606955757610) (lf 1597575) (lf 1597575)) (lf 532543) (lf 132507192107217) (lf 9298239956233342550032)) (node (node (lf 13892968591) (lf 122609640112210) (lf 13892968591) (lf 13892968591)) (lf 61028331806795) (lf 2105591) (lf 8855301932278463594524)) (node (node (lf 33537050976269) (lf 909835981346619412) (lf 33537050976269) (lf 33537050976269)) (lf 66526963769369) (lf 3162419) (lf 8855301948771138011194)) (node (lf 7046766601) (lf 1892455) (lf 13087408144) (lf 122604673794056))) (node (node (node (lf 11208302727) (lf 122608700391480) (lf 11208302727) (lf 11208302727)) (lf 614467) (lf 16846315731) (lf 1116976278524985368)) (node (node (lf 3422724115) (lf 74770817679368) (lf 3422724115) (lf 3422724115)) (lf 132505178595473) (lf 8658067553) (lf 9150566931048665137180)) (node (node (lf 1269911) (lf 1062940778772758566) (lf 1269911) (lf 1269911)) (lf 1126021967331868874) (lf 3342661) (lf 9150593972437638709312)) (node (lf 3154468903) (lf 13282160193960349040680) (lf 1080971125435793466) (lf 1004393985764278284))) (node (node (node (lf 2885787659) (lf 909834889686761540) (lf 2885787659) (lf 2885787659)) (lf 12027736550504384708614) (lf 16577880247) (lf 119856968712216)) (node (node (lf 14429659287) (lf 882782497342423052) (lf 14429659287) (lf 14429659287)) (lf 8929206034056095482002) (lf 3162371) (lf 1135009369000722472)) (node (node (lf 6509830169) (lf 972886377069330488) (lf 6509830169) (lf 6509830169)) (lf 1826911) (lf 3277149) (lf 138552827412566)) (node (lf 1369155863667081232) (lf 16846250155) (lf 9150269686876188377104) (lf 14965686292))) (node (node (node (lf 9731940491) (lf 1062972120894373958) (lf 9731940491) (lf 9731940491)) (lf 14027415693) (lf 1153058410315186392) (lf 10469310492)) (node (node (lf 118757524684936) (lf 936839987327189012) (lf 118757524684936) (lf 118757524684936)) (lf 65426781003847) (lf 3326221) (lf 8855274920576303972398)) (node (node (lf 1368103) (lf 945870276460675132) (lf 1368103) (lf 1368103)) (lf 843877) (lf 3342701) (lf 9298167937122211463254)) (node (lf 66524279136281) (lf 7584211023) (lf 105562780467216) (lf 105014500933670)))) (node (node (node (node (lf 872488965) (lf 1062972119015325738) (lf 872488965) (lf 872488965)) (lf 1564859) (lf 9445818464107210014928) (lf 85772107743256)) (node (node (lf 2214731785) (lf 1044957723592818776) (lf 2214731785) (lf 2214731785)) (lf 8191291231262545068174) (lf 2056439) (lf 119857237147676)) (node (node (lf 85837127663781805736280076) (lf 972891874627551252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 123709622493337) (lf 3391803) (lf 138550948364346)) (node (lf 10994736881380117200906) (lf 16040927463) (lf 1116999920173121560) (lf 1004411577682149384))) (node (node (node (lf 11208417415) (lf 14966030392) (lf 11208417415) (lf 11208417415)) (lf 1663171) (lf 1990869) (lf 6863008534118911098904)) (node (node (lf 14161240211) (lf 972852292208754696) (lf 14161240211) (lf 14161240211)) (lf 1080987069898670224) (lf 8657969249) (lf 9298275991627431346204)) (node (node (lf 1237135) (lf 8560262118987189125158) (lf 1237135) (lf 1237135)) (lf 53332555817045) (lf 3293511) (lf 117661569302606)) (node (lf 1071961176664227982) (lf 16108036326) (lf 16644595832) (lf 891817738975625228))) (node (node (node (lf 9597722763) (lf 122608700588100) (lf 9597722763) (lf 9597722763)) (lf 1035945575395639430) (lf 2039929) (lf 138548666662936)) (node (node (lf 14429642887) (lf 76971988418572) (lf 14429642887) (lf 14429642887)) (lf 51132995625029) (lf 3285391) (lf 1135012667535654952)) (node (node (lf 10805813401) (lf 114355383959608) (lf 10805813401) (lf 10805813401)) (lf 1827035) (lf 3473761) (lf 131956428636256)) (node (lf 31339772796967) (lf 1639371844329750628) (lf 8855139796094808195088) (lf 122608700391444))) (node (node (node (lf 10537279629) (lf 122609103241290) (lf 10537279629) (lf 10537279629)) (lf 15906513093) (lf 16846250203) (lf 7084333436405832597532)) (node (node (lf 6107144219) (lf 3758506004) (lf 6107144219) (lf 6107144219)) (lf 9076798002144061571222) (lf 3277077) (lf 113261375242286)) (node (node (lf 127005338427527) (lf 8707773038774536716358) (lf 127005338427527) (lf 127005338427527)) (lf 942187) (lf 3252619) (lf 122609640030271)) (node (lf 66524279021593) (lf 16175194287) (lf 113259361976336) (lf 105014501015590))))))
set_option maxRecDepth 524288 in
private def p14886 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x125424c820d0272276a2c9c9db09420832102c4790409137e1b084de8a0704fc23640eb86da140c0754587897e161c4e1457389ba15ca262c4c50b2527f609f80f093f726740f5407580ea00724fcc3f1084527de23c834f096e122e2ad8557091527d60b280a893db03540f349e1811a276e0d089a4939f03540f549c9806e06124e3c58704ad26de1d281849333057c0914997821e120419e46c9894e0c0231bc081015d16c604689a48b3f02342c845998ac2095a2cac0810521164e0b682bb06e916461ff89a48b1f10144d2458d87460f022c4c13f01f1161e24685570ab5124e0198035029104ae095849280f301e400e457f87e227022b2c3ff0375148e29185648afb08844e3457b846626da0f4c22103d115e611189e08ad3087c364456386be18da295c02313b5067e02e819e86d716642cf42298b3616c210bc21704510936119824c86b308cc4e440fb879603ea0cec1730339095e1ac836a843708d412b41e1843607820bcc17102f109a611b826883b705d40ed4525842e265a124c23304910d6e0148998848b08cc12242c584720b12161c23905850cce1ad83328a4714ac291412b8ac604aa283c5630a0d0046292801089ef149427b44ed8a4a13b22b3c57d0af5155e2c7858c8a3f163c28f44e38b26138a2a7c5790aad15362bf854c8a8b15fc2a244f38afe13ca2a5c5890a9514562c485148703161c1c042198b0e0862285c5870a9d124e2ca849289c7164424943818ace0e0226dc569070104ae285812a8023138c00844d789b6004210cc4d70021081610c820484d708dc1354267846e099a163c239058d0da61ac83688c83057432049c382b6273a4d8c23513850b3e1af82ce88db088c23641bb844606ea152c36305490cde1af833684e308fc138429f86c60a7a14ec36305390a8e1b182a283cb08840f241eb844207aa169c24105a5081e10f820685af090416b425f847a097a181c36106050c061b0830085ff0d8417f41e78442079a12ec23d04b9096611e825884b708f412d42d584820b5217dc36105f50bf61b082fc845b0874116422b843a08aa1b9c35d06e50cee1af833a86730d7c19c433d86be0cf21b8c35d06e10dbe1ae836e86eb0d741ba4261847a098249cc24113d915561b085548b0b08844d845038aba161428141bd8302061c1d481bc809b06e4049808d00991c2e06489d504951b7605c85ba8a37161428d46cf87fe1082364c1a1040d193e0b280b084c301041d782608123024c048801c849708cc125464186b213041b4456f8c8215bc31981ef0d9515be0fc856e8c83192438481f30db118de086808902910db61ac836c8c5b0e941e045a987f60fe41c741e3844203540f145838aba16142c1459b8b3616a431881f10c5916a60fe81f70d91166e0ff81f503f619022ccc59b0b3207f42d4459b83fe07ec2cd45bb846600a406389d5049516c632786368b3f16c42dd81f90b3d1a1e47d88d3022e24e233dc387002e061a105c21f0415193e32781f903de1b3a327c6dd03e61c2a313c6270cf607cc3434645826a050c07846378c8a18dc0f6864e93e727ac4f749f186c20d7419449ef806e061a4f6c35f06c20b4a4f5c3ad075212ca0ecc17503b1190e0af80f08adf190c0f6864887730e6401783b9009215662b784eb8ab213aa4f4c16501f107a60f480d501ba014a4f3c23d074609724f2c3a5030508be10e8167045d083610f820c837f088c0df4163843a058c11549e387260ee22f4c0990bc317842f181c90bd127860dd89df880610041c742478466091a4eec30f061a1d824edc3930495152604e80a1115112d625a848a833f08dc1e58549033d2766013824c8413087c2188208833f05cc02e819e849b0e541264511872a0f24119817300ae009c0cf8511049914d62ac853493af04b409b80f893ab14dc280c5250a01274e1c183850905162e1d7858a82df134c0b7823093a3023405744b9898e08c2114c4b90451273e1ac84bf055e0daa4e6c16b0461145e1198395049103ee02e819c8167161c28b40ad816604c405640f781ee04bc07d49cb89ce14ba4e4c0230491271e4ce81e6815704cc0a280aa8a0b163c28242cf88fa0b3c19d45618a5204a62b18560824f049c0968128938b02dc06449c3873a00c412b44e78b12139a4e0c3ff084911ee23d84b2937f065c45f49bd878e0f7a4ddc3c907bd26e60b380f4936f09241f189b58a6215d62bf8574936706dc4a149af881a0eda288c9af0a2126c622e80e103cd26be2c3852c935b026445f49ab881a0f7a4d4c11900e1155622e80e105fd13fe2bc84fe8a1304ac2aa858f0a11269e234846f096515ae159847587fa1092236c3ff037d10a6236847509650f9601f818687c30f941bc83e08847108c24c84288a1b15ac28649a5844606f2004c009000626922a0c0d501e10a861b182a08a7f156429f45398b0e150226cc4d90a7115ae2c3856a8adb161c28845518a76150a003c00700060f240ce44df81ae052212ac4df0aa1000600480010732095226ec4dd0ad914ee26e853a934b0f1c134454984d2138627085128373088c0dc44e189c215224d1c5870a19093e11d824e934312dc25f83dc933f036c06f801c933b037406c801c9337034c068801c84630874118458b8082061a28ec51d0b26162a4ccc23305c6091a4cbc15d0451) (q (ReplayFast.packedGroup 6 0x1e1a000c19f01560f6c28c85db031212bc0a2849d02660024000827b04ee0dd442c82a3083e02c451840098a3205140998861050202c43064001833e02ac1ed85190bb606242578145093a04cc134800110a600243ce426987b614642578145093a04cc42b87a100130a0420f800901621782000c0ab033e0504000800905021e6401087dc801318fc0d5881480030a5400485510001067e51a85da815705042ed8a3504d20f2c055819f0046007c3de419f8f32009c3c140ab8bb628d428c8189095e127413f82790156109c29e87ad033e1e0a29ec5190bb6062400f85e887971f3c00f87ae84d3000c28c85db0312191c140827b050a224c44288a510ea0a54000853d0a8a09a41e581ab1039191e2ed8a350c8e008c0d887ae8c8f176c28c8189095e051424e885310c2219413e8283054a215c42c8295084e10443a2460d8a322184306827b1101183625785db0312051413182a5093a14641ed842110c221c43d68281111e103c14a80a10c1917d61cc83b68ae70e441cc840b076e15cc1ef45e98f8602843da419f828a12bc151879d0f461e84208809d052a18320a0c141043e088c2ed822103060e0c0c08013035228d428c84af093a067c40888190f1a17a404081b10502108440a85e1814217822f4c21f0446176c11081830706060400981a90a32206451a81b30f1a051409983f1015217a20cfc5f50c7e176c1118221043e060c1c18181002606a451a8189028a04cc05481b307e217a43ce87990f1e1e5413f8279033d17a6111821d032e17842f480a10f7a09fc3e1463f8bb628d428c8189095e127404081b1084218fc3ce87990f1e1e54140827b033f080c3d187a1052a067a31fc63f10460a042f080a1104d18fe10f863f10ca21140cb840d04061b5231fc4a5043e1274140848f0bc2028444988491116103410184890e451786111821d032e17822fac5db146a146410f84af093a21843d6882d0c7e1f2c14082850102109c44788a5109e028420782030be918fe28c85db031221c411a882d146a1eb40b9822304420604015805701321f042778219016e1fb20a0c5db146a18fc3c3863f0c8e065c31f86470bb6090c28c814106b214c42ba852f09ba14dc27b81890fee1ffc3df88128fff176c0c48615035a219c43a83c713551efe2ed822104461efc1db839703051efe2ed8189081a104443a886904ea0a0c43387bf00ba1fee04c806c8fef18fc32385db048614640a083590a5e137429b84ed044608740178399008e0edc3d4c1cb03a61be2323c5190fd918fe28c863f0c8e065c0c988408c8f14643d681950f2118fe2ed82430a3205040c4863f0f5a1e741cc82490a6e14bc27b84dd076e103420887af0f4606b413a82830f1a1e843d4878300ba26a231fc5db048614640a0822104460d6429b84ed0c7e00ac0c0463f84460874023861b8db2071c36145198bb6088411189e489d7272c125437b81c616ea0a0c61b10c20e544528141035a20620a0c61b10c206244388a350f5a008c1bd88410f5a050410f813304420874416884f0fda03c410180e5016e191c31f81db03da146427587f28c3728d40a0821f026604ec110822307220e4c43287990302060c0d8801307061f7407888230f7a04840d48835108a039408b88110406186a3f9c02f00911f4601780e500911f0602b806c8c2b087c111861187b2019c0d4438187920e02307c3cb04d10c3e18783170c1d14ee30885d7061a185226bc53b09ad1ed6257849d054e109c0a282a30f961efc3e08295082218320c4c22104460ebc020818884bf00e412f478980ba0f2c13546f580b201c22f8c40d0db5176e3fd85db0ffe06ac3f981b1043e12bc24e8223043a089c3fb82030dea1b440e181c5032617c438b8789014a10922edc7ff0ff61f443da8145026604ec111821d022e089c09086750cfe070c0e285db0d2e0af40574a3d8406076a51dc119019128e621680bb058928de176824e946b08841118a33806e0602518ca3114661d0c156860494670abc15485fe9463181c3a282ab0ebd123623c848c942300740488a1088cf125c180436986d2160c2334a2f892e129c210448182ce08aa19dc10f09020cea245c4b7091528b6044808b003928ae025801c9453116c0f5444d869e047a0fbc4cd0461078615486a2817f07dc05f40cd819a11340f04a278cb227743a84a1f943e19723b3c16b04551d5e3ab830b0eb60d043b347578d3a0d3c3ab4a25806e014a511c0e1060503ae0ab80ea8c530d0431447558a4e1d5418b86548a4f0c2c186865c817f033429340bd817e02f40a44a2185920bea3a6c3130e99287e1888652943b004c02945278976055c18b80ea8a3f0c7c127417b8a3e149a049c09302f606fa068c40501a1286e07083009433035c180448b89160da24e3c4b7138d285e04881be81a7090411f833881a3025c0df4079826e034c068807913312856137810d0679284e08481489423068c4d24a0f82720cf2506c3af0082097a2c7c0970b1d282e03684f70a6d282626e852e940f0fbc2124a0581aa03d22c9c089015d15fe267857e840b270c0d08231025a04c42c9410381fa0812080c10102060072102c213040912e60b584b88aef13dc2bb4a0388aa12ca294c4d1046104a6294812906d928060a689ff13ef084c4fb49ff869e12dc12b49c38342) (ReplayFast.packedGroup 6 0x39c329464781c60caa2a7c36106c6153a310c2e90c510e6605b83988be304ac40180370286126c09a84a9093a08c40f38847030212c40a3849b0766065411381bd035a21dc36785f08c2f079c0de458181c6014a1ccc36106c60e62193c645064d13ee17086290a21118627384fa833f0ecc0cf82028733209413087f8833f050c09a819f01ea0e641cd8533093a03a425483b3093611dc230865c8a230d841b1880904c221aa1cbc3b30405067e1cd83990a22200c0a184a903ce0e5c4f786170c420e641cd849d0a22209405b835d06c2160c193837705b2067c17685808a230e5c2884617828612a40f3839907360e5c322812b13de200a2c1c36106c61e7c130878a8a230d841b18258893b0d841b1883904c21ff2232c9a309c90e060b9849c85bf22242c1886c85b70d8c44d888710f621ac20582950e8908e60b983910701080e3f582030fe205043d98113095a128c0a3849b026a06ac04087db091e269421082310912103439d8707038e185a101c14103621eca0a0c11305be0bdc0a0827504f21f543f287df0726009c124853709ee02743e0414182261fc416f82f70faa080c3f481410fd611941e483910c8d05061e4839105b20ba417687e702821f7a101c7f105be0bdc3ea82390fce18a43eb82d905d61f7c28882030fb508e63f887eb060a0b7c08984ad09360d74160823905de09cc20f87e508160d9c3af423985b61fc416f82f70faa0f240898391047209cc3ef8647804e15ec24487da8473044c256849b06ba107c3f2840b06ce1dba0a0c239081a05044ec4627873600b40c881788c430d841b1839b07321f4c13087e08b070d7c1b182950e8116061b0836307360e642a7c80104c22152299c36106c6202c130886c86ab2034130886e85bf0d5416f44e389ee14dc12442df8c5201ac09a813d06be1fac3f181230fce0cc427182df0d51138e3f5811d0fb50b7e16f8465849e1f7a1aac06b022604d409e87eb0fc6048c1aa850b088a0b640a1813509521f6c3eb87d903ce047405d87e705d21fa407a84610c4d0d56222805906be13bc3ed87d9023a01c401387df05d60bb43f387e90662118435b40bb866202ea089c46509c6227c089835d06c2038c222832a86a714c42ba85330a9e16041aa83530296121c043458182ae2684043453d86ba0d843a882a90ea5138e08987ef01d2210a232c78d08ca1a6c3f744658226038c1ae8361064e1d1c3a5830d113d118e198869e86b70d7c1b1829506621a9a126c58308c9044e45081130cce218c41787ef00520b9405b853d04990a6605a85ba852f0bac314412b86c20d8c3114113914e0a643e686690c8e0b6414c87cd114e04ac441862102261e041ae835706be0d8c1ad889f06420ba444c87ef114202e40148331048e1d6c3ac87410a5a0a0c22584bb0a16224423182c7052e160421584e286b7191c16c87ef005220bc05b835a8c8f191c45088a705321f3409588830662198c16f8669850a218a14cc12b110622843338863053218a444c833105be198a14cc66710c6009c45082d9105e1fbc05b82988ccf1884089814306c204d41b1824f05d60bb444c889f01e60bcc311887289eb01c427a84ff0195198e1af8748825704ac3f7466188660b5a095c6610f9a009417b881b00ae04ac44c882f016e228408c807109ea13fc06182d90c51198641780b704fa229c13d88a110c60b941ca85ba825704ac3e6827d114e09ec4508863072a0b7c36e87ee85f30d741af86ad0eda0d0c3b8412b82561fba17bc35f06c60a6e03383d904e104ae05c80250256229c13c886311420b8414cc119018613fc299824682570a64095829b146e218a0f0c41f03c10a6e01280b904720b843c389d8825704ac089429982322282095c661113d021e17c82f705360a640954085810a021c10c466185e621cc1b0835f06c6096412d8383002609c2310c8a106ba0d7c33286210bd317a4330866b069e19b2330c343069219ba310c35d06c20d7c2238443087a24e41948899113e0b6c330866306861882332c135027a0492089c35d06c20d7c3ba81130cca199c4508341088e19a21adc35b0a7b14f429b411386ba0d841af88a10d5e1dcc08986b106921acc3bb41138eea1fbc16c813d0226266403f878311220a0c14088a710c600a41ca824b0a6e140406180b7105d1abe3f788a1027a1abc4cc81130eea0b641ae836300fe1e0c44882bf05060a0413b8407114e218c4418029072a092c1e3852d0a6e14c429c85010aea030c1ee800f068209aa357c8a10d5e1ace22387748d5f1abc1b0835f0d651dd63ba88a10fde0b943c6c24f10c51dd61b087468d671dd41a186b28d5f0d841af8341069e1aba3c3c9d501851e0e1ae836306c2180c3a882ab0e7d1a6e17086478c52226231fc1b702f118a621989388c4700e412d460d86821aa20c4c3c7072a06220f0c1e10d3517a631186290c491786175824e8bb7132423b447b898611ea29dca09076d0c3e187853a8aa30dfc163454580b201b229ec501018d146622e8a22834f069c0858206817702ec21682c6893b06dc07d43cb885a28f2134c21909f1067e07285ba8313092c0a0c9b507bd02c602c833104d502ae26e89ae80130e6420883b68003176c51a814100020024010801f0f6100260a080010f0600943c340018282067c00080230052))) (q (ReplayFast.packedGroup 6 0x1be126836c800701cc001806e8587008c16142c78072279a161c04713960d620b0c16100fe02a214cc08d0371099e2af85670825099609681390151094e29d824884a30e342be4239872a15ea11ac0270491086e0a8844c83e728d44f941e1843e11ea0ecc32101e9066618b874c82e705444ff40fb82e603ea0a1c4c10a4905060968139015d045622e8a1a81ff11cc31640f3873e0e842594061869e161a02fc06100be2692074c137025e048a073c3a704b9030e06180a1013a22aa061c8c7013223b2055c363011e0522043c1650ac628ac1af8a1280b71334117402182d618da006c35d06be1d6434f834f0eb900261198135027a0024010829700b600343e3889502460ecc0a0889d02320d7c043827308c621f2043c3b311120d6c0f0887c801b008414b800d112e08cc17983b30406016c0068361026a04f43e481230d3a045c426400d8466016c00682f306c204d409e808702461a72043c2f306ba0d841af874f06861d42006c05b00420a5c004800d026a04f41d987c5028204640918087006e160402d8135027a0ecc01082970f8a050409181190012050c07a861e810f050c09a80f30f4a039c30f405b80420a5c119805b04f612b424d836106c60ecc1428281083e021c446889710fe228c205829505e61da2043c087095a126c1d9841f04a20d841b182db05e60cc439f853d10f1021e1b0835f010e0bcc3a74087895a126c1d9841f06ba0d7c44d888708160d9c3bc405b8012008444e827b10fa0a5c44a83310466094413d887d05020b7a010c3b30042080a027c2f314710086027802103320e4c2dd80b500b602e405b882880b70d841af8660809f003402780370b01013e004805b009d02163a3830d0e95016e02d87a701ca20f202dc0e901ce1e4a027c009026a050c0798233004206641c98029049614dc27685010a5a0d741b0835f06c6195432986570ca219642ce804f00b6021405c8895088a149a042c253046a030c042821902a203fc13280870f4e065c3f9408786ae0bd4179877f0a120cca02dc35f06c210cc14c82d6809f0d841af834305de030c21980b505ad0086004814306ba0d8409a835f10ba0e5c0cc80210f3603cc07386550ca6195c32c85270882197c1a0885e80430e5c004885d028604d4010885b0c52217c07a883701d20dea010c3990019002651b83b30406066402780090c420034119885b01720e643cd8021106e03943e884e909fe031a027c0090c42003451b885b0732065c3cd40098012013c043811507260ecc1018199005202e4125852d0a6e02cc28080ab1042016c3dc4115810e013c00483930c4200342568143027a12a41d98203033200a405c8115049614dc28083290f2e016c3c24115804608cc1c9819909d61f42055c0b9085a16ec0f981d8810f00243dd804f07260ecc0a08025033202e412585370a0220cc02dc1170191013e00486210f8a0ecc0a080250726066412585370a0200944258829022e2712004c2330c42013c1cb81990052016c1c9824b0a5e13740cf8195076e002420688870506226a02dc04f0c4220ea027c04f07260ecc1018199005202e4125852d016606c40d5883110a20f2c40f404f809e065400684b1028e050c25481970f2600dc0d58616809f0e4c0cf83b304060664014824b015614ba006c3b3040620340cc8233001a20041d982dd0726092c29885750a6e1404296850b0a72086c404804f0efa0d5c1718239100a0cc416182c706fe10ac135826700b60a544038283101e0d4c0618115010e102424383dc8473066410d8809001a0ecc40082dd04660e4c125852d0a6e14041718235033e0bdc13e87f5101e08e421687f885c7013c51d87b684c30cc42a880b0801b003451b880a83c312b424d835d06c609e40f086a084370034310880a801b0ecc006880104c2080a006c3b304060034406404f816e1fe2006c3b305ba08cc1c98199049614dc280852d09b2067c1ae8361026a04f41af82e30e9e1d4410d8343001a00ac017869d01861e2c091807f01c6013a171c233072606641ae82f3101218a43fc80b70b7611144ee42dd8052080a130c23306c204d409e880d04c217843db812310120464179869c84c309ec402836106be20342f0880905e60cc43a7419985ba098416c8233095a050c09e84a90c52216c404839300520b8c44a832910761e94322819885bb098416c82e105ba200442e839906ba0d84193419993e20664072845f07710e6616084ad028604f42548329806e079c060867b14220602130c2d9049d08ce11983930a9e093c11983930a9e0ecc10185f10b06050c1b0813506c60bb4079835505da14cc073837a846708cc19485f10b060ecc101814306c204d41b182ed0a6603cc073839904c221bc1bdc35d026a04f41af837a873317c42c183b304060ca411982ed0a66039c09a814301e60d7409e835f101a0dee22381250bd108ce19482d90be2160c1d982030a9e08cc28882e906f508ce2a7823306520b642f885830a560b041b0852f09ba0ecc101835d05de127432383990b750dee1cc853301ce16ea194c3b304060ca412784fb0a9d0ca612783b3040617c42c18143026a153c33182330be2160c295852f09ba067c1ae836106f60ca422f819713c50dee1d9820307320dea24ec5f10b06067c22f89e303321272331c53301e6) (q (ReplayFast.packedGroup 6 0x12616c86290fd60b8444b40318012217c3f5803105b20b843148896806320fc3f585f1002200c43d58355032603940638461009100c6004885f06ba0d8c05281b1057e228c20381888023002442f80290fd5002614082730f9221fc11b80590012044c00880250fd5004612782d90a9621bc14b8a37112e22743f585f100222034222862c80230bcc0b880310022154c21682c4801309cc43f82810f92016411b83b30406009405f87ab025621bc1d982030be20a5c51b8009112e22740b8803105e6053a05fc2810f920ecc10180250be209fc4518391033e09cc43f83c700b208dc1b0835f06c60d5405f886f046605c412c825b00220e1400a84db05ae225c216c42d105502fe14087c90766080c012827f1146026405f454b86c20d8c2a5461780da1f0402c881705ee21fa307c29505e61cfa2faca0b06b10d561b08363005a00bc1aa45f1816e20aa2f4c01b012e0102245c34f02a2122a21cc439071d152e1d182588213043408444a182da0dc21e6c23f07990426084801c88ff0a7414f84a1141d11f623e847f071d0a8e04782a288ab0e8422a838e879b0f341c745438a96150a2dfc4cf06dd131e263822c8b77007c023414382ba050a1f4c03700a109761f4838e8083010412e459d82d20dc21d7c3bb071d09761d7825c8b331164180458787060f0221ac437086a12ca2c1c455096610dc181454d8a9a14c2218c2b9084d10be218842f0965160626489c089a705b426982308af713344e6456787c215dc001456388a20c022b0c38307120b5400a825c89970f3413843a7941a06fc20283a686e7132c19183728abf00740488037037d156611f823b051d153e25381ea807b0e1401e453d80a200cc01c82a28a5f00e4028407d826204e403e81208a57128424a84208a4f020c09340cb8942125421240098012044a062c0cb000a031228ec3a3077d02fe017840d0722065c05f450d8ce219e40e486748953084433943a9839e07041d484a88a031a4c38982130e6913a633a86df04261b42254c68d0653084435e43278a1a13a200bc08109420fcc00b816503660f4c19482bd09720c9c132443d8316065449d4327887a12e41934329815e05040468089090d0c9e4ef8527095108d61c9823481c31174070401b875e0c9a00bc01b0972014c00b844b0a0209920f8c039065107b60f881ed03ea07ec38441ed8e1e07b43984415882a10ca26bc9b5048913160c58195127d105e00a8052879700e4029436b8072039a132c51d04ca1c040e0872e84cb07140e786f880371284040836b07f20ffc1e582650896006c24343cb882e02b21b5c4c507960daa1d4c20f0ded02a604680a886d714f425c8433088e110c297819909ae0ea41b585bf0b7a0ed44b443a98a020ea226bc4a703ca08a426b43a98a560ea401f854e8aa325a40c7893087530ea40c1454f894e079a29fc9bf12d114f629e83cb82ca111c22183ca8a7b10cc25c8081094e110c29783f3088e066416d81e7045214ee25886e883e31b6437581f10d9512fe36c86eb03fa18ca133c6350c6207243154257897e099c12b453385b627a2297c44708860cb202ec05d0c1d14ae1d481848a4f16ac0e785b88a4b071431d45238daa083c33c451d8d861b640e486e88a330cb419280d706050c263a883090cb1144637586e706161b9226bc93112d2064445f44a98b7a277a20fc6eb0dce0c5c319414f89ae26c20a5c14f02950f2e20f80f085eb0cb41e5832a829712a40a5419985ea066432c450f862e1cb20a7c4a902aa053c312450d8a1a084410a868a8a1b1c8410786ba820b0684082820c8a1302041ab4501887a277a27fc1730a46040a27dc30508bd04de09b8211042a1a3a09bc6bf041e1c92034c137027e01a44cd431186220d2c24544eb91b6026445e444d889a040a22fc3dd0811112e21e85a880df12ec225830b00dd082e25084a708be082a18ac3150f5213aa18ac6070bee07242f7419981c60bd40cc83150e950c3e071830e89d71c040e3872e85170af414544e98d2a1c54109873889bb084434444b192d610344b442ef85de10442078994895305740a881570c390e9e1d3825885b704bc16d449d8e761a5c109871688131d5451343dd88120f720a5c64b02961a52246c0810159121e0d9820b035111ee185872888c70e5416143818ada0e0201ec03d04b9117e09b81e6833306643b0442b825e10aa226c51d091910ce1cf83be883f107c07b40dd83ce079406e8184885704fc05743fb87f60f0220fc0d70649104e108812885ff0bfc17d80df04b91026120823d05f50f764cf830081b70c0406d82fa87730af421142dd83fa0b72075c32b07720cb2067c0cf096e03aa1e5c2e706050ee61648518876f0ae4211439982ae054c2f3424d869e085412640db81b60b520a1c4c10b32050a05fc0bf0be90e5e18b873086f70cb4164832a821f043c08382d486b7028430340e181c207aa10bc14f042a085a1abc16d057602ba16fc39d00620b7c0bc435386a6230c0c788b086a7065c0c68934866718d436d81ef0d990ca601a8302864f01040c2430d8736189c28683b685eb066450f42ef932210344c94239804608e2094c15d02510b8e02089e685bf143c29f89b085bb055418b812885b704fc054424d8c8215840a14129898204a40a140bf8ab2011a039c099017d) (ReplayFast.packedGroup 6 0x10b62cc856307810dc600f87fa86df0dc41b7812f08cd0ade15b8474885304c44fe42218442035407442a3854614f2213c38d07b9101601f803b01d10fde23c821309150ea615e83f10b29002600483a88483002412043ed801210a21f3c0090b050ee6004843486bf002421740f3801203ca0f0c00903c102f600480bc86bb0024249434b801227aa0f9c00903e50c2600489a68293002425940e980120522036c15f01d203d2007c1c1038617e2002c00f000a01b2183c037136d098610a814284630e141df413d86120c1c1898654801b0f9c2124009801a002209ac5d50ba60c2c2eb41258a72142c130400d8462111c09a813d024a00321a4c445078500a608c8028867f0e0c4e4400d86ba0d7c11f800d06860d0435242f987721a92118c4a30462126c24783f304631994118834905f108c61ae835f04620d2c19f83450d750d2e1af835d04621ae41a586b4869319941ae835f06921834355434986ba0d7c1a783490ed50f3e2618a068773137434843af887605721b5c4c307de0dac21243ab838e0734362421b8a0e086a1d4c3a508de269c21783d702b90b261d283be80c3018416442e180c20b82018c06100610e9e0308a16833f01840cf439780c210e21c7c06108f90e36030845482130184084404980c201221c5c0610abd0e1e03089fa86f301841d7425d80c20972034c06100d10dae030844a810f0184043435180c228aa1a6c06114210d1e0308a2c866f01842be431980c2277a03cc06100f10ab603085a8855301842bc428b80c22672144c06113350a1e030899e803b018400e415d80c20e3a008c15d002103261ae80c881230184048425188ae094203ac06102ca0a1c0258a2b00ea164a143c061015a193c045807484bf0e944f7424d8632158a120c46b08e212ca11fc7630d420d243ac423b889e0ec2118c34706a20d343bd413993b604e42b4420b841627820f2c45303d5059e23c815d04bd053e0b38528829b07ec126411f85520fdc12b40d388a60792030c23b047e01842cb80d30b7216ac0e781c10b7a16d42cf81ad03560a2a069c0610ece165a030c5ab039a070c2da80610ece16e2030c5970b72058c2dc8061098e0e342248097899a08b2030c5b900c201ac2d0816f01a6047c04b814d057e08ec11f81b1050d05360a684410b81047e04b8231040a088c1c6838b090a120c1b58009023e0ffc26883f10d9e269c0a6c38709a20fc40a7411f829a090408f85a703a216da120c5050ab605cc2d681d10b9108c611d823f054e0a1c1f882310b920ab42e1423185560abc2e240618b420de42ac83db046216cc10283f10b4e16bc109847900c205bc2d642318ab20fc41bc823f04760a24153820502de07442e585b714021722069c23f0482034c19b812d092a08c2162c21305890de62ac83ed047e08ec144809702de0afa1b9c9f702e50dae1b58349069e171a1b5c5a50682168a1b1c1a1036508f60b48372812f101411e823f012e0a92018c385077600c2169c43705a50c461cb864884bf08441884217839a1cb20bdc17b042d074e1f886ce811f103c27f406380c6023a073c6e90db2074c2f24063807214bc046806301a3034407381be80c7088c01c80530a5e02341d3816509be08f4020858b0b1e097c031857c86c31534158435586aa181c0e6872e86ab073c0e885f6865307142f7408f8072023c02842f78c220a3a13ec24d0ced097e1d5845d04bd023e01c8053011e1204132408f811e08361f883b8811f163404780a703ee08320a8c34f02a2271a106c265057a023e047857b04c9023e01c84c905ee109c21282c7011e0834029816504f90bde1fe836a84fb09f405742e5849a1762170c3eb071d0b264ef838f079e2692162c4b7069e1132150c49d05421a3410a87228543083c1944297826212644d2425b894e126423b416d82da02ba0cfc389033d091e4d98930833b027402bc02700ae01b427784f70ada14dc0ce8379049100a601482e50e1508ce04681be841b023c1fe82b70541080e18f859c833f06942bc4189830e279401d89a482b3114c4e7411f81fa084c08f415586c2280a0a7c3c10d9d051e1c283c082570b2419d4123899e0fc415c84248243134411641138512132c1484101804e138c00140e592aa258c170890e81b3045400d80e08193088c26783ff096502fe06c845303cd01260808120806316a4210401182aa05642ea40098022080c0898009054e12b40a3849b026a04f42138411006206c405787c90246213404e81170bbd00c6004801102261044256849b054e109c2518147026a04f401881ab134a2134247820d0462049424e83a90a4500c60048011095a126c1538427028e0d7409a8363015e28c2008c00900621f2404e801110be009c024853709ee185a024c01110be00c43e480270092091a018c0310362228a018c0090022217c1ca8031081e14c42ba81ab1376205a018c01110be0e5402482448023002415384ad028e126c1ae813506c600c413d8279015e0042018c87f0062228c2a5886f00120a5415384ad09360d8c212840f0e8900c6142854b10de002414a8135028e002415380af0f920d8c04e85fe802310945184009911a002442f8011006221fc17b8277102e1f2402b80be8063002442f801100621f2402c80bf8fd601242f8884d022e032427e84f300e1)))) (q (q (ReplayFast.packedGroup 6 0xf9c2cc815c8563287427d42ab80ca0424138429586c2145a02ec2950562150c02e42a383fe07e4398426984d2003213ec28901e9077e20481df078109a62c6809484ab1324018842104a70fe41d7423d8c96143c39b4227826a079a101c13513d9078615d84a083bf0e8c2cc41d9898610820bcc1310a8100ee01d81868197004c065416b8a221b64376827d0dcd04a636c81290dcd055e1118149037e04d41d6818682ab055422c815c819b1c2439880cd0c91051e0ab85ce828b133c218413588b6115c0ae4133861e04d2096c445049d046e1ea814881df065c04140e38a3e03d2068c0a108c5032e00a838a817702840c680ba818f00e402080d0818b00340318094808f00b402340bb805a008c02384e509da268c29b817906ee0d62041c39304a5013e0b580ae806703b407780e880570e5426b83de804b243c4868911120e08f44844021871e013a007c133028a02ba006c02500aa003c153802500560954217800d143a00cc1d0838700410096151800f054e0094065802b04aa00340638435077607b2012c24f054e080c518804b085d003e00782a3058e077c12a802b085e09a413d8083010206ac2f0824f00aa080c240803503c200cc0ec80e305b228dc222844701ea04b419c8207028e02ec4c78025127902ee19380bb0eae252a05dc11b064e03143ab84f91302263428580ba82eb125c2538424804300842b7414792e225ec4bb814712f103ce252833c8057093c17680f3050a0954217803303b2003c0ef800d073e06ac041808100aa12040ba892f12be25044a6802b062a06dc08d83cf0d0905d6079800f085e093c0ba8035010201544dc8255085e00cc0ec8226801b093c1e083bf099200341cb426984d20a32151c24f07e20d22134c27b01e70954217803303b2003c12782eb088a03cc1e14255874a0a8a11ec295054e183c1b3836f0e8508be22882fe844f08bc08b41df844e077c127800f00aa080c518842f006600dc0ec823d04aa08be13482ab045d09a61d5872c84ab053c02a424d87820e7c212423d80aa120408b422f8bfe1b840e186fe801b0fe40064227885e093c007804b058e00d40f08033006e07640098081004214240a08265044e0f041958409074207ac114890e844f0fc42648425055a0fe414682cf04e10786127824d085a0f0417383a10605077e21780330026003c16381df0096093c284844503c107de0e781c50df907861e083a109f60bb448f41df885e00dc01a800f058e015412788f705da10b448f890b01ea062c0b484450a2107662368433037d05d610184a100a9045e2f785f703821792079c3f103660a34308833b0535031e4e7815907420f0205bc335009f0f54138402b92be25342448960801f0a042178037006a00cc01582c7049e0b640fb805501c608f415f841d08da08bc293804f088a0f040638a29146e0bac216800f11a623c446f802583161442007c23700b20094079800f0a21009634388fb124e03140128175016e09a2079c1ed12cd003e0c5895912ce25944a8891105e6045c0078680818f03cc02781f700aa093c293842f006e00cc11e82bf08da038c139827f050200d400982c705b228dc1758445088e06cc21685870352265c0ec80c71246051c49241d991de23cc0a3c331028d03ce027842f03ee015411e82bf080e107401b803308da093c293822f01c609cc13f8281006a004c16382d9146e10b422283c10b0e03cc0638447036606a44cb8a2903b21d5c11f41d991aa234446e88e303be1224113870c828f14443ab87050386184a079c055047a0a0401b80f3119a2324288818b119503ce1e38037049e0b6417580f30162151c29c82550ae202ec1f08489120103ce49088f90a22062c48640c780b2046401284f4809f093c17680f3009e10bc0fb8055047a0afc01b803308da093c293841904e609fc1408035002a004c163842d088a0f040a383a1018e265c0f082d7130624644c388e712e61d5c08c84890d7503ce027842f03ee015411e82bf083a00dc019846d01e61064139827f050200d400a8013058e093c4c282e7077210b416b8997018e07641dd812d071e0cf2063c587035206ca027c1f700aa093c071827305020b1c16c8437123a25f447580b9004a031c27c850b146e26240278948886f07dc02a824f0a4e08f415f841d045e10bc01b803308da09cc13f8281006a004c1638441086e239451b8445088e06cc216843911d111060fb8055049e149c11e82bf083a08bc2178037006611b4139827f050200d400982c7122e28dc2228447036610b448d84398b0e06a428882f3132e003c3ab8702886f07dc02a824f01c60b6408c80c509fa13cc001843704e60b1c13f897f03ee015411e82bf083a08bc2178037006611b401a824f146e1114216898b0a220bcc0e181cd0df510de08c824f05b207dc02a80e3018a13f42ba84f90a1608f415f840704e60b1c1f08489146e25d44b7804f128d03ce127827f050200d40098133094a07640d983c10b0e03cc10f81a8847b0ae411e83c283ef10bc01b8015057a10cc1d383c3014e07dc1324435843a1344079426f84de0ce2217c05100a6059412782eb088a0f0c15e8081018310ac057814101820d1a1fec34f06821a7a152c10b020e0072151c24f088a0f0204ac3fd054609cc15a82a5012a01421fec3fd0865) (q (ReplayFast.packedGroup 6 0x19c30a83d904e200841c6837b02560e8c0d485030605036e064828e81b3101c04140d385220326090820d00f606ac2b2409384ee256a041c8bf12d623744a78099019e259a01fc03f11c101be4da8248807f22a446b8023119e0e6c470808311ad00861ec806700420522014c3f1060a0026004806f02ee0004517852b0192275c01f80c9029e00a40048a2f0bb6108c153820d00f61b3c26180d3012607b2064c009145e14ac10680d902de032403d40d98052002451785db08460a9c04286cf09a2130c08480d38a7e04a44e1817c810b0834042403f899e05a4064810a805303dc00484230572002451785db00de10240cc80d901be0ffc16582cd00520c0401f834c805317a4014858a80df01bc10880d188da053c04ac20d00f501be00483b7001228bc2ed809500de07ac0978529021102560048a2f0bb608342038353083e25a445f896b12620e440c881b5010b048403d406f824208a2004c009057201ba03dc11700f501be004806f099e0612037c00907f6048a018c03103f207fa018c5cf03f6175a004c0f7001100ae1ff82fe805301342c84009805200c40048177012a000420c818108d2062404980dc80130024014809701a615ba004c02900621324203806f02ee000404a841900120d7c184818906f20e3c2228585049e0f14169808512d62554072802a812b00c42c08175039102160378029012a10640bb8001001211140c485850109025601884c90b02109406c80950109027e068895c812b0fe41cb406f80520a8c04b819f00de22fc1068931031a01ee30d85e480df00a4037844503d101be04a802909920a8c1fc8425071200c40378469088a0c24042838f01b501be04a82a307f21114184838f0566061a014c121021204841d9820d005222fc4b583c10c5a0e8c4988957031a094c153818d0dd6179437386d9013e071c03782de8053161c0cc841f08120b6417883c10c5a077c1c683a3050e288417d825b083a0bac09e84070ad601ec1178395005609141e483c70a5a14dc12c84d909ee0a6c0e288b5128a23f404c80050051096e20f836b0a4e041c15e4253841a0dac4ae80a10bce17ac2e685ed096e0e644a7848906d1024e1ff809304a50966496818d1175094e19b823d80320d3211dc3ff074d08be462818d126d04f645c818d1255021609e8084830f09642b0822e830b10941dd82528217042c0c2411581ae04542cc8186842304c42c441fd8a9213aa0f7c5cd0bd607f42f14189874a06220f4c6330dce0c4c371418183020eba0e4c0dd13c9071646789b111b106061e983d70611037e2aa858b05f60bf41d683e481b303640c0801b0306037c2cc41c18cb201143024137862208f2096c20f054204dc1da812d0e32084c39e41bd8e620ed4397417d8dda1b6410886d282db1ccc39683410e5504de10782a1076a04da096c1370d31005e02a8081002d046e133811b0c7a0704326411b839e1492088c17d0475029e0de829881170f4408d4085810a194a029c6c9057d013e0e48332807307bc0e281cf0a19005e193841700aa005c1348a25068e00e4132404d834a09ba01cc43b0619005e02a82e7002e00e40538269057609945128417143a088c026838b0342129c088403980aa09a420b806308560a44029834702da0bd425382f2802f005c09680550ece005c029803700260f2c00682e704d200e4187853b04520a2c1324039809e015419d84a7057600e2027c017079600341738269144a013c177830f0dd1013e02a8053011605b420b804f07960ac4253833a819f122408e8566802f0c9c1a182a705ce09a4021833b094e10cc12d806300aa287400b80a306b20d5c51281e907ba0c3c11484b1019d0d6650e805500c60d5c27d434b8dda1b4c37383f70ced0d261c183be867709a419d434385ce0a4219ec34f0d210cee02982f3819609920f7c2f30d2d013e1a3804e8393072436081ef0c550ce620183ae840f1b7c0e486c6821f08240878206866b0854388406188760182173c2e7064f1d9c02a4111824e0442187c4c50aa1033e37786f30de2033c31a430d863206fa173c1ad00aa09a451282e68517105c1458a250a9e0e2a084c109097d0bfe049834c85e714340e08682838b14340e2867e85cf0a6413241bd946a00dc519808d037907a651281e884df05f40ae4135826a0e1a134c20d00a9097607d84e10f11088612e8a2e812b09a4110400d812a0032086c10d04dd0b5e15c857e821705dc08542cf804617d2080c393020106460c8830c83ff07fc2fe4117822e070c0e686f8844300040c6879082870a9437381430db108361068220857b23040c68932856f15142bb89bc85470eec1d7426983160002106c3f1041a0ea4006826909920ada0f8c6770dda085436c416192a6065c45b4111943a105c029832b06ba07c41bd811080fb01f40b0403980a600e4158418f9252063c4a9420f854613a410a820f0dad0a8e33e84a90ce905ee3b186a10e5a05ec35081030e3508fe107871e84430af424641558986123a0a4c155029100c62648030830b10140c24033843e00ca085c00106950426151864903f61972083c23f07fa1a941a1875c803b00dc4e48a33144a0e141a582210216042400e810709050a9637686e7069e19da019c053054a00ca163c109067103ce09d80f2821704340858482857f) (ReplayFast.packedGroup 6 0x26c0ce807500ba06d447a8909074a0f3406d8182820306b447e40e380d6090c15383db052102ce0358243054e016c1484005804e08d4298857501c6016c48a890300da0f841bf809d046a14dc27b852d01660404002821303b623fa071c8af013601be0cb806e806b06c4465401d922201ac019801d00aa0fa401a80ed049e038c09384470549018e05e88af00c600dc0764063817a22bc489890b0822041c086842300c609ec08888ca80c724544858909078e15cc031890682230274303410d9226242c2088285119602741f88606820f02f401988ae817b244c48584110086028405e8423091a181a05ec913121602840cb8411050a09e4465890900b20dc42788515017903d607a88af031a23d2045c4690116041a085c307009a269207fc1ad0b6102f60ea80bd03ad024609284ef0de9012e07f8473146e012c0a78090820f041c0ae40bd836a02f2070c0e10301022e070808a820f03841af40f983ee081a07ac193031622b206cc1bd0db1006600c80d881e70d3c13040e382d2038a054c0a903a20ca2078c0e708d903b605180ec8123005c0068015012103b607680f11166062c1a940f1832a0d4a076c19306a5031e01680c681d3083437440cb803e032a053c2a7014d0396019848c812b068404a40e18446087403d40df879201b203ac099031a037c232807481bf00bc1ce818d0c7d032e2068099056d03261e480c0818f0634231400f8e4e003c37140c1881e01b205fc0e7037d02f6112807a802304441b2801080f703c403d40b787e20952057c3f10a5502ae05584bb097a1cb2055c76109821cc2054c6070e02070c374406f872601ba053c0ad01910296065801c8113029400b800d07d2005404440a5802e02dc006807a814700cc1f48015016e024603d80898476034201dc13f03ce00ea032c02300c9021e39986ed039a182a03fc6090c060c2c3024077878618b40044075805e16ea01bc037003901360d18251009901be00582c280db0e540374065881a0e4406f837d00dd016e01983e9035a005405b809100f5014623c821302a1012e106862d00aa0022024c40b00dd00ce0068016803b005c0068050802b0054028400f839a1802006c00d00fe01b40b28049001b0034007876702ca09f450280f10346029a007c00d02ca03e403b8533001b00740b2808113a2003c0258081003a059421581410156003426980f0801b020400e8165015e02240068325049e00cc03a404b80b603c2019c11305a2030200ec06d0152016c191831d001a00741278473006628d410f844301c100ce2558a35095e0ad431183b1043e0294182803306960fcc252813b044603cc50a826d090d00ce01983eb075d00ce15a80a5051e0a6c0d9401d80da02a415a80a3014a03b4025800d02ca08340748033010e007412782310692019200ec0a9063a01b4051800d01da007404382b50c46093c05e80bf01ca0bfc20083ae817b0ad405280a7053606b4147401d81520074106834904620034036824f01da028c0b280e9056a02940258033010e0196155828f07e6105417089d307d9007603680a30152059400e80a900da028c006804b006602f415a80a500b628cc127806507e60382032c16501da03a4025828f055601941e88240817b02a403680a3009600cc19180bc803b05644e48383088611c400e40bd860a110c1a5406d82ca020403640a981020ad400682bb064a01a406b8165044602a404680c70b0a029c0d18351017a0c0c24b849f094e07cc11940d5875a1462006c081001901de03b8288801b003404680698ece03c2006c00d02ca03d406a81ad015e09d403440d5890200340b280f5051206cc0d180f0801b0594057800d0ece27d4025803306420c7c10682e9087e111c26a83eb04ea0b8407882c70806274c0ab400d93ea03b40d9800d0406069406a400d83661d9c106832113ea012c01980ed063e003421f844709aa041c18682f6820f28d451981f3010e069424140e180a60382078c20d04c90126025804881ab078c19f822680db0b6c078400d85da003403f806c801b083417680f7001a07840b280f501aa0bac2228289021a111c3b381a7020e08340f68951025a25b2006c51d00190046008810a8223004408881530bf50446008864b0217056c0a340ef8b2200ec0dd40e7826204fc07a40e58806044205bc481002d019603280b6819b08a406640e1887a063a06fc02301dd037611682970455036e1c2845701b9034e14e829f0932034a06cc1a30121034e0988374812302440dc40d186aa039a064c4110c0d002e00582ce807b163c02082a9007a06e204ac209063204e2029c2f900a60cd4100821305f101e62f286e9055e1b9a029c23f0e6500060bb858b00020c0424b805280df01bc1ef40738dce1b4c37684ff0ced019e0f881428013002421480d0807f057c03c80f0804326b446e400987e200841db800880430fc400482b9004200fc2c08094806300c40f7403f80120ae400484cf049900a61568424804305bc004c3f1001209540104009804200a420d8473001100a61f88021041a160403d809700430084090810880430fc4064802108460d4c004832b01c208340148121054e14ac203815500ce00fc31986e70dd601cc3654067824e178c2f382e50bd90086069802901920364195832d083210740d982b301b6))) (q (q (ReplayFast.packedGroup 6 0x1d94351821301fa040c1b98521013a086a00fc22501a100360198081015a008c00f84b9001a0094084800d0576007c0108002804b008c00f82bb001a111c19640238886007e01380250cee009c37680290af6009c0118033054e0034106802d01e6020416d801f059210cc0f28233009d007e00f8028805b009c0164029804e00a4016c7670db100a601380230dd600a401282a7001a0894016863905ba03e404a820e805b08940138025041a00b41078215012a00e2016c225004e008c3758025054e003410682dd0c3203cc2cd811b005e082c016402f854e008c0068025004e1bac16e861902e6156c2ab834f005211e425a402d8c5e0b74375402981d2009e0138767004a00a40114027839e00b420680690ece008c01282a7041a020406c87330d22009c02883630e2100b60e787670e66073c0348081054e00940118767001a0aec0a582b5067a00b41ed8363005e1c4401182a709fe066c0d9402f804a1a42016c257023e12441fa89c713c21402014c2a7001a08343b286a30cb61cbc0fc80f280471d9c15d80230e590096019807c803f009400f8233033e0ce2012c57b004a01ec013c08d01fe100c0304025803e00cc03e857b08860aec153800d01020d8c0d9819b009a15bc029816100e5008e15d820d0ebe073c3734021888e066200fc57b00f5007651b804880030e241c283e50001006e1ff80ee802f0fbc0ec4007833601ca002c1a100f5000e00180a3117d000e0028969000e255400d82c9126200b40c6801712d6027c00181ab0006024c00b896b12860f2400d800512d20b24123800712aa0e5401180fb04ba144c2b685350ae2259c125834507c5005e00d800512d20b24498800712aa000c0d782470176005a00dc00712aa008c001840707e206ac4b580df1285005e141895c800723740028969000625ac1f8801712ba001c4aa81ad12860b24123819c802f00144b4800312d60fc446e801f008606b40108943059224c43e0827509de0e044ad400391ba010c010800712aa253c00b8003023a259a00bc01f09ee14dc28b4007800a005c4b44005803a25ac002895d08160ecc003808108460d6a003c01d000a25741d9804311ba026c21180a6800b006c4aa8281049e237416c8273003e259c4ad82eb000a001c4b1401b8036007600e81b111b9007600e895d013601ac1d9804313f2029a00ec04304fe25540d888dd004201ba00bc0250a3a255c017801712ba0a0413982c90462237413f895b1262007c4b3896b078e05c400e4017804a0a9c00b83c2804b004c042401d80b208dc002811900e213bc29c821904d602c405a832f12c60bac16a401b80ca25aa00cc6090c1618142fb814d0bb9005e00b84c907e210ec0144017812e0394068401387fe005c00980bf01ce042c12f40178026002c108862d08d9004e1ff801b00be004c00b801909a2107424b83f10016007445f896b12ba009c4aa802301820f2401240278026006420e83ff0016125c268801b00be00744ae80170b1a255c013827b12b5009e45f80a1080e0174012c1ab1285006e00980170032134420e83f10016083420380c30062020a009c01909a2133c20e849700160ffc106858d00360094009823c804b005c1ee813303fa007619b822880370064005858d099e125c1ff805f08bd00661ff83f11382029400584070b0e0f04316807702420e8c00c80f1026a0a04213822905721024041400b80160eec00d845301c2164401d85648037002c1dd83ff01c203ba005c4c903a5001e05c81190121001600388cb12220014485800b00362454139890900b20f1c00e80c5049e22bc1b884ef0a7202c4012401d800a242c1398909122a244c00e8391019622ba00dc01b0017001c465800512162414005805b115e0264037891308360b2400388cb0016016c4578905000a242c13a890900b20dc427884e70132009c47a80f5008d002e4828915001600d448980ed00ca00dc457404988e60f0c0258076806b002c003828f000a242c05180f500ee0b241d284c90832022a005c905122a0e5400388cb014622bc04c800b08c5006e002827f1215001e002890b0506001c4828911122a0014485827712120f1c05188af047212244814007800a0a044854005800a241400388cb003609ec484401b800a24141278005120a006c012c2eb1219006e4888005120a006c51b8331058200d401283a3088a0ef2012c911121e0d9c13182a7004a034c23f8758806b244448783670036001448282a7041a16fc06288af01ee0704373401b800a24141538062800f001448282a700c6001c4578005018a2412003c005120a001c13c809b122a103c48880cf1205001e03582a712120a341f8805906e213c427380071226026c02182c911ea03d401685ba800f001448282a7076602f2002c005000e10444894007800e245402d88af000a101c05081b1035a232c47e8057059206dc47a4007881e001600288cb000e06ac47e4007803622bc02d8915072a0f241ef85710ada00d4489806d000e06d40db830711e900d602d891507920e5415383b30092108c0038033002e06d424083148037008c00d80c91229006e01a8005816622bc04d80051226009c03a8907003623f40d68915052a031c14982e311e9006e0ce81b5036e006c47a407581c6245408080b3115e001448980e3122a) (ReplayFast.packedGroup 4 0x27e41538005003200040058109002201540bb801d0082007c001841f039a04da00fc109015601ec182836d0aba146c00f8067025204140be401f839a1924066804501d605b4460401d800e0acc4fc401b815e001a00cc605042e1b9a005c07b0016001a007c5f70c0a104c2f94005800e0b5c03d4001800e01ec16b8007000a000400e80b6800b001c000801f0636003c06b807b002a0c141ff800500320294321400580f6001c0028585007a006c08780d48033006436c86eb0dda1b9c0b386d2803f001c03d802103da02240bc804d0b21006600c81cd003e1cb2010c0890002001c03d8015060a001c03d83ff007e10a40b5859113b600640cd817b039a007e348871107ee1cca00ac3ff0c5a005a000c01f0002005407b401f800e01ec1ff80130289000603d80070016004c00f802103da000c0008511039a01fa000c58b000100860158006803f002c36c87310e5a007c0158708803f004c0ee81f50b16000c23d8001822a000450c817f0441001e068801f004217940e586c3040a05bc03c84c702c6001c06e4021803e074405482050be605bc26381630c0a182c2ee80dd0336023c162401f803e1cbc37480a9040a1c74010858f098e1d940b781630ebe28c41b986a28043181c00f872f0dd202a4102871d033605bc26381630ebe)) (q (ReplayFast.packedGroup 2 0x1ec000856503360684002800301da27e415385270011000e003807b0002000a004c2d700e5001603d800700020ffc00b8003802628dc04480088003001c03d800b000200540434001801618b4242800500320004003800b021201ec4fc82a70036000c2fb86090ba203cc18b85dd020a003a001c01b000e) (ReplayFast.packedGroup 0 0x340038121000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14886 : (runProg 6 (evenMask 217) (s14886,get4 s14886 0) p14886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h110 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s14886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6256,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1447,(R u127 Z2847 127),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z6618,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,(R u102 Z1963 102),(R u127 Z3166 127),Z5096⟩,⟨⟨(R u79 Z645 79),(R (R (R Z7096 u74 74) u89 89) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2240,Z3420,(R (R Z5470 u36 36) u100 100)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z7798,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u49 Z2524 49),Z3858,Z5942⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6408 u89 89) u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u127 (R u79 Z1598 79) 127),(R Z2907 u88 88),Z4914⟩,⟨⟨(R u24 Z372 24),(R Z6692 u110 110),(R u24 Z372 24),(R u24 Z372 24)⟩,Z2027,(R u127 Z3254 127),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z7158 u74 74),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2284,Z3595,Z5704⟩,⟨(R u86 Z1051 86),(R u113 Z2622 113),(R (R Z4152 u36 36) u100 100),Z5998⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6482 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u122 Z3003 122),Z4980⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6825 u92 92) u110 110),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z2083,(R u63 Z3274 63),(R Z5209 u84 84)⟩,⟨⟨(R u79 Z752 79),(R Z7427 u92 92),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2351,Z3661,(R (R Z5763 u36 36) u100 100)⟩,⟨(R u24 Z1187 24),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R Z4588 u36 36) u100 100),Z6070⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6558,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1817,Z3091,Z5037⟩,⟨⟨(R u79 Z557 79),(R Z6979 u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2145,Z3326,(R (R (R Z5269 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z786 79),(R Z7671 u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3762,(R (R Z5784 u36 36) u100 100)⟩,⟨Z1366,(R (R Z2777 u22 22) u38 38),(R Z4769 u84 84),(R Z6136 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6272,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1495 u89 89) u94 94),Z2870,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z328 79),Z6636,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R u102 Z1972 102) u110 110),Z3197,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u79 Z657 79),(R (R Z7110 u74 74) u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2246,Z3462,(R (R Z5598 u36 36) u100 100)⟩,⟨⟨(R Z969 u81 81),(R Z7808 u110 110),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u113 Z2534 113),Z3868,Z5966⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6428 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1629,(R Z2911 u88 88),Z4920⟩,⟨⟨(R Z400 u88 88),(R Z6719 u92 92),(R Z400 u88 88),(R Z400 u88 88)⟩,Z2038,(R u127 Z3258 127),Z5173⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R (R Z7332 u92 92) u94 94),(R (R (R Z723 u74 74) u94 94) u110 110),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,Z2291,Z3618,(R (R Z5711 u36 36) u100 100)⟩,⟨(R Z1075 u81 81),(R u113 Z2633 113),(R Z4212 u84 84),(R Z6014 u110 110)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6506 u94 94),(R Z165 u36 36),(R Z165 u36 36)⟩,(R (R Z1735 u36 36) u38 38),(R u122 (R Z3012 u114 114) 122),(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R Z484 u26 26),(R Z6885 u74 74),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2110,(R u127 Z3295 127),(R Z5236 u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R Z7608 u89 89) u110 110),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2358,Z3668,(R (R Z5769 u36 36) u100 100)⟩,⟨(R u24 Z1191 24),(R u49 Z2707 49),Z4712,(R Z6088 u110 110)⟩⟩,⟨⟨⟨Z244,Z6574,Z244,Z244⟩,(R Z1894 u38 38),(R u122 Z3099 122),Z5046⟩,⟨⟨Z581,Z7011,Z581,Z581⟩,(R u122 Z2165 122),Z3355,(R (R (R Z5274 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z791 79),(R Z7679 u92 92),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2477,Z3774,Z5825⟩,⟨(R Z1392 u92 92),(R u86 Z2783 86),(R Z4781 u84 84),(R Z6152 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6310,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1504,(R u24 Z2878 24),Z4892⟩,⟨⟨(R u79 Z340 79),Z6644,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R u102 Z1976 102) u110 110),(R u63 Z3238 63),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z669,(R (R (R Z7114 u74 74) u92 92) u110 110),Z669,Z669⟩,Z2254,Z3517,(R (R Z5653 u36 36) u100 100)⟩,⟨⟨Z980,Z7824,Z980,Z980⟩,(R u49 Z2542 49),Z3880,(R Z5982 u92 92)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6444 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1656 u88 88) u94 94),(R u122 (R u113 Z2943 113) 122),(R Z4926 u84 84)⟩,⟨⟨(R Z404 u88 88),(R Z6767 u92 92),(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R Z2053 u36 36) u38 38),(R u127 Z3262 127),Z5179⟩,⟨⟨(R u79 Z744 79),(R Z7338 u92 92),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2300,Z3635,(R (R Z5715 u36 36) u100 100)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2645,(R Z4248 u84 84),(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z6528 u94 94),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,Z1765,(R u127 Z3050 127),(R (R Z5013 u36 36) u100 100)⟩,⟨⟨(R u79 Z539 79),Z6927,(R u79 Z539 79),(R u79 Z539 79)⟩,Z2122,(R u127 Z3299 127),(R Z5247 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z7639 u92 92) u94 94) u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2367,Z3703,(R (R Z5775 u36 36) u100 100)⟩,⟨(R u24 Z1201 24),(R u113 Z2738 113),(R (R Z4741 u36 36) u100 100),(R Z6106 u74 74)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z6590,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z1923,(R u122 Z3109 122),(R Z5058 u84 84)⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R Z7027 u110 110),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z2189,Z3373,(R Z5307 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7705 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2502 u110 110),Z3810,Z5849⟩,⟨Z1401,(R u102 (R u86 Z2795 86) 102),Z4838,(R Z6164 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6338,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u63 (R u15 Z1569 15) 63),Z2891,(R Z4904 u84 84)⟩,⟨⟨(R u24 Z365 24),Z6664,(R u24 Z365 24),(R u24 Z365 24)⟩,Z1989,(R u127 Z3250 127),Z5146⟩,⟨⟨Z689,(R Z7146 u74 74),Z689,Z689⟩,Z2271,Z3560,Z5661⟩,⟨Z990,(R u49 Z2597 49),(R Z4056 u84 84),Z5990⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6460 u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u122 Z2994 122),(R Z4936 u84 84)⟩,⟨⟨(R u1 Z415 1),(R Z6819 u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u102 Z2070 102),(R u63 Z3268 63),Z5186⟩,⟨⟨(R u79 Z748 79),(R (R Z7349 u94 94) u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2343 u110 110),Z3642,Z5749⟩,⟨(R Z1176 u88 88),(R Z2671 u36 36),(R (R Z4516 u36 36) u100 100),(R Z6052 u89 89)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6542,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1812 u100 100),(R u127 Z3061 127),(R (R Z5017 u36 36) u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z6973 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2136,Z3318,(R (R (R Z5258 u36 36) u84 84) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z7656 u92 92) u110 110),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3756,(R (R Z5779 u36 36) u100 100)⟩,⟨(R Z1259 u26 26),(R u113 Z2745 113),(R Z4751 u84 84),(R (R Z6124 u74 74) u92 92)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z6604,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u102 Z1956 102),(R u63 Z3128 63),(R Z5070 u84 84)⟩,⟨⟨(R Z616 u92 92),(R Z7062 u74 74),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2204,Z3412,(R (R Z5454 u36 36) u100 100)⟩,⟨⟨Z940,(R Z7713 u94 94),Z940,Z940⟩,(R u49 Z2510 49),Z3823,Z5863⟩,⟨Z1411,(R u127 Z2834 127),Z4853,(R Z6244 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6260,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1452,(R u127 Z2850 127),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z6620,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,(R u102 Z1966 102),Z3175,Z5099⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7107 u74 74) u92 92) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2241,Z3434,Z5495⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z7803,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u113 Z2530 113),Z3860,Z5954⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6410 u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u127 (R u79 Z1599 79) 127),(R Z2908 u88 88),Z4916⟩,⟨⟨Z386,(R Z6696 u110 110),Z386,Z386⟩,Z2028,(R u127 Z3255 127),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z7161 u74 74),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z2287,Z3596,Z5706⟩,⟨(R u86 Z1052 86),(R u113 Z2623 113),Z4172,Z6002⟩⟩,⟨⟨⟨Z141,(R Z6484 u92 92),Z141,Z141⟩,Z1712,(R u122 (R u90 Z3004 90) 122),(R (R Z4981 u36 36) u100 100)⟩,⟨⟨Z481,(R Z6826 u92 92),Z481,Z481⟩,Z2105,(R u127 Z3292 127),(R (R (R Z5212 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z753 79),(R Z7429 u92 92),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2352,Z3663,(R (R Z5764 u36 36) u100 100)⟩,⟨(R u24 Z1188 24),(R (R (R Z2699 u84 84) u100 100) u114 114),Z4636,Z6074⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6560,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1871,(R Z3092 u58 58),Z5038⟩,⟨⟨Z565,(R Z6987 u94 94),Z565,Z565⟩,Z2151,Z3327,(R (R (R Z5270 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z787 79),(R Z7673 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3763,(R (R Z5785 u36 36) u100 100)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z2778 u22 22) u38 38),(R Z4773 u84 84),(R Z6140 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6276,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1496 u89 89) u94 94),Z2871,(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u79 Z331 79),(R Z6638 u110 110),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u102 Z1973 102),(R Z3200 u58 58),Z5134⟩,⟨⟨(R u79 Z658 79),(R (R Z7111 u74 74) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2248,Z3465,Z5606⟩,⟨⟨(R u24 Z975 24),Z7810,(R u24 Z975 24),(R u24 Z975 24)⟩,(R u113 Z2535 113),Z3873,Z5968⟩⟩,⟨⟨⟨Z88,(R (R Z6436 u89 89) u110 110),Z88,Z88⟩,(R (R (R Z1653 u88 88) u92 92) u94 94),(R u49 Z2929 49),(R Z4922 u84 84)⟩,⟨⟨Z401,Z6726,Z401,Z401⟩,Z2039,(R u127 Z3259 127),Z5174⟩,⟨⟨(R u15 Z741 15),(R Z7333 u92 92),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2293 u100 100),Z3620,(R (R Z5712 u36 36) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u113 Z2634 113),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z6016 u110 110)⟩⟩,⟨⟨⟨Z172,(R Z6512 u94 94),Z172,Z172⟩,(R Z1736 u36 36),(R u63 Z3024 63),Z5008⟩,⟨⟨(R Z485 u26 26),(R (R Z6889 u74 74) u92 92),(R Z485 u26 26),(R Z485 u26 26)⟩,Z2112,(R u127 Z3296 127),(R (R (R Z5237 u36 36) u84 84) u100 100)⟩,⟨⟨(R u15 Z759 15),(R Z7613 u89 89),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2360,Z3690,(R (R Z5770 u36 36) u100 100)⟩,⟨(R u24 Z1192 24),(R u49 Z2719 49),Z4728,Z6090⟩⟩,⟨⟨⟨Z247,Z6580,Z247,Z247⟩,(R Z1896 u38 38),(R u122 Z3100 122),Z5047⟩,⟨⟨Z590,(R Z7012 u110 110),Z590,Z590⟩,(R u122 Z2170 122),Z3357,(R (R (R Z5275 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z7680 u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2478,Z3793,Z5843⟩,⟨(R Z1393 u89 89),(R u102 (R u86 Z2789 86) 102),(R Z4782 u84 84),(R (R Z6156 u74 74) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6314,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1510,Z2880,Z4894⟩,⟨⟨(R u79 Z343 79),Z6646,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1977,(R u63 Z3247 63),Z5140⟩,⟨⟨Z671,(R (R Z7115 u74 74) u92 92),Z671,Z671⟩,Z2255,Z3524,Z5655⟩,⟨⟨(R u24 Z987 24),Z7825,(R u24 Z987 24),(R u24 Z987 24)⟩,(R u49 Z2544 49),Z3881,(R Z5984 u92 92)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6452 u92 92) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u122 (R u113 Z2946 113) 122),(R (R (R Z4927 u36 36) u84 84) u100 100)⟩,⟨⟨(R Z405 u88 88),Z6776,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u102 Z2059 102),(R u127 Z3263 127),Z5182⟩,⟨⟨(R u79 Z745 79),(R (R Z7339 u92 92) u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2317,Z3637,(R (R Z5716 u36 36) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z2647,(R Z4252 u84 84),(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z6534,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,Z1783,(R u127 Z3051 127),(R (R Z5014 u36 36) u100 100)⟩,⟨⟨(R u79 Z543 79),(R Z6928 u110 110),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2130,(R u127 Z3300 127),(R (R (R Z5248 u36 36) u84 84) u100 100)⟩,⟨⟨(R u15 Z763 15),(R (R Z7640 u92 92) u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2369 u38 38),Z3706,(R (R Z5776 u36 36) u100 100)⟩,⟨(R u24 Z1202 24),(R u113 Z2739 113),Z4745,(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z6592,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u102 Z1951 102),(R u122 Z3111 122),(R Z5061 u84 84)⟩,⟨⟨(R Z613 u74 74),Z7029,(R Z613 u74 74),(R Z613 u74 74)⟩,Z2191,Z3375,(R Z5311 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7706 u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2503 u110 110),Z3811,Z5853⟩,⟨Z1402,(R u102 (R u86 Z2799 86) 102),(R (R Z4839 u36 36) u100 100),Z6234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6340,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u63 (R u15 Z1572 15) 63),Z2897,Z4909⟩,⟨⟨Z366,Z6668,Z366,Z366⟩,Z1990,(R u127 Z3251 127),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z690,(R Z7147 u74 74),Z690,Z690⟩,Z2272,Z3575,(R (R Z5668 u36 36) u100 100)⟩,⟨Z1023,(R u49 Z2598 49),Z4080,Z5992⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6472 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u122 (R u90 Z2995 90) 122),Z4955⟩,⟨⟨(R u1 Z426 1),(R Z6821 u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u102 Z2071 102),(R u63 Z3270 63),Z5189⟩,⟨⟨(R u79 Z749 79),(R Z7350 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2344 u110 110),Z3644,Z5751⟩,⟨(R Z1177 u88 88),Z2678,Z4548,(R Z6056 u92 92)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6548,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1813 u100 100),(R u127 Z3062 127),(R (R Z5018 u36 36) u100 100)⟩,⟨⟨(R u79 Z551 79),(R Z6975 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2137,Z3319,(R Z5265 u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z7662 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3759,(R (R Z5781 u36 36) u100 100)⟩,⟨(R Z1260 u26 26),Z2753,Z4757,(R (R Z6128 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z6608,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,(R u102 Z1957 102),(R u127 Z3154 127),(R Z5071 u84 84)⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R (R Z7064 u74 74) u110 110),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,Z2236,Z3413,Z5458⟩,⟨⟨Z960,(R (R Z7714 u94 94) u110 110),Z960,Z960⟩,(R u49 Z2511 49),Z3829,Z5865⟩,⟨Z1412,(R u127 Z2837 127),Z4855,(R Z6246 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6264,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1471,(R u127 Z2852 127),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u15 Z315 15),Z6622,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u102 Z1969 102),Z3177,Z5101⟩,⟨⟨(R u79 Z647 79),(R (R Z7108 u74 74) u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2242,Z3452,Z5499⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7804 u110 110),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u113 Z2531 113),Z3861,Z5956⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6416 u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1606,(R Z2909 u88 88),Z4917⟩,⟨⟨Z392,Z6702,Z392,Z392⟩,Z2029,(R u127 Z3256 127),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R Z7165 u74 74),(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,(R Z2289 u100 100),Z3613,Z5707⟩,⟨(R u86 Z1053 86),(R u113 Z2624 113),Z4176,Z6008⟩⟩,⟨⟨⟨Z158,(R Z6494 u94 94),Z158,Z158⟩,(R (R Z1733 u36 36) u38 38),(R u122 (R u90 Z3007 90) 122),Z4989⟩,⟨⟨(R Z482 u26 26),(R Z6827 u92 92),(R Z482 u26 26),(R Z482 u26 26)⟩,Z2107,(R u127 Z3293 127),(R Z5218 u84 84)⟩,⟨⟨(R u79 Z754 79),(R (R Z7430 u92 92) u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2354,Z3665,(R (R Z5765 u36 36) u100 100)⟩,⟨(R u24 Z1189 24),Z2700,Z4640,Z6080⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6562,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1886,Z3096,Z5042⟩,⟨⟨Z579,Z7001,Z579,Z579⟩,Z2154,Z3351,(R (R (R Z5271 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z789 79),(R (R Z7674 u92 92) u110 110),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2454,Z3764,(R (R Z5787 u36 36) u100 100)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z2779 u22 22) u38 38),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z6144 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6280 u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1497 u94 94),(R u24 Z2872 24),Z4880⟩,⟨⟨(R u79 Z334 79),(R Z6640 u110 110),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u102 Z1974 102) u110 110),Z3201,Z5135⟩,⟨⟨(R u79 Z659 79),(R (R Z7112 u74 74) u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2249,Z3498,Z5607⟩,⟨⟨(R u24 Z976 24),Z7818,(R u24 Z976 24),(R u24 Z976 24)⟩,(R u113 Z2537 113),Z3874,Z5970⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6438 u89 89),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1654 u88 88) u92 92) u94 94),(R u49 Z2932 49),(R Z4924 u84 84)⟩,⟨⟨(R Z402 u88 88),(R Z6732 u74 74),(R Z402 u88 88),(R Z402 u88 88)⟩,Z2040,(R u127 Z3260 127),Z5177⟩,⟨⟨(R u79 Z742 79),(R Z7335 u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2294 u100 100),Z3632,(R (R Z5713 u36 36) u100 100)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u113 Z2635 113),(R Z4240 u84 84),Z6018⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z6520 u94 94) u110 110),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R Z1737 u38 38),(R u63 Z3025 63),Z5009⟩,⟨⟨(R u15 Z518 15),(R Z6896 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2113,(R u127 Z3297 127),(R Z5244 u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R Z7636 u92 92) u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2361,Z3691,(R (R Z5772 u36 36) u100 100)⟩,⟨(R u24 Z1199 24),(R u113 Z2732 113),(R Z4734 u84 84),Z6092⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z6584,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R u102 Z1905 102),Z3105,Z5050⟩,⟨⟨Z600,Z7017,Z600,Z600⟩,(R u122 Z2176 122),Z3359,(R (R (R Z5276 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z793 79),(R (R Z7682 u92 92) u110 110),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2479,Z3794,Z5846⟩,⟨Z1399,(R u102 Z2793 102),(R Z4783 u84 84),(R Z6158 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6322,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1516,Z2886,Z4899⟩,⟨⟨(R u79 Z344 79),Z6656,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1978,(R u127 Z3248 127),Z5144⟩,⟨⟨Z684,(R (R Z7116 u74 74) u92 92),Z684,Z684⟩,Z2258,Z3546,Z5659⟩,⟨⟨(R u24 Z988 24),Z7846,(R u24 Z988 24),(R u24 Z988 24)⟩,(R u49 Z2547 49),Z3885,(R Z5986 u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6454 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2952 113),(R Z4934 u84 84)⟩,⟨⟨Z406,(R Z6781 u92 92),Z406,Z406⟩,(R u102 Z2060 102),(R u63 Z3266 63),Z5183⟩,⟨⟨(R u79 Z746 79),(R Z7340 u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2341,Z3639,Z5731⟩,⟨Z1129,Z2665,(R (R Z4332 u36 36) u100 100),Z6038⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z6536,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,(R Z1788 u36 36),(R u127 Z3056 127),(R (R Z5015 u36 36) u100 100)⟩,⟨⟨(R u79 Z544 79),(R Z6966 u89 89),(R u79 Z544 79),(R u79 Z544 79)⟩,Z2134,Z3316,(R Z5255 u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z7647 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2370 u38 38),Z3735,(R (R Z5777 u36 36) u100 100)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R u113 Z2743 113),Z4747,(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z6594,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u102 Z1953 102),Z3114,(R Z5062 u84 84)⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z7056 u74 74) u92 92),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z2198,Z3376,Z5443⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7707 u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2504 u110 110),Z3813,Z5856⟩,⟨Z1403,Z2806,Z4846,Z6236⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z6342,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u127 (R u79 Z1589 79) 127),Z2902,Z4910⟩,⟨⟨(R u24 Z369 24),(R Z6676 u110 110),(R u24 Z369 24),(R u24 Z369 24)⟩,Z2024,(R u127 Z3252 127),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨Z691,(R (R Z7148 u74 74) u110 110),Z691,Z691⟩,Z2278,Z3589,(R (R Z5669 u36 36) u100 100)⟩,⟨(R Z1046 u22 22),(R u49 Z2610 49),(R (R Z4081 u36 36) u100 100),Z5994⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6476 u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u122 (R u90 Z2998 90) 122),Z4963⟩,⟨⟨(R u65 Z447 65),(R Z6822 u92 92),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u102 Z2072 102),(R u63 Z3271 63),Z5191⟩,⟨⟨(R u79 Z750 79),(R Z7379 u110 110),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2345 u110 110),Z3645,Z5752⟩,⟨(R Z1179 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z4580 u36 36) u100 100),Z6062⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6552,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1814 u100 100),(R u127 Z3063 127),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z6977 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2140,Z3320,(R Z5266 u84 84)⟩,⟨⟨(R u15 Z768 15),(R Z7668 u92 92),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u127 (R u79 Z2437 79) 127),Z3760,(R (R Z5782 u36 36) u100 100)⟩,⟨Z1341,(R Z2774 u38 38),(R (R Z4758 u36 36) u100 100),(R Z6130 u74 74)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z6612,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u102 Z1960 102),(R u127 Z3162 127),(R Z5072 u84 84)⟩,⟨⟨(R u15 Z621 15),(R (R Z7070 u74 74) u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2237,Z3415,Z5463⟩,⟨⟨Z961,(R Z7772 u110 110),Z961,Z961⟩,(R u49 Z2514 49),Z3830,Z5890⟩,⟨Z1413,(R u127 Z2840 127),Z4857,(R Z6248 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6268,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1494 u89 89) u94 94),Z2859,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u15 Z318 15),Z6632,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R u102 Z1971 102) u110 110),Z3191,Z5125⟩,⟨⟨(R u79 Z656 79),(R (R Z7109 u74 74) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2243,Z3456,Z5507⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7806,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u113 Z2532 113),Z3866,(R Z5958 u74 74)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6422 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u24 Z1617 24),(R Z2910 u88 88),Z4919⟩,⟨⟨Z397,Z6704,Z397,Z397⟩,Z2030,(R u127 Z3257 127),Z5167⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R (R Z7328 u89 89) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,(R Z2290 u100 100),Z3615,(R (R Z5710 u36 36) u100 100)⟩,⟨(R u86 Z1057 86),(R u113 Z2632 113),(R Z4208 u84 84),Z6012⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6500 u94 94),(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1734 u36 36) u38 38),(R u122 (R u90 Z3010 90) 122),Z4991⟩,⟨⟨(R Z483 u26 26),Z6864,(R Z483 u26 26),(R Z483 u26 26)⟩,Z2108,(R u127 Z3294 127),(R Z5221 u84 84)⟩,⟨⟨(R u79 Z755 79),(R (R Z7580 u89 89) u94 94),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2355,Z3666,(R (R Z5768 u36 36) u100 100)⟩,⟨(R u24 Z1190 24),(R u49 Z2706 49),Z4696,Z6084⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6570,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1892 u38 38),(R Z3097 u58 58),Z5043⟩,⟨⟨Z580,Z7010,Z580,Z580⟩,Z2164,Z3352,(R (R (R Z5273 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z790 79),(R (R Z7678 u92 92) u110 110),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2465,Z3765,(R (R Z5788 u36 36) u100 100)⟩,⟨(R (R Z1390 u89 89) u92 92),(R u102 Z2782 102),(R Z4780 u84 84),(R Z6148 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6288,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1503,(R u24 Z2875 24),Z4890⟩,⟨⟨(R u79 Z335 79),Z6642,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R u102 Z1975 102) u110 110),(R (R Z3227 u94 94) u110 110),Z5136⟩,⟨⟨(R u79 Z660 79),(R (R Z7113 u74 74) u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2252,Z3505,(R (R Z5615 u36 36) u100 100)⟩,⟨⟨(R u24 Z977 24),(R Z7823 u110 110),(R u24 Z977 24),(R u24 Z977 24)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3875,(R Z5978 u89 89)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6440 u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1655 u92 92) u94 94),(R u122 (R u113 Z2940 113) 122),(R Z4925 u84 84)⟩,⟨⟨(R Z403 u88 88),(R (R Z6736 u74 74) u92 92),(R Z403 u88 88),(R Z403 u88 88)⟩,Z2050,(R u127 Z3261 127),Z5178⟩,⟨⟨(R u79 Z743 79),(R Z7336 u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2295,Z3633,(R (R Z5714 u36 36) u100 100)⟩,⟨(R u86 Z1112 86),(R u113 Z2636 113),(R Z4244 u84 84),Z6022⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z6522 u94 94),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R (R (R Z1762 u66 66) u100 100) u114 114),(R u127 Z3049 127),Z5010⟩,⟨⟨(R u15 Z519 15),(R Z6920 u92 92),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2115,(R u127 Z3298 127),(R Z5245 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z7638 u92 92) u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2364,Z3697,(R (R Z5774 u36 36) u100 100)⟩,⟨(R u24 Z1200 24),(R u113 Z2733 113),Z4740,Z6094⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z6588 u110 110),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R u102 Z1906 102),(R u122 Z3108 122),Z5053⟩,⟨⟨Z609,Z7025,Z609,Z609⟩,(R (R Z2184 u74 74) u110 110),Z3372,(R Z5300 u84 84)⟩,⟨⟨(R u79 Z794 79),(R Z7697 u94 94),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2501 u110 110),Z3799,Z5847⟩,⟨Z1400,(R u86 Z2794 86),(R (R Z4803 u36 36) u100 100),(R Z6160 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6336 u110 110),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u63 (R u15 Z1563 15) 63),Z2888,Z4902⟩,⟨⟨(R u79 Z346 79),(R Z6660 u110 110),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1980,(R u127 Z3249 127),Z5145⟩,⟨⟨Z688,(R Z7137 u74 74),Z688,Z688⟩,Z2261,Z3553,Z5660⟩,⟨(R u24 Z989 24),Z2594,(R (R Z4012 u36 36) u100 100),(R Z5988 u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6456 u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2955 113),(R Z4935 u84 84)⟩,⟨⟨(R u1 Z414 1),(R (R Z6818 u92 92) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2066,(R u63 Z3267 63),Z5185⟩,⟨⟨(R u79 Z747 79),(R Z7341 u92 92),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2342 u110 110),Z3641,Z5748⟩,⟨(R u24 Z1130 24),(R Z2670 u36 36),Z4504,Z6040⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6538,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1789 u36 36),(R u127 Z3057 127),(R (R Z5016 u36 36) u100 100)⟩,⟨⟨(R u79 Z545 79),(R Z6972 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,Z2135,Z3317,(R Z5257 u84 84)⟩,⟨⟨(R u15 Z765 15),(R Z7655 u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2401,Z3746,(R (R Z5778 u36 36) u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R u113 Z2744 113),Z4749,(R (R Z6120 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z6596,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u102 Z1954 102),(R Z3122 u92 92),(R (R (R Z5063 u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R Z7061 u74 74),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z2203,Z3380,Z5451⟩,⟨⟨Z917,(R Z7712 u94 94),Z917,Z917⟩,(R u49 Z2509 49),Z3817,Z5859⟩,⟨Z1404,(R u63 Z2814 63),(R (R Z4849 u36 36) u100 100),(R Z6242 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6344,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u127 (R u79 Z1595 79) 127),Z2906,(R (R Z4911 u36 36) u100 100)⟩,⟨⟨(R u24 Z370 24),Z6680,(R u24 Z370 24),(R u24 Z370 24)⟩,Z2025,(R u127 Z3253 127),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨Z695,(R Z7153 u74 74),Z695,Z695⟩,Z2281,Z3591,(R (R Z5671 u36 36) u100 100)⟩,⟨(R Z1048 u22 22),(R u113 Z2621 113),Z4116,Z5996⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6480 u92 92) u110 110),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u122 (R u90 Z3001 90) 122),Z4979⟩,⟨⟨(R u65 Z450 65),(R Z6824 u92 92),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z2081 u100 100),(R u63 Z3272 63),Z5192⟩,⟨⟨(R u79 Z751 79),Z7389,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2349,Z3649,(R (R Z5762 u36 36) u100 100)⟩,⟨(R Z1180 u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R Z4584 u36 36) u100 100),Z6066⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6556 u110 110),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1815 u100 100),Z3071,(R (R Z5020 u36 36) u100 100)⟩,⟨⟨(R u79 Z556 79),(R (R Z6978 u92 92) u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2141,Z3324,(R Z5267 u84 84)⟩,⟨⟨(R u79 Z785 79),(R (R Z7669 u92 92) u110 110),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3761,(R (R Z5783 u36 36) u100 100)⟩,⟨Z1343,(R (R Z2776 u22 22) u38 38),Z4765,(R Z6132 u74 74)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6616 u110 110),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u102 Z1962 102),(R u127 Z3164 127),Z5091⟩,⟨⟨(R u15 Z622 15),(R (R (R Z7095 u74 74) u89 89) u92 92),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2238,Z3417,(R (R Z5465 u36 36) u100 100)⟩,⟨⟨Z962,Z7774,Z962,Z962⟩,(R u49 Z2518 49),Z3854,Z5930⟩,⟨Z1414,(R u127 Z2841 127),(R (R Z4860 u36 36) u100 100),(R Z6250 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14886 ok14886)
