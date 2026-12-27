import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s21433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740897712635932) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 122609640210514) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061472918) (lf 972870984980430890) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224522429)) (node (node (lf 9887580933094851559428) (lf 105558753935404) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064487979) (lf 882803388063301640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 9002956971651933814852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178773)) (node (node (lf 12282159251) (lf 9298239979323086733370) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 7305649320498383061004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846250187) (lf 3408225)) (node (node (lf 1826967) (lf 9298240000213807661152) (lf 1826967) (lf 1826967)) (node (lf 7449731147) (lf 9002956945263654748180) (lf 7449731147) (lf 7449731147)) (lf 139104933028069) (lf 1117015863829921888))) (node (node (node (lf 1089541) (lf 9297978754052024352796) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 882782497342062600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 1098981670956531768) (lf 67626072694859) (lf 67626072694859)) (lf 2105595)) (node (node (lf 9731956875) (lf 138546787287084) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 882808885621522440) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1098987168515031110) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 10537361547) (lf 8855446067257749012544) (lf 10537361547) (lf 10537361547)) (node (lf 4765294601) (lf 1098955282677432332) (lf 4765294601) (lf 4765294601)) (lf 16980517101) (lf 3228021)) (node (node (lf 15100813457) (lf 118753631862792) (lf 15100813457) (lf 15100813457)) (node (lf 925793) (lf 882795691481956388) (lf 925793) (lf 925793)) (lf 16577781943) (lf 864770297587662864))) (node (node (node (lf 13221798021) (lf 8855364982673246896156) (lf 13221798021) (lf 13221798021)) (node (lf 16308953267) (lf 909808493555515400) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 129749620686904) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 1812111379) (lf 864786791604420654) (lf 1812111379) (lf 1812111379)) (node (lf 16980091067) (lf 1098986069003108360) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 1099008059235991656) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 85835946946058649289785356) (lf 8855446074954330406990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 972854492306014220) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3441021)) (node (node (lf 1351813) (lf 122606553202724) (lf 1351813) (lf 1351813)) (node (lf 8929206034056095482002) (lf 891802893152731172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140754200477940) (lf 7600923328666862616592))) (node (node (node (lf 5033271307) (lf 864786790262095916) (lf 5033271307) (lf 5033271307)) (node (lf 134153036513444) (lf 1098968476816801800) (lf 134153036513444) (lf 134153036513444)) (node (lf 1826911) (lf 990895279094595644) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 1243039678521843730) (lf 1008906378532257846) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 96718788228421268288241696) (lf 118754235842568) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121032807) (lf 3244363)) (node (node (lf 778273) (lf 1117024657037197396) (lf 778273) (lf 778273)) (node (lf 15906463941) (lf 7231925398996240449556) (lf 15906463941) (lf 15906463941)) (lf 16577880243) (lf 95663149137955)) (node (node (lf 90068884532266470469812234) (lf 122608163815484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610133) (lf 8707745999584586399782) (lf 64327403610133) (lf 64327403610133)) (lf 9298289549712696230074) (lf 1116971880478834704)))) (node (node (node (node (lf 90119) (lf 963856087935975452) (lf 90119) (lf 90119)) (node (lf 11068532865973856010252) (lf 122610311299164) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510288983) (lf 1062942977796407338) (lf 6510288983) (lf 6510288983)) (lf 139104127525053)) (node (node (lf 9887652997286160605188) (lf 1080969471201902636) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103916399648923) (lf 990889780730806280) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 9002983993249698086980) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 14429905047) (lf 8855365002464456196160) (lf 14429905047) (lf 14429905047)) (node (lf 56630687883271) (lf 8707601870102859120652) (lf 56630687883271) (lf 56630687883271)) (lf 1941613) (lf 3309923)) (node (node (lf 2214830097) (lf 120959097626716) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 9003001981259928535060) (lf 131405532684431) (lf 131405532684431)) (lf 1135043461982863588) (lf 702640709660016656))) (node (node (node (lf 4630585349) (lf 8855274910680699322396) (lf 4630585349) (lf 4630585349)) (node (lf 12953444497) (lf 990868890009567240) (lf 12953444497) (lf 12953444497)) (node (lf 120410684874907) (lf 1062957271447273528) (lf 120410684874907) (lf 120410684874907)) (lf 2105535)) (node (node (lf 13892706443) (lf 1135024762163740716) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 972880879511109640) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 8117540285406610391122) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 14698111123) (lf 963883575726997582) (lf 14698111123) (lf 14698111123)) (node (lf 5973270537) (lf 846753702739410956) (lf 5973270537) (lf 5973270537)) (lf 7584210991) (lf 3252619)) (node (node (lf 352291) (lf 6980100104) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 7231970443788607258660) (lf 1728595) (lf 1728595)) (lf 66528440393785) (lf 1080943082922672144))) (node (node (node (lf 4764852231) (lf 1080949679992766492) (lf 4764852231) (lf 4764852231)) (node (lf 8929061901273685835922) (lf 1098959680723648520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 7748515319844572790844) (lf 68725718556701) (lf 68725718556701)) (lf 8658034801)) (node (node (lf 10134659219) (lf 1008901980485746734) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 990900775847247880) (lf 16980091037) (lf 16980091037)) (lf 16443547813) (lf 3375425)) (node (node (lf 103914386186381) (lf 9298239990318203011150) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328519691862294538) (lf 8707854071681992327180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17248952557) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 91266445205542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972369429) (lf 8117540260117842952228) (lf 48933972369429) (lf 48933972369429)) (lf 2056315) (lf 9150449830861283524624))) (node (node (node (lf 10403029131) (lf 927841584031383596) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 801734195516096520) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 1098981670956892220) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 10537312403) (lf 8855446061760190873654) (lf 10537312403) (lf 10537312403)) (node (lf 17248559293) (lf 1098999263142838280) (lf 17248559293) (lf 17248559293)) (lf 1925227) (lf 3162451)) (node (node (lf 86441664369572614215221262) (lf 8855419057754612645974) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463885) (lf 846758100785922068) (lf 15906463885) (lf 15906463885)) (lf 9224480056519836713138) (lf 123156241842260)) (node (node (lf 837765199679471754) (lf 972885278027612228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135043605) (lf 93465468141610) (lf 64327135043605) (lf 64327135043605)) (lf 68727329235005) (lf 8855401004873196158992)))) (node (node (node (node (lf 1106053) (lf 1116978477548273692) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 134155384815720) (lf 11745452175) (lf 11745452175)) (node (lf 8120967257) (lf 8707746006181656166450) (lf 8120967257) (lf 8120967257)) (lf 9445872513899808129212)) (node (node (lf 86321394720901) (lf 1008919572671741996) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816351084699) (lf 108856349229064) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1098986069003403332) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 118757994446996) (lf 1080969471202066496) (lf 118757994446996) (lf 118757994446996)) (node (lf 127008023044231) (lf 7305676342096147333132) (lf 127008023044231) (lf 127008023044231)) (lf 13429788193594314407980) (lf 3244397)) (node (node (lf 6510092321) (lf 105015977410568) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 7231889378995314442276) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7986667575) (lf 702640712344371216))) (node (node (node (lf 2483200005) (lf 864776895999770652) (lf 2483200005) (lf 2483200005)) (node (lf 131954281660560) (lf 738671705165299720) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029609626) (lf 111057654333496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056383)) (node (node (lf 7600842263877932630150) (lf 1135026961187029036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738221912093) (lf 1098981670956531720) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 1062964968028962898) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 8043618171440365453450) (lf 1117005965339295822) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565257) (lf 882782499758440460) (lf 565257) (lf 565257)) (lf 16175194319) (lf 3449251)) (node (node (lf 1400995) (lf 882782499154460684) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 8707709969688055742500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 66528305946681) (lf 7895990169053459496976))) (node (node (node (lf 13355835527) (lf 8265105201110486532124) (lf 13355835527) (lf 13355835527)) (node (lf 12013838485) (lf 882795691481792520) (lf 12013838485) (lf 12013838485)) (node (lf 139103322218715) (lf 9002893916859104002108) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 12013723795) (lf 8265123225404600696878) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 945866977925742600) (lf 516151) (lf 516151)) (lf 7047274535) (lf 3506497)) (node (node (lf 121506572181645) (lf 1117010363385823316) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893197963) (lf 7231862348601457147924) (lf 13893197963) (lf 13893197963)) (lf 7852679219) (lf 927848735286345744)) (node (node (lf 12282290311) (lf 122606955855914) (lf 12282290311) (lf 12282290311)) (node (lf 64327135158341) (lf 990882084955062308) (lf 64327135158341) (lf 64327135158341)) (lf 16980599019) (lf 8265069165716397735952))) (node (node (node (lf 13624270987) (lf 1135007169977434156) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 891806189405683720) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 8707755023276515573828) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 1220741) (lf 9150449853951027707962) (lf 1220741) (lf 1220741)) (node (lf 581699) (lf 6051198665889813790732) (lf 581699) (lf 581699)) (lf 8255266891) (lf 3359067)) (node (node (lf 1564833) (lf 9150593984532266614870) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 882786897804951572) (lf 15906611341) (lf 15906611341)) (lf 13724936103172250681444) (lf 131954482479188)) (node (node (lf 8633913991695749628042) (lf 1062957271447494724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748167) (lf 846770195413827626) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700) (lf 9150566924451595370512)))) (node (node (node (node (lf 1138823) (lf 8855220867485170778140) (lf 1138823) (lf 1138823)) (node (lf 16040452239) (lf 765688905285599240) (lf 16040452239) (lf 16040452239)) (node (lf 16711950553) (lf 882808885621522488) (lf 16711950553) (lf 16711950553)) (lf 1007711)) (node (node (lf 702640716170477700) (lf 119852807913516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010609527555859234970) (lf 120952453529608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 945864780378947654) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 1269787) (lf 8265105220901695832128) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 801717706465624076) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177963) (lf 3285391)) (node (node (lf 15100813469) (lf 108864469516296) (lf 15100813469) (lf 15100813469)) (node (lf 647185) (lf 765702103586127908) (lf 647185) (lf 647185)) (lf 16712130743) (lf 9150287701274697891856))) (node (node (node (lf 11074117765) (lf 9298023790048298139676) (lf 11074117765) (lf 11074117765)) (node (lf 11289920813158002606098) (lf 81367618715656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 990910671452045368) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 9731956877) (lf 1117024657037197356) (lf 9731956877) (lf 9731956877)) (node (lf 12953559227) (lf 972885277557686280) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 1062968266563846232) (lf 7315693605) (lf 7315693605)) (lf 3277107)) (node (node (lf 18143888187405) (lf 8855401038958056620110) (lf 18143888187405) (lf 18143888187405)) (node (lf 860249) (lf 909804097522712588) (lf 860249) (lf 860249)) (lf 16040911055) (lf 3219847)) (node (node (lf 1315106069726666786) (lf 81370840555540) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1089990970954113218) (lf 882795693897973796) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 113643749955258445950812216) (lf 819734302656217104))) (node (node (node (lf 891803995751956615) (lf 9150593952646429409308) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16443220133) (lf 972867685371379720) (lf 16443220133) (lf 16443220133)) (node (lf 16980386013) (lf 945859282820808764) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 14161436819) (lf 927841584434233398) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 1098989367538040840) (lf 1564855) (lf 1564855)) (lf 16577781959) (lf 3293509)) (node (node (lf 8117288054694580748428) (lf 1135026961187029076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410416439435) (lf 7231871355800711905300) (lf 120410416439435) (lf 120410416439435)) (lf 16846332147) (lf 131952334995500)) (node (node (lf 1360036) (lf 6980100152) (lf 1360036) (lf 1360036)) (node (lf 64327672078421) (lf 1098968476817358884) (lf 64327672078421) (lf 64327672078421)) (lf 16846315707) (lf 963849490866536464))) (node (node (node (lf 7453250302387237781643) (lf 1080966172666970156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 93465468026888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345441441) (lf 7969939303522319876164) (lf 141302345441441) (lf 141302345441441)) (lf 3244301)) (node (node (lf 1237139) (lf 8265105217603160948794) (lf 1237139) (lf 1237139)) (node (lf 1630403) (lf 666609717644263436) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 3244381)) (node (node (lf 1564827) (lf 9150593986731289870426) (lf 1564827) (lf 1564827)) (node (lf 129757137682572) (lf 909808495569223700) (lf 129757137682572) (lf 129757137682572)) (lf 13724936103172250566740) (lf 1008926176385433690)) (node (node (lf 33538124898317) (lf 122608834904134) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211661586583) (lf 8707746001783609655338) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180221) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 90117) (lf 864776894657429532) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 118754235899992) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 8707836073776157229098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527069)) (node (node (lf 9887652990688889487364) (lf 963875879145439276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94905178124558541550665754) (lf 891810587452260360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564909216) (lf 8117540277710028996676) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227925)) (node (node (lf 14429642899) (lf 927847081992372288) (lf 14429642899) (lf 14429642899)) (node (lf 125357547602052) (lf 7969732107153134878732) (lf 125357547602052) (lf 125357547602052)) (lf 16846250155) (lf 3490145)) (node (node (lf 1564815) (lf 9298276037806919712880) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 8117540251321749930004) (lf 131405532717255) (lf 131405532717255)) (lf 16980582645) (lf 1135030262339436640))) (node (node (node (lf 872488965) (lf 7084387479601361141788) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 891789696731021320) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 945863679390810168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105591)) (node (node (lf 9731956871) (lf 1008923970718318636) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 891816085010481160) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 990902975675990090) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 12550643867) (lf 9298167925027583557696) (lf 12550643867) (lf 12550643867)) (node (lf 729159) (lf 7231970430594467725324) (lf 729159) (lf 729159)) (lf 16980484325) (lf 3277173)) (node (node (lf 15101075617) (lf 120952453586952) (lf 15101075617) (lf 15101075617)) (node (lf 794641) (lf 972867685371543588) (lf 794641) (lf 794641)) (lf 16577650871) (lf 927820693310373904))) (node (node (node (lf 882795696851353733) (lf 9298086840443081441308) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550824083) (lf 945837291111350280) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 134148204068920) (lf 68725987057749) (lf 68725987057749)) (lf 8658067569)) (node (node (lf 3422724115) (lf 8265006131814288850990) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 909835981346619400) (lf 12953559197) (lf 12953559197)) (lf 15906676933) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 9150593980134220103758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519692063694914) (lf 8707836057283482812428) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7584194665) (lf 3506557)) (node (node (lf 1876133) (lf 105014500982822) (lf 1876133) (lf 1876133)) (node (lf 51133264076883) (lf 8707755005684329529380) (lf 51133264076883) (lf 51133264076883)) (lf 136905708437720) (lf 864770298930003984))) (node (node (node (lf 5033287691) (lf 95663149137964) (lf 5033287691) (lf 5033287691)) (node (lf 134153036513428) (lf 882796790993436680) (lf 134153036513428) (lf 134153036513428)) (node (lf 794719) (lf 8707854098070271393852) (lf 794719) (lf 794719)) (lf 17248952513)) (node (node (lf 1243039678052057092) (lf 8043744286519220420662) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11806492703664705601568) (lf 1062968266563715080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8121032805) (lf 3260747)) (node (node (lf 221207) (lf 1135039055815114836) (lf 221207) (lf 221207)) (node (lf 13624713357) (lf 8117369114535909539860) (lf 13624713357) (lf 13624713357)) (lf 16846315731) (lf 1080969474624847936)) (node (node (lf 102816082649227) (lf 891820484734795844) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 909818391173873702) (lf 64327672045637) (lf 64327672045637)) (lf 2072701) (lf 1134986279256752144)))) (node (node (node (node (lf 155655) (lf 981870486713892892) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 129749620686943) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 1098971775352242218) (lf 8120901719) (lf 8120901719)) (lf 9445872513900345131228)) (node (node (lf 86321394720907) (lf 1116998268757737516) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001394393267) (lf 97863514603528) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 990899677141106756) (lf 942187) (lf 942187)) (lf 3375389)) (node (node (lf 14563860629) (lf 9298086860234290741312) (lf 14563860629) (lf 14563860629)) (node (lf 98531217821735768159698950) (lf 747674510937079820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68727060930605) (lf 3342691)) (node (node (lf 4362346525) (lf 76972189384712) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 1062930883168501780) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147495) (lf 6420169578360718196752))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 1581201) (lf 76972793364488) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 1098986069003108408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 11745222791) (lf 1008926169741606956) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 990895278289027080) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 9002984000946279481426) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 12550627467) (lf 981897974504915022) (lf 12550627467) (lf 12550627467)) (node (lf 7047012361) (lf 8707709956493916209164) (lf 7047012361) (lf 7047012361)) (lf 7449731119) (lf 3375481)) (node (node (lf 417827) (lf 14966128648) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 7969840206738331500580) (lf 50033618231379) (lf 50033618231379)) (lf 70926621122617) (lf 1116971880478507024))) (node (node (node (lf 4764917767) (lf 1116978477548601372) (lf 4764917767) (lf 4764917767)) (node (lf 12685041829) (lf 765702099425329160) (lf 12685041829) (lf 12685041829)) (node (lf 12839492374438441861204) (lf 7969876248729490063420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034785)) (node (node (lf 10403094675) (lf 1080959575597416494) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898730652) (lf 108858631045128) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15369543845) (lf 3408193)) (node (node (lf 88521223348365) (lf 981902372551442516) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 9003001976861882023948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140753663541484) (lf 3408255)) (node (node (lf 12282355879) (lf 1098983323579875366) (lf 12282355879) (lf 12282355879)) (node (lf 51132995625029) (lf 972867686445547556) (lf 51132995625029) (lf 51132995625029)) (lf 8389615707) (lf 9298023783451228373008))) (node (node (node (lf 11476770955) (lf 100061195714604) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 93462246801416) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 7969885260326791331908) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 1220755) (lf 864793388674187322) (lf 1220755) (lf 1220755)) (node (lf 17248559265) (lf 129749620686856) (lf 17248559265) (lf 17248559265)) (lf 7315742795) (lf 3227987)) (node (node (lf 1319067) (lf 9150566962934502342742) (lf 1319067) (lf 1319067)) (node (lf 15906611397) (lf 7305793440084505690132) (lf 15906611397) (lf 15906611397)) (lf 2007157) (lf 123158389325908)) (node (node (lf 1053944579064422562) (lf 107764958167108) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426781003799) (lf 7231970447087142141994) (lf 65426781003799) (lf 65426781003799)) (lf 68726792364093) (lf 9150548910053085855760)))) (node (node (node (node (lf 1138821) (lf 1134992876326191132) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 666609712007053320) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 909824988243640370) (lf 136904298930391) (lf 136904298930391)) (lf 9335178535360133824700)) (node (node (lf 9731940485) (lf 1080977167783411756) (lf 9731940485) (lf 9731940485)) (node (lf 138001260109995) (lf 111055640920072) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 9003074065242245660740) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 14496743572) (lf 1116998268757901376) (lf 14496743572) (lf 14496743572)) (node (lf 1035945575865442498) (lf 8117333081340843999244) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13429788191944845590572) (lf 3260781)) (node (node (lf 1319069) (lf 107764957872136) (lf 1319069) (lf 1319069)) (node (lf 8781650092016033906830) (lf 7305676355290286866468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130803) (lf 8043483056850111528976))) (node (node (node (lf 4630683653) (lf 8265006121918684200988) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 747678904554258440) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 990907372917112888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023663)) (node (node (lf 1187857) (lf 1080987063388209196) (lf 1187857) (lf 1187857)) (node (lf 68723839311917) (lf 891820483057057800) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1098993765584797778) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 1286173) (lf 1135020364117213262) (lf 1286173) (lf 1286173)) (node (lf 7047159877) (lf 8707745985290935238668) (lf 7047159877) (lf 7047159877)) (lf 16175194287) (lf 3473785)) (node (node (lf 1466531) (lf 76972794044428) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 7305793448880598712356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 66527500640313) (lf 8264925050528321617936))) (node (node (node (lf 11208417415) (lf 8265123215508996046876) (lf 11208417415) (lf 11208417415)) (node (lf 16443138213) (lf 891802890870751240) (lf 16443138213) (lf 16443138213)) (node (lf 123709890977949) (lf 891816087292264508) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873)) (node (node (lf 14161207443) (lf 8855446057362144362542) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 972888576092618760) (lf 516143) (lf 516143)) (lf 6912794663) (lf 3522881)) (node (node (lf 121508719730837) (lf 1008926169741606996) (lf 121508719730837) (lf 121508719730837)) (node (lf 15772377291) (lf 7748371182666264117268) (lf 15772377291) (lf 15772377291)) (lf 8255332435) (lf 1008895936393117712)) (node (node (lf 15503646887) (lf 882803389875388466) (lf 15503646887) (lf 15503646887)) (node (lf 46734814781461) (lf 8707854084876131860516) (lf 46734814781461) (lf 46734814781461)) (lf 16980599003) (lf 8855364976076177129488))) (node (node (node (lf 11476885643) (lf 864793387331960876) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 909820588183601160) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 9002902928456405270596) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 10537312389) (lf 9298023806540972556346) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 7231790286609372577804) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3391835)) (node (node (lf 1826977) (lf 9298167937122211463254) (lf 1826977) (lf 1826977)) (node (lf 129757137682628) (lf 8707745989688981749780) (lf 129757137682628) (lf 129757137682628)) (lf 13724936103172250681428) (lf 1008923975214694486)) (node (node (lf 33538124898341) (lf 972886377539240006) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804250415303) (lf 8707709972986590625834) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672121417788) (lf 9298140877041540218896)))) (node (node (node (node (lf 1204359) (lf 819740899725983772) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 801717702841434120) (lf 96218744414351) (lf 96218744414351)) (node (lf 136354476007638) (lf 972880879511109688) (lf 136354476007638) (lf 136354476007638)) (lf 974943)) (node (node (lf 3154255887) (lf 123151745450028) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029098) (lf 6979780616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 972886378143219782) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 3959660571) (lf 8855401031261475225664) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 882782497342423052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484331) (lf 3457393)) (node (node (lf 1319057) (lf 108858027065352) (lf 1319057) (lf 1319057)) (node (lf 7584096335) (lf 8707628904894762926116) (lf 7584096335) (lf 7584096335)) (lf 16577880279) (lf 9297861653864642740240))) (node (node (node (lf 13221601413) (lf 927827290783072284) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357025861650) (lf 846758097832804360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 118754235842616) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 10805715085) (lf 1135039055815114796) (lf 10805715085) (lf 10805715085)) (node (lf 106115557187741) (lf 990899676335603720) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 9003074076237361938520) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 33537050976269) (lf 9150548944137946316878) (lf 33537050976269) (lf 33537050976269)) (node (lf 729097) (lf 8117513225325939146764) (lf 729097) (lf 729097)) (lf 16040911023) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 122605479460884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981902380672499858) (lf 8707745998485074772004) (lf 981902380672499858) (lf 981902380672499858)) (lf 113643749955258445145505848) (lf 8264961079325340647440))) (node (node (node (lf 1188959098322862084) (lf 9298167905236374257692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16443220117) (lf 990882084149297160) (lf 16443220117) (lf 16443220117)) (node (lf 15101304989) (lf 972880880585080892) (lf 15101304989) (lf 15101304989)) (lf 17249018097)) (node (node (lf 1220629) (lf 7896134305132256542774) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 990907372917112840) (lf 1564847) (lf 1564847)) (lf 16577781927) (lf 3342661)) (node (node (lf 8117414157133615939732) (lf 1080987063388209236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129206509461643) (lf 7231889370199221420052) (lf 129206509461643) (lf 129206509461643)) (lf 16443662547) (lf 131954482479148)) (node (node (lf 1400875) (lf 129749620613176) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 9003074047650059616292) (lf 51133264076821) (lf 51133264076821)) (lf 16846250203) (lf 981863889644453904))) (node (node (node (lf 1155085) (lf 1116994970222805036) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 1062942977795899400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564942040) (lf 8117513256112264724548) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453)) (node (node (lf 1237127) (lf 8265123232001670463546) (lf 1237127) (lf 1237127)) (node (lf 1663171) (lf 6272631652368769122316) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3277149)) (node (node (lf 1826971) (lf 9298167939321234718810) (lf 1826971) (lf 1826971)) (node (lf 129757137633420) (lf 7969939277134040809492) (lf 129757137633420) (lf 129757137633420)) (lf 139104933028083) (lf 1080983764853276707)) (node (node (lf 59927477723179) (lf 111057654505546) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 891806191687614506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224719085) (lf 9150666003643397701648))))) (node (node (node (node (node (lf 155653) (lf 927827290380140572) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 122610042863704) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777753) (lf 990885383489945642) (lf 1777753) (lf 1777753)) (lf 139104664527037)) (node (node (lf 9887652997286160605194) (lf 981890277923356716) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 94905178124558541550600218) (lf 909824986230177800) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 972885278631592004) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 12282159239) (lf 7896134310629814681664) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 8117306059743079727116) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3514795)) (node (node (lf 1826959) (lf 105015306608690) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 990873288862040084) (lf 113813078204559) (lf 113813078204559)) (lf 16712114405) (lf 1117024659922944112))) (node (node (node (lf 1409359877) (lf 837755298235498524) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 945832893064773640) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357895706) (lf 990899676335603768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105583)) (node (node (lf 13892722831) (lf 1080981565829988396) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026797) (lf 909830483788398600) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 1062960569982451786) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 14698127515) (lf 9150666030031676768320) (lf 14698127515) (lf 14698127515)) (node (lf 860231) (lf 7969840193544191967244) (lf 860231) (lf 860231)) (lf 1135039063399416036) (lf 3309941)) (node (node (lf 303139) (lf 120952655151112) (lf 303139) (lf 303139)) (node (lf 925713) (lf 90166933258276) (lf 925713) (lf 925713)) (lf 9150697582724241866934) (lf 79170474704912))) (node (node (node (lf 1105927) (lf 981870486714220572) (lf 1105927) (lf 1105927)) (node (lf 16308986035) (lf 990873288056143880) (lf 16308986035) (lf 16308986035)) (node (lf 53332555767837) (lf 1099008059235991608) (lf 53332555767837) (lf 53332555767837)) (lf 8658067553)) (node (node (lf 5570207763) (lf 927837186387722286) (lf 5570207763) (lf 5570207763)) (node (lf 16980123837) (lf 945864778902454280) (lf 16980123837) (lf 16980123837)) (lf 15906676901) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 9298167932724164952142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175256455500754599946) (lf 9002983962463372509196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13577380161132323242088) (lf 3539325)) (node (node (lf 1368103) (lf 860290894061338662) (lf 1368103) (lf 1368103)) (node (lf 48933972369477) (lf 8117513238520078680100) (lf 48933972369477) (lf 48933972369477)) (lf 140754200477912) (lf 8265006115321614434320))) (node (node (node (lf 5033517067) (lf 1008901980485435436) (lf 5033517067) (lf 5033517067)) (node (lf 134152365310100) (lf 945847186716147720) (lf 134152365310100) (lf 134152365310100)) (node (lf 778331) (lf 9003002003250161090620) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 10182981046450943836164) (lf 8265105215404137693238) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 120953259130888) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8121098345) (lf 3293515)) (node (node (lf 778267) (lf 1135043453861691476) (lf 778267) (lf 778267)) (node (lf 15906611403) (lf 882786895388934164) (lf 15906611403) (lf 15906611403)) (lf 16846315699) (lf 1080971125838446656)) (node (node (lf 129205167055019) (lf 909834883244310596) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 801734199140040746) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366109) (lf 8043744265628499492880)))) (node (node (node (node (lf 155659) (lf 1008892084880769052) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 129757338239080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288981) (lf 7748515314347014651954) (lf 6510288981) (lf 6510288981)) (lf 9445872513900345131196)) (node (node (lf 9731940491) (lf 1135012667535654956) (lf 9731940491) (lf 9731940491)) (node (lf 103916399583387) (lf 103358120001544) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 9003002007648207601732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 14563942549) (lf 981890277923520576) (lf 14563942549) (lf 14563942549)) (node (lf 127008023109831) (lf 6936741460621285212172) (lf 127008023109831) (lf 127008023109831)) (lf 13429788193594314408036) (lf 3211625)) (node (node (lf 6509830173) (lf 81370235961352) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 1098959680724336660) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147479) (lf 7084252365015470014480))) (node (node (node (lf 2483134469) (lf 9297996768450533867548) (lf 2483134469) (lf 2483134469)) (node (lf 1974465) (lf 1062926485121237000) (lf 1974465) (lf 1974465)) (node (lf 8191345281055680184474) (lf 990900775847247928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 13892706439) (lf 1080983764853276716) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860077) (lf 103361072824328) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 990907373722501202) (lf 7315726437) (lf 7315726437)) (lf 3457325)) (node (node (lf 14698111115) (lf 1008919572671791182) (lf 14698111115) (lf 14698111115)) (node (lf 729157) (lf 7305793435686459179020) (lf 729157) (lf 729157)) (lf 16175194347) (lf 3408249)) (node (node (lf 1351843) (lf 129749620613128) (lf 1351843) (lf 1351843)) (node (lf 102158438020456222141603906) (lf 8117414159328276348964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 66528306077785) (lf 6862972500923845558288))) (node (node (node (lf 4765048839) (lf 1134992876326518812) (lf 4765048839) (lf 4765048839)) (node (lf 12685041813) (lf 90163711868936) (lf 12685041813) (lf 12685041813)) (node (lf 12839366271999406669852) (lf 882808888037507132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034753)) (node (node (lf 12013707411) (lf 1135002771931168814) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 1062958370958917640) (lf 532543) (lf 532543)) (lf 1099008066820014244) (lf 3440961)) (node (node (lf 103914654638221) (lf 1008923970718318676) (lf 103914654638221) (lf 103914654638221)) (node (lf 14698537163) (lf 1062926485121990668) (lf 14698537163) (lf 14698537163)) (lf 1990771) (lf 3506559)) (node (node (lf 11745419399) (lf 882798991828877354) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045651) (lf 8707836070477622345764) (lf 64327672045651) (lf 64327672045651)) (lf 8389615675) (lf 927820693713305616))) (node (node (node (lf 13624254603) (lf 1008906378532012076) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 846770192460890120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 8117459212916736180292) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 10537312389) (lf 8265006138411358617658) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231151776) (lf 134148204068872) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7315742763) (lf 3277139)) (node (node (lf 1319063) (lf 9298140915524447191126) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 7748515297854340235284) (lf 14832672909) (lf 14832672909)) (lf 66528306159701) (lf 131948912214051)) (node (node (lf 1053937981793255562) (lf 107759119622212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151126) (lf 7969840210036866383914) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658419804) (lf 8265123208911926280208)))) (node (node (node (node (lf 1204357) (lf 783712102706954268) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 738667307118723080) (lf 11745419407) (lf 11745419407)) (node (lf 15101272279) (lf 8117513246216660074546) (lf 15101272279) (lf 15101272279)) (lf 9445872510601273245884)) (node (node (lf 10537279629) (lf 1135020364117164076) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109979) (lf 115454224302088) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 909835983359918150) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 14496825494) (lf 1135012667535818816) (lf 14496825494) (lf 14496825494)) (node (lf 963883583311200390) (lf 765688909446594572) (lf 963883583311200390) (lf 963883583311200390)) (lf 13429788193594314358828) (lf 3309933)) (node (node (lf 10805813393) (lf 107758515421192) (lf 10805813393) (lf 10805813393)) (node (lf 794703) (lf 7969759141945038684196) (lf 794703) (lf 794703)) (lf 16712130791) (lf 8264843985735028801552))) (node (node (node (lf 4630814725) (lf 8855301932278463594524) (lf 4630814725) (lf 4630814725)) (node (lf 11289668611578869858322) (lf 765693303332175880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 115455700910136) (lf 1810525) (lf 1810525)) (lf 2023647)) (node (node (lf 1140957193) (lf 1117015860944044076) (lf 1140957193) (lf 1140957193)) (node (lf 68723839311901) (lf 909834881834975240) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 990910672257384536) (lf 7852630117) (lf 7852630117)) (lf 3162419)) (node (node (lf 15944730714125) (lf 8043744299713359953998) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973254153) (lf 891789699013197836) (lf 5973254153) (lf 5973254153)) (lf 16040943823) (lf 3539321)) (node (node (lf 1351717) (lf 122604942589964) (lf 1351717) (lf 1351717)) (node (lf 133605361377491) (lf 7748515306650433257508) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950943320) (lf 8855220860888101011472))) (node (node (node (lf 13355901063) (lf 9298140883638609985564) (lf 13355901063) (lf 13355901063)) (node (lf 16443138197) (lf 909817289648668680) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 909830485801779260) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 12013756563) (lf 9298167915131978907694) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 990902974870536200) (lf 1581247) (lf 1581247)) (lf 16040911047) (lf 3547567)) (node (node (lf 121508719730829) (lf 1080983764853276756) (lf 121508719730829) (lf 121508719730829)) (node (lf 14698504331) (lf 8117306064141126238228) (lf 14698504331) (lf 14698504331)) (lf 7718199347) (lf 107214597963820)) (node (node (lf 8486322024707295297670) (lf 97863514972210) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 9003001990056021557284) (lf 64327135158293) (lf 64327135158293)) (lf 16980598971) (lf 9150512881256066826256))) (node (node (node (lf 13624369291) (lf 102260219002924) (lf 13624369291) (lf 13624369291)) (node (lf 855784546461073558) (lf 945849385739436040) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106390194929471084095537184) (lf 909834883848290372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211529)) (node (node (lf 5838659591) (lf 1008908577555513402) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 7748299120674179547148) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3490139)) (node (node (lf 1269911) (lf 9150666042126304673878) (lf 1269911) (lf 1269911)) (node (lf 120959836651660) (lf 9002893894868871446548) (lf 120959836651660) (lf 120959836651660)) (lf 13724918087124272316500) (lf 1008923977362178134)) (node (node (lf 24741897609229) (lf 108864469794886) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 7305793452179133595690) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245805) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204363) (lf 8264961085922410414108) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 76969572139016) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 990895278289027128) (lf 1794139) (lf 1794139)) (lf 909407)) (node (node (lf 5301739535) (lf 131948912214060) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 129749620293640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 990900776652734534) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 6107144219) (lf 8265123235300205346880) (lf 6107144219) (lf 6107144219)) (node (lf 581701) (lf 972854491232010252) (lf 581701) (lf 581701)) (lf 139104396091621) (lf 3482023)) (node (node (lf 1581217) (lf 111057050353672) (lf 1581217) (lf 1581217)) (node (lf 6510206993) (lf 801730900605157412) (lf 6510206993) (lf 6510206993)) (lf 16577880247) (lf 783705503087034384))) (node (node (node (lf 11074183301) (lf 7896134290838605381660) (lf 11074183301) (lf 11074183301)) (node (lf 12550856883) (lf 882786895388639240) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605909) (lf 120953259130936) (lf 68725718605909) (lf 68725718605909)) (lf 9445859000902036996286)) (node (node (lf 87970662170764) (lf 1135043453861691436) (lf 87970662170764) (lf 87970662170764)) (node (lf 139101174472891) (lf 107759119400968) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1062970465587101788) (lf 7852564517) (lf 7852564517)) (lf 3326259)) (node (node (lf 51129237020685) (lf 9298122896727891165262) (lf 51129237020685) (lf 51129237020685)) (node (lf 860169) (lf 945832894541742092) (lf 860169) (lf 860169)) (lf 16040714415) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 882795693293994020) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089988771729391762) (lf 9002893903664964468772) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905775554777) (lf 8855256889685120040976))) (node (node (node (lf 1138699) (lf 9150666010240467468316) (lf 1138699) (lf 1138699)) (node (lf 16443023509) (lf 90166933094408) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218653) (lf 8707836083671761879100) (lf 139103322218653) (lf 139103322218653)) (lf 17249018081)) (node (node (lf 1243008891726479364) (lf 8265069186607118663734) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581121) (lf 115455700910088) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 1117015860944044116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 8117333085738890510356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662515) (lf 136352529055788)) (node (node (lf 32438747504683) (lf 990895278490615868) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610181) (lf 846767996390572070) (lf 64327403610181) (lf 64327403610181)) (lf 16846250171) (lf 1008885487811330064))) (node (node (node (lf 15944059559941) (lf 1135009369000722476) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023607) (lf 1098971775351734280) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714764448) (lf 945863680867319876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221)) (node (node (lf 1499287) (lf 9298167921729048674362) (lf 1499287) (lf 1499287)) (node (lf 1728707) (lf 6936714439023520940044) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3293533)) (node (node (lf 1237135) (lf 9150666044325327929434) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 8117513229723985657876) (lf 1695823) (lf 1695823)) (lf 16712114419) (lf 1080983764853276739)) (node (node (lf 59926403964941) (lf 122609103339594) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191327264458147414166) (lf 8707755008982864412714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224719069) (lf 9298239956233342550032))))) (node (node (node (node (node (lf 286725) (lf 85767544471580) (lf 286725) (lf 286725)) (node (lf 11068532865973856059428) (lf 120953259155548) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5973401685) (lf 8707854088174666743850) (lf 5973401685) (lf 5973401685)) (lf 139104664395965)) (node (node (lf 9887652997285959254020) (lf 1008911876090232876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916399648939) (lf 945853783786012680) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 8707836088069808390212) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 14429642887) (lf 8265069192104676802624) (lf 14429642887) (lf 14429642887)) (node (lf 5839118407) (lf 738667311682322444) (lf 5839118407) (lf 5839118407)) (lf 9224444023324234301610) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 12818571320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 8707854076080038838292) (lf 131405532717199) (lf 131405532717199)) (lf 16980549861) (lf 1117024662070427760))) (node (node (node (lf 2483101701) (lf 8264979100320919928860) (lf 2483101701) (lf 2483101701)) (node (lf 1974447) (lf 972854491231649800) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 107759119401016) (lf 121510733439179) (lf 121510733439179)) (lf 2105567)) (node (node (lf 11745222795) (lf 1117010363385823276) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026781) (lf 945859281344233480) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1098989367538286666) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 12550627475) (lf 9298239982621621616704) (lf 12550627475) (lf 12550627475)) (node (lf 581641) (lf 8117414146134136815628) (lf 581641) (lf 581641)) (lf 1957999) (lf 3342709)) (node (node (lf 319523) (lf 12818645000) (lf 319523) (lf 319523)) (node (lf 7584096273) (lf 1098968476816965668) (lf 7584096273) (lf 7584096273)) (lf 2039929) (lf 1008885487811002384))) (node (node (node (lf 2617319431) (lf 1008892084881096732) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 81370839941128) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 7305793462074738245692) (lf 68725987057693) (lf 68725987057693)) (lf 8658067521)) (node (node (lf 5570453523) (lf 981880382318870574) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472861) (lf 972886377069330440) (lf 139101174472861) (lf 139101174472861)) (lf 16443547845) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150666037728258162766) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 990868890815528972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16175194349) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 105014501376038) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610195) (lf 9002956954059747770404) (lf 64327403610195) (lf 64327403610195)) (lf 140754200461528) (lf 8855301925681393827856))) (node (node (node (lf 9597722763) (lf 864791188308672556) (lf 9597722763) (lf 9597722763)) (node (lf 134153036398740) (lf 990883183660941320) (lf 134153036398740) (lf 134153036398740)) (node (lf 778327) (lf 1062952873401057340) (lf 778327) (lf 778327)) (lf 9482761497348356702400)) (node (node (lf 1243039678521843716) (lf 8265123229802647207990) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953559201) (lf 1062970465587003400) (lf 12953559201) (lf 12953559201)) (lf 13282196226605860044900) (lf 3342667)) (node (node (lf 778263) (lf 8265123247394833252438) (lf 778263) (lf 778263)) (node (lf 14832722061) (lf 81370840236052) (lf 14832722061) (lf 14832722061)) (lf 16309182643) (lf 1008919579315667022)) (node (node (lf 129204361715851) (lf 945863680263340100) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045589) (lf 882798990016839722) (lf 64327672045589) (lf 64327672045589)) (lf 68727329366077) (lf 8265105194513416765456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992438812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 134148204068959) (lf 11745452199) (lf 11745452199)) (node (lf 8120901717) (lf 882803390479368242) (lf 8120901717) (lf 8120901717)) (lf 9445872513900345000124)) (node (node (lf 10537246859) (lf 113255335444524) (lf 10537246859) (lf 10537246859)) (node (lf 138001394393259) (lf 107756703383560) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1062957271447568452) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 10738647188) (lf 1008911876090396736) (lf 10738647188) (lf 10738647188)) (node (lf 118211393151111) (lf 7231889365801174908940) (lf 118211393151111) (lf 118211393151111)) (lf 13429734148749317144620) (lf 3178861)) (node (node (lf 4362346513) (lf 90166329114632) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 6936741473815424745508) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147447) (lf 7600761199080276983824))) (node (node (node (lf 4630618117) (lf 7600923335263932383260) (lf 4630618117) (lf 4630618117)) (node (lf 1974417) (lf 1098955282677071880) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675162) (lf 108858631045176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056415)) (node (node (lf 13892968591) (lf 1117012562409111596) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 1062952873400696840) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 9003002015344788996178) (lf 7852597349) (lf 7852597349)) (lf 3506477)) (node (node (lf 14698373275) (lf 1080977167783460942) (lf 14698373275) (lf 14698373275)) (node (lf 860229) (lf 7969876222341210996748) (lf 860229) (lf 860229)) (lf 16175194343) (lf 3424633)) (node (node (lf 1368227) (lf 134148203995144) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 846766896878944292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 66528306077753) (lf 783705505637187600))) (node (node (node (lf 11208351879) (lf 8043744272225569259548) (lf 11208351879) (lf 11208351879)) (node (lf 16443220147) (lf 846766893925957640) (lf 16443220147) (lf 16443220147)) (node (lf 15101305051) (lf 8707746011679214305340) (lf 15101305051) (lf 15101305051)) (lf 8657969217)) (node (node (lf 14161191059) (lf 8265105211006091182126) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 1098987168514752520) (lf 516155) (lf 516155)) (lf 1892455) (lf 3473729)) (node (node (lf 103914386137229) (lf 1080981565829988436) (lf 103914386137229) (lf 103914386137229)) (node (lf 15772278987) (lf 1098955282677825548) (lf 15772278987) (lf 15772278987)) (lf 7852679251) (lf 107212047745040)) (node (node (lf 15503581351) (lf 93465468461098) (lf 15503581351) (lf 15503581351)) (node (lf 51132995624981) (lf 9002983975657512042532) (lf 51132995624981) (lf 51132995624981)) (lf 16980599027) (lf 7896134284241535614992))) (node (node (node (lf 11476787339) (lf 1080963973643681836) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 882798990016725000) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 891820485338775620) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 1286293) (lf 8855301948771138011194) (lf 1286293) (lf 1286293)) (node (lf 565315) (lf 1099008059235991560) (lf 565315) (lf 565315)) (lf 7449960523) (lf 3424599)) (node (node (lf 1319055) (lf 8855446079352376918102) (lf 1319055) (lf 1319055)) (node (lf 15906414733) (lf 8117450179329202356244) (lf 15906414733) (lf 15906414733)) (lf 68727597867093) (lf 131952334995540)) (node (node (lf 1053944578863022218) (lf 122608700686404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 8117414162626811232298) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658419772) (lf 8855419019271705673744)))) (node (node (node (node (lf 1335429) (lf 8264925057125391384604) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 747674506507681800) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 1062947375842918450) (lf 16711885015) (lf 16711885015)) (lf 1056863)) (node (node (lf 10537246853) (lf 117653516222508) (lf 10537246853) (lf 10537246853)) (node (lf 138001260044443) (lf 118753161838600) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 8117513257211776352326) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 14496825492) (lf 8043744292016778559552) (lf 14496825492) (lf 14496825492)) (node (lf 1035941177349128326) (lf 8707628891700623392780) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104396091627) (lf 3342701)) (node (node (lf 12953329821) (lf 122608700391432) (lf 12953329821) (lf 12953329821)) (node (lf 925775) (lf 8117333094534983532580) (lf 925775) (lf 925775)) (lf 16712130775) (lf 8855139796094808195088))) (node (node (node (lf 10000375941) (lf 9150449837458353291292) (lf 10000375941) (lf 10000375941)) (node (lf 11289920815357227327522) (lf 801722100888010760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555817045) (lf 1098993765584617528) (lf 53332555817045) (lf 53332555817045)) (lf 2023615)) (node (node (lf 10035172900632860393480) (lf 1135030259721961516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723570745373) (lf 945863679390810120) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 9003002018643323879512) (lf 7315693637) (lf 7315693637)) (lf 3195187)) (node (node (lf 33537051025421) (lf 8265105228598277226574) (lf 33537051025421) (lf 33537051025421)) (node (lf 7046995977) (lf 8707754992490189996044) (lf 7046995977) (lf 7046995977)) (lf 16040943791) (lf 3187075)) (node (node (lf 1315075282931302404) (lf 860278798225293332) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 120410953375891) (lf 8117450188125295378468) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445950943288) (lf 9297942718657935556624))) (node (node (node (lf 13356032135) (lf 8855446047466539712540) (lf 13356032135) (lf 13356032135)) (node (lf 12684927125) (lf 945846087204503560) (lf 12684927125) (lf 12684927125)) (node (lf 14832853149) (lf 8117513251714218213436) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 14161240211) (lf 9298239972726016966702) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 111057654333448) (lf 1564859) (lf 1564859)) (lf 16040911015) (lf 3260741)) (node (node (lf 6936696433977169445004) (lf 1117012562409111636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 9002749779680795328532) (lf 129207314800843) (lf 129207314800843)) (lf 16577896691) (lf 107215269134380)) (node (node (lf 1368229) (lf 122607492726834) (lf 1368229) (lf 1368229)) (node (lf 51133264076869) (lf 1062939679261524004) (lf 51133264076869) (lf 51133264076869)) (lf 16846315739) (lf 9298086833846011674640))) (node (node (node (lf 13624500363) (lf 1008908577555300396) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 990885382684229640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 141302345474265) (lf 8707773037675025088580) (lf 141302345474265) (lf 141302345474265)) (lf 3178765)) (node (node (lf 5838921751) (lf 8043744288718243676218) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 8117234002149041668108) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3539291)) (node (node (lf 1269903) (lf 8855446081551400173658) (lf 1269903) (lf 1269903)) (node (lf 129755929673868) (lf 891794097059708948) (lf 129755929673868) (lf 129755929673868)) (lf 13724936101522781798484) (lf 1008926174237950042)) (node (node (lf 59926403964965) (lf 108858631249990) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116164807) (lf 882798992432857130) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245789) (lf 9150593946049359642640)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855256896282189807644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 846753699786227720) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278219) (lf 103361072824376) (lf 51133398278219) (lf 51133398278219)) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 136347495596076) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 134148203675656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1062958370959196230) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 10537361555) (lf 8855419045659984740416) (lf 10537361555) (lf 10537361555)) (node (lf 7047012421) (lf 76972793724940) (lf 7047012421) (lf 7047012421)) (lf 16175177957) (lf 3178869)) (node (node (lf 1843361) (lf 115455096930312) (lf 1843361) (lf 1843361)) (node (lf 7583948817) (lf 846766893926121508) (lf 7583948817) (lf 7583948817)) (lf 16577781975) (lf 819734300642869264))) (node (node (node (lf 13221666949) (lf 8265069172313467502620) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 891794094777597960) (lf 12282388627) (lf 12282388627)) (node (lf 51133398294557) (lf 1098999263142838328) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 1204243) (lf 8855274920576303972398) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 1062957271447273480) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1098999263142936668) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 51131384569869) (lf 8265123242996786741326) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047159817) (lf 9002956940865608237068) (lf 7047159817) (lf 7047159817)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 90166933577764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089990970752647314) (lf 7969885242734605287460) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956283609) (lf 837748701165731856))) (node (node (node (lf 2885787659) (lf 9298239962830412316700) (lf 2885787659) (lf 2885787659)) (node (lf 103366039732372) (lf 1062939679260966920) (lf 103366039732372) (lf 103366039732372)) (node (lf 1135030266232520860) (lf 9002983988851651575868) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018049)) (node (node (lf 10182981046450943836164) (lf 8855364996966898057270) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705601592) (lf 1098993765584617480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1108016365720617126) (lf 3162443)) (node (node (lf 8117414157133615890572) (lf 1135030259721961556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832722117) (lf 765693307493105684) (lf 14832722117) (lf 14832722117)) (lf 16577880275) (lf 138546787147820)) (node (node (lf 90068884478223274941366282) (lf 103361073111100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 882796793409601574) (lf 48933972254741) (lf 48933972254741)) (lf 16846119099) (lf 1080943082922999824))) (node (node (node (lf 24740957921293) (lf 927847081589604396) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 97860293378056) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 8707809066472044118084) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490065)) (node (node (lf 1761431) (lf 9150666026733141884986) (lf 1761431) (lf 1761431)) (node (lf 1613893) (lf 7231862344203410636812) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3318163)) (node (node (lf 1564823) (lf 9150666047623862812768) (lf 1564823) (lf 1564823)) (node (lf 5302214727) (lf 945837292588253204) (lf 5302214727) (lf 5302214727)) (lf 16980549875) (lf 1080987066810892384)) (node (node (lf 33538124849165) (lf 115455701016658) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 909820590197129258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224653501) (lf 9298275985030361579536))))))
set_option maxRecDepth 524288 in
private def p21433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1a0dcc1a5037108ee0d5823a846f06ac11b42e1859a0b8216fc2cd05bd0c061778300875f0bd41d7430b85e20c2a1d6c2f507590ece17a83b2884b119421246d38daa1b4a0b4c70502d11a3e382868e8d8f1c1437a467f8e0a19fa351c6c70d4519f6363867c8d7b1b1c35e46fd8dfe1bf233dc6ff0cf51c6638e871a8d5b1c7435646ef8e621bba385c73f0e791bce39f86f28d871cfc36146978e921a5a334c7490cd11bc63a486f08d831d2436046bf8e921afa384c7190e451bee38c86fa8df31ca437c46e18e521b8233cc7290cf1123639b848c859f1cdc16746e98e6e1ba230fc74b0c3d1c1e3a6861e8d2f1d1c30f448d8e0e123234ac70b09191a4e384848c82d31a5c0b4466f8d2a05a2334c69302d1003e337800e859f19a40074283859e0a0a142c2cf0509108e232842287db119c1f643ef88ce0fba1a2c2f306890d26179834886870bcc1a143b185ea0ec223ac46308e935e60d88d789aeb06446ba4d6d85ae35b2241c46b0905353616a8d4c9a6f11bc69b4d5185ae35426aec2fd1ab934d62798d3485a3159c1684ced85de33b20dfc4b9037d338616b8ce084430b6c110439388e20e4a0f4c1b103d107b60d881ec83d706c40f5442b88da10aa1aec2fb06b90e36238838c871711c41c5439188e20e4213bc2d904ed09ee16c827a87730bf41dc42a185ae0a8214dc2d705350a6616b829883ab06bc0ea41ef836207ba665c06f19950f0617e83c087770bf41dd431985f20c62201c46f08051006237840087ff11bc1ff427585b209d213cc2d904f109260d9824883e306c40f8431785f20c5a189c2f906250c5617c8314877f0bf41df43fb88de0fea1fec46f07f90bb616a82ec88ff11ac23f4d7d8a62333a219c46d086510be236842e885b11b4216443188da10c223ec46b08f911ee235847a890311ac240431b85f20c6a6acc2fd1ab1350e0d88d4299e30b646784d7b809e061a6bcc21100de07b228ec6870e49136e26d85c08a2f145c28e84a88637015c26e831a8b9f06cc2ea85cf049102ae05580a7003d35de16c859901fa09e26bac4630ca211d21dec2fd077935ce158844511e135c61ea8c7a8d231b5434848f1832223c26b7c19b021d35b62ea829a9a9f353c5da8b51079e2eda6b5c46f08d6106a6b4c52f0a5a12a2684c2d901fa09d2397c7310e5d246e488891b0756247a43dc20f03d520de5c48c8d07a632ba1dec567077920ae43d883710560a9440843bd81b20ef2478c4630ca211d468482e290f723c444582a710f5359e01b8ce4853b0b5c14e4d6582d605d40874d6382e606040874d619aaa357e0c9817502b5357606783be9ab7092400f81e302560a7a6acc46d08de0ee26abc4db09ae18f211cc1ab047135560c9810e91e30aac15888f0915f229c1d588ae9aa70bf406783bc9aa3175414e4d4f9a9e2d4c1e58b549a9f0f941e98bc48e73195439c4d4d8cb20bb26a5c2fd0779352616a819d058a0bb26a3c09b04190a7e16b829e9a8b0b5c2ea829e9a87141403b81ee98ef13b42798c769a8314ec29b84a89a7f06a402f81e0890719842414c6b9a7e32141958c6a9a7f0cdc1908c9a9a7b1fdc03f88589a7718ac31085c49a73190c2f84d3781fe0ffa699c02f1a6534d60d4806503c134ce25b83008db31bfc36c4d3182d605d408a4d2f818a00c41ea8ce91a5b339c07146878dfe1a1a344c6c70d1134ae56d8ae907a22aea694cd2907ce0f3c56f4d2995b60f545744d278932126c2f04d2585aa19940d182ec9a4719942404d218cb2184268fc64705c1347625a85e70a25346e68686530c79346617c847108de0c6a68bc6651a2d1ad639b86b49a2f11ac0d184829a2b066c689c0a50179045e08b84bd0972324a08bcbbb096a2ef2089c11302da045a168c0d9078109b6168826c8d631d24358468d8e7e1a32688c19d1a1f03fc08a4d0d8ba2173c2544d0b89fa14fa1c7c471015e0e3a684c6d10e071c143814d07806e337400f4cfb85ae177439cc52d0c79057e23682d70bbe18f20aec15d02d6057a33ac48d19f6144a0dec4b30379171e34d87390ce9170e2e386230b8534160dd85111a071c4434e4d01834a06f267fc023016a020a67ec48d19f71c3c39b870699f317941f38576837f06940168203037d33de275850e8e231ca43884cf58e1e143a679c6a1037519c633887230aed33c62d1810904f133be2a1850e99db12ec01983e9060133ae1ea80c501c933a625e81be99cf1a7c342c7190d091b7e36f87370ced339603580988a2b11ac24145118a2a12142884ce389d6144a670c5dd0535337e035820f03d9337606580c9030d0e3e29e838e99b711c429e83928c2b07ec5cb46138c26188430a4cd981fa043a36ec471071d19ae39b86de800f19ac36e4001800e000426881c68d531cdc354470d81fe061a376c6710dd919b6336870c8d7319c435c4cd78dc21ca4375430385ee0c0a372c6df0e6e1c3a353c7390d4d19ce33986e48d4b1cdc35246ab8e521aaa66ac103020e007a669c1050202007a668c0fb01f2007a667c46d069a0e3a666c6c10e921cea171c2cd05c502de03f80b6999706bc10d81e8986f0f8c1e58c3699930c7c19b8333158d06ee0d281ba998f18a43108123053933160278053030d330e6618cc50046009c5784cc5998628c40168a129987009401580311429) (ReplayFast.packedGroup 6 0xf06237846d006612ec67686db0dae1a2438480e30aee02fc062854d07822802754c46f08da11c41898315093200641ae4ea784ba182a752c27904f60904751c1d309513a7e1b880bc8f9f3a7c235847108de1f3a74fc22f1d3d3a861f483d314223a6c5004e9f88d611bc2388e9f126e0e5c4b74e9f874211bc238839512713a76237846d1d313a6e2ad8d589d33033c1dd4e978a4a13e41ba4e95909a10e44224e938bbe04bc14f4da18c8e172c6d04d4780ae351a748c65b0b8934be0b58d2e99bf197466f4e8f84fe07ba746c04d038d38ce0308e328dab080c36a4e8b83ea29ea744c48b07613a1e0dd8e2380c213ac7114cf38cf633ca742c345073a1132682c5e51a093a0e319854a9d0307fc0dd4e7f827633aa73ec5d3085539ee25981ba9cf301840414e77824a10ca677c4eb19dd39d603084eb068d34fe27681fd1a7d39ce2ea860c9ce3161c3064e6f805a009c5104e6d806a3402735c2e10d7a16e2334cd810cd21b226ddc18b1b75364e25f80351b25384670880e49cd312fc01a81ba9ccf12fc722c0351c8a06ea732c0c301b9398e006823a9cc313b428946bd8da61cd234ac23b0d7a1a5272fc7350da60b9243ec2b510f9397636d868901bd396e2488e598942162235dc0c300661aea72bc03301c61a1436b83009cab1b6c34480e29ca718341b8860e9ca309f44384e4f87a6031401a8d2c9c9b13b42874e4b8b5e15d2724c999038a0762723c0c501c5391635086d9060138ce20f834893eb340c28749b78a8613ac4d3c50f1c661c5a4ccc9a7064a269c4db8e2d067a26624d3c9a7136e38b419389f49c87156c6a54e418bd6389a71fc4a103e138f616b82d905b638a60f58e2903d138ee33684e69c7303341244e378982180c2c44e3580be020a719c6a3037538c6282807703e138be2798346939712bc4e545c78b8e06ea4e5c551139538b616c82db1c57137402b81d49c53126400c81d49c4f12e40dd8d0319c5364e6c983009c4b143c38b86a30371388e34c86a10d3a19ac33d8711068e020c1cf850e9c43018470cc6a10cf6021a705c06509e60d224e5c5ad07c215d2439c2af10e515c634f87090ae126de4db81d8938f156c2c449c581b2159c12449c3836e386404149b793860b5c314863705aa271c71089b704ba095c4e585c1138a16bc7054e2181b6387270fc2d705b6385a705c0ef10551aee11c8e0b0d751476071851d0ae938760bf8171021d386e02f80869c3319e434e4e1780d607a270ac1b503b1384e0188d2c9c23339c6804e0f85b60b541184e0d87e2354a696cd2d1a01382e34380e29c13156c6ae47cf9c120e8c1ca87ce9c131f9c1cc89368ac315942b04e07806206da702c58d081616d2701c175086501c6038806706ed38062e38d009bff04bc2ef842e9bfb0284051801e9b7f195c6df4dfb82361734141470583461c120d0c1a10a2936b615b81dd1b5936261578d8881af035c00f4df999a6007c11f82789a0f01ac0d88d069bef110421f895e9bd30e846f44df587420e544204c45988a31042d88cc0988b16b42d98c44916337d4458843b102537d621c8447101537ce2c685b881af035c06981869be3048c15f81569bdf0b5c09181869bdb048c14f47d58faa0e641d289468fab1fec1cb87d486a704941a984309bd724c41ce87e09bd30e544a34dc783da14d46e34de78a7a02bc1c84de5824201e605480789bc701ac6f0c4fb03d919460c886509bbf149c2a54ddd824635426edc1771af20a7a6ecc50303dd375e2e585f28d8b1b140a14dd5821210021aac355025a10c26e9c34d0c4218946e8c4311b9f05dc36e4dcd9b0e0512362c68f0d89362608d85cd1b1205126e5c037013137260bb84309b8f141436e4cf98ba633e26e2c6611b2d370e290854a9b8318b42a54dbf88b212026dec371090136ee17181451b731a3c3684db781fe100a142c11b050936d608f8121003d0a1615782849b67156c6a94db18c4609ea33ec67d0e2d166e2cd863c8ac3158431e4daf8ce61a4a2eec5dd053d360615a8d809b5b046c142c5cd050936ae33084809b5313ec0f54da7898e0c0a386c46f0e1936963308d7e9b47191c6d0c2e30be6367e38586ca9b0b03b46c24d9d882a343a22ec65708b9366e0928cf89b33195c22c8d97833e12026cac65708b2337a6c9cd010d461b6a6c8c17d021d363e2ef84328b23164407b83ee9b1b03f413c4d8b8de21a2a6c4c5f31b0f1a443a24d8581d2007a6c1c0fd04f514ce299854a9b03191c171445d833211742404d7f8332116c2404d5b824a10c26a3c4dd063134be0bb80bc9a47047422084258b96109268fc6c70e8533e61a6843099d312e410181bf1a06144a66fc1a1090101e61a8807890f70d341c7474d869a1d2e09785df0861193e0c5864f05c5194632882e28e9304742e583ab08450836295820c8e8f172c211473f88ea17cc380c70b0e011cf61bd8377069a117a39cc06f00ee1b720b4c1690e0d1cde298854a8e6317c425a85f28e5306cc6ad4723896a33e205bc189016d17462e887388e3b06bc43d471b85a6351a382c46b1a451bfe1668d1e8deb069469746d5806233a20dec1a503790d2e0d88cde846b06ac11a41b7834a06da172c2cd05c907860d481e083bf06a40ef41c985e60d2a0d3c1a70391071e0d381c6841b0b4c106434785e6)) (q (ReplayFast.packedGroup 6 0xb2a775c397120d3ba606a81869a5b125c24a8d2c9dcf04bc09383be9dcb042413d4ee388261712770c3a10f4d3b7e1988aea9dbb2bac6478321193d3a362698e8c9db703bc6e54e35874a0e5c3d146f38de61b2a679c02d19e638d2042c02d19e6021276cc11d1b9a375a76bc031037539c631686251ce13b5614382ca9da72f5c52f833717753b466208a9d066e30a2763c0691d8d05560aa83729d9f04bc1504ecd92120e5449045bb85c21af42dd4cc995c2332455c4ecb80aa0fd418c491f9222247c21e89269d932dc45658b8c8d1300443444ec782920262762c24f04f13b0e31286330b0a1702760c02514a131c6195833718e132ee2d78cba9d7f007404c40898396360a042c0890006021275ec1230539087610e853e9d77154475cc0c304753ade072800d010d3ad603981ec8f9f08740f545c7804e171a17ac2f50f9d389625c8e249c9712bc72549f9897227e236ac1a50da937de21d8df68e9310fc3a44ea1820a3a82737c0351cdd37ee1578dfa86a7115c1a94d818316360267cc45519f136760cf8d9c9b37115c6cd4d498cb23522722c4bf07ca39120efc4ed03bd3ace1a880a9071939b62588e6c9bab168c6ea426d8b1e09b2758c125085d3abe0cc847c9933326419e83251589326664c832715b93aae02a8314928305d40b681588fa33aac3e88399074a25023e8ceab0fa20e5c3fa4ead89fa0d72755c3a307420e543e94ea989aa0c5a753c051030d3a860e8827a98df0e644834acb87c60fa45c24ab398de2acc565832515792ace5598c6f866231ba559cacb15653a761938bc09d370c741978ca09d2b030c68c4c6f867a0c9c6374acb865e0c7456545c78b8e016a37cc6f90dd53a3e231846712e13a2629a84a89cff113c1a68e579ba612040b5816f0862386e31686dc9c2315742c44d6b80d607ba6acc6250c5a182a699c19705d934b6668810e9a3300c47084cef829e359a508c0271a01283674a8846941324bc4ad839d0fbd2816035820f03d1280620f8e891c6527f62658041060527e61018cee93df053c6e549e1806234024ebc3d50ae926ee35a81ab091a08ec2748e8e936b00c40628d2c93571c44286493380d607b2495c03b06051f3e06385550d291b5e09f80868d27111c4a9468584ba095c3064673909601fc3f0466f865e003a31ac4fb03dd189e1bf83448783189c31a83c08c5f130c181447189f61492184c18102e60452180c02d037506160fe8e1a8093012416740df8dde19ba007c9ab06120db431c80df0a12189c2a5800f14021f3c18083ab030a11ac0b984710c5e24b44ad839f017a1f72317c63901be1424313854b001e28043e78301075606140b9862f07360e7405e87de8c5f06140b98471125e0e9c05e87cc8603003c50086831422037c28486270c6a0c041e38a05078317046b5430188e211b4495846b12a618e4313854b06010c260078a010d06284406f8509078227f4317862708da282430583cd083e17944ac42d189d6107c1a1400f9d3a26ec1e089fd08de11b41dd8d590036126c68c89f9001e0dfc3418a1101be14241e089fd0c5e189c2388e75136a0db4504860b07ce1794499400f88da11bc1dd801b1ab2126c68c89f90d06284474e89bb05ee0b444eb80c30aa206ac06f84b5078227f427582f30f9e1b8c33986e10e121a4c391830914120db44da80610056003a341cd6301c7131c36d40df81be26d4506846f08da038c50083bb1ab2006c24d8d1913f20dbc18e89ee86030e6c4aa40e381be26d450683711412283406f89b5078227f420f80e307960dbc4f740e388d611b4238895312560e741cd87db045e255206fca0d078201ec06f80e306ea038c50484c1078227f474d8a0106021b6c4dd430180f605cc0bd846d01b604f40ac841f079e2112071ce5701c626ec301802b078227f4030846b08da117c750813301ce1a0434186850cd619e436b8081060212141cc834681c7180c75640df941a28446998a0901be3a74500854f08d611b41b589ef005e12ec1e883010dae1c242bb85e31d55037e50889bb0056038c50080df0d0a1b5c6768e5681bf0314753802b08d611b406f8e7f02662784304845e81c73a9c237846d077602fc1b580e313de1a1436b8cec9d4f0fa472bc36b13dd34ce5068d6313820f0421a89d180f60dd24e0c4c30db700fc18143c188de11b41e08a0108e21b6c1ae801d07751b6e1e08a01094235621e0c3c1136a0da4506836706c628244f784b707961b6c4dd80c51cad1b6e1e089b506c60d9c50489ef07960da4313862f0db6184412d860a8db7283407786db0bd617944f0825b14211b6e235846d109a256421d895e87833aa44e883c113761b6c50689c103fa34cc5048ea704ba28442f283cd11413a9e1e089bb0db634cc4e0862f0c4e3a9a699c35f135727bc19889aa938334cc4e04ead88d611b4755c0ef08bd34ce36d8a0d1d522744699867b0d4206fa754c46d08e2397603b850506b934ce01686db141a080c71a80b513550f061e08a0d0db70d844f7831d1d5227e21e0c3c10db627bc06d807b030a05cc0bd89ab06be28240ac80bd079e02d43c846db8056031417a83d31cba34ca1e0c46b08da04cc09e813b141227841e08a110c0e117a1e0c13d141204cc1ea86db027a28241af83c113dd1b6e235846d0bc6117a344c0190131) (q (ReplayFast.packedGroup 6 0x393e32e851481cf12fc72740e181ce00140704c0d818a030c606464b85f2192a42fc2a910bd23f647e8f46843b13fc10e4e8b897e3d725f3c50917cd2ec63248f428f9f13fc3e748a78b3a229a5c7c5d91d791a562d18ee486a7176c1a941ab83561a52325c4d5095111d63258474894b00b42524b0d95f62ec257ecafd040607f45c84afd961e07dc57f4afb95f62bf2342cbd70d0a2d3257dc20503f6080457d4afd971e2bf40fb8b0c971f080c5c74c3b9a860dd2040c13d01ca0034040421d89ae08725f4cba503ee2fa25c7c1fd040a2e3a54bce8b03fa080c52548ed952e0cf461d4827904e23b2625cf3f18952c6e50e8337163538be511831f14550f6e0328e2e87930f241ed8cae9ecf0f841ec83c716f93d9643c888890eb220440382a710e93d8e1f183cb15bd2d565e28b5507aa2f527b0ccd11add18461b686109ebf12cc6604f5d896e12c45eb4f55896612e425f8c8e9ea7115409845c78a9e15da023c0470b8d3d466db841a9e9f161c7a74e718c5a18943068e711e9f15fc6b44f3996e20cc45234f199e3229bc1978a789e330cf47aa4f0d9e1a2ab41978aa09e1b0cf41988c4c9d1728640fb8a148d0b07d460440d7945a3a2c52f408b844a022c06b819b1e9e045206bc0d701161a126eec25b0225342e1c18d0a989f2eec5fc81f3189d36560f98c5c993706cc7a9468583b21a1408949c3833637b2045cf57011518e62b38f50894b017c0fa89c2893b00c451e442989723402045c22f044a022c21480eb01e21292214c19b1bd2043a045c08b033608bc1128d9501ae18ec31c808d0172024c24e8c9b021e061c075868503b206bc00f80570c66106c2018ddd1e1a115421483729e1b357409884a11e3137761b18303071a3ce2342c62d0c4a1a1264dc0fd19352f9e25b811691db23b44194ba194d607dc526453f97ce07dc5d04195838602462c384cc8117089416480d71e1a06546ee822f01de3d346b2817d01f603f40ab853f0122022c0d6849d1e3523b647682ab110d3d6e12c81d89eb3106c6984f17835a070400f4eeb9e2e33426f6c10f022603fc20d453f8c5a1894306825f0afe14fa6eecded04aa37725f9cb2904062eba5d8cb2b17e607d45d8487990f2203c15288289d9b2df41e88b6e9d473b341d08eea90ef0c8459a40d78c6613d42918225045e1274751819b1b2a3d5c43b8c9b1e9a043c08a80eb01e2106c06b8dfd835e06b40ec40d789ea18ec31686391bfa02f40c3836906e20234098842b07e20ed406b84d709513d561988bf69e330b041228f189bb703bc13344a58336127468a80bd094a37f264dcc9b1bd2076404680931ea921de1608dda904f21dc41382a51019376e2918225045e127427a862d1bb63a7c31d862d0c721894160860f1e32091412981b30952355c0ec4f578c4a18cc752c5830b8121e615882a710f121de15882a710ed3a8e1208f111bd202340498cd284833c4475241099e22042477282411d4533ce0fa8cf29e3335b478c8d509bd305b40be80bc8a8b13942a248fd91fa0aa415a882691fb23f4153885a8be7173408d85f29b0f172c08e8441084517ce6c385f28a7f14fc1244d5b9bd225fc1cb8942834f105428a404d809a069a21dc43b0fe5114e2298d5a9eab06b46684f538a7e007a6bdc63b0c72326c6bd81d49ea303641df4f4f81fa326a7a6c0ef1aa93d2e22f83729e4f08f4793829c8b77163c13e85ba9e930c3c02c4ef5872a1f5a637cc6f0f892efe52c8327177d3ba631686331de914fe31d863901a23ba2252c49f094a14fa170c64d05c1127617c849c9e8f20cc47682af1245127617d849d1e8b02941c64f438c96193449045bb8c9a16ea7a0c0a300b1326e0298f2a958f326c19e8325158d326e5708327193537e67508df89e7f3cfc199833f15413cfe62683351559312e62d8c4b066e2aa279ec4d506253ce62478f389e77249c41a82af11dd3ce6248853e9e2f129c6a54db99b72050206bc63b0c7218cc02c840305fa035a24ec49d1e2d3cae31d862d0c7218947954f37993a0c846454f3580d2019c0c34f3380760262798c051062d3cbe27f81ec9e5b01cc0c34f2b9aae075278dccd11e36007a794c24b054135860778d609e4f05d413c4f25866e289a791c5af196d3c8627f81ea9e3f00e46724e538c5a18947294ebd857e091475e4f1d87461e8a78dc0eb021d1bfe0c582b50dfe1af47834ded824637b275ac29b1d6a0a7278cc12b03d93bce2248ef29e2f128c29f42f583560bd26f6c62d057e37b478781569e2b13d42924f1382460afc11e829c9e2306bc0d982769e1f13fc4994f0d8c5a1894164860c9e171cec2f846c5889237ec157811b0d893a2629c8e889e13203c15a88ba9e0f19042b785b89e0b073402c4f0387fe0fec08383169e030bf417c83fa9dff06cc17e8567095109061208278914f09046c64897912e102c203889e912f225c20788a697832f041908bb89dfb04940ac4efb8ade17c277cc45508611e8e1ca87a28207100408183fa9def01bc0f64ef5886605d42014ef38be2361e6c381429be71cbc6f94e9b856a2032639ce9b19220c946394ef1824a115c2184eef850e07aa700c23d19e1040e08183be999310c421581291a9521c66ae8d369003200415a887098d731ac6644bb3866e0cac5d9405b9c02016a776c2650486) (ReplayFast.packedGroup 6 0x1194231846712ce337c1d287e481071e1c232846708c6020c226896708b2252c4b6856f0dcf3af44b5444d88d2119c231844f069a24da041c08308991b5631983830805020e04183f1063a0cc44cd40838daa00843c3808308ca118c20a89528dc70cc44d446d58f0e0084226842708d2118c227834d010624b2226c02106be27b2041c3d113fd008622686e701061e1c257800706da0c0c1af8021007e0104371833d133a26344c782031c461b52373c44d0dda0cf400387870df60f9c37346fb8f0e12bc04185430bca246c37d86fd0e261c94286848b0aed1be601c809881070cbc04186f8889b0cbc37c408381060dbc1b58361000e11343c386ed07ce0cf437346ed867a2692226c007089a1b8e19e898a889b113447f833d1339113637186fb067a26942328463089a04f4373c6db1319144e32e847a889713dc27c842a875b13e4254430b8a8e18f2032c46908ca0192003c7871272130c0038a0b01070cf44d64007928e001c501833b1351002632b847a800f132c4a389bf0986124c24884ab08d2119c1d6836306be26cc5038203005a112c2f289ff037e1a64350869d000e19ec37e87111236144c28883e709120e944dc80831c1a002418589f6875b27ec27583430dce1b8c33586a30dda1bec38789af13be0eb44ff89f9140e0de42f2891b19c60f9c0fb89b9139e35743a58d6a93f30db40df89b2875b1194233854f075a0ecc1ea80c7137209344ea4947867a251c2a184cb0956263c4ce8343141e19ac2f2870f134a27e41b6898a941f13ac1a186e50a19251e19c833d064a283c247849313362d641a6894696b30c4c4d083f1133d251e4d08947133d283e19e844b06be26924ddc65b0a9526be1008d1c80cb01941a2494787e20ee247fc46908ca23fa0a8c1511b9508de2a8823692371194231891a875b1194233854f075924e649c894186620cbc4d4493993da1be619e899488971194233854f079a112c37c83ac8897119423185e5079a112a48fc01b1a95246e2f2844a9213019c03686dc868711a423284eb068523fe030834491bf105449a47ef89260c0a3f4c66108f51f4e33087368f0f26bc19e8a0e869313ac1a447398a621ce46f047859e4238c436e475d80ae1d723b8c19f08f91dbe2cb85c08ecb33140ea476397ea2fdc1958a6e8eb71d6c5d98bc08ebb137418b475b94ba294418f8a528eb3167c2004755851e37623a8c3a90845157e2b1855f0c791d3e1e68bb48dbf0f445e242858c8217341428ccd0be11ae62ac85570c791ade0c482b700fe0512106c5cb087a17b204fc09f04191a9e2ca8593095116ee27d8d6a88ff197c23f45178cb6145c2c9857b0b81125673c86df1ce903b611880af0a7a03b223fc2c31a650d661ac839288d7194c305445387f2015418c43bb89f20d72183c3131e7a0bbe26c863c82430de43178374823f197420c847e81d30f2c1f18cb28003116c0cc84810c4a1174757811f0002369424a80e9047103b61c78d43044103a620a82db033211ac074810b01da37f40558def030e048400f81cd1e0a08847a38d43071d08e64a08f4c80a3014418a411f8002116c0cc811f01de34bc0ac411f88b63694382823081bb063c171400188b61c140008097011e03bc0cc82ef021d00060008da5012a08c417d838f074a0e5c3a840018332369404b808f1d5e10642358095046216ec20a80dd00021e144ba89250ff61e1c668823902ee05240918125023e23fc4be83bb054a0eac62c8aa7066e1d3c624423985b6061c0578399128d000606e823900010bbe6fe8cd0847303746d2809504623abc20a8405011e025c22d819908d60c0c1b18493098e120422e838f0c7e188c3108f470112114c1dc82ef04720c1a177c91b124e247c2b78cae84730bbc11c43078fd21f4c3f787fd060e0eac21e8c9685df0a8c6b04239831e0e6417189391292237c366856f04fa37ca06ecda5012a08c47578415011e025c0cc846b0ee21dbc3ef8cd1073224bc057853d071e0e446f78d431a8e0882000c097011e3abc20a80011dd63d32000c0ef1aca16ec2358da5012e023c04a8eaf083208c4077845b033204cc0ad875505920004177823901ba0f441e98837170a096412784a30962353c5b18b871cda155406381f709c21a644dd8b5c81bb2df465683e9006620dc12c824f1a9e305473680c301b908e61f283cb065e2dfa000c75b00022db41f38c8104b2093c2518d4f181a1d62000c20b079a0f3c5ba8b7116ca096412784a304fa353c5b08b731eaa155406381f704722d6c35b86b9041e1a9c34f8b59000234023adcb6f18f603141ea883704b2128c6a787599eaa1d5e0188d0101bb339c06e475585b61f1c3b1876519a2061c0578399121116ee2358da5012e023c04a8eaf083208c416d845b03323dbc2dd8d608e9f023c04b845b03320c0c2488497090207bc00f8625039a08822ddc405054605240c380fd0eb237f466887570e9e1d743aa818f09ca16ea3acc75b0eb233427b7c0af1edb38d43d48e598732224a251c4c11cb2149224ac2fb05ee128c24a852506e53cfe79f838a9d5f116c7574f6b8aba09227b4c48f093214927aec1fb175d3bae07c82fd1dd53d1e79e8d4706263aac18a849900a237bc0f782209e870c4c79fc31900a21b7276cc189056e01fc76c4ee589ee149275ec19f0832)))) (q (q (ReplayFast.packedGroup 6 0x119423084630ef21ddc3f689790b2e0e944bb85310d7218f42a584c109ee12a4186831d06c20e2a1a1c597000e0ffc1df80151b4e1dfa0d3c46508c6024403280a5034e1fb400383a512ee14c41a183838982152a1a1c18308c2001c2328463014a1fb41d289770a621ae42d38dc30b11069e032816f034d0b9617286bd0b6d025631583f707f90246032818308c2001c04886b9015e02a40bb834d19f20e2c17c830d012a105c2cb863d0bb6040e00b877e812b001c2c484ab0922131c26484c113360fc450781f10dda25044f289ed137a27341a1854303ee19ac3878e4c812301940be86330712100420b863300ca05f41c48403076e001c2ad82fd070e2d6c05680a902de05dc71b8e7f19f202442c4801f098e0ddc01b8dec80cb0194667810300ca025418783f507e2001c24b862d070610cc094812d02d62d6417c84550122007c078810e892f105c0814095869a0e32048c497094e1622032c10300ca138436e838d082a024200bc4c70606005c25440918a6214d4003846508c61ddc4bb864b074a131c26484c10fda0ddc1b980950122117a270c06509c6040c00389a109c20fc418e44e18206105427044e38a720c341c8431d863a0cbc19289e289c3040c0328417000e1194231897901fe1b541c8830d1342001c032846308ca1ddc07f86d507220c341d6854b12ee139437189ec80cb040c03280070ab61574232846108c6105407f86d50d720b644cc898511ce0ece135898680cb040c1c786dd0a620fec2328463076625dc3bd877d082625f419e84e309c201942a6899d09d636bc1a1406587f60cf403289ac87f7001c2ad855d0a9a0fea032c0070ab61574250854d065e0cf403243b3800e156c2ae84a10a9a0fec2a1832f067a26b4032c3b313a6019406343b38ab6124c181836b133e00fc4d283cf1319031e232846713ca279c4d880c70766335c47f406588ca119c499836f13ca279c4e680c70766335c03243fb88ca119c4fd89d513fe031c1d986eb0dc20d0c03288ff1416273c6f189b28207001c1fd89a90c66040c4e4c55b1a6d040e3198535000e040c3bf84c70606005c32549a9800e118436e8391128e0c343bf89a185f6131c181801701050eb617d84c107590fee1fd8cce928f1ae42ad855702fe0ffa1fdc99b000e0fec2ad86331e0214d429c89470951266e00384c70efd265626084c70ddb27c41978a0a87f718cc37683fa928f005c181877e893f126c24f830d00411e1e094801e8f071e0c191833b13351e0e4f9832713410086744838b07220d5c0be87590951001e003802114060cec01089a88eff1dfc4f4833113411dfe19d832d13291d4e0ba817d1c3610ca376c62d0706380c1ff43fd82ee0e1421943fb87fa0fec0be863307211b160cf8482889b067c28a4083869e12a2003c46908ca119c2318083089a1b144b3893f000e0fc41c58f450a621fb41d28976800f277c01080070f0e27fc1e883d50dd91bee1c5838d0c6605f420146c5928e1134041800708ce118c362875305fa1dfc37d89730f0627da37dc9df0042001c3c384550df51dfe23384630dba0e2c0bb83f119f225ca3a9c6c5128e1134041800708c61d4c4c582f90efe1b744dc81770f06174c219477f810618b42198947089a1b143a9898b061e2d64231877f074a11543fc878313b11dfe04189470a6211343628b5908c611544c0475396b2119c231845512e51b164a389df089a020c003816108ce118c3a98a0f0efe1dd43b9841b11f22724319862d0a623a2473b843312de15a44288175074a08cc3f386c501b635ba4e4c6dd02ee10cc3c0c62b0c4217023bfc0830ea61e1c003844d13be251c2b7846313160be43bf878113711dfe22689df128e1e1c2b780830ea6262c31689c908660c3c23183a50efe27643c0c4170f012766094812d02d60be44fc801e939314c423188e5882e25fa3bfc463082e1fda3a9c0070042020c226894708c60bf447283f1076a0e2c7a285311d121d4c1d2877e91cb119c23188e507163d1429887e7074a25ba472c46308ce106c1de8d7711ca351c4ea89d904d627225adc38b071a18b46e44b59885610b43168dce928f11a4231844d08ce24dc3c389df128e25142b784171285283e0978d8e928f113401080070f0e11544a3476b8ed21dac4af89b90ba63a241da84550855281e232846312a5277e226846508c6254c226846908c624b40038083089a277c2318a0707160be43b489b8940f14c43168633000e020c22689df08c61da43b5895b1d120e941da87dd1dd210cc2b480a5061e05ac0968c9b13f3024c68949f7876a3a224efc44d137f119c231894c889b3af4226498f858a0bb2226c4150f0e1134227846508ce25ac22c894b0ade25b2226c415089a020c72b84150042001c3c3846908ce263a4dcc38b0dba0fc418681770bae10ca4c5cee90715246e3ed83a512a9175e2eb85db095117a629886dc8b8f12f41e685e90b8d020e0418021000e1e1c234846712360d344c5898f8df624a24c5c91b069a020c01080070f0e10544a3c46908c61bec496491b8106113420a80830042001c3c3846508c61bec4a9431d93ee0c744f64725814a0e4237dca0707c60f9c376c9ed0db626e2226c46508ce118c4b3844d1b8a25a2226c46708ca1e1c226896b12961194231846712ce15bc6cc896c889b) (q (ReplayFast.packedGroup 6 0x17f41c586dd00ca16240b780a907e238346a580151a59031e73f8082812b131c2c440838042025432b80830b4e024400383890b11025623184650042020c23389670b4e188c003861d0c32059404a88e719e21a5411981c5018e24740448e0104aa234447d89c30fda0e944bb871b0caa1acc4bd86c305520a0a063c46308ca008404185a70122001c32c866312f616244bb81dd09821394505409588c611940108083012a169c048800704fa247432c897b0b1207744ca4095812a020c010846508c6060c081897b0cb2195448e80c712ed040e0c1808303421cd4369872b0d7e0254010862108ca05840b3846303ba247408182e083bb008423284630cc625dc28588aa8307020c0d087330e32025401080070ad6187430c846502ce185c23181830a8a25da0c1c6550cc625ec0c1891c8343001c2b5861b0c2e16e419c85b683071884395872d0d7e1c2c2f7810385460ad4154885311f6331c789823304da239a04ac08308ce00843308465012a25a43328917018e195c2d38091000e162426089da812b105404a40c7800e15ac30d81610c2e150c17240958042195c04185a7012202540034083812200840818021018e0244312800708ca118c3bc877712f216fc32d897713360e943f680a509c6020c36e4103818e188c20a80ff033e21c408840c788ca119c23189670cba25aa04ac99b0b11024601080070ad6157404880950cba195c33280c7080a1054311861b08ca058430b846712da245c4b581831cd6119c23281a1122d031e01080950cca195c32e8091000e1574311856b0c3211940b0861708ce031c4b6891712d61dc421a81830206068613e8d8d11c5060e232846705460ad4154884f198e23da081c5f11b3e0b82063c021000e156c3118d36812b0244003855b0042188c232846708c6259c69b84630122119401080070926186c0b0809512ee24e41d287ed060600ec68a40958b7e1954331891d12f625e42028953114e239c06e827d10a63c1c5c7873511f61b4c15482e08123001c2ad80210c4a18841a6806587160ff436e4021800e18640b0846300ca02440638103086a008424985590ab6155c04a838f0df6281c73b8a0f0ea60ff41ff86dd0ed614c442388f512b60abc1d283fb0fba150c6d1822b121d025600380210ab6031c0488065012a03fc36a40958aba118423186b905b226644c283b311c10086063809100ca118c0d0809500421da40c18e89069a26e20c1c4630122019400381030342130439b895b069a001c26084c7086a15ac30c816502c2118c22b845506ee211c4af807b050a0adc44d40219336031c0d080950122019423084630ed2008204ac2fd05f60be44c540219d12127c01085d709520d5c36e8183012a18f20d0c09100ca281a081c09100ca11942318953018e0244032800708c60d345ac8b5b05fa156c18683f10ed2040c6e885db0bae005c26083728207001c29a8102818f024403289be81230244032846508ce39fc4a54091882a39fc6cb80910a2a05b40598065000e1194230891b0a6211644a3838306861622048c06508ca10540d08e7f0fb5019603280c708b20772032c4670122019406384651cfe25b2048c0c71cfe024206ec27d0dfd024600380910b4e0e242c48e11018e01942b5861b0c321194230861708ce35fc06e8449033e145420283df0d7214c44b48387074a245c11587e487bf186c232846705aa0b644cc8985122e238c13586fe8713001c2638938870f0ad469c87410e5e0e220eecd97018d037623284671cfe213a063c0910b4e0194003846508ce118c4b38387018e037442881dd0b12131c260834d06e507762ac855b1d610376233846312e61184224898901ba14c435c83830b110376233846308ca259c30c816502c225bc4b9856b069a1d345ac88f90ab60abc2c48285098e2742063c06508ce118c1c3897308ca259c04885a7000e15ac30d861902c2185c21a80dd0a1238dc2f6854d0ab2156c3a0873b0e5e1b040ee8851069a0dac1b88433141e05dc47c8d7d055e17cc6fd896f018e0f7c1c4c4e50b6907762ac846508c6119c1c440dd80ca119c231838712e611944b380070ad618640b2816103ba131c39b896f086a0d3422b837710a201ec14282a3055e23e40978a0f077a0372142cdcd1a71077621a80910b4e001c1c3806508ce118c4b9846512ce15ac2c4855b069a21ec22b8a0f119e214447c82af050a0774451438788ca118c233806512ce001c22a846508c6119c4b385d3069a33242ad8b58834f04bc06ec5df05390246048846700ca118c0d388511d1e001c2c1897308920e1c06e82b51232100e0ce82ec81bb01940488e8f08c6119c0d38851000e160c4b98449070e1dd42be87730b0a3a2423289670ad6186430b85f10e8a1b4c1a686dd02de029417687e701ba24621c3c46708c6001c2c189730ad618640b28617054617c43a1873b0e8a1a3c36086d31b02246415c88a311f21adc6d687e70452233a0d3c09108c601942338e8f08ca259c003856b0c32058430b858312e6161423f8919034e0e1c1dbc7450da60b8a1c4cd9b12cd0e1e2f885ef086a14241a6837312560de20d3c46708c625cc15988a2812339fc032846508ce1b9a032c00708ca1184032816f0306029404881a7070e145420984810fe20e944be85310d7238dc2a54387800e) (ReplayFast.packedGroup 6 0x10260078cfa8783003c66e4309801e18f20c3c00f030d06063208efa82e70e3c6e34135801e06bc2fa85fb0a36355c25440c1818204d4072410388122542007c00f02061a0c3378996820706040b983c10229003e18483c11ac6038c0078103067a265a482c01d03dd240633586e9140123fe06188f891f70c541eb48f999da00cc72a48df91be24b247bc437087a10fc42d852110ad23d61ce89028817102c4a647f38fb6110c3f946c18d82152a1f6c7430d8e1d0437783ec8e8b187479382790c421d12185c5490615239e28c851f095111b6236808b0b06194c2e9860b0c7a238e28d85230d4d237e1ce839f12b515de2c2857d095107862a884b50bce13b42bb871f0d521ad40f048dd8a121cda46dc31915651b9673086e51c15234602a8ea6919f110476c48a3825e177c6ff83bd0539226e3f3815890e318846e0485f832635940ab4851815a007a427cee71aa120f606283b0905337fc1b38a0e896318cc31285c085df135417742f785ee12c200bc2f7002d175e17b85d6814b0bdc05247e785ee36d228bc2f70a2d1a9e17b86a68fcb0bdc7b0478785ee3d3a3c2c2f71ce1090617b824082130bdc084478385ee3c5a3bfc2f71bf11df617b8f1a8ef70bdc744477985ee36123bbc2f71a0d1dd617b8d408ee70bdc6b4472985ee1ca23b5c2f71a351da617b8d0c8ecf0bdc669475385ee33423a6c2f719a9007e17b801e89530bdc254474989ca38122f8ce9d14b906ae0618551035505ee0bc817a87b30ad42f843c787b20f1a230c05708c10e0e06a83828a6b174c77c4343805a0d0a259c4b313c1060e32f898e820304040c143e180d61d521adc53506b502ae17b8dfd01550206015808087930f841e444d789ae35ea3a2c16d05d91cee0ce8d4c8e6b06cc0d78d088e6719546e1472d889e0d722f8c4410be111d60c6844708e9187631586230572187414e472b87e2351a38dc29d0532140c49943dd8b7a16fc31e43d78b2a137a1e3c3dd078e31ea1e1c3d907ae0f0c6404445887e1124222897a8e3306340c581890f891c063808aa106563132380c321063e2ab237fcba115391bee32d85c08ddb194c75240d7952e035a375c62d0c1d1b9e19b8bfa8cd3197c32d823085f30b3408e866881ef0aec69940df81ee037a17bc2f705f22aca1f6c3ab07da058c3a346e38a12152a370c42b0daf05ac31084808dab19141598d750e02375a360c5091b451afe55d8ac9063e2b9235ec32118e90bf615a82fc8287062c08e81428be3172c32385f08d6701fc6dd417b82f618f2331c2031755018e06287568093018c0244657804e134e25c89a6863b08f413b82750c560c72026c4d30099192e2e0862b0c1918760b582ec823f067c08f461b9952320c1e88cb68c2b18546318bef03ee2eb230ac61b0c2a2f4a30dc1f30402301a30cc32b18d9185e298838a8be702bc66d45ef832603bc0ad45b9844e07b22dbc5cb0e9219042b786f11e1516d60c98dee8b37064c77e458186ca1b722a2c5850b85147620a8d1689eb13d427b863c8a2b0ac43cd44e38c4215a2270cf3b09c220a415a890089c30a9c42f43bf8ab60efa1adc0a906b512de7aa8e8b177612b45dc44b18af6160425444a7979616bc5e7449f997632e2172c65f05c9125e16d80a700ea061a23ec6591ce511ee12e85c288df384412f423b8aa208ea140cba50b5a2e9a0f0c2811cc607821adc35b0db911a607f8597082e0ffa231c19d19b1118626e8cf103a9114603b850503d9104e0cf80fd02290ff62cc8d8287f7197c20143df83d202a43c243bb897a0f344da43b780c21b5a1d9c46f0b350e262b08248870f153c062851c87070a241244343897a3a0218ec17505390bf6323811d088236ea17dc1e900de3cb2172c5990b89068625c81a085c312cc0dc42a9961207cc58b428586ea0eec1bd42838c723824130423f896e12c425d8cc0834300b41018e86830708fc13a417195fa2fe45dd81f51665059e4f5833d13250596015813b010d058625c89f5037d04b605a8cf282070cdc0074091857a3542010c2db0a7618f2003c46708ca11a401080910206237c0488103082a001a06ec24f19e1001e048844f020600840038ebd0e0a119c23489051252101430d893b033e36640008481127a20f431182b501ba112446d89dd01fa3b12081c091000e1dfc0b0844f025a131c23e847b02d619744e3810282c31dfc00384c702c2119423480210122119c49a8459033e14547278623139216220b0c771012104b632b845108f5040e217862108f5031e22a8354814b04b43c3409192720084048875d07120c0c02081d881231e0c231802108d20e243b38467126e001c230809101fe105c4a185891a92241c18e8303007e029413e8ded1ade23740b887d10b46174408440a582c2185c72f81a08123118c2348467126e156c2ab8db681070edc2f740218206266c0108183018e020c04886250c42001c2318dd3069a366c2fe838b0dba01942c4816707f205dc0b780a50cbe0a0c0b28981074a1fe2141c95b04db0e943ee416588c6031c01081dd0c42001c2b5861902ca058430b826d01b6095412d8ef3053a23f2136c1030221077642b83a50f29060e0818083004218943108007069a1b74032816f02fa36cc08841678cb619542c441038106024401086250c42001c2df8dd3069a))) (q (ReplayFast.packedGroup 6 0x27ec64040d581aa061a33ec2450535104673c867d19ed102e205895c881b20dc4fc8d711251040e206841102051d363a683f100b127ce4f98308917b2dcc443487d90220ad445e42a7854e21f25a0c5d516812dce74d88b69153202415a88a896df0c945674aa995520cf462d4b6d81e203ac00f4b618fce2d8228bc5170b2a1bb25b5c52d0a5e15dc258466f933219ba507c2ef141d23ae2a587371d590aae47582ab10612c1658281f9172d2c9e0ff81f3162503961e780e4852b0a5406a824892bf2fbc59381f51759254e26085888e7f13045b246458c8a1cfa47bc2bf02be117a423c23d1b1910e621c88f7088a214a21cc95f12a610e422088f7108d2d9635c858895e300cc578459f8b3e137a592cf0d03f63c62581cb0304022c0c0fb8bf08c2319542a5862d0c2123ce4798a5e80b7009c02d4b01829e2c0231dc6290c76152a42acb5f18160f9c6024437886e215253dcb25067a0cc461348f391e629ea5b1c6231d052c96547832f15352c360fb82031629292e5868a4b03f6293a586c1f7040229b2581cf5d17312c061268b0085532c3415481f903fe2e6a4b7cb0312de2c925b0c96705952d76247849b0b11294e19e8a52959b0c941938a5c870f0e1c64f833d15990e1e192832715d50096012838691e707cc55748399b2a300a416ca5303ee29c2191cbbf06760c8c52948238a0607aa156c8f3105a208c156883896b3140c184496d98ba25b45e64b45943a29341018a9c83fb2c1c0fe8b989327003c4c9818694331e043b7830693b708140fd8b4513b628625a2c20503f62c525a1c8770dce07f43b1470190ee1d8c1028700905b0a94159882c905f0acc41748f385620adc15588f2968319543064b378aca0982599c1ad03821df2597c4f90db92cb62ce8d8c91f33ca416547e587ce2aea2cdc3e911f1115e22b859a897f024c04687e4897712ec25f8be717b52c8e078877c963b08f416547478a161d1a4fac5a30efd102616b8309081227d258dc5d9054127764ee82fa962f13d429244db89b617042cc81d49613140c5844b118bbe3b3a587ce2b19e2351a584c28f03d52c0615082ca95fb0d4436e4a97968216bc5a249178cbe245a507c00f0631282e337876493ff38f40b78ef709321d9243bc9ff1c5e0cdc43b4a078936352a501cae3190e0cdc65c4a018b321bb24ffcb2d16620cac51049fb87ca24a24fcc92907d220da4fbc4f713eb176425449f38766167c25449f18f7609f43e246d588721b524f6c641119d1ee63e187e104fa1ee23f9c7f3086e10e43f149eb8f9a0e6c3ee449f988a127a4f4cb1d0b5a2c7a4f3c28d02920b2a2d0c2ef062d0c7e18f8b71148e0c845bb431f8b420cdc18f8a3e8b4328f41958b6a8b3b16842ce84a893cb37f416d81e3051a1d4c0c349e395d629e40fb8a5c93bf07bc25082488a03140418449dd851a061a2afcdfd05b617fc28d85230abe12a24edc337161d27665998a2d066e2d324cacb29132a2c8a4a0c16f02fa250408749d58a6e1dd45c781ee93a7022c78a49d180de02c2477c835055623ba4dcc9b913a231a42d88c5a93a316bc2d98c5e932316bc628416782ce0cc44c847639dba31c455f831f15991b9e3b189d10dce29c24e8c31f064229e24e7c9d1139e2ab24e8c9cf064e314a4e7c325067a2a8a4e6c65b0aee272635385c09337042c08681868e031c044cd8c4693872d047928b2e937f1b743ae8ab2937b2c6c58f49b99842307c2d68c1a934f269c31586ec936b17544d349b380d61c6c0f449b180d2026228ac4c508e1141628a8504935b07144cc856104e213d425449a9838a26640c387670ec9269e2c186530c191f0663783950f8126960bb816f02b5267e4cf8a51067a2ee24cfc32f06622972414c82905660ac4426451585661452414c915056e20c2282c78d056e1f2a1aec06b0a0a350c414835c933b031468c499b98a60cdc551499783261c324cac337143d18f6353863c93270fd418a498f9d22170c26086a68f4f033400f47a1817602e40c3479f8f421e7c13e87aa8f471e9c3d1498d9daa09924c5c0a5085d262601586870cf63ada448ce19036d1e9e78e839911211e8e3d187a6930f12f44f0498589f63bba4bdc20309d605824bcc397107d25ae4b58979166e07d45fe497983ee080c58849738bd61442480c901128a0e643fc490187463bd22ebc5d7086107c614b81f08d0313ac17984b50a9e33f467b40e5818a04f401589010d0203924b7c20112db07fc5a1496b96022f0c0fe8b9292d32e5c58281fd17a5259e0958127824e007a4a8c411105525360b78d90928f0b6407e818692873a4c31c494181d603c40554745847a0ae43a24747823a190c15b84411bae347c3a341818892060249ec2b91a4924ee05582209273083c228493780a6013c0c349358d2a0ef2494c929126a2e041f18b6c926b0f2c1e68b7492533b345c4491d8baa0af4307491b8a621b741c78ef6923301cc0c349178b321702483c19702460aec0ab48d1897206e2007c00f11a10bbe00782ee8617003c18543dd801e0f7224bc00f092d13d600784f48b6b003c2da42fb801e0bea1c4c00f0711008600780208eef003c79a455f801e157a35cc00f0d710c1e00783068ecb003c3b24561801e15823b5c00f1bdd1a0e00787768ba3003c2e8466f801e355a31ec00f0ed5) (q (ReplayFast.packedGroup 6 0x6343cd878d0daa1e4a0c6c18d041a111c21d420d91e219143e541f9860e1524559822d01be0b2c16b851f0a32076412b820914f608bc6fe8bf303f210243cf42098226067c6cb83650af107e606f82a3060e142428f8519156608b416581d9036a082413d8257022610141258a7b045e37f45f985490a8e04dc1d1841b05ae146428f8dfd0a8227cc1f983f10bbe23dc1e98439067a2d1a09bc6ad0d9e1abc381886d0ca21f243e584750f19037e116830715660c1453d822f1bfa147c28c8bf31e1a2fd4106822703f213f4430880310ce0b4c04d8189026e163c6ce8883112e119c06f859083f32acc0fc8f191bc21ce400c83151b3a163e1d18432841b08bc116830714f637f428f851917e63c345fa8ab30a92142413d872d080a0e641d181d9044e10cc6ce819f1b2e113c1b2882f09fa22344458867110621ac44286410ade163c178820c905f0ab416b857904a221f445e882f108522f615b82b1121521f639c85e902ee0a62219c433117915e66b2894d0bd2264a00dc96d0032006c2bc48018b6216cc5a744fd90fa09f4400439d8596177c1ce430784f613f4183486d93e21fda419c83304fa2072219c43312460adc419443385660ac442d430794f609ec117887116c60ddc6c1822d03b2089c228839d1e1a0c1c5fa8409874621b21cec2571aca23e2183cf191e1a07e44ca427b886614842198307045e151c2a48d97045a076411386f91e3e00e4034890904f6095c12882991e1a2cdc78e882684f729ec2198547045e076437c8909045a147c34483070a92365c08988d904b2102413d831507e210341ce48d99c3a044c53d84330a8e08bc0ec86f9121208b434483071e1a2acc13d831507e22d942068829905221aa219c22f060e10cc0ec4887921e238413e895c886715cc37c4307860e0dc431d822d045e359c43880371362372c033899b0d8a076412b829f0f0a312c55c895111f90c1e117830706e238744388689045a076446c865517990c1e1b88367129a17a44388d65022608bc3c284331b3a198418347858f0a1cca219c68915660c541f884331e9521b644388b504fa21b25fec7690c192fe66d2841a97eb14143cf4bf38b3a360a5f7cbe71e992fb6113893290d721ac44f827d11012fa6077885e92331d4c6aa406f80de2462468c941044114462888d0311a126ae4d5869c925b005475f439d8f720e641ce892c97cf025c047875287a70f4c5094bdb82162f4e3bb8dca979f165c77148fb845e37f437c8689139a242447d40258b5e12bc01249c387e61692183c8710e6e18ec1838ab28e5b270c3968a2b06662882396c335067e2cc227ec66106ee1cdc5b1863b179a13f400c872c881308bc6fe88d908120b2a50dc831121a110448a4a178f221f6c22087e28a2f37f428b46bb96d6152a041c647010515565b589ba87a7286c50b8a21144a155413583d30d752cde4d8871b055927667688205137923ce52588f2820f041c4ec49db966e2f02269c4ed09a527660568f48932b26544ed89d8979b21c455987370b412f165f48c409787158435c826291eb089c22844098c56137c20448d980723b1c78f88f8873b23d41ce8deb04fa236229fc53f18512f061308e3904cd2efe25c8d04977713b432b4bb980362eca13dc75d04f52ed6298822f1212372a5cac4ed02c113661748b090611079e0f3822084f71a541898eab09b209ea570c53d176908d6061823495732e54570832f15712e5619e8331190920e65ca8839040207dc5f64b95972a2f325dac0af0441169618482ef0b492ece00c8131126d09de2ce827696430ae41148e16926b24d44e248cf85d20b9c5848e291e42332c184827313b9092606a82488af304c4007457380da0dca243c579090e15ca321c50b0c86233a4f4c9e916412eb60358bab84263cba5cacb9503f62eaa5d3ca990bca2a725cdc65f1a652e663bd838a824f0a6c14e81e3024d10de2228443086d2e1e0ff8b4c8e8f0eac3a34b7597e6319a4b7c4a116e925b65c383188cc725b4331896e972f04f44c449458eea088247ac7c311ea243a43cc879172e1fe41cf8944972f0e6c1d387d68cc708143314afb897a3302154cafb05512e4e06a8728971320a44508881056a201a5c3cd2705dd23ae475837696cb152428f8b648bc314642f0830a92531adc6c5842491df05340a4818690f31ff44c0839d1291035606880d4906f21e44778f64881b103449483e7106d2b2e31b86290b8127ee26084f50bea1492280cec9159627ea27ec4fd0a012bce01a8af295973b2456583e5197d2e1632989c89703194c30748ff87d223fa5bfc2911c7e09225bec50307b92c761338b1d04c92bc60178af095e700b40188af28e5b1cb41bd4b77879632aa4bcc08b07ae18f242bcdf512f2215a5bac4930a492dce1d68374908321043cb839d10ad27fe3bd839093f732441f38c8a87db113c23b8d270cdd01de03b838e826b148c09a402587aa0092178c43d07d90126178804885f3062c17c49d3843627fa3a4c22f13a5030601580c08b4719243a441098b46042233ec5d90cf927e607e8f4c923b196448e48e79bfa239a14ac56505291ace6fe84a88cdf071433742f988ca0be22dbc2b10d6510fe21f85b682c3080c0b047859bfa1e12454c87d1115220e45488828e5b1cb41bb427984f23c443b34837879e) (ReplayFast.packedGroup 6 0x8bc42f89cf06c610cc2aa82e280f701a420b82250456028405c807b033608bc151808b01b600dc075825704b607642588acb1a8e266c392811910c20a6475188570316050434686cb0ca236043278980853306bc16084371765022e115819b021e359470e80f901f60a640d681d704b2070c04587830f0201b448488f90a0e0c544bc429983b206bc25f40bd9bfa12fa034c22b014202e40cd822f017a075c6f689fd04ba094412b841b1e1a01a438682990c5218c4413860d088d01a64fe8ded04ae3c34075825104ba01a45998107072a184c6b68f52817b02f40ec819b1bda042c05081c513321ddc1178dfd1646015c01b841b13ea08ac55989cf06c61b6c1b68555098e184c1cac43305c73a8c42b83950742210a05ec1d9033637b408580a1038a26643bb822f1bfa2c8c02b87a1006e106c4fa822b0546046406d807b15660d8c2aa8ea310ae356c0c58bb11b720b8a051cdfd0b3d02860cd80bd014602846f48d6f1bfa2c8a146c07303620a341658131164611543a685da847f08fc25684b519210bd62578c1117c231fc26882f490ef0814527486d838a266466c8d650ec9219e34a83fd083521860d784db0ca62d822cec2ab05621672148c07301aa0a444ef44af895a12bc649483f99c220fa049c08d01261d4a42fc1d91a8e2aca419cdc71065216e42d8a8b065e2a0242dc33d0662303a045c62d011623e23adcc8f067a2afa190c0d702e20c844b5459b984e310c61a8b67018a166a373c75b0dce07d443b48539a8e08845708f3c8c5718ac31089fa90a316cc791484b83fa0cae06b832b12d521266a381d890870ac44494841987a2a641958c2c8bb737fc6a181ef0bb610aa41fc67d095120ce24c83128d0b081458341fd8d0a07f45868684905f34042148afa8f4f061c06a87a68e9f22c43a7482583ee2faa40dc913122a1f0c48689ed106102c603380b0900713dc4e184f485ef0bdc35380208fe719bc0ea44078c46101a2f6c6410bd90f1e4e281d31dfd086e10d89d081d303a41e3446f88de099a104c2090dad1f2e06283cf1a311e3e0d8878e8aab17cc2aa47a780e62dfa0f0c1fb03c114e60478de487af14e41eb41e78cba2f3a053c0a703cd11f615e847c8f3705dc4e9421f89fe087a0d9c1b30f4d1d36008874c8f272b2c50c478f93aa3cba3c6c1af135111b60d989ac886f11542364307941a10dc1834127848a049a3a7c8b71156110440647399756186a36bca090dae27aa381cda9123a11c21aac74b0ba60d5431a46eb953e0f3454a45ad8b5a2c144af42a5854a20921cdc40b1e290826104844910f108264208209074e21041cd82088dbf2bdc5a583d51675057e0af84fb1dfd1b5e1d388de8dab00b444846cf839e0882357cbab06111ab661b8c2a8c8b0e3c11846379322313230dc20d061117864b087e1073e24c22efc1cb0461087e10f8ef68433086411845ad964e257a103c623040d167e4fb829e8b3b206c425827d10610f0e1e18d2a848303f42ce82408b2330fc61c85ad1879163e2c78aa8875725f41d589748b1f0ce419d8aac8af31b741c685390631158e3ef83970f9915561c5838d009e3caa28bcb83196e0f5465444df8fe6137a27ec43b0721138600f843b15f9115e22b832f06622bb226fc7dd0ff210f43f6447b805200cc51844759aa63a6424d85d688cf0fc41de415782ee05bc0ab432d865a2ae222bcac1067a3242223c3a109c110ee05488508873013c1c8440b8c4a1baa204c0d50711101e31284de87370e6c3c743e3881e101c4b843d7861a167a196c33b065a0ce455e43d3889e18e21e5c849074a1e421e2c29b0dae0a62149c3cb05260f5a074c0e907a505fe0bf83c487af1d3c5de43d398fa0f3464843cb97aa1b7c5db43c7997e322c1e88cac87873d8c55b83cd158105fe1e183c707c605fa1e3c3c316ee32221bdce930c720dea1e2c61b078e32341e28cae86f70a6c14c85631dcd0496092842c860f216c21e885285270f8c1e58bc6841321043ca839f107d081e31586330c6e27ca0fcc103081505fe1e68c7882bf250c4e240df82be037c32d81f90a2e082411682cb060a3d340bf80ef0a2e081c6fe85bd0afa17845f384568413037c0fc865b05260824182429381be07e46fe8b6b0cb638745e1830705261702183c0df045e37f45b58e1d0cb62f0c4a683fb02be07e428b82070832105c2de88e70bc20f5c6be8eab1aaa3c3421982ad1e39057e0af80df03f2196c7ad830482bf07e406f865b02be0c162e082d78b260a4e2ca88e682bf057c104c25d03b1057e0fc80df0cb637f46b2815f0b821e041338595053e131427d89cc82bf037c103822f1bfa2dac16b865b0b7a057c0fc84f5098235940ec825305320a4c104885e8527037c6fe8b6b03f2145c1038419082e117c47d88f506e909ee15c83fa841b140c1498905071108266fe8bef1e3d081e0ec847b022507e66fe855501bd076e5f38d54831b37f41648f4d01de2f9c42f40df81be03bc08980df1c3a064c6b2894d0e1a2fe209bcbe702b1037e09b852101bd04de13d80df0caa1ccc559837b0e6e3aa422a801911d5037e18385490a1208bc6fe851f0a322fcc53d8ab3045a037c16582d703b2095c0898d65080a08240fc8137081208bc03f83a3106634f209bc1b505461e7c4368137040e076c1ce88f90b92))))) (q (q (q (ReplayFast.packedGroup 6 0x182e192833d152117ce36f85f306320f3c59f45f3879a0f9c57a45ed879a290a2ebcb550bae2d5c1e78bc68baf0f341f38b528b7716ec6a185d70c69176e2dd8c3a8baf004c09045b59a22120217bc65305ee2e12098c2c3026113d62a2830289bf291c1978a3c892b13ac73a84950cd60e9467a444392220e943e1443d96da099a1cfc6d710f2110c21e84df127e0e7c4bb44758792145a219c20f13090ece20f86e486332e3419e8a4882b305dc0b78158844333c42368694835f130402b84dd06320fcc18b8e2d035e16fc27a84a90ab215741d9853d08c101466a38ae100a2214a04fc1c501de120c4fe80ef013e06740cf8f1f03ae037c1188ae10fa1027e12b825d1a1e027c11085c31a4a040c635422181de372c03380371362075c06f825d1a1e070c0368f1f04a237f411881ad08660884319862d0ad211d474c844f0fa1027e68780ef1b96019c0368689013d0416082827487a30f443568c3e87a316d461983d1184916d661b83cd184507160e285b3808a383a0e2c999038a18ec1b780de8b3f074c5f9421f8716087c1c6459d841e07622aac0ef1bfa064c2aa876b17ce37c22b8c1d913fa037a0aac15506ed15b602287d08aab03bc4a6450393fa0762271c0450f4905e60ba817913b912162a789d6887312e40fa802d08721a740dd43b783fe00b41bf8061076e19dc33d866b0d420d1c24281ba89ab351c16ccde705b1078e00e801303c624ea25fc4c7125504ee09d8228897712f450844af8e0608c2241c10d008a2f6a240c04504610c1632d830481c3339c0704447837e058434d84891c7510e602f86ab0cf21c4469f8087055e398221bc6550a9510ce42985f288430734118440f84620f8e10a81d8835b06b411881d712890f160e681d8872b1e04305437b805a3884180435d897a15c468042f19b26320a098c2b902610a0614085b30b622f6214bc27103a903ce0798042845308a4406839505e20a5c40242f1900e08a4406835d101e067c2418415101216343308d97086a103c1bd8e7f1b7e202c40985cb05e215bc37185ec872b3af440842d78b820b5c2a5437b852e2014298880f06bb0e941bd429787320e5c1ae422984520e8c14b437b808a1e221aec80f052f08bc3c4407385f60a5c03984ff1d690bd63aa86ae85c72bcc57841f987ca364a081c1f902060f8a055c1b10ea607bc0f680ab0b690b7e0eb80de839313c4210883d19ae072216cce2b0872075211fc23f10550a6e31184e2851b2274272889e847f139441b42298742203a112c9b30246385a0f8c36f06da184a051cf6908e2028a0d5c4d1035506a626a8d0a8337066c19e83251591066e64e832715c905ee0bd833d16dd05ee650832715d901ee03d8cbc82cf00741218634825f0e5c43f40cb9e12222205ec5351ed2175a049c8731119011602280ef01790116022819b022a37a46fe809281730bbc18c40b3891e1b6a039c07302f6140c0f840a180c20d22034c3bd04c9011605080451c3e02e40cd806902161a0c0598f410696124436d8ab28167066c05080b9008a387c034899b07821a0c01b806b011602cc6ce869507e2041c148835d02ce08a46a48b211c2e378c065812f1e95059e0cd80a1008a387c05c806913360f040358037011602cc34a8291082e1a0c0838d9d051a032c53d8f0d045e356c751885704fa0ac4434839710dd032e4fe80e304c102ce0508045017208940358833126501a60508045036212fa022c0bd021602840348419082a01141b7822b045e217c53d84c503ae097412b8d9904a2149422b8f0d04ea3384059404580d2106405e8dfd0456042c0508415008a217c78c8a7b03ae09740d484571b32095c78681c304a209d4059827f06f620fc1e284cf06ce20a40658b25047e13b42f388a90ebe15b433a40cb8196050676f8c8e81970cbc63b82f48167050441582ad0ade3944446409f8af20c52022c069083202f46fe82250456028401b84150172066c059836313fa24ac1b680e303b202346df848f0956124c24081c51a8e1e346a9863f0c4618843148f450196332400f8bb3108e01140b38b89013d059e14d8167193222bc16c85f100b62b941e68aec85b30c9419e85af159d059e0b383868537210464c86eb079a0cf4621409f870e027c4358167853617c40fb816685370c9419e882c813f0e1c4208a1b05be1b24358829b10c6027c447429b97420cf45e2416794f204661938bfa817b02f405041178976045a034c0a1017201a416c8369035a066c11782e3097e042c12e80eb04a2046420b8acb0f02266c3bb829b06e204c45c0896f19910466050806905b206b426281d710ce08ac3a4803905c612fc128810b06de066c117841b072a3da44b786670a4a023441f877d1e82200c08c8166872b028403482d9035a075c05c803905c612fc128825d033635b41ca86290c623a7c307439581d6042c05083690172066c4cd877706e21df4098874d1cf90b8e0d68257097d0b660ec81c513320284034836f0172066c05e803702160f043bb808b15650a661b48e530db905062ce8874811706bc02b801e80f72f440fb8c0480d302840cd806900f60b6407e8cd91aee16647508777006e06ca03dc06904560284117807b134e02f404589fd04ba09443c0829b1e1a04662238432811702841158069082e01ec4d381d91a8e) (ReplayFast.packedGroup 6 0x238c376405380a6074426444419bce08c217ec519131d027602287af013a0e64462409d813a232402283a30f5d027629d88cb045a2304298886305fa1ccc04e88cc85fb0acc158845c813b230446580450f5e369473f8815118e0bf4220807f01391176466845d102914ee02283a50f5d0a9616e887505620a9228bc21704610f2628b83c91ece0c620dec1bd105d14de12b81d88a5714ac1184533802215e2295c53b0d9d026e04d85628a5334a418c85ed1489145e1e4851706320f345bd44ff8c0a13fa124c533049101ce299807280df14cc03745278a66233a17ac53305e902e629980b8852314cc14844ff8a661cfa264c5330f4d12ce2998738881314cc204401b8a66006a106c5330419129e29985a4892b14cc5dc40d58a660352232c533162d1136299862a888b14cc47744438a6627ca212c533141d1046299899287fb14cc4cd43ef8a6616821f5c53314150f86299899687bb14cc31e43d98a6624da09ac5330269003e299800e85df14cc177430b8a660c2a1e5c53307b90bee29982fa871314cc1c443c18a661dda1d7c5330d710c262998764860f14cc2b042438a6617420f7c5330781074e2998308830f14cc0c341b18f820e8c63740bb8a6607543b280bb0d1102ae022806b1db602aa088c3071bee111434989588157011403580ab1e3e044472d83ae8157044472d8d6b00d6025c05582bf171e090c2c484c904bd0446299806b036216140e9819317ce1554077878f02222df40f741d383a601146b38f1f022616fc2de8533079613fc5ac43cb8a6616142be806b036207b42bb87750042186c1f0825e875f16740f643819cb607ba153c25705d9074e07e8d7703a606741fd824d021d074e2cc8d770702074c12986fa83a70ff40e982a71aee0e041fe83af04ce196c6fe88a70b0a1dcc236854a875f16641c08d7704aa1bea1c0c3fd055b01142ef4093855a024a153cd77049e16641fe80450df6177a049c229054e024a17cc57f0b0e12a213cc19f19b1091e00a824704f10b4e3f08961059b0e9c4ae422184fe3ae210fcde708a2087a0b1c1f71c99050e77087a8816f02dc51d40f5844238aa05bc33d16d102766c086cb0e161b44363868f0d92191c0c582cd08ca36842e581431a46361c1ec873100560bcc0308cf70a9e0314208870f0cd61ba473a83af013a0be41f580f50d2e0b3c295876081370e641d2892e80fb01146cc819f1d7a0e046d58435089e0f2c221807d122a25943f189590c9a109203ec381044e110c1e5819f070236ac22784350d8a105420280451d7a01f43ed88c7129624344ab809b0b1a191c6c086cd0da21bbc33f88990b6e02dc0b1832707dd01f622183cb033e0e046d584350d8a10543308ebd1b3200040228b8905a61134323807c889b011475e83810cc21b1420a819f1b5610d41e58443000236645c482d3089e113444088dd103501f60c485cb023a360417e8da30b6e1b44365807d0d8e1c2c1cc84951a450b4e2e582d3000e1f843ec87c30c8216340c58d811b461b242848ddf0d2d11361cc890288870f2c0cf83811b56113c33080451b3200043c88831109a21141cc818f0b9620ec298884d106210d45c486c0879708b41c0cd9900020114221844d07021c1421a844f07960e941cc896312aa24bc08e838f068224a444e4381800201141e5844d1b320e041d28962884b04742db88a087030e042128d811221109622683811b0210943218880884b10942264381889a110c1c08425874a11344aa8e7f073224ba1c0c6cb0e161b44363868f0d923af40228007023a172c22084251b0e1adc1a0838f0bc219041d2876d122224bc16682b507b20e046eb86970b161a02226c533008a129c3ed8d990fc600043c88443033e158c6f3838f0682348c37b86d3089a199428e8528889b01143f1844d0f21129e0228e7f0ac5113602285368887011422187df072e1132169c2cd05a62302221cebd1b32000402283a507320f2c465892f12c625841698e7f0c82255408e8441088612cc37b8691094d12ce2998ebd12c214744a7858d0cca258c4aa84410b960474320819f000e10941a084b30e0e149c1c58529927a006a259c96312aa110408e868f094f1adc44e44438882172c08e81890732110c25382b505fa36842db86d10d9601f4363870b084a12563988494889b366400080450f221f343f18e7f142e1f6c08e85cb09661f6420a851d01fe113425386230da20ffc3638750896701143ef87af0a520b4c6cc87e31d7a1f8432080010f22001c2c6861f0d2e1b0c36484b28a6f36043e144b3808a1ebc3f184a7127a1efc6d687a4894f360422143d587aa391a140c281094e2e8a243c4b30d3e1c242d783e70bca121a299c5331c91121634f8709090914ce4fe8e4905be16ca23ac65b0a650f3e29b8c4e871b10ec1c643c988ea0f241f383cf1955016602c878286630cc459844df9e720cf426f45378a6e08044124537972207ec5d44483942a21dc52f4005800a06ea02dce130016016a0bcc17702f107160e2848284831cd4120420d8c420832171c2ff05c50d6605483588437013c10d44d989f635e2053c537014d0b6e16d8b92824f37f409342d585aa13621aac45506a918a60e28bd2841b18b4106460f9bfa2ff21f6c45907d9183649682848be317c45668a528c17182c61783271535)) (q (ReplayFast.packedGroup 6 0x340434c866b0d6a018400583e7159210cc1bf83db068e0d1453b84e9083a1c7431c827f1d762a22005c0610a5212f468086990cd628fc1bf8345083a18e4132400786de270466185b3097a340434c866b0aae0dac1b0804d075201840038a45148628fc20f8626800f018417984bd1a021a8434386990cd61a940d280c100162a644d18ac915b60dfc0628ceb090a07241a382cf009204e42d485ab09de012c003400b897a04f40728d1913121404562800b03fe07d41bf8aa714ea2614105820f038d0ea656a8a4107762b42026c36f1382330c2d984bd1a021a842ab836b06c2013456a8a41027a3a544c48a8503ea18e4539874b09f61c7449a404d998612f468086990cd61a9403083a9084610cc326859914660dfc1db8e8d009a0f6c05b820b04d628d44c28a36886719ac3528a9914ce0dfc026834504d6107431c8a8888472b2451f813d0daa3a540ff81f515062a8c538828712690ea603084bd07522b2451f813d0daa3a540ff81f515062a8c2198a70875301841d48cc3097a340434f87090d421a1c34c866b0d022a644d18a4501820dfc1a38345091613bc27884230aea1b1c2d485ab0aa91a060308cc3097a340434f87090d3219ac326859906fe0d1c24586699c96291a326c061198612f468086a10dfa19ec34386990cd604f404082650c72107474245b39382155c1b5836114aa28c452d80e514ae17c439581d88aaf130c36d862f06de28bc50a8a1d19860dac514864d14260f9c00a8a2b097a340434f87091c9615346a5832507e2288a218cdfd072a16cc22041a9808a19a20a3c1d3035210c2029c14700a607621ffc9c70b12155c1ff40c78ba6031a33fca5104022afa33ccb9f1b263062019c03316a119de0168e868ceb0064754467185822d02136cebd0cca09b41d0866483b703bc16181db17d1199602287df00fa0e8c4ad4651869a2d6a30fc61f1b0e107c6d0464d9426289451783bb1429140668c899d01862a1a244c3f10629071e0308347068a122420f81c714c90c7e2808c73063e0fa41f3861918e61f9418f447988f2061a325c6530c9518a632f86288c8f0bac0e9464586c60e2a321c0ef1acd18fe5148a5b15ce2e5453b463d8c7a01f4443463d808a0e8c3dc463b808a3db231ac2e11cd2381c5b840699c8601a2295c65f0edd11ce25c8f5e887f006431a8050862b0c4c18a849b123d032e31d88a5008a1ea444e84731166000475e8229117218f445d852b1cfe22b421f82a31a4a032a31ec4731b3222ca31dc4731b3a22ca239c04508e6050a318c1c10b3918ae17382308347131423240f99a2e27f407c84150c56068c24e8315156503e631581a3093a068c68b84150c56253408780f90af20d443c1462b84ae3492314c6a70b89187e6c086f31a450a8601d858513620a8230dc04502d605d43148d648c1337f45f741db9bfa076a303c0ef04710b5e25882d68bfb17940bd438d92d20e340fb8203162517de69883088bb3054c1bc449f988a127c47645cb88a22ce209dc20502750b7e4fe82de85fb37f432d82fd0d75154e6fe89188a4f0b7c265803906050f260bf89c1079104d62fd813482c712e40b1430183fe0c0224ec0fb021d0fe6107852681a7034c1fc42e385c6172a01ac035093905e60b58178852305dc148407382d601ca0e4c5530391049e2ec8126852305ac148445385960a2c13243f987f2281c22945ed9a8e037a2f0c19d1bd916160358f3289071614241820303fe2aba2efc7bb07421ef22e8c3a312410e365a481f5180d024623e8255012100a66fe838c804700a47378a5100462bfa03ac43b003e01d436e43eb898e15741f545cb95e62bfc0158b5088b70114677407180e201d603a818682b7066422d815a888f12e422341479bfa359c0358147029606cc00f89b3042207ba1a7c34f17311216242898689c32dd42708b8717ad13861008684819306741768d2507f637f468881030191045602281428193067408a80fb022603246888625158e351c0ec803d158e138475542a5854a21d2220c6050e76110209ac3af0269171e5708f308b7f09c43f94459808a18241b284590a421cec32287d088db0ba423645bd9d7a1f422dbc607015511ee01a847a806700cc0188ec0885b1b8421644d38062080472042ab83ee134a02cc1d700b10a9615282aa8b6711342fd83af05dd16967b4896f16e514ae71a8e58811b023403580670a5516864968ce51275167e6818e7a895f0e3c257459996ce0cf451c458d9bfa123c24c859e805f0b044da4029805e00a401a8a148b1700642dc43b18bee17f40e9410583a20412002c4bd0a9e171c20f871f0e4e1ba435180050761091e04b808f048d161e3f981d88163013c0584247848e007a199c587066a0ccc5754587991e0cfc55f4585945a28541008a1e8aef12e44c385e51355158e6fe84e08ac31a7c2458670893b009c24e40658a620d3403283f10c2d064e0c98dec8ab3365c20d427384e6061a029c04f00a5129e1f984a687d737f43b9416987d60762003c00702d115560038706872b15fc2c3877a8617194c1ca414382860e8c1d288b2860b14843e842fd9bfa0bf41b7830511ce0b7c0ec84dd15650c1618285bd0ab20c2a254c2b303610b5e32d82d685df13042fd851b05de12a229dcf150796128a264c14f0389027e022809e88bb) (q (ReplayFast.packedGroup 6 0x121c0fc8ab1097e2a82092c125062a1954020822f0d120db40ff887107de2aca18ac041086e37f402087871ab10c1e515820515d50c160208b6285ef150c54d42b5856a225217ac0c11ccd0b8642d84df11fe115a16bcc8b067a2aea168c2030be1071e0ec8369137d001e0228006808f132c36d4017808a0b5c0238c67002e3c32023c047059e0762023c9cf0eba0df42c7872b18b2351c1f980451e1a0b3c5d784b9155a009c0e381bb0d3219ac023836d06c631841688c54808f0b3c2848046838f14246fe8b0309c21614035820f038e07a216bcf0d05ae2ab4167804118ce15045d7822705c22fc45818bba85c301046338541175e01142288c5509d6195c27082250b090b5e0208c67155a089c16b84eb09da31542288bf085af01140208c67059e2ebc25c8541004e195c58184e10b0a2eb403585b90c2204cc68089bb09221a741b6871118c214342f28c6904aa271c05b87cb18b10b3e4fe8f0c85930104096c045002d011e5d78c6709722ca40238bf1025a2ab2023cc6716522ebc27082c917ba12e455680b5008d0b265d78c6709722ca401681bf09c2388c49c8c5484db01143214239883a0d22092c041024908c65ce8b190406305a115c6451565086602089ba8413010443841ff80821cda0fac041045e15cc4f741c99cd21a7438881631e31071e02b82471c55014e0a58052836f114478c41b18f560e8c45a41af9b4e0afc00983808327083c71441818082131474b41398b9a0602082c78304960412092c2c90f09002600480410c0a146c0228dfd0bea1cec11882f70a3618146fe86030bf6156410385f5088601046cc873b1ea2086428b82310426156c0d681d881bf007430640098082180c004856d0082020e02284408083037c559851f0db6151c2a48041060e27f409c40418a920dac4738d970a9208b41b0851f0db60dac1b7808300820482041c521045e037c1b0861701ea0dac1b785190a3e076409c866f0b92020c2b5826708a60a2c1e38124831f1afc79b83370c31038609e83e701c2261a0c5c00101de064a0acce69036e0b840168b3081eb056448040df81ea351c06f80f51a8e140a07ac0f50ae1056625487a281eb147c26e85470a92089c07a414383162a4200bc0071b320c141b0838f0a3637f426189fd138204e400b8b8504ce18ac6f640b384ae044a04dc5df07460e9447440178aba005c3bd8b99061a02ca003c00713fa063c0a14007898627044fe813906d605641b087051e2a3b940d88007085a1d2c58e89c4800f27044fe81390c720dac2618f151dca06c4382836104620e3c00383c90135001e261836106d61c14118838f138227f409c86391e2a3b940d8847106de001c7b6807d0be6175c0fa81ae8363128c1e58512835f0cf442a415986d6130c78a836f06c227040ac86dd00021f420c7c36109860dac0c7836f0a4a3c546fe87d10dba0d6c056877902b1063e1b584c31dca3c541b0818f02223744104418f89860d84238836b06de063c7b48f150b5a130c3e8838f0dba05dc0b7840f03b211b4184419188c20c6a0c7c9c1027304e4132418b86fe2a4a092c125057e349a09cc25f0272151c2a484ff1d7a071c09c85470a92097c27f836b0c0a07640d783cb0b920d84151836f0ad608b42a3838b045e020e28481b11202020c0c5818f032208e43ca41c784be181409c85490a8e0ebc6fe8519131e254a09cc4c304be18142268f1509460f2c089413784c2038c12f40d581aa04dc0088013002a00fc020803b1aee044c4a68d650272105c08f8849072104e620b80c50c66189431684b10172131c721842f02723ab41bc86ed08c904e631686251bce161a09bc0d51aee0c0c4fe8da7091e170c20b84b1008a16f426a81d8823f01142de40d581aa00fc12880cd008a37f436d85451d86105c2de884909f903560628dfd021e359409b894d19b2043c07d80c50226105c1de8d6503fe03540e389fd023e011442482670b7a3acc2bc839106c20d8c319862505ea072206ac0d5038e031408f8dfd0222117409c41ff885e37fc2b2824883930e340a141c78226105c4fe80451bfa131c2ae894d0b7a21244ff413988d633642e740e5897a11ca062c0c50b86038c08940c5882e0314072894d02720d7c05941398962369c1af853281cb1b6c071848f06be12c479f40c586d627f40228dfd0b7a196c23a89bb10e20b5c1f5852d1b4e131c59680110b0d02ce36e8f3f01662532060c45707d2137a040c06b008a372a030c22b04d9013610a81d480971d741c78b0e80932d740ea400b889a130429d400786d60d841b785571382330c2d98007001612f468086a10092013453981f50095013666184bd1a021a64335804d00c207d453b813d07ce039474a8a7508ce29a2030c37b027a29dc1ed837d0eba0762026ca45146a0f6c279837d1c661224521404b95aa29041f38b9680930dbc4e08cc30b66155c003800b097a340434d866d0d3e1c24350867b0d0e0dac1b080490eba122429483a90096290c54a8adb14ca020456e85af09a20e94273404b8a9e012c07286690b31012e54c8e4b15c9012627d804506d60d84261891b095d002e1b5836115d20c6456c813d01ca018436a8adf03ea0fc453e862f062a13640098172800f05ec2d9836f1382330c2ab836b06c2001c0058ad507ce2902005c529097a) (ReplayFast.packedGroup 6 0x116418185bb01be24ea00ec0c70042146c0048523040e01046a484810036029400e86b30536094401181d8803b0084004851b0a46081c0528db7018e1b6c31280411a92120422c81cf07ae0c440ec81c1013e14041ba8e5d050a007449d40238bfe194c28d80090a46081c0208d490902006c0e78215019e0a6431280411a92120410a80090a36148c1038653039e033c1c886b30a9a17fc107867d0036098406686db021211642f1802300c2022c29c80f3078603a41e88293066e08fc628863706b903ce31e82a50cf1018629186db00c1033e3ae8f511e05029601085ff0a360024291820700823524240801b014a075c0e78eff04c102960638021019e148c36d85ff0c4a002428d8d490082120422c81d90382027c128893b014a0ed40798019020e0a12079c0411a9212040e085ff08b2049c2dd40a58d6635744278407062202946a18534818f00842ff86250a360024291820700823524240801b0212098c13381c103ae031c079815f0ace101c188872881e7146c0048523040e01046a48481003617fc084862504ce075c0e0865313fa116420686650c7a35842cd8533051a26f4272853a818f01046a4848102ce2342010c51b0012148c22180411a92120429e856c803717ec2fa802105f1004615c82e905ce006a004c011008200242628f151ed2149427c8f43008215b400880090082131429284f91e2a0e2a008c009008225bc008406181e2010a02cc5c30222156416683ea802301641dc80c70012018426085890cbe11fc22f80f30aaa34ec17284f903b2088c3f9801109e60482079c00900150186063800900b20104030841b0cbe11fc13d819d08be044400d80d5031d018603089c1022501860308103001201640c5845f022203ca030c0c700120164020847f00c2117c1e440c78082031c24040f382fe0bc2063c0090082031c28a84c51e2a075c46840c7808215b44248de6817b068c0ec4083812e03ca004c0830bf217fc0048041058a0b0424080af0a7a0e4421f80b8810700240b784590082020c20d843108160cb41b086dc8107148c28d80830a090026020800908b2146c29180bd0836016402081131d3204b40bf84e6817b160c2824009889a148c2bf82ef0011016602c80bd0702032205ec059058a0dac020896f017a13dc27c8cc8817b01041b58525098a07646a386510ad5016602080bd00b2031c0ec840f1a8e145c1c8856c818f010428a84c5073a0d4c2924059808212040638059069a15b2063c5230a3602f430285050ba60104240836b03b2145c0e7855f1eb210ba05ec04106d602f4063812903b2108428b8135087904a61b580bd008212040eb80590252228c6a1412980821204291836b00a200241cd88d080b3031c29a835502ea05dc094805100b102f6020896f1ed210ac28a84c5035a14940bb84f9017910ae020848103b216741568e93178211341d6842b138a36cc12f42f185e22f221c0c3fb08350dae1c0836b06590e0620d8455001601047b4836509623cfc2b64347874a0e841a34319808214241d283a1068e0e0418d84870c9e1b44363861f063221ec2404399885a0dec1cc8948885b0e941cb842c801f003c18b457b808225ba2bac459123915ce020811482df01040b780af1a9a12022b5c0410ad9159602082ac8ab727a44008a968ab316444288cbf0b6232d22abc52902ad002e020800a88f701042928f15165d0e7e1d1839e810701042bd85f505de020a1ddc5d1078d089661e8c430b3230d41dd8ba4806b1114279403388f600d40194045808a0892150c0450541037e02280de81eb011407a41b1808a06c2218c045086115566fe86288a9f011448045499bfa169217ccdfd05f1151e022862a8137011404d434f9bfa0d3a03acdfd00e9151602285848a7701143394533808a1682123cdfd048d02c602280b08a2f011428b42ef9bfa0bba1cacdfd07290b4e02282d28a5337f43bc45219bfa2daa28fcdfd12cd10f66fe843c8a330114799440f808a103a289cdfd16d914166fe8b848843011421041ad808a06b205ecdfd017909de6fe82768a0337f44c5421b808a086a0eec04503b910ee6fe843a840f37f410344ff808a24b227ec0450f3d13ee6fe8b9889e7011434444f1808a21e2277cdfd13fd139e02286d6888737f422144d9808a27ba26ac0450df113460228f1e899737f444d44bd9bfa27221eecdfd07b912be02287a28953011428244a3808a26c2243c0450e3105460228150814b37f405243ad9bfa0eb2242cdfd0fcd03b602280ec88eb37f43bf4473808a3b1a236c0450fa911ae6fe876888cf37f43b34099808a0262230c0450f59007e6fe801e88bb01143c54441808a1e7221bc0450f6d10ce02287b2885b01143eb4423808a1fda1f9c0450fd50fae02287e087d301143fa43c7808a1f1a1dec0450fb90ede02287b0875301143ff439f808a1e5a1c6c0450f310e06022879486ff01143fd437b808a1ff21adc0450f690d1e02287c4868b01143e4431b808a1fe218cc0450fd90c5602287f085770aec66380f6845f1674228405380a60b3c5274225824606343a5815b073d014e54681b5008a005c18a8f0d05922abc2a181d90b3a24e455284eb02c2287c1b6803b0b0a2aac1128053045d0c56786831505922aba18ac01714da13b42a181b514963892117c017016e)))) (q (q (ReplayFast.packedGroup 6 0x1745bc803113c238941558699091613a45ff86b5044e3bbc0f58221182501760438ca30a82054c104822d014a2ce40df81610d4213a4276867b17fe16e402e8cff15ad0296092803709460292043c041086a0dcc0438b79045a10d4020803f04120de409284730149021e25c85410062278471282ab0d4213a45ff867b17da2ce409e8087027701742dc41398a82393467b850f12e613a409c836717da2ffa09ccbed180904d676b8b70825b01042a08aeb172a29e2094c0410a822d345158b070cae13b427585cb1629030e52e8203145502de02082df03f9020e0e2808f0a51011e0038045001201045598481082a0142022c0070659002e004837100161dc2012c053002e307463280b7004a315a015c4b90ced00162f2802a800704a454782c9153a04d454c8003000a2a6c2a18047149a030c2cc8083002600ec5d58a1d168a011409e8447019608a42d38733035d030e0018005008e29340948a8f05922a7454d8543026a2a6422d8a1d168a00b45df80e3153d020e0028047149a04a454782c9153a2a6c2a181350b32020c2f18ba7153e030c0b080ab1439049e25689b6818704a454782c9008e001454e84eb045e2a4a041c047149a04a454782c9153a2a6c2a1808309d62a4c1b18b450a21020e0238a4d02522a3c1648a9d1536150c256850d0e2e1a8c4c38da7153d011e0948a8f05922a7454d8543095a001400181351532095c12582590b3229fc54f855101862e9c391871f0e421ad4388823b0a1a09fc275812c808b04a454782c9026a2a7c5d38a99153a1664015c3e7010500160948a8f0592001437f8a4d153a29ac2768a9b0a863892002ca6b0006001412b8598800b000c09a8129151e0b240028ba7008d001609a8a9902522a3c1648a9d000a2a4c02287150cf600ac1b18a1c805704f40158184808b0114001400580060014022c045008f096454f404582522a3c1648a9d09da12d417b850c800b0d04001813515321c3c389866b0e120f6c705837d0286107c54a848911da09641258a9f1536272c53f4003826a2a640948a8f05922a7402985eb008e2a4c09c8a9f096a000c0ae80450b3229ac1f381e103f61b941d98a7f083a18e454a400382722a7c0948a8f05922a740238a9309d604d454c80530bd629342698201135e16640028e270e1e2a54001866b04720a0a022c13502522a3c16481390c26011c54c8a9d00a617ac0ae85990276049c03584d1134a357c2938173008a13c470b815b1afe083c6d8829082bb011c09a8129151e0b2404f83788277098c09cc129151e0b240238135097e0de2023c053026a2a640948a8f05922a7409c859906c628741028a9b095a150c4b987170d46011c54f830104ba2932023c129151e0b2454e8205026a2a642a189730e2e1a8c1a180471499049e0298129151e0b2454e813501b6049a09cc053026a036c0948a8f05922a741b18127824e287209ac129151e04e450e89fd026904e6094836d151d04d60948a8f05922a7452681a106be2a4a057c4c500821204057847a825b350c549412985fe29ea093c15d0275047e0ff8d99095d03160938f570252160c3c080090616006c160865303a61dbc2ca80c5025a095c4a681351a863d0c08f4135803606542c187810ca6074c2c982c50359047e00d82c11a860e4c08f412d8b061e0432981d30b2a002418580c5032a0f743b78a01109204b409a83670a0d04d62c18009061603145008321025b006c160819303b104a62c180090616006c1608653024a28043b782df018a07642f681931685049e08a85210e65006e2c1801b0c9504860008dec80e705d40394109855e04e2083c57508f9040e02086708147124405140f38082152a003c041000d03a602087d281bf010428a40cf80823da2066c2a31781031e004873c817b01042a440a9894e074a039c17900e5029622d8b00800b0f3400240a389420d3a045c0ef0aa5020e25c81bf0ac233a2030c36d097e184a010c62303fd007600b833d00a5006e75e8009803601040038021001215cc00d800b08ae101400e804100b2018404183a50cca26042b788e481070104004801b004210142b9800b08ae007402c80610ada0ef41f4831b0ade0adc211852b063101861d083a30cca0dec6b9856f078e14ac1bf405983ba0e841cf405785d2074a010c00901fe007400d800900421d646ea84010c6615ac1c882d90152076402b84d513fa0d940c04057871615aa010c01b0012008402b84c107fd015e010805700b2130c196405983ae1d7400480410b6a006c02085251e2a00241f182230b02199c23283f70792016202bc01b008225bc7b481d90a2a131402b802280b30104332801d0036112c02c40238046120202bcd11001100862e180090b2e006c260857d0b8a197c010865f008211c47b481d90352008e2e381ac8043015c3ae84dd0aca07541d6838e803b006c020801d057e048c05184c1098a376a00ec041003a1204161802106e23582010c041003a12041618be8803b00741b2838f0ad5007600d8021003a085410b80090046018426280830ad60e44187848507c1018600d804108f615b2011c36f0c0d008602084710986176a00ec01b0082234431986250179006e22c801d0bf23584020801d0c5a00246a485d50a36148c08482070902006c2fc89db08d6073c1eb81c10ba6) (q (ReplayFast.packedGroup 6 0x267c3ad897b02c22ad427681b68057012401a8531043203a40108541067a0ce401682090082089c015803100aa014c5138a5915c625ec5694055808215041af8451069a1d3c31f405380820de422f8065083500c60248021064a0cf40168041044e120c06b803105960a1c58785708057012401a82270056014c228891b0bd2124436d815680a714e46b0835f0bd202b42ab402b8092181c024804100420cf402980d7005600d4298821901d2089c0d8835f02a6330c00185af0ae2212402a80dd1c5501565778ad9024e2982029c035044e0afc1ef4049806a14c4484822b009200ec182822708ea38ac2b84049806a1504298822b1212008419e832f0082089c4cf875b00923c3433f805308a20dcc55a81510066049a029c13514dd01260108541065e01043ad899f067a12dc11384d90066137c0248a6f03ee167c0b1404988a224cc70b828706e62ad4274827f161e216c2db82f314c606ac22b403580420c9419e802d008200d432d8661095e153c07a805300aa0124559805d070e0db42a281af0bfa2b2202ac0350cc212bc0108325067a010401880498eba15c201ac0f30a5e00d4257804900563674189402b80420c9419e8041044e15041c385f1144600ac0b08ac309da114453840498a8203cc01a84af1afe0084192833d041201045d684f307de2acc1b6803b0fd2369c0e2838714e22b242f8817b147e13b42bb40358a5e0084192833d008201245d688f300ba0c5c7988055006901764168386809314b40108325067a01040248031870e0b44511402d860a01041138021024a1954399824303fe14bc19e8325005a00c4024896b1e4216e40098da7020501262978041062e162c06b403180420cbc0208ab302e2162c18b402d8caa047a010c021005a03a411385310e66082416f85710be22974715884906762f2c03289f90222117c5e8402d8ae21d7401082df0be1009e35e8c94804301040108027169a00b40968c09016a1292016c571044e01040108aeb005a0c9c64f8e2b06821d74025823d07bd009e0da81250c12009c018845b045a0122018c22d0c1213fc0208021004e0494165805d171600c41278b1100be0db41df8c8f01ce32c202fc609005a0d04020820905420dca018c02100822e2c01881250c120bf462081b519822c740de86a10db233b4647836d197a0f9c31e405d84120292013c609024a0104010802d002e08b40138c0903e6024c17e827f0cfa34d43548699037212ac2c480e4804f01040108017045a182409281b501261514040825f047a15c41138e2b0ec500860168541097213ac02e80171c4a07dc02f80270266023c04b814f029205342b8822707b2007c05f806307b2025c047834b1c2e12640ea878d048e008405840638eae2d7a013c0410a8200b402e801709d6389402f8125045a018c0fb8027010a116c1268be4810b01042a0802d00ba005c2758e2500be04941168063004e0b2c113857103ee02145f2823d1c560462042c1b50091018e0da89e308b60126055898c804f08cc02f81250a8200b402e801709d6389411682cb04fe0bf4113857109e607dc01384290d321ad4024806308b62ed40e2819118020ca45fd4063836a2d7c0558264809308cc0da80db046a0994134804880bf150401684eb1c4a017400b897b097206d402080b7163e08b4113805f15f2278434c869d0d6a1c4428685e300c62634165824f04fe08c411a826904d62c2c7158a2b064e2cd2031c4b90a8200b44bd805f15f227843508687006213ac71280b700ba005c1138b09068204cc77880631cca2cf431c8b1880bf1504016805d002e01041a085d9005a13ac2a0897b00ba005c71280b7036a010458f822700be08b4126823104b62d3c2a8817909720bcc0d282cb04fe021434c869d0d6a19ac2468711046e08ec267850d04d209ac00685e516160d245a38309083a067c22f40858a8200b44bd805d002e096c5a784eb1c4a06d425d80c280bf096c5a784b90a82178c28687170d4612ec515405d89d60804712402d8a8200b400b805d0402017c04280871672058421c82270a2213a45ff81eb03da179c0958ca704aa082414e408791ea00b400b805d04021504712851109da17ac043835f18090216016801700ba080425c81b90d3a1c4409c405f805a005c02e8201097215040428b79037200c471286a10d3a0aac274867b0e222ffc09c8017167204ec0b2405d805a005c0208ca5008201745a683630281017602088f5181207cc02f86d5027e32f41af805c805b01040168ca511ea30240948363169a129402080b515d504a6016804100bb323c0208ede805b150402e88f5010a00b409480b7010e058c276871702c21a8c7348b3082530d9c0fa408791ea2fdc2a081c8805b021447a854106be0d8c05b808709da301458a802d177e096c6054087844e06d42a081610251021647a84b90a82021c1af8363016e021409ac4ed1c49021605b8c0516be2c5409e8085016a29e2043c1b511ea12e42a0808706ce02dc17181bb0d3a1c4472681c917ed021e0da80410a82021c0fb807b16be07e45fb40878972021c0b187170d4639a409a4087980a2d7c7228bf680bb12e4618805d040607dc59c8bff045a089c0928e1708b6279c499827f050e2de424c8c1313c21a6435a823504d209ac5f180bb029a0c2202ec4b90a82) (ReplayFast.packedGroup 6 0x1160008043074a1c1428e838d07e6113c03e87470629010e6cc803780aa0e941d4402b93fa031a012c001059500866ce8050801700246cc82c90016033c2bd80070446007c06f84c500422aca00fc00703b1002e00480c3000e03e40ec40078056007c6cc8025008a075c0058415000e351c3734025804a00ae00f820f00563494061402b841e030c15c83f8803f002400f802583ae002c01b401f8056064c00f820f0186075c004804304be069c15d861d004a19640398090804b002c012800908be0de2021c02b0f36075c004800b003e1384148804307fa00b2021c20f003e030c02186230805010e015820f0186007c0eb82670522010c175865f0cb22d741844043841a083c3f98019096500ae00f820f0186075c015825f04de09c43a287cf05f6208c323402b841e074406180fd033a01bc289401f841e030c1fc8287004a012c107821f161205e4061813301ca0ba401582d48017007c0058057008e0ba41738061004a0554021804f091e126c26e805e809f015c0eb804e803f002c02b8059008e0ba41738061004a0554021801f03ae0fb402740619b7a002202bc0c3042a04a4023806c803f002c6ee801e8017002c02c8a050016075c0238d250012015a005c047003e075c061820f0016015e47983cf066e2c0c00b8c0903e63b4a005c0091b32002a023c047001e044a023c0e3003f075c012801f04ce015c061820f008e03bc007836f00ae030c1b681f10c2a0e3c3b880e8808f075c00f826700ae030c1078ddb038a019c1e788f3066a20e200fc1d7008e046408f8061029e111413280d1012e023c00f4061808e030c0128061099201ec1c7836d0ee2037203dc04703ae047c094806d804a26fa033c0091b320112030c4ff008e030c10781cf024a04a40eb80250226003c03080091b3215ec229806680c3099403082cb071227146cc80c50c02103431e8003044a0cdc29f406184ca0a2c122806080cf030c10781cf03ae047c0948025038e018628384cd0d65011e02b894d03ae015c13282e705d201641118047030e09bc26b8408808f015c6b2404386e61c14004402583ae009402380091b320da41b28361017a1c1413381290232010c0338eed0ac61d7403040678332132a023c04706c6019c3ad893906c601b40fb8f1880db0d8c4cf4067808e0d9c49c806700da0f94197807a80db011c1b1802509bd019e02383631b26267a023c939006f035c19e81fc804b03bc03383511272009400480370552011c173806d03de0d3415c82c5092a007c01f80c680db0094004893900ce0d4401b81fd070a0caa023c06706a20464289403780ae00dc04c80c30232007c0a58046804b019c1a8802500ae00dc04c80c30232007c0cc804787c607ba012cd99127201b4012804680db01b46ce8d4680db24e40338de701861c141af832080cf24e43ae806100ce01b401b803480cf1d74425406186c22aca02fc36709f60372027c057033a336430d805e809b013c026405f83b2088c05d405781de071401b809900be128c162809f00ae088c3168067033a251c68b805903b202ec7158d2706b2037202bc0ef006e026402f8067094606744a3809f0106015c3128060810703bc01b809900ce128c0ce8947013e188c030c22302d1017e07781c50191016615c805f024603dc310829f00d6016401c808a80b3017c09180f70c420a7c136805f0446048c07b8621053e24cc5cd80591cb6099a02fc05f0c42100a02fc22309e60184268805f03b2188c2df861c80c3186c14f405f89e6134449981d909323c9c0ea40599b320af42ea80091a42063415e810709e6088c6a6816b0e36351478784d112660ec40ec8499052d014e16e80c28077019403f80b4805301f4093402580120d94382400f80b20d8c01280c3071e00a46cc8053007611cc6d3836d06de24ac247819f001e017a02cc9fd0076369c012805904cd017e09d838680b3030c1e28082805300941b180dd071e030a012c03b004a023c0cb8029029e34b44954029804a0d8c1b6870501ba00a436e81770bdd00a63128d32804b0d8c1b6870501ba0e3c08a80610076369c27f84f30a32071425180290876158c2bc86330c4a18b41f883f502720f0408882e7004a016415b805e80c300ec6d3836d06de01846ac82c712121462074c0f301d104ee0bd85e5033502c610580c280bf02c41d183a500bd03ce07984490a9d02c605883a10635008e1d283a108450086010802281ab008406a41398042051a09ac0210cc904ce0108546825b008431d40cb8042032a04dc021013504ae01083ba811b008404641298042145a093c02105a504560108114824b0084156411f8042103a08cc0210841040e01081ac81eb00841d5405980420162079c02110ad03b6010883681d3008427340e7804203b2072c02104390376010856c81b7008423640c38042120205fc021106902de0108924816b00841bf40b180420dea056c02106b502ae01088be814b0084469409580422062043c021103d0216010897c810300844bf406580422172031c021124d017e010898080bb008446b40558042260a029c02107310126233827480832794165403581160262018c3af012900b6241833f0cc5006e15182b100360e32010c22d004100ae10d83d904e61fca010c2df0082089c0108541065e0cf4024802b1442))) (q (ReplayFast.packedGroup 6 0x7640038217039a088c08f80050a26009c2e1801d0229009e085810d092e26fa010c005036a07645598113036a1cac42484690041007e06480c2801b0014004c0c307f6005a002c24d049e044c002800d00120da41b88705005d003601380051c2a003415c82c305d2088c27984db003e00ec2f083ed04f2075200fc1b5003e032c019811709be0e9402d400d9c2a06d4094811f001a00ec1b389be80771034395831e801b06d4061859d0416007c31a86990d52045c01d8c8f17ee077c0068e1316e100ee0da801f01960cf4019cabf0a862af2002c113036a007c17a8005001206d400f803319222cc45b880e10dea322c1e98c7c806700140da801f02b21a843438033007606d400f80cb09be115c1d282d707ce138a01dc009089e137c22b863907aa0cf455b4005800a009e0608d92800b06d400f81590d3219ac01d8c91191e2cc455e8b71000a322c37a8c7d01b218e4034841d084e0fc4050802680771d6c53d84570a860cf42d78447144100e601d80c3127a00e201dc03d00a6230c02080430e7600ea021c053118600e44328045056e010a022c04100a6230c01c8433014a00242858059165601fc021c81701de0112020c05311860ae401c403b807a235201cc03901960e9422040399a92076c0088043008200f401d88d50866029440b818900fe142c01c8d88808700040208d17008610dc1d2805c8087105404e804700860252023c0110ade046c08484490e821d0c397868f0d6e02b42d183b680870e9422e404181560e94230403d87460e84056403b8c92190402e40398892027201bc003025900be00180c3071e04b2016c4190229007600e802c80430074017802d004100be00b8003022a00ae015819f1b32007400b800303ae00bc01e809f015e0cb453d837704a2042c0388049019600d61d284fc805f00ac0cf80011b32007400b8f0d093a075c04980c30a7a078c599402b803a005c001802b1e1900b66ce885e805700046cc80cb045204bc1cb82b48007000c061401d803a00ac4fe84c7026e044c4a6846f0aba366420d80dd072a13bc18689a10db900ae00e89fd04cd007600e86db0926123c4fe8021033e00fc07180170056042c0ec8125009a03340c381190a3d00ae36d848f13fa00840cf8d9d082600dc0ec88490bee008e6f3812c8043005c00dc0c30006045200bc19d05da34940648625002e042c07580f10836006c0ce80dd061e01d200dcd25156600dc08a40179a4a1782005c2671ed6097a001c01f0016000c059400b80060cb40018017097e002c021801b13fa138200dc00b0059005e00180111372002c24f82050ab60804140809f0225000e001801f002e132400885a700360534090401b8446005c01c800709a213542998ae1014e023401140178022005c0108003000e3d6c22b85af14f5005e0108017000600ac01780071eb6167412581c30036001c53d885b05c22f7c135809a805f095c2ce402b8446000c00b821100533664000819f0c620102010c01713fa167200dc101020a029c13b4017800e140c0058b4300a2001c5708d9d01b9000e005800700062b8400b801b01ba0084380401b8006005c5928003002e001c570800b03b21d8c01c88d10cea00d200bc0030016003c4fe82a88007001c0ec82cf0022000c111800703b2005c5f4801b01da0c7401482b100560adc031402b9b3204aa014c0bf04fa021a00dc007000607640088223002e2fa400d82b1056609f40148d9900560e8440e402b8386002c0038d090b1a022412986230c1d00a6049831d1041006e00381d90446005c5f4801b074a12a200dc2231b320d1a00bc039002d000e00381d90382000c00bc06b0069000e00381d90006005c4fe8046802f005c19b89fd1831006623c80a88023007c4fe801100520cb4559804b0022030c00c82130076006c005800701ce0a3c0f283cb038600bc15f84bd0cba00aa025c03b003609643c9865d01b9006600880c30036002c0038b4315c201440f380dc802300ec00d865f05ce0044153801e802300ec173801b01aa007c00882590075004601d82e70036197c3c0852b0b82245c2c9801104ca0e0c2128ab28023088c00d865f0b82165429581c3097a236c00d847f00760ae417381830a561e04258865f0016006427981e91686141c00883570f2500ee00d83fb0075011e00589d8807700ec01b8f0d0016011c0a0804b040a0cc2025c00b060d011e786833d008e08141978a20808f002c1978abe8087002c3968c4b040a0ccc501403b803e00a600d8039005213d41964029803e00e4061800f003600d420b806b00a22aca011c62d0c66096412581c30d6627f42b484891565006e021803700363c3400381d90052095c011810e806f001c28140298052044c07f801b0076030c023884913fa095c6254029803600ec014810b01fe03ec0b680c3000e37b423b8503156605f40b68175017201442088f0d00ee1d52014c10b01fe00ec06180471d962124069802916ba27f4206401b8076006c05b83a50689006e1588037031a006c6cc818d10b20e9c0324037856600da016c9fd0059011e6f380da8047067c01140439b32008a01dc03b0047008c021404580b2241a021c081074602d201dcd25054600040218045016a00ec032818901b61c1473f8435026a021408e81450d161bc46c38d9d01e9) (q (ReplayFast.packedGroup 4 0x140eb81130a6e00aa002c00100363674424800480073af400d40018162000c00681c3000e006c6cc80010056002c12582570596040c6b28b1a801b006c004c4150011000e001802c801307646a38008801700a401c4005800a0c8a004c0050be1001e4a08038800b06d400281d91a8e367401040059566002426386db036a0764002825f0012369c00a8013098e001c08a812d1b32379c73f80a30266030c1748ebd026200c412084d6801300140da826104ca07640038023022a04b409980c31cfe3acc15c82c3092a144a002c00b000a00241b1838f06da003c0da81d9000e1dc4257400b800a0064263855d04aa06d40ec800d001216740e781cb0d6635942ee800b002a369a004c00d0011006600681b504ce001401f81d9003234c400f82230b3a07340d98079006d0066002800d036a099c0ec803f021a006400483e3039a0ff414a87ef05b500660e58008801b093408981b503b2093400680190446118c715860a803300340da81d90186049409481cf004200941458289048a06d408f84190c163b2c00c40259b320092010c1b5003b00840ec400d836a0764126801d004e0b9c15c82230019009e00e81b503b2001c0658021083200d2010c0070229007612681b503b2118c092400d929a21b424d8248800b008412a800d036a) (ReplayFast.packedGroup 1 0x2000c68b8001000603e400440038002007408a80110b4e067400b82571bd90006000801b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21433 : (runProg 6 (evenMask 217) (s21433,get4 s21433 0) p21433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5075 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1094,(R Z6664 u116 116),Z1094,Z1094⟩,⟨Z2240,(R Z7480 u116 116),Z2240,Z2240⟩,Z3219⟩,⟨⟨(R Z269 u38 38),(R (R Z5366 u86 86) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1452,(R Z6808 u68 68),Z1452,Z1452⟩,⟨(R Z2504 u104 104),Z7758,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3412⟩,⟨⟨(R u79 Z550 79),Z5706,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1737 u38 38),Z6908,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2743 113),Z3759⟩,⟨⟨(R u79 Z753 79),Z5870,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1980 40),Z7162,(R u40 Z1980 40),(R u40 Z1980 40)⟩,Z3002,Z4714⟩⟩,⟨⟨⟨Z35,Z5126,Z35,Z35⟩,⟨Z1181,(R Z6721 u68 68),Z1181,Z1181⟩,⟨Z2312,(R Z7642 u92 92),Z2312,Z2312⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5402 u86 86) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,(R Z6829 u68 68),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z7795 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u79 Z646 79),Z5747,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1822 36),(R Z6981 u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u102 Z2793 102),Z3845⟩,⟨⟨(R u79 Z793 79),(R Z6011 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z7228 u92 92),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R u127 Z3062 127),(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5169,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1265 90),(R Z6740 u68 68),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,(R (R Z7685 u92 92) u116 116),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z411 1),(R Z5457 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1533 90),(R Z6847 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2572 113),(R Z7852 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨Z692,Z5832,Z692,Z692⟩,⟨Z1871,(R Z7028 u116 116),Z1871,Z1871⟩,Z2859,Z3876⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z6224 u116 116),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2135,(R Z7262 u116 116),Z2135,Z2135⟩,(R (R Z3119 u92 92) u116 116),Z4851⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5316 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6763 u68 68),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2401,(R Z7727 u116 116),Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5634 u106 106),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1629,(R (R Z6875 u68 68) u116 116),Z1629,Z1629⟩,(R u36 Z2655 36),Z3665⟩,⟨⟨(R u15 Z730 15),(R Z5850 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1956 102),Z7097,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2953 113),(R Z4341 u106 106)⟩,⟨⟨Z1048,(R Z6524 u116 116),Z1048,Z1048⟩,⟨Z2152,Z7360,Z2152,Z2152⟩,Z3175,(R Z4887 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5082 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1102 u24 24),(R Z6692 u116 116),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u36 Z2247 36),(R Z7486 u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3223⟩,⟨⟨(R Z273 u38 38),(R Z5370 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1479,(R Z6814 u68 68),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z7762,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u79 Z557 79),Z5729,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1785,Z6915,Z1785,Z1785⟩,Z2753,Z3773⟩,⟨⟨(R u15 Z760 15),Z5939,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z7169,Z2022,Z2022⟩,(R Z3012 u106 106),(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5135,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1216 88),(R Z6727 u68 68),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2339,(R Z7650 u92 92),Z2339,Z2339⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z341 79),(R Z5407 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1504,(R Z6834 u68 68),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z7833,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨(R u79 Z657 79),(R Z5817 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1827 36),(R Z6989 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u63 Z2815 63),Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6019 u68 68) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z7238,Z2083,Z2083⟩,Z3075,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5175 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1287,(R Z6747 u68 68),Z1287,Z1287⟩,⟨Z2367,Z7691,Z2367,Z2367⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z434 65),(R Z5490 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1545 90),(R Z6852 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2576 113),Z3614⟩,⟨⟨Z705,Z5836,Z705,Z705⟩,⟨(R Z1896 u38 38),Z7032,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u88 Z2900 88),Z3881⟩,⟨⟨(R Z941 u20 20),(R Z6283 u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2140,Z7283,Z2140,Z2140⟩,Z3124,Z4857⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5344 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R Z6780 u68 68),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7731 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u76 Z486 76),Z5647,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u88 Z1647 88),(R Z6880 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2700,Z3697⟩,⟨⟨(R u15 Z741 15),Z5854,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1960 102),(R Z7125 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2961,(R Z4658 u106 106)⟩,⟨⟨(R Z1070 u86 86),Z6551,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2156,(R (R Z7431 u92 92) u116 116),Z2156,Z2156⟩,Z3196,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5086 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),(R Z6708 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2259 36),Z7595,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3227⟩,⟨⟨Z284,(R Z5393 u86 86),Z284,Z284⟩,⟨Z1490,(R (R Z6820 u68 68) u92 92),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z7767 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5735 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1811,Z6937,Z1811,Z1811⟩,(R Z2777 u38 38),Z3813⟩,⟨⟨(R u15 Z768 15),(R Z5986 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),Z7192,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3037 63),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5141 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6731 u68 68),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2345,(R (R Z7664 u92 92) u116 116),Z2345,Z2345⟩,(R u127 Z3256 127)⟩,⟨⟨Z349,(R Z5411 u86 86),Z349,Z349⟩,⟨Z1514,(R Z6838 u68 68),Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R Z7840 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨Z669,(R Z5821 u106 106),Z669,Z669⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6998 u116 116),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u127 Z2840 127),Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6063,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,Z7246,Z2108,Z2108⟩,Z3087,Z4807⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5179,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1322 90),(R Z6754 u68 68),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2377,Z7696,Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),Z5499,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6857 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2598 49),Z3618⟩,⟨⟨Z715,(R Z5841 u106 106),Z715,Z715⟩,⟨(R u102 Z1901 102),Z7043,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u49 Z2921 49),Z4020⟩,⟨⟨(R u84 Z951 84),(R Z6340 u116 116),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2144,(R Z7287 u116 116),Z2144,Z2144⟩,(R u127 Z3152 127),Z4879⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5351 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,(R Z6784 u68 68),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7739,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5661,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6884,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2717 49),Z3733⟩,⟨⟨(R u79 Z745 79),Z5858,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R Z7134 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z2987 u26 26),(R Z4664 u106 106)⟩,⟨⟨Z1075,Z6563,Z1075,Z1075⟩,⟨Z2217,(R Z7441 u116 116),Z2217,Z2217⟩,Z3200,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1165 88),(R Z6716 u68 68),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u76 Z2287 76),(R Z7633 u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5398 u86 86) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1494,(R (R Z6825 u68 68) u92 92),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z7784 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨Z618,Z5739,Z618,Z618⟩,⟨(R Z1815 u100 100),(R Z6968 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2782 102),Z3823⟩,⟨⟨(R u79 Z788 79),(R Z5994 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7199 u116 116),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3051 127),Z4766⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5147,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1259 u26 26),(R (R Z6736 u68 68) u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R Z7678 u92 92),Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R u88 Z382 88),(R Z5415 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1527 90),(R Z6843 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2548 49),(R Z7846 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3559⟩,⟨⟨Z682,Z5825,Z682,Z682⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z7013 u116 116),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z6159 u116 116),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2130 u106 106),(R Z7254 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3094,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5188,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u90 Z1332 90),(R Z6759 u68 68),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u102 Z2388 102),(R Z7720 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R Z5625 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6862 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2634 113),Z3639⟩,⟨⟨Z719,(R Z5846 u106 106),Z719,Z719⟩,⟨Z1912,Z7058,Z1912,Z1912⟩,(R u113 Z2943 113),(R Z4302 u86 86)⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R Z6483 u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z2148,(R Z7291 u116 116),Z2148,Z2148⟩,(R u127 Z3163 127),(R Z4883 u106 106)⟩⟩,⟨⟨⟨Z244,(R Z5360 u86 86),Z244,Z244⟩,⟨(R Z1390 u92 92),(R (R Z6790 u68 68) u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2499,Z7754,Z2499,Z2499⟩,Z3375⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5694,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6898 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2732 113),Z3745⟩,⟨⟨(R u79 Z749 79),Z5864,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7149 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R Z2991 u26 26),Z4696⟩,⟨⟨Z1084,(R Z6592 u116 116),Z1084,Z1084⟩,⟨Z2230,Z7451,Z2230,Z2230⟩,Z3212,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5077 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z6679 u116 116),Z1095,Z1095⟩,⟨Z2241,Z7481,Z2241,Z2241⟩,Z3220⟩,⟨⟨(R Z270 u38 38),(R Z5367 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1470,(R Z6809 u68 68),Z1470,Z1470⟩,⟨(R Z2505 u104 104),Z7759,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3415⟩,⟨⟨(R u79 Z551 79),(R Z5725 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6912,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u113 Z2744 113),Z3762⟩,⟨⟨(R u79 Z754 79),Z5872,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,Z7163,Z2015,Z2015⟩,(R u90 Z3004 90),Z4718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5127,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6722 u68 68),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2318,(R Z7646 u92 92),Z2318,Z2318⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),(R Z5404 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,(R Z6830 u68 68),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z7812 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R u79 Z647 79),Z5749,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6982,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u102 Z2796 102),Z3847⟩,⟨⟨(R u79 Z794 79),(R Z6013 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z7233 u92 92),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3063 127),(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5171,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u90 Z1267 90),(R Z6742 u68 68),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2360,(R (R Z7686 u92 92) u116 116),Z2360,Z2360⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),Z5460,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1538 90),(R Z6848 u68 68),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u113 Z2573 113),Z3591⟩,⟨⟨Z694,Z5833,Z694,Z694⟩,⟨(R Z1892 u38 38),Z7029,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u40 Z2871 40),Z3878⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z6246 u92 92),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2137,Z7263,Z2137,Z2137⟩,(R (R Z3121 u92 92) u116 116),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5320 u86 86) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z6769 u68 68),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7728,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5638,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1630 u24 24),(R Z6876 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u36 Z2661 36),Z3666⟩,⟨⟨(R u15 Z731 15),(R Z5851 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1957 102),Z7103,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2955 113),Z4542⟩,⟨⟨Z1063,Z6535,Z1063,Z1063⟩,⟨Z2153,(R Z7374 u116 116),Z2153,Z2153⟩,Z3177,(R Z4888 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5083 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z6703 u116 116),Z1129,Z1129⟩,⟨(R u36 Z2250 36),(R Z7487 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3224⟩,⟨⟨Z275,(R Z5371 u86 86),Z275,Z275⟩,⟨Z1480,(R (R Z6815 u68 68) u116 116),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z7763 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3451⟩,⟨⟨(R u76 Z595 76),Z5731,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1791,(R Z6929 u116 116),Z1791,Z1791⟩,Z2768,Z3774⟩,⟨⟨(R u15 Z761 15),(R Z5955 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),(R Z7170 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3023 63),Z4753⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z6728 u68 68) u116 116),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2342,(R Z7651 u92 92),Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z343 79),(R Z5408 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,(R Z6835 u68 68),Z1508,Z1508⟩,⟨Z2541,Z7836,Z2541,Z2541⟩,Z3521⟩,⟨⟨(R u79 Z658 79),(R Z5818 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1828 36),Z6990,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z2826 63),Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6020 u68 68) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z7243,Z2084,Z2084⟩,Z3084,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5176 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u90 Z1319 90),(R Z6749 u68 68),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2369 u38 38),Z7692,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z437 65),(R Z5491 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1550 u86 86),(R (R Z6853 u68 68) u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u113 Z2577 113),Z3615⟩,⟨⟨Z708,(R Z5838 u106 106),Z708,Z708⟩,⟨Z1897,Z7033,Z1897,Z1897⟩,(R (R Z2906 u104 104) u116 116),Z3882⟩,⟨⟨(R u84 Z948 84),Z6290,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2141,(R Z7284 u116 116),Z2141,Z2141⟩,(R u63 Z3127 63),Z4858⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5345 u86 86) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z6781 u68 68) u92 92),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7736,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5656 u106 106),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u88 Z1652 88),(R (R Z6881 u68 68) u116 116),(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u49 Z2706 49),Z3701⟩,⟨⟨(R u79 Z742 79),Z5855,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1967 102),Z7128,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2965,(R Z4660 u106 106)⟩,⟨⟨(R Z1071 u86 86),(R Z6558 u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2205,Z7434,Z2205,Z2205⟩,Z3197,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5087 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),(R Z6713 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2274,(R Z7609 u116 116),Z2274,Z2274⟩,Z3228⟩,⟨⟨(R u102 Z286 102),(R Z5394 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1491,(R (R Z6821 u68 68) u92 92),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z7768,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z5736 u106 106),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R Z1812 u100 100),Z6942,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2778 u38 38),Z3814⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5990 u68 68),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2029,Z7193,Z2029,Z2029⟩,(R u127 Z3045 127),Z4763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5144,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z6732 u68 68),Z1235,Z1235⟩,⟨Z2347,(R Z7674 u92 92),Z2347,Z2347⟩,(R u127 Z3257 127)⟩,⟨⟨Z353,(R Z5412 u86 86),Z353,Z353⟩,⟨Z1515,(R Z6839 u68 68),Z1515,Z1515⟩,⟨(R u49 Z2545 49),(R Z7841 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨Z671,(R Z5822 u106 106),Z671,Z671⟩,⟨(R u36 Z1832 36),Z6999,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z2841 127),Z3862⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,Z7248,Z2109,Z2109⟩,Z3091,Z4809⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5183,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1323 90),(R Z6755 u68 68),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2378,(R Z7702 u116 116),Z2378,Z2378⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),Z5503,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6858 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨Z716,(R Z5843 u106 106),Z716,Z716⟩,⟨(R u102 Z1905 102),Z7047,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u49 Z2929 49),Z4034⟩,⟨⟨(R u84 Z952 84),Z6411,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2145,Z7288,Z2145,Z2145⟩,(R u127 Z3153 127),Z4880⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5352 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,(R Z6785 u68 68),Z1387,Z1387⟩,⟨Z2454,Z7740,Z2454,Z2454⟩,Z3326⟩,⟨⟨(R u90 Z502 90),Z5662,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6891,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3735⟩,⟨⟨(R u79 Z746 79),Z5859,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7135,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z2988 u26 26),Z4678⟩,⟨⟨Z1081,Z6583,Z1081,Z1081⟩,⟨Z2223,Z7442,Z2223,Z2223⟩,Z3201,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5120 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z6718 u68 68),Z1167,Z1167⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7638 u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5399 u86 86) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1495,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R Z7788 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u15 Z621 15),Z5740,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R Z6972 u92 92),Z1817,Z1817⟩,(R u102 Z2787 102),Z3829⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5995 u68 68),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z2038 40),Z7200,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3056 127),Z4767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5165 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1260 u26 26),(R Z6737 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R (R Z7679 u92 92) u116 116),Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u88 Z393 88),(R Z5416 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1529,(R Z6844 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2549 49),Z7848,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨Z688,Z5826,Z688,Z688⟩,⟨(R u40 (R u36 Z1836 36) 40),Z7023,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u127 Z2850 127),Z3873⟩,⟨⟨(R Z887 u20 20),(R Z6160 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2131 u106 106),Z7255,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3096,Z4834⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5189,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u90 Z1333 90),(R Z6760 u68 68),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2389 102),(R Z7724 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3295 127)⟩,⟨⟨Z459,Z5626,Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6870 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2635 113),Z3641⟩,⟨⟨Z720,(R Z5847 u106 106),Z720,Z720⟩,⟨Z1913,Z7072,Z1913,Z1913⟩,(R u113 Z2946 113),(R Z4304 u86 86)⟩,⟨⟨Z1023,(R Z6487 u92 92),Z1023,Z1023⟩,⟨Z2149,Z7292,Z2149,Z2149⟩,(R u127 Z3164 127),(R Z4884 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5361 u86 86),Z247,Z247⟩,⟨(R Z1392 u92 92),(R Z6791 u68 68),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2501 u104 104),Z7755,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5698,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6902,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3746⟩,⟨⟨(R u79 Z750 79),Z5865,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z7158,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2992,Z4697⟩,⟨⟨Z1085,(R Z6619 u116 116),Z1085,Z1085⟩,⟨Z2236,(R Z7458 u116 116),Z2236,Z2236⟩,Z3214,Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5080 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,(R Z6680 u116 116),Z1096,Z1096⟩,⟨Z2242,(R Z7483 u116 116),Z2242,Z2242⟩,Z3221⟩,⟨⟨(R Z271 u38 38),(R Z5368 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1471,(R Z6810 u68 68),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R Z7760 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨(R u79 Z555 79),Z5726,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6913,Z1765,Z1765⟩,(R u113 Z2745 113),Z3763⟩,⟨⟨(R u79 Z755 79),Z5903,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,(R Z7167 u116 116),Z2016,Z2016⟩,(R u90 Z3006 90),Z4722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5131 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6725 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2319,(R Z7648 u92 92),Z2319,Z2319⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z335 79),(R Z5405 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1502,(R Z6831 u68 68),Z1502,Z1502⟩,⟨(R u113 Z2536 113),(R Z7815 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨(R u79 Z648 79),Z5750,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6987,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R Z2801 u86 86),Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6015 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7235 u92 92) u116 116),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3068,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5173 u106 106),Z88,Z88⟩,⟨(R u90 Z1268 90),(R Z6744 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2361,(R Z7687 u92 92),Z2361,Z2361⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z415 1),(R Z5481 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1539 90),(R Z6850 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2574 113),Z3595⟩,⟨⟨Z695,Z5834,Z695,Z695⟩,⟨(R Z1893 u38 38),Z7030,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2881 u24 24),Z3879⟩,⟨⟨Z917,Z6250,Z917,Z917⟩,⟨Z2138,Z7279,Z2138,Z2138⟩,(R (R Z3122 u92 92) u116 116),Z4855⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5323 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6773 u68 68),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z484 u26 26),Z5639,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1631 u24 24),(R (R Z6878 u68 68) u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u36 Z2664 36),Z3668⟩,⟨⟨(R u15 Z734 15),(R Z5852 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1958 102),(R Z7108 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u113 Z2956 113),Z4544⟩,⟨⟨Z1064,Z6539,Z1064,Z1064⟩,⟨Z2154,(R Z7420 u116 116),Z2154,Z2154⟩,Z3194,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5084 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R Z6704 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2253 36),Z7591,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3225⟩,⟨⟨(R u102 Z277 102),(R Z5372 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1481,(R (R Z6818 u68 68) u92 92),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z7765,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨(R u76 Z604 76),(R Z5733 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1808,Z6935,Z1808,Z1808⟩,(R Z2774 u38 38),Z3794⟩,⟨⟨(R u15 Z762 15),(R Z5959 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R Z7171 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3024 63),Z4757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5137,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6729 u68 68),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2343,(R Z7656 u92 92),Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z344 79),(R Z5409 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1509,(R (R Z6836 u68 68) u116 116),Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R Z7837 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3531⟩,⟨⟨(R u79 Z659 79),(R Z5819 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6992,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R u127 Z2834 127),Z3859⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6023 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2104,Z7244,Z2104,Z2104⟩,Z3085,Z4801⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5177 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1320 90),(R (R Z6752 u68 68) u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2370 u38 38),(R Z7694 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z440 65),(R Z5493 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6854 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2593 u116 116),Z3616⟩,⟨⟨Z711,(R Z5839 u106 106),Z711,Z711⟩,⟨(R u102 Z1899 102),(R Z7034 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2912,Z3885⟩,⟨⟨(R u84 Z949 84),Z6311,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2142,Z7285,Z2142,Z2142⟩,(R u63 Z3128 63),(R Z4876 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5348 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R Z6782 u68 68),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u76 Z496 76),Z5659,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1655 u92 92),(R (R Z6882 u68 68) u116 116),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u49 Z2707 49),Z3703⟩,⟨⟨(R u79 Z743 79),Z5856,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1968 102),Z7131,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2968,(R Z4661 u106 106)⟩,⟨⟨(R Z1072 u86 86),(R Z6559 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2212,Z7439,Z2212,Z2212⟩,Z3198,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5095 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),(R Z6714 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2275 76),Z7619,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3229⟩,⟨⟨(R u102 Z288 102),(R Z5396 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1492,(R (R Z6823 u68 68) u92 92),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z7773 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3463⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z5737 u106 106),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R Z1813 u100 100),(R Z6943 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2779 u38 38),Z3816⟩,⟨⟨(R u79 Z786 79),(R Z5991 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z7197,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u127 Z3049 127),Z4764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5145,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1256 u26 26),(R Z6733 u68 68),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,(R (R Z7675 u92 92) u116 116),Z2348,Z2348⟩,(R u127 Z3258 127)⟩,⟨⟨(R u40 Z366 40),(R Z5413 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1516,(R Z6840 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z7843 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553⟩,⟨⟨Z676,Z5823,Z676,Z676⟩,⟨(R u36 Z1833 36),(R Z7006 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z2846 127),Z3864⟩,⟨⟨Z864,(R Z6092 u116 116),Z864,Z864⟩,⟨Z2121,Z7251,Z2121,Z2121⟩,Z3092,Z4810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5186,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1324 90),(R Z6756 u68 68),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),(R Z7709 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),Z5505,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6859 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2632 113),Z3620⟩,⟨⟨Z717,(R Z5844 u106 106),Z717,Z717⟩,⟨(R u102 Z1906 102),Z7049,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u49 Z2932 49),(R Z4264 u86 86)⟩,⟨⟨Z969,(R Z6439 u116 116),Z969,Z969⟩,⟨Z2146,Z7289,Z2146,Z2146⟩,(R u127 Z3154 127),Z4881⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5356 u86 86) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1388 u92 92),(R Z6787 u68 68),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2477,(R Z7745 u116 116),Z2477,Z2477⟩,Z3352⟩,⟨⟨(R u15 Z530 15),(R Z5689 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6895,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2727 113),Z3739⟩,⟨⟨(R u79 Z747 79),Z5860,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7136,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R Z2989 u26 26),Z4680⟩,⟨⟨Z1082,(R Z6590 u116 116),Z1082,Z1082⟩,⟨Z2224,Z7444,Z2224,Z2224⟩,Z3208,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5123,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R (R Z6719 u68 68) u92 92),Z1168,Z1168⟩,⟨Z2295,(R Z7639 u92 92),Z2295,Z2295⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5400 u86 86) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1496,(R (R Z6827 u68 68) u92 92),Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z7791 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨(R u15 Z622 15),Z5743,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6977 u92 92),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,Z2790,Z3830⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5999 u68 68),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2039 40),(R Z7224 u116 116),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3057 127),(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5166,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1262 90),(R Z6738 u68 68),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2354,(R (R Z7682 u92 92) u116 116),Z2354,Z2354⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5417 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1530,(R (R Z6845 u68 68) u116 116),Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R Z7849 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3561⟩,⟨⟨Z689,Z5827,Z689,Z689⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7024 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u127 Z2852 127),Z3874⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6195,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2133 u106 106),Z7256,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3100,Z4835⟩⟩,⟨⟨⟨Z194,Z5190,Z194,Z194⟩,⟨(R u90 Z1334 90),(R (R Z6761 u68 68) u116 116),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2390,Z7725,Z2390,Z2390⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5628,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1606,(R (R Z6871 u68 68) u116 116),Z1606,Z1606⟩,(R u113 Z2636 113),Z3642⟩,⟨⟨Z722,(R Z5848 u106 106),Z722,Z722⟩,⟨Z1923,Z7078,Z1923,Z1923⟩,(R u113 Z2947 113),(R Z4308 u86 86)⟩,⟨⟨Z1025,Z6519,Z1025,Z1025⟩,⟨Z2150,(R Z7350 u116 116),Z2150,Z2150⟩,(R u127 Z3165 127),(R Z4885 u106 106)⟩⟩,⟨⟨⟨Z258,(R Z5362 u86 86),Z258,Z258⟩,⟨Z1401,(R Z6792 u68 68),Z1401,Z1401⟩,⟨(R Z2502 u104 104),(R Z7756 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5704,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6906,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3747⟩,⟨⟨(R u79 Z751 79),Z5866,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z7159,Z1977,Z1977⟩,(R u90 Z2995 90),Z4699⟩,⟨⟨Z1086,(R Z6620 u116 116),Z1086,Z1086⟩,⟨Z2237,Z7459,Z2237,Z2237⟩,Z3215,Z4902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5081 u86 86) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u24 24),(R Z6691 u116 116),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u36 Z2244 36),Z7484,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3222⟩,⟨⟨(R Z272 u38 38),(R Z5369 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1478,(R Z6812 u68 68),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z7761,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u79 Z556 79),Z5728,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1770 36),(R Z6914 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2750,Z3765⟩,⟨⟨(R u79 Z757 79),(R Z5907 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,Z7168,Z2019,Z2019⟩,(R u90 Z3009 90),Z4724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6726 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2326,(R (R Z7649 u92 92) u116 116),Z2326,Z2326⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z340 79),(R Z5406 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1503,(R Z6833 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R Z7816 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R u79 Z656 79),Z5751,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6988,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z2806,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6018 u68 68) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2050 40),(R Z7237 u92 92),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3071,(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5174 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R (R Z6745 u68 68) u116 116),Z1273,Z1273⟩,⟨Z2364,Z7688,Z2364,Z2364⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z426 1),(R Z5489 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1542,(R Z6851 u68 68),Z1542,Z1542⟩,(R u113 Z2575 113),Z3613⟩,⟨⟨Z702,Z5835,Z702,Z702⟩,⟨(R Z1894 u38 38),(R Z7031 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u88 Z2889 88),Z3880⟩,⟨⟨(R Z940 u20 20),(R Z6282 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2139,Z7282,Z2139,Z2139⟩,(R (R Z3123 u92 92) u116 116),Z4856⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5341 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z6775 u68 68),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7730 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3316⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5643,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u88 Z1646 88),(R Z6879 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2669 u20 20),Z3670⟩,⟨⟨(R u15 Z737 15),Z5853,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1959 102),(R (R Z7115 u92 92) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u113 Z2958 113),Z4636⟩,⟨⟨Z1065,Z6547,Z1065,Z1065⟩,⟨Z2155,(R Z7424 u92 92),Z2155,Z2155⟩,Z3195,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5085 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1156 88),(R Z6707 u116 116),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u36 Z2256 36),(R Z7594 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3226⟩,⟨⟨(R u102 Z282 102),(R (R Z5390 u86 86) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1482,(R (R Z6819 u68 68) u92 92),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z7766 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z5734 u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1809,Z6936,Z1809,Z1809⟩,(R Z2776 u38 38),Z3810⟩,⟨⟨(R u15 Z766 15),(R Z5963 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),Z7191,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3025 63),Z4760⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6730 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2344,(R (R Z7657 u92 92) u116 116),Z2344,Z2344⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z346 79),(R Z5410 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,(R Z6837 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z7839,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3533⟩,⟨⟨(R u79 Z660 79),(R Z5820 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6996,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u127 Z2837 127),Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6027 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R Z7245 u116 116),Z2107,Z2107⟩,Z3086,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5178,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1321 90),(R Z6753 u68 68),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2376 102),Z7695,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z441 65),Z5495,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6855 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2594,Z3617⟩,⟨⟨Z714,(R Z5840 u106 106),Z714,Z714⟩,⟨(R u102 Z1900 102),(R Z7035 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u49 Z2920 49),(R Z3988 u86 86)⟩,⟨⟨(R u84 Z950 84),(R Z6339 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2143,Z7286,Z2143,Z2143⟩,(R u127 Z3151 127),Z4877⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5349 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z6783 u68 68),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7738 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5660,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6883 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2712 49),Z3719⟩,⟨⟨(R u79 Z744 79),Z5857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1969 102),Z7133,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2977,(R Z4662 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R Z6560 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2214,Z7440,Z2214,Z2214⟩,Z3199,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1162 88),(R Z6715 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u76 Z2278 76),(R Z7630 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z5397 u86 86) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1493,(R (R Z6824 u68 68) u92 92),Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z7783,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z5738,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1814 u100 100),Z6944,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2781,Z3817⟩,⟨⟨(R u79 Z787 79),(R Z5992 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z7198,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3050 127),Z4765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1257 u26 26),(R Z6735 u68 68),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2349,(R Z7677 u92 92),Z2349,Z2349⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z374 u24 24),(R Z5414 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1520,(R Z6842 u68 68),Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z7845,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3555⟩,⟨⟨Z679,Z5824,Z679,Z679⟩,⟨(R u36 Z1834 36),Z7007,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z2847 127),Z3866⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6106,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2122,Z7253,Z2122,Z2122⟩,Z3093,Z4812⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5187,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1331 90),(R Z6758 u68 68),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u102 Z2383 102),Z7719,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),Z5507,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6860 u68 68) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2633 113),Z3637⟩,⟨⟨Z718,(R Z5845 u106 106),Z718,Z718⟩,⟨Z1911,Z7052,Z1911,Z1911⟩,(R u113 Z2940 113),(R Z4272 u86 86)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6440 u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2147,(R Z7290 u116 116),Z2147,Z2147⟩,(R u127 Z3162 127),Z4882⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5359 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1389 u92 92),(R Z6789 u68 68),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2492,Z7746,Z2492,Z2492⟩,Z3372⟩,⟨⟨(R u15 Z531 15),Z5693,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6897,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2731 113),Z3741⟩,⟨⟨(R u79 Z748 79),Z5863,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7142 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R Z2990 u26 26),Z4694⟩,⟨⟨Z1083,(R Z6591 u116 116),Z1083,Z1083⟩,⟨Z2229,(R Z7450 u116 116),Z2229,Z2229⟩,Z3209,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,(R Z6720 u68 68),Z1171,Z1171⟩,⟨Z2300,(R (R Z7640 u92 92) u116 116),Z2300,Z2300⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5401 u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,(R (R Z6828 u68 68) u92 92),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z7794 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R u79 Z645 79),Z5744,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1821 36),(R (R Z6979 u92 92) u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u102 Z2791 102),Z3842⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z6007 u68 68),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z2040 40),(R Z7227 u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3061 127),(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5168,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1264 90),(R Z6739 u68 68),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2355,(R Z7684 u92 92),Z2355,Z2355⟩,Z3264⟩,⟨⟨Z406,Z5451,Z406,Z406⟩,⟨(R u90 Z1532 90),(R Z6846 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),(R Z7850 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3572⟩,⟨⟨Z691,Z5828,Z691,Z691⟩,⟨(R u36 Z1838 36),Z7026,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2855,Z3875⟩,⟨⟨(R Z889 u26 26),(R Z6223 u116 116),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2134 u106 106),Z7260,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3109,(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5191,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6762 u68 68),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R Z2397 u106 106),Z7726,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z481 u12 12),Z5629,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1628 u24 24),(R Z6873 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2645 u116 116),Z3661⟩,⟨⟨Z723,(R Z5849 u106 106),Z723,Z723⟩,⟨(R u102 Z1955 102),(R Z7079 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2952 113),(R Z4311 u86 86)⟩,⟨⟨Z1046,(R Z6523 u116 116),Z1046,Z1046⟩,⟨Z2151,(R Z7359 u116 116),Z2151,Z2151⟩,(R u127 Z3166 127),(R Z4886 u106 106)⟩⟩,⟨⟨⟨Z261,(R Z5365 u86 86),Z261,Z261⟩,⟨Z1447,(R (R Z6806 u68 68) u92 92),Z1447,Z1447⟩,⟨Z2503,Z7757,Z2503,Z2503⟩,Z3397⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5705,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1712,Z6907,Z1712,Z1712⟩,(R u113 Z2739 113),Z3756⟩,⟨⟨(R u79 Z752 79),Z5869,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1978 40),(R Z7160 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u90 Z2998 90),Z4710⟩,⟨⟨Z1093,(R Z6663 u116 116),Z1093,Z1093⟩,⟨Z2238,(R Z7465 u116 116),Z2238,Z2238⟩,Z3218,Z4903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21433 ok21433)
