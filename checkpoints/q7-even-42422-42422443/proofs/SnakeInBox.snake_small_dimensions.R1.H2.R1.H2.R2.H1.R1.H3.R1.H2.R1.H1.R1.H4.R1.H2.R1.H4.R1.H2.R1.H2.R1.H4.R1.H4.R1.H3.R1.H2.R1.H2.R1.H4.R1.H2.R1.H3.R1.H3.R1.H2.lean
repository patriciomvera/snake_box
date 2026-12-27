import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s18660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666010240467468316) (lf 57349) (lf 57349)) (node (lf 7449468971) (lf 105015977639996) (lf 7449468971) (lf 7449468971)) (node (lf 106994141370981130044981282) (lf 9002857882564526833714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 1155211) (lf 9150666020136072118318) (lf 1155211) (lf 1155211)) (node (lf 31339772715033) (lf 1044957723861254236) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040943823) (lf 8560280153176907939914) (lf 16040943823) (lf 16040943823)) (lf 3309941)) (node (node (lf 12282159239) (lf 9150566962934502342742) (lf 12282159239) (lf 12282159239)) (node (lf 47834057990151) (lf 9003074032256896827400) (lf 47834057990151) (lf 47834057990151)) (lf 141303956283625) (lf 7084387473004291375120)) (node (node (lf 8191210140627507527822) (lf 1004393986301149204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119861130453138) (lf 7305712375291212873748) (lf 119861130453138) (lf 119861130453138)) (lf 17249018097) (lf 8043645190834743672856))) (node (node (node (lf 1006706695) (lf 1135007169977434152) (lf 1006706695) (lf 1006706695)) (node (lf 7583834129) (lf 1044957722384859206) (lf 7583834129) (lf 7583834129)) (node (lf 16040911047) (lf 9003056040948131495986) (lf 16040911047) (lf 16040911047)) (lf 3260747)) (node (node (lf 13892706439) (lf 9150449853951027707962) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232307) (lf 630578720528236552) (lf 67624059232307) (lf 67624059232307)) (node (lf 140753663541480) (lf 8707908158857985982556) (lf 140753663541480) (lf 140753663541480)) (lf 79169333821456)) (node (node (lf 101715631349897) (lf 860285394489851912) (lf 101715631349897) (lf 101715631349897)) (node (lf 15570878600) (lf 801717705391882252) (lf 15570878600) (lf 15570878600)) (lf 16846250203) (lf 136349106503696)) (node (node (lf 15100813465) (lf 860280998456541222) (lf 15100813465) (lf 15100813465)) (node (lf 1549304248956297302) (lf 8560136008302017871892) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3211529) (lf 8855446045267516456984))) (node (node (node (lf 22541666164743) (lf 14362001448) (lf 22541666164743) (lf 22541666164743)) (node (lf 1548467) (lf 1098989367538212938) (lf 1548467) (lf 1548467)) (node (lf 16712081641) (lf 1062950674377670712) (lf 16712081641) (lf 16712081641)) (lf 3359067)) (node (node (lf 87970662154376) (lf 9150593972437638709312) (lf 87970662154376) (lf 87970662154376)) (node (lf 12953559227) (lf 765686709349597192) (lf 12953559227) (lf 12953559227)) (lf 13724936103172250681444) (lf 6715317483540607893520)) (node (node (lf 14698111115) (lf 1044957718224109576) (lf 14698111115) (lf 14698111115)) (node (lf 1941725) (lf 9002902897670079692812) (lf 1941725) (lf 1941725)) (lf 9445872513899808129212) (lf 8264843990133075312664)) (node (node (lf 126455515504774) (lf 105014769614890) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101305051) (lf 1044916484390453268) (lf 15101305051) (lf 15101305051)) (lf 3326229) (lf 7084333436405832597532))) (node (node (node (lf 9597722763) (lf 7084387489496965791790) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 115461539430482) (lf 31339772796967) (lf 31339772796967)) (node (lf 1639378441399517284) (lf 990895278289256508) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178857)) (node (node (lf 1243006692703223812) (lf 9150666037728258162766) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1581247) (lf 8117414143935113560072) (lf 1581247) (lf 1581247)) (lf 16577880279) (lf 963849490866176016)) (node (node (lf 8117414157133615890572) (lf 1004413776973873164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62127843434513) (lf 9003056020057410568204) (lf 62127843434513) (lf 62127843434513)) (lf 1958111) (lf 8264925054926368129048)) (node (node (lf 11745452171) (lf 1044957721042681906) (lf 11745452171) (lf 11745452171)) (node (lf 1827023) (lf 990883183661350950) (lf 1827023) (lf 1827023)) (lf 3162411) (lf 9150449837458353291292)))) (node (node (node (node (lf 90119) (lf 837765192095219752) (lf 90119) (lf 90119)) (node (lf 1071961176664260774) (lf 1044957721713770556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16242262246) (lf 8707773027779420438578) (lf 16242262246) (lf 16242262246)) (lf 3350935)) (node (node (lf 1286285) (lf 8265006136212335362102) (lf 1286285) (lf 1286285)) (node (lf 66524816023593) (lf 1062977068226936936) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040714415) (lf 127550328864848) (lf 16040714415) (lf 16040714415)) (lf 3424633)) (node (node (lf 13745439023113) (lf 8855446081551400173658) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736546106338197510) (lf 666609716033650700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1153058410315284664) (lf 105562780467216)) (node (node (lf 4362346525) (lf 1004413777510744084) (lf 4362346525) (lf 4362346525)) (node (lf 48934106587207) (lf 8117369114535909539860) (lf 48934106587207) (lf 48934106587207)) (lf 17248952513) (lf 9298023787849274884120))) (node (node (node (lf 4765048839) (lf 1135009369000722472) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 1099000917913403462) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076870068535266164902) (lf 8117414170323392626744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211601)) (node (node (lf 9346855575561) (lf 138550948364346) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010609527555859234970) (lf 9002641686692668473352) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7852679219) (lf 138546787147816)) (node (node (lf 828746454143238280) (lf 891817738707189768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12175328513094792527882) (lf 9002812825677532119052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2072701) (lf 8855419019271705673744)) (node (node (lf 319523) (lf 1004403883113906214) (lf 319523) (lf 319523)) (node (lf 9224371956933029675210) (lf 8707754996888236507156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457291) (lf 783712100156768284))) (node (node (node (lf 9740061023700435124228) (lf 16643981352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548473) (lf 14965997648) (lf 1548473) (lf 1548473)) (node (lf 7315742763) (lf 9003074058645175894072) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 5570207763) (lf 9298276011418640646208) (lf 5570207763) (lf 5570207763)) (node (lf 16980123837) (lf 8117369107938839773192) (lf 16980123837) (lf 16980123837)) (lf 1675407239156768868) (lf 85771570872336)) (node (node (lf 18143888187405) (lf 860268902083624972) (lf 18143888187405) (lf 18143888187405)) (node (lf 129757137682572) (lf 990868890010124300) (lf 129757137682572) (lf 129757137682572)) (lf 2105595) (lf 783709901133512728)) (node (node (lf 2751782921) (lf 1044940128319766570) (lf 2751782921) (lf 2751782921)) (node (lf 16980386013) (lf 8707854076080038838292) (lf 16980386013) (lf 16980386013)) (lf 3391773) (lf 7084369465202851627036))) (node (node (node (lf 11476885643) (lf 9298023799943902789678) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1044957723190165586) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980517101) (lf 8560280145480326545468) (lf 16980517101) (lf 16980517101)) (lf 3342697)) (node (node (lf 10537312403) (lf 136353804124246) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 9002920909869565952008) (lf 1581121) (lf 1581121)) (lf 16577650871) (lf 1134986279256391696)) (node (node (lf 1319055) (lf 1004418175020449804) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 8117315071340380995604) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8658067577) (lf 7084369463003828371480)) (node (node (lf 1053944579064422538) (lf 1004411580903374904) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 106390194929471084095471648) (lf 9002812842170206535722) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326251) (lf 8855364982673246896156)))) (node (node (node (node (lf 1138823) (lf 1116988373152940072) (lf 1138823) (lf 1138823)) (node (lf 3154452497) (lf 108858027147334) (lf 3154452497) (lf 3154452497)) (node (lf 1892455) (lf 1062947375842721842) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 5301985295) (lf 136351656640566) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 1099008059235991647) (lf 12416639129) (lf 12416639129)) (node (lf 62129722695761) (lf 1098999263142838352) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)) (node (node (lf 48932092846101) (lf 9298240000213807661152) (lf 48932092846101) (lf 48932092846101)) (node (lf 13893165191) (lf 9002677717688710758412) (lf 13893165191) (lf 13893165191)) (lf 8389615723) (lf 9298023783451228373008)) (node (node (lf 6509830169) (lf 105013293285396) (lf 6509830169) (lf 6509830169)) (node (lf 999917328870719638) (lf 6936804515414115024916) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 1080969471201902632) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 111063492919370) (lf 16308953267) (lf 16308953267)) (node (lf 66527500738601) (lf 891813887195267128) (lf 66527500738601) (lf 66527500738601)) (lf 3162451)) (node (node (lf 5435957261) (lf 9298239979323086733370) (lf 5435957261) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 8117233999950018412552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443662547) (lf 684626310882066448)) (node (node (lf 6107144219) (lf 105012487913480) (lf 6107144219) (lf 6107144219)) (node (lf 14698504331) (lf 8117396131735627300876) (lf 14698504331) (lf 14698504331)) (lf 68727329366077) (lf 9298239956233342550032)) (node (node (lf 30239724216359) (lf 1004418176765280294) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224371956382669815962) (lf 8707773011286746021908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260685) (lf 927827290380107804))) (node (node (node (lf 9731907719) (lf 1117010363385823272) (lf 9731907719) (lf 9731907719)) (node (lf 2007225) (lf 127556167467088) (lf 2007225) (lf 2007225)) (node (lf 16846250155) (lf 8560199080687033729084) (lf 16846250155) (lf 16846250155)) (lf 3473761)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (node (lf 1548445) (lf 828737103596027912) (lf 1548445) (lf 1548445)) (lf 138555110105330) (lf 9150287701274697891856)) (node (node (lf 51131384569869) (lf 1004396184787566604) (lf 51131384569869) (lf 51131384569869)) (node (lf 113813078204559) (lf 990868890010189836) (lf 113813078204559) (lf 113813078204559)) (lf 2105535) (lf 10200875032)) (node (node (lf 3825541129) (lf 1099000916034355242) (lf 3825541129) (lf 3825541129)) (node (lf 1826911) (lf 9003074038853966594068) (lf 1826911) (lf 1826911)) (lf 3440927) (lf 8264979100320919928860))) (node (node (node (lf 15944059559947) (lf 123156980039726) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 120952655151192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7584211023) (lf 108857557385286) (lf 7584211023) (lf 7584211023)) (lf 3260781)) (node (node (lf 5838675991) (lf 138553095848026) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231151800) (lf 1098953083654373384) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 66528306077785) (lf 95667175669776)) (node (node (lf 1269903) (lf 1004423672578670604) (lf 1269903) (lf 1269903)) (node (lf 63228026183699) (lf 6936741465019331723284) (lf 63228026183699) (lf 63228026183699)) (lf 8658034785) (lf 8855256894083166552088)) (node (node (lf 12684976269) (lf 122607895248952) (lf 12684976269) (lf 12684976269)) (node (lf 1153045214564941984) (lf 990885382684606506) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227955) (lf 131951865233436)))) (node (node (node (node (lf 872488965) (lf 12214255656) (lf 872488965) (lf 872488965)) (node (lf 7583686673) (lf 122608834773062) (lf 7583686673) (lf 7583686673)) (node (lf 16040927463) (lf 1098976173398622258) (lf 16040927463) (lf 16040927463)) (lf 3342663)) (node (node (lf 13892722831) (lf 9298276005921082507318) (lf 13892722831) (lf 13892722831)) (node (lf 16711622809) (lf 6789032397843495747592) (lf 16711622809) (lf 16711622809)) (node (lf 1153054011731837160) (lf 1044956066809086040) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359103)) (node (node (lf 84122774184073) (lf 860268901815189512) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575865442438) (lf 9002776796880513089548) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980599019) (lf 117657408552976)) (node (node (lf 10805813393) (lf 1044957719029415956) (lf 10805813393) (lf 10805813393)) (node (lf 66526963769431) (lf 7453331363877431509012) (lf 66526963769431) (lf 66526963769431)) (lf 3293443) (lf 8855401009271242670104))) (node (node (node (lf 7305658333200028598407) (lf 963883575726948392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 1044946177043005514) (lf 133603213598867) (lf 133603213598867)) (node (lf 13282196222757368004648) (lf 1062950674377605176) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599)) (node (node (lf 720655664502898824) (lf 123158187999296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860061) (lf 6789149491433807593480) (lf 68723570860061) (lf 68723570860061)) (lf 16309182643) (lf 8264825971336519286800)) (node (node (lf 14698127515) (lf 74773166751752) (lf 14698127515) (lf 14698127515)) (node (lf 1941707) (lf 8117414146134136815628) (lf 1941707) (lf 1941707)) (lf 114852675792889672121417788) (lf 6862891440528599253016)) (node (node (lf 127005875364007) (lf 1062954526560845862) (lf 127005875364007) (lf 127005875364007)) (node (lf 68725718605853) (lf 1044916484390387732) (lf 68725718605853) (lf 68725718605853)) (lf 3195157) (lf 1080949679992406044))) (node (node (node (lf 2885787659) (lf 1117024657037197352) (lf 2885787659) (lf 2885787659)) (node (lf 16443220117) (lf 129749620613200) (lf 16443220117) (lf 16443220117)) (node (lf 13429788193594314408036) (lf 990895278289190972) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162467)) (node (node (lf 7748434236364146507923) (lf 8265123242996786741326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 7453331357280361742344) (lf 532543) (lf 532543)) (lf 16712130803) (lf 837748699420753936)) (node (node (lf 8117288054694580748428) (lf 1004406080392364044) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998018190) (lf 8560280119092047478796) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056383) (lf 1116976278524985368)) (node (node (lf 1400875) (lf 122607492530226) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 8560118003799113007142) (lf 778319) (lf 778319)) (lf 3211559) (lf 105563585773596))) (node (node (node (lf 1206973497100812292) (lf 8265105211006091182126) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1515577) (lf 129749620613208) (lf 1515577) (lf 1515577)) (node (lf 16175194347) (lf 1062960569982255178) (lf 16175194347) (lf 16175194347)) (lf 3482023)) (node (node (lf 12282175639) (lf 136355548954736) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 8707854069482969071624) (lf 581699) (lf 581699)) (lf 113643749955258445950812216) (lf 7084369458605781860368)) (node (node (lf 1564823) (lf 1062972117002059788) (lf 1564823) (lf 1564823)) (node (lf 133605361377491) (lf 8117333085738890510356) (lf 133605361377491) (lf 133605361377491)) (lf 17249050873) (lf 102264782405656)) (node (node (lf 129754989936780) (lf 105015977574460) (lf 129754989936780) (lf 129754989936780)) (node (lf 876647) (lf 846774591849726002) (lf 876647) (lf 876647)) (lf 3359031) (lf 8855401011470265925660))))) (node (node (node (node (node (lf 90117) (lf 9298239962830412316700) (lf 90117) (lf 90117)) (node (lf 96218744414351) (lf 122608163684412) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925351) (lf 9002902918560800620594) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 10537279629) (lf 9298239972726016966702) (lf 10537279629) (lf 10537279629)) (node (lf 66524279136297) (lf 1062972122370768988) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040943791) (lf 115454627168336) (lf 16040943791) (lf 16040943791)) (lf 3342709)) (node (node (lf 14429642887) (lf 8855446079352376918102) (lf 14429642887) (lf 14429642887)) (node (lf 56630687883271) (lf 6567707499954620760076) (lf 56630687883271) (lf 56630687883271)) (lf 136905641238713) (lf 8855274904083629555728)) (node (node (lf 1318945) (lf 1004403881905946644) (lf 1318945) (lf 1318945)) (node (lf 133055269986450) (lf 7453286327881157722132) (lf 133055269986450) (lf 133055269986450)) (lf 17249018081) (lf 8265006119719660945432))) (node (node (node (lf 1543577607) (lf 864793387331960872) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862459121680) (lf 1062958376529264710) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 16040911015) (lf 9003074055346641010738) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 13892968591) (lf 9298023806540972556346) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 8117197971152999383048) (lf 67623924949035) (lf 67623924949035)) (node (lf 140753663525096) (lf 9003056064037875679324) (lf 140753663525096) (lf 140753663525096)) (lf 10200834072)) (node (node (lf 6789122479188201341064) (lf 860288693024784392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 8117369110137863028748) (lf 1663051) (lf 1663051)) (lf 16846250171) (lf 138548129792016)) (node (node (lf 12953329809) (lf 860285396503117862) (lf 12953329809) (lf 12953329809)) (node (lf 1549291054346977304) (lf 8707709960891962720276) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3227913) (lf 9150593950447406153752))) (node (node (node (lf 13745036271621) (lf 14630469672) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466517) (lf 1099000918181838922) (lf 1466517) (lf 1466517)) (node (lf 136355549880550) (lf 8707854095871248138296) (lf 136355549880550) (lf 136355549880550)) (lf 3178845)) (node (node (lf 1204243) (lf 9298167925027583557696) (lf 1204243) (lf 1204243)) (node (lf 1548475) (lf 6936777487219280986120) (lf 1548475) (lf 1548475)) (lf 1675407239156768882) (lf 6862891436130552741904)) (node (node (lf 14698373275) (lf 1062954524547579912) (lf 14698373275) (lf 14698373275)) (node (lf 1810573) (lf 909804096448970764) (lf 1810573) (lf 1810573)) (lf 9335178535360133824700) (lf 8855139800492854706200)) (node (node (lf 126456052375686) (lf 122606955659306) (lf 126456052375686) (lf 126456052375686)) (node (lf 139103322218715) (lf 1062930883168370708) (lf 139103322218715) (lf 139103322218715)) (lf 3375385) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 8855274920576303972398) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796951) (lf 122609640079442) (lf 31339772796951) (lf 31339772796951)) (node (lf 1639378441600868452) (lf 1044938474623008828) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211625)) (node (node (lf 1243008891726479364) (lf 119861129461846) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564859) (lf 8560136001704948105224) (lf 1564859) (lf 1564859)) (lf 16577880247) (lf 1008885487810969616)) (node (node (lf 86441664369572614215221262) (lf 105012756348940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 6567788569145960087572) (lf 62128917192721) (lf 62128917192721)) (lf 1958079) (lf 8855220865286147522584)) (node (node (lf 15772016811) (lf 1062972119552196658) (lf 15772016811) (lf 15772016811)) (node (lf 53332555800657) (lf 1044926379995103270) (lf 53332555800657) (lf 53332555800657)) (lf 3195179) (lf 9298023790048298139676)))) (node (node (node (node (lf 155655) (lf 864786790262095912) (lf 155655) (lf 155655)) (node (lf 1071961176664260750) (lf 1062972120223285308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7315726437) (lf 9002920932959310135346) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 1171471) (lf 9150449851752004452406) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 1062977070374420584) (lf 66524816023577) (lf 66524816023577)) (node (lf 1974385) (lf 129749620555856) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 18143619751945) (lf 9150593986731289870426) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504384708614) (lf 666609716570521612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1121531563521933496) (lf 8265006115321614434320)) (node (node (lf 6509830173) (lf 81370236452884) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215052822) (lf 8560090972305744085012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248821441) (lf 113259898847256))) (node (node (node (lf 9597689991) (lf 927847081589604392) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 111057050402890) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1908841) (lf 8560136028093227171896) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 44531361898505) (lf 9298140900131284402234) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029098) (lf 6567707497755597504520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7718199347) (lf 16107044899)) (node (node (lf 828750302635278472) (lf 1004411577682149384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12175328519691862294538) (lf 6936804511016068513804) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727732084845) (lf 8855446040869469945872)) (node (node (lf 352291) (lf 860290894061338662) (lf 352291) (lf 352291)) (node (lf 8191345281055680184474) (lf 9002902902068126203924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178765) (lf 819740897712603164))) (node (node (node (lf 9740061028098481635332) (lf 16912449576) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685090965) (lf 120959097602128) (lf 12685090965) (lf 12685090965)) (node (lf 7449960491) (lf 891816086218522684) (lf 7449960491) (lf 7449960491)) (lf 3375457)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (node (lf 12953559197) (lf 8707664918298619166728) (lf 12953559197) (lf 12953559197)) (lf 16712114419) (lf 7895909104260166680592)) (node (node (lf 33537050976269) (lf 1004384090159480844) (lf 33537050976269) (lf 33537050976269)) (node (lf 1695823) (lf 1044912086343876620) (lf 1695823) (lf 1695823)) (lf 2105591) (lf 819738698689347608)) (node (node (lf 7046766631) (lf 1044957720505810986) (lf 7046766631) (lf 7046766631)) (node (lf 15101304989) (lf 9003001981259928535060) (lf 15101304989) (lf 15101304989)) (lf 3490077) (lf 9297978754052024352796))) (node (node (node (lf 13624500363) (lf 113261375242286) (lf 13624500363) (lf 13624500363)) (node (lf 101717107859607) (lf 1062972121699680338) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980517101) (lf 8707854098070271393852) (lf 16980517101) (lf 16980517101)) (lf 3178861)) (node (node (lf 10537345173) (lf 123159932829786) (lf 10537345173) (lf 10537345173)) (node (lf 4362575929) (lf 74772696924168) (lf 4362575929) (lf 4362575929)) (lf 2039929) (lf 6715398548333900709904)) (node (node (lf 1564833) (lf 105012756414476) (lf 1564833) (lf 1564833)) (node (lf 1513271053890756624) (lf 8707610881700160389140) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 8658067569) (lf 100065759117336)) (node (node (lf 1548459) (lf 1004413779926663224) (lf 1548459) (lf 1548459)) (node (lf 106390194929471083827036192) (lf 828755795830571050) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3244337) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 1135002771930857512) (lf 1204359) (lf 1204359)) (node (lf 7583686697) (lf 122608834707526) (lf 7583686697) (lf 7583686697)) (node (lf 7047274567) (lf 1098976173398556722) (lf 7047274567) (lf 7047274567)) (lf 3227975)) (node (node (lf 9731956875) (lf 8855401025763917086774) (lf 9731956875) (lf 9731956875)) (node (lf 16711622839) (lf 1099008066416705644) (lf 16711622839) (lf 16711622839)) (node (lf 7584194665) (lf 1062977062656868432) (lf 7584194665) (lf 7584194665)) (lf 3391869)) (node (node (lf 48932092846089) (lf 9298276037806919712880) (lf 48932092846089) (lf 48932092846089)) (node (lf 15503909063) (lf 747674509863337996) (lf 15503909063) (lf 15503909063)) (lf 8389615707) (lf 113259361976336)) (node (node (lf 6509830161) (lf 122605479329812) (lf 6509830161) (lf 6509830161)) (node (lf 1108007568553951382) (lf 8117396136133673811988) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3219847) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 1116998268757737512) (lf 11208351879) (lf 11208351879)) (node (lf 16308986035) (lf 111057050468426) (lf 16308986035) (lf 16308986035)) (node (lf 66528037642281) (lf 909828285704781880) (lf 66528037642281) (lf 66528037642281)) (lf 3195219)) (node (node (lf 44532435656713) (lf 9298276008120105762874) (lf 44532435656713) (lf 44532435656713)) (node (lf 1548349) (lf 8559955857719852957704) (lf 1548349) (lf 1548349)) (lf 16443662515) (lf 6420151563962208682000)) (node (node (lf 10537361555) (lf 74773166686216) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 7453331359479384997900) (lf 129207314800843) (lf 129207314800843)) (lf 68727329235005) (lf 9298275985030361579536)) (node (node (lf 30239724199943) (lf 122606687289382) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810525) (lf 9002920916466635718676) (lf 1810525) (lf 1810525)) (lf 3293453) (lf 10469310492))) (node (node (node (lf 10268778631) (lf 1080987063388209192) (lf 10268778631) (lf 10268778631)) (node (lf 16443187349) (lf 127550328922192) (lf 16443187349) (lf 16443187349)) (node (lf 15772246187) (lf 8707773033276978577468) (lf 15772246187) (lf 15772246187)) (lf 3490145)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (node (lf 2072765) (lf 828737104132898824) (lf 2072765) (lf 2072765)) (lf 8121147479) (lf 9297861653864642740240)) (node (node (lf 85837127663781805736280084) (lf 1004400582834143244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1071978770998051014) (lf 1044912086343942156) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056439) (lf 963853888912687128)) (node (node (lf 7046897705) (lf 1004411580500721714) (lf 7046897705) (lf 7046897705)) (node (lf 794719) (lf 9002812839971183280166) (lf 794719) (lf 794719)) (lf 3473695) (lf 8855274910680699322396))) (node (node (node (lf 15944059559941) (lf 131953073193006) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 122610311200856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584210991) (lf 990900775847395398) (lf 7584210991) (lf 7584210991)) (lf 3309933)) (node (node (lf 5838921751) (lf 131956428636256) (lf 5838921751) (lf 5838921751)) (node (lf 9445602264933595545760) (lf 1044909887320686600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528306077753) (lf 8264925050528321617936)) (node (node (lf 1564827) (lf 1044940126306500620) (lf 1564827) (lf 1564827)) (node (lf 12470512453668972421186) (lf 7453250299084138692628) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658034753) (lf 9150404799263056248856)) (node (node (lf 1548429) (lf 1044940129259290680) (lf 1548429) (lf 1548429)) (node (lf 140752589668512) (lf 8560280135584721895466) (lf 140752589668512) (lf 140752589668512)) (lf 3277107) (lf 136349911810076)))) (node (node (node (node (lf 1409359877) (lf 1008906378532012072) (lf 1409359877) (lf 1409359877)) (node (lf 4362412049) (lf 1004423676470984774) (lf 4362412049) (lf 4362412049)) (node (lf 16577798375) (lf 8560280139982768406578) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 11745222795) (lf 105565599039546) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120780440) (lf 6936606350433440595976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153054011731837160) (lf 1062970465587003480) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3383707)) (node (node (lf 101715094462601) (lf 1004384089891045384) (lf 101715094462601) (lf 101715094462601)) (node (lf 1908935) (lf 6936777489418304241676) (lf 1908935) (lf 1908935)) (lf 16980599003) (lf 119856431841296)) (node (node (lf 12953329821) (lf 1062972117538930708) (lf 12953329821) (lf 12953329821)) (node (lf 53332287348761) (lf 846758099175309332) (lf 53332287348761) (lf 53332287348761)) (lf 3318163) (lf 8265123213309972791320))) (node (node (node (lf 1122313) (lf 1008919572671741992) (lf 1122313) (lf 1122313)) (node (lf 1089973376620322962) (lf 1044957722653294666) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136905372803303) (lf 1098979471933440056) (lf 136905372803303) (lf 136905372803303)) (lf 3178841)) (node (node (lf 79724123619464) (lf 131954281152576) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723839311901) (lf 6936723444023752441864) (lf 68723839311901) (lf 68723839311901)) (lf 9224480056519836713138) (lf 8855121781696298680336)) (node (node (lf 12550627475) (lf 122604674023432) (lf 12550627475) (lf 12550627475)) (node (lf 1663117) (lf 8560136003903971360780) (lf 1663117) (lf 1663117)) (lf 9445872513900345131228) (lf 7084252369413516525592)) (node (node (lf 127005338427527) (lf 1098983323579875366) (lf 127005338427527) (lf 127005338427527)) (node (lf 68725987057693) (lf 1062930883168305172) (lf 68725987057693) (lf 68725987057693)) (lf 3227925) (lf 1116978477548240924))) (node (node (node (lf 5033271307) (lf 1135039055815114792) (lf 5033271307) (lf 5033271307)) (node (lf 2007189) (lf 129757338239056) (lf 2007189) (lf 2007189)) (node (lf 13429788193594314408036) (lf 1044938474622943292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260771)) (node (node (lf 1220629) (lf 8855419053356566134862) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 846751502105542664) (lf 516155) (lf 516155)) (lf 16712130791) (lf 864770297587630096)) (node (node (lf 8117414157133615939732) (lf 891817738975625228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8781650092016033906830) (lf 8707854071681992327180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023663) (lf 1134990677302902808)) (node (node (lf 10994736874783047434250) (lf 1004418177570586674) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 846767995316830246) (lf 1843423) (lf 1843423)) (lf 3227943) (lf 7896071240443822080028))) (node (node (node (lf 1206980094371930122) (lf 9150548926545760272430) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558569) (lf 129757338239064) (lf 35737953558569) (lf 35737953558569)) (node (lf 16175194343) (lf 990902974870650954) (lf 16175194343) (lf 16175194343)) (lf 3178869)) (node (node (lf 14429659287) (lf 138554572243056) (lf 14429659287) (lf 14429659287)) (node (lf 614467) (lf 9003001974662858768392) (lf 614467) (lf 614467)) (lf 113643749955258445145505848) (lf 100065222246416)) (node (node (lf 1826967) (lf 1098955282677751820) (lf 1826967) (lf 1826967)) (node (lf 133605092909203) (lf 8707628896098669903892) (lf 133605092909203) (lf 133605092909203)) (lf 17249050865) (lf 8043618169236979400728)) (node (node (lf 1433647) (lf 103360469008444) (lf 1433647) (lf 1433647)) (node (lf 942183) (lf 8117414167024857743410) (lf 942183) (lf 942183)) (lf 3424567) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 155653) (lf 9298275991627431346204) (lf 155653) (lf 155653)) (node (lf 131403384971431) (lf 1004423675799896124) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990887) (lf 909824986633027634) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 10537279629) (lf 7084387493895012302902) (lf 10537279629) (lf 10537279629)) (node (lf 66524279136281) (lf 1098999263142862940) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911055) (lf 990907372917112912) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 14429905047) (lf 9298167937122211463254) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854511682) (lf 6789068428839538032652) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1153058410315284712) (lf 9150422809263519252496)) (node (node (lf 2214830105) (lf 1004406080929234964) (lf 2214830105) (lf 2214830105)) (node (lf 133055538421906) (lf 801722102901522452) (lf 133055538421906) (lf 133055538421906)) (lf 17249018049) (lf 8855301930079440338968))) (node (node (node (lf 2617319431) (lf 1080966172666970152) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667081232) (lf 1062972120894373958) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 16577781927) (lf 846777890384609336) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 7600842263877932630150) (lf 131953878499386) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 8559919828922833928200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990771) (lf 9003074085033454960744) (lf 1990771) (lf 1990771)) (lf 10201096216)) (node (node (lf 720660063086346376) (lf 1004403881100640264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12175328519692063694914) (lf 8560090967907697573900) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16846119099) (lf 8265105194513416765456)) (node (node (lf 15100813457) (lf 1004400584578973734) (lf 15100813457) (lf 15100813457)) (node (lf 51133398278219) (lf 9002857866071852417044) (lf 51133398278219) (lf 51133398278219)) (lf 3293449) (lf 9298167903037351002136))) (node (node (node (lf 22541666230281) (lf 15033172008) (lf 22541666230281) (lf 22541666230281)) (node (lf 2007219) (lf 122609640030288) (lf 2007219) (lf 2007219)) (node (lf 7449976939) (lf 9003002001051137835064) (lf 7449976939) (lf 7449976939)) (lf 3277149)) (node (node (lf 1543675923) (lf 9150666030031676768320) (lf 1543675923) (lf 1543675923)) (node (lf 1581245) (lf 7453286321284087955464) (lf 1581245) (lf 1581245)) (lf 1675405039932162148) (lf 7084252365015470014480)) (node (node (lf 1286173) (lf 1062972116733624328) (lf 1286173) (lf 1286173)) (node (lf 1941645) (lf 9002920912068589207564) (lf 1941645) (lf 1941645)) (lf 9445872510601273245884) (lf 9150287705672744402968)) (node (node (lf 1035927981531652230) (lf 105014769680426) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16980353243) (lf 1098959680724205588) (lf 16980353243) (lf 16980353243)) (lf 3424537) (lf 8855220867485170778140))) (node (node (node (lf 11476770955) (lf 9297996778346138517550) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508531) (lf 1004423677276291154) (lf 65424767508531) (lf 65424767508531)) (node (lf 16175177963) (lf 1062952873400926268) (lf 16175177963) (lf 16175177963)) (lf 3228009)) (node (node (lf 1243008891927830532) (lf 123159664394326) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1564855) (lf 8707709954294892953608) (lf 1564855) (lf 1564855)) (lf 16577781975) (lf 1080943082922639376)) (node (node (lf 1319067) (lf 76972189941772) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 6936723450620822208532) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1827007) (lf 9150368770466037219352)) (node (node (lf 12550758539) (lf 1098983324385181746) (lf 12550758539) (lf 12550758539)) (node (lf 106389051217826615441096736) (lf 1062940778773020710) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3244331) (lf 113260167282716)))) (node (node (node (node (lf 155659) (lf 11677319208) (lf 155659) (lf 155659)) (node (lf 1071961176664227982) (lf 1099000917242314812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852597349) (lf 97862441107506) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 1140973575) (lf 9298023804341949300790) (lf 1140973575) (lf 1140973575)) (node (lf 66524279021593) (lf 1099005860212703327) (lf 66524279021593) (lf 66524279021593)) (node (lf 62129856946281) (lf 134148203937872) (lf 62129856946281) (lf 62129856946281)) (lf 3506553)) (node (node (lf 31337759285257) (lf 9298239996915272777818) (lf 31337759285257) (lf 31337759285257)) (node (lf 14430101703) (lf 8559955859918876213260) (lf 14430101703) (lf 14430101703)) (lf 1153058410315186360) (lf 8855301925681393827856)) (node (node (lf 2214797329) (lf 122605479264276) (lf 2214797329) (lf 2214797329)) (node (lf 135804116164807) (lf 8707664924895688933396) (lf 135804116164807) (lf 135804116164807)) (lf 9482761497348356702400) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 12885426216) (lf 10134560903) (lf 10134560903)) (node (lf 12550856883) (lf 122609103142986) (lf 12550856883) (lf 12550856883)) (node (lf 66527500754985) (lf 8707709980683172020280) (lf 66527500754985) (lf 66527500754985)) (lf 3293521)) (node (node (lf 1140957193) (lf 9298167921729048674362) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029082) (lf 6936642379230459625480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577896691) (lf 16107044931)) (node (node (lf 828750302635262088) (lf 909832137216704520) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14698537163) (lf 828739302619283468) (lf 14698537163) (lf 14698537163)) (lf 70926889558125) (lf 9150593946049359642640)) (node (node (lf 417827) (lf 1004411579695415334) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 909808493958610964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195149) (lf 837755296490520604))) (node (node (node (lf 9740061028098951421958) (lf 1008923970718318632) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16443220153) (lf 120952655151184) (lf 16443220153) (lf 16443220153)) (node (lf 7181262891) (lf 909830484191166524) (lf 7181262891) (lf 7181262891)) (lf 3408225)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (node (lf 16980123837) (lf 9002812823478508863496) (lf 16980123837) (lf 16980123837)) (lf 16980549875) (lf 8264843985735028801552)) (node (node (lf 51129237020685) (lf 860278797688422412) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535523139655) (lf 1062926485121794060) (lf 44535523139655) (lf 44535523139655)) (lf 2105583) (lf 864774695634141208)) (node (node (lf 57728185999399) (lf 1062954526829281322) (lf 57728185999399) (lf 57728185999399)) (node (lf 16980353181) (lf 8707908119275567382548) (lf 16980353181) (lf 16980353181)) (lf 3522845) (lf 7084387479601361141788))) (node (node (node (lf 7453250302387237781643) (lf 117659421818926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 1099000918718709842) (lf 135802102669479) (lf 135802102669479)) (node (lf 1974509) (lf 8707908141265799938108) (lf 1974509) (lf 1974509)) (lf 3195245)) (node (node (lf 85772108734610) (lf 131956025983066) (lf 85772108734610) (lf 85772108734610)) (node (lf 96718788228421268288241696) (lf 990866690986868744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66528440393833) (lf 7084333429808762830864)) (node (node (lf 1826977) (lf 76972190007308) (lf 1826977) (lf 1826977)) (node (lf 63228026216531) (lf 9002758786880050085908) (lf 63228026216531) (lf 63228026216531)) (lf 8658067553) (lf 7896026202248525037592)) (node (node (lf 1400973) (lf 101161445752888) (lf 1400973) (lf 1400973)) (node (lf 140752589668572) (lf 846770194340085802) (lf 140752589668572) (lf 140752589668572)) (lf 3326257) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 837769590141796392) (lf 1204363) (lf 1204363)) (node (lf 4362461201) (lf 1004418178912763974) (lf 4362461201) (lf 4362461201)) (node (lf 7047274535) (lf 9002956961756329164850) (lf 7047274535) (lf 7047274535)) (lf 3260743)) (node (node (lf 9731956871) (lf 9150593966940080570422) (lf 9731956871) (lf 9731956871)) (node (lf 12953526425) (lf 5460866824533992112136) (lf 12953526425) (lf 12953526425)) (node (lf 7584194641) (lf 1099005860212703312) (lf 7584194641) (lf 7584194641)) (lf 3416479)) (node (node (lf 84628054252200188107210772) (lf 105014501302310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14430036103) (lf 8117315066942334484492) (lf 14430036103) (lf 14430036103)) (lf 8389615675) (lf 8855364976076177129488)) (node (node (lf 6510092321) (lf 1004423673115541524) (lf 6510092321) (lf 6510092321)) (node (lf 1108007568553853078) (lf 9002839851673342902292) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227907) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 1135012667535654952) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 122609103208522) (lf 16308920467) (lf 16308920467)) (node (lf 13282196226605860044900) (lf 101160975990840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277139)) (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (node (lf 35738222026781) (lf 8707529810309797806088) (lf 35738222026781) (lf 35738222026781)) (lf 16577880275) (lf 83572547584016)) (node (node (lf 10537361547) (lf 122604673957896) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212746) (lf 846753701128798220) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 68726792364093) (lf 702645107438092312)) (node (node (lf 88859811084653856798556166) (lf 1004423674323501094) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68725987057755) (lf 81369766690836) (lf 68725987057755) (lf 68725987057755)) (lf 3326221) (lf 963856087935942684))) (node (node (node (lf 10268844169) (lf 1117015860944044072) (lf 10268844169) (lf 10268844169)) (node (lf 1548437) (lf 127558314950736) (lf 1548437) (lf 1548437)) (node (lf 9224444023324234301610) (lf 9002920938456868274236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 8560117987306438590472) (lf 16980091037) (lf 16980091037)) (lf 8121147447) (lf 783705503087001616)) (node (node (lf 85837127663781805736280076) (lf 860288693293219852) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 999912930287337614) (lf 1062926485121859596) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056431) (lf 1008889885857480728)) (node (node (lf 7046766601) (lf 1004413779524010034) (lf 7046766601) (lf 7046766601)) (node (lf 778331) (lf 6936804525309719674918) (lf 778331) (lf 778331)) (lf 3490079) (lf 9150422815860589019164))) (node (node (node (lf 9887580933094851559428) (lf 136351119769646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 127558314950744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449927727) (lf 1044943972181147718) (lf 7449927727) (lf 7449927727)) (lf 3342701)) (node (node (lf 10268893331) (lf 136354475212896) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231151776) (lf 1062924286098604040) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 66528305946681) (lf 9150368766067990708240)) (node (node (lf 1826971) (lf 1044957718492545036) (lf 1826971) (lf 1826971)) (node (lf 12470512451469747699730) (lf 765693305882492948) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8657969249) (lf 9297978751853001097240)) (node (node (lf 1941693) (lf 1044957721445335096) (lf 1941693) (lf 1941693)) (node (lf 876645) (lf 9002839868166017318962) (lf 876645) (lf 876645)) (lf 3309875) (lf 138548935098396)))) (node (node (node (node (lf 1409392645) (lf 1080963973643681832) (lf 1409392645) (lf 1409392645)) (node (lf 7583834153) (lf 1044943978019749958) (lf 7583834153) (lf 7583834153)) (node (lf 15638257863) (lf 8707854092572713254962) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 13892706443) (lf 8265006138411358617658) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 7453115184498247565320) (lf 33539064487979) (lf 33539064487979)) (node (lf 132507124990184) (lf 1062977062656868440) (lf 132507124990184) (lf 132507124990184)) (lf 3408255)) (node (node (lf 88520954912905) (lf 1004393985495842824) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630345) (lf 7453286323483111211020) (lf 1630345) (lf 1630345)) (lf 16846315739) (lf 123154966773776)) (node (node (lf 15100813469) (lf 1098959680724262932) (lf 15100813469) (lf 15100813469)) (node (lf 66526426882073) (lf 846758099712180244) (lf 66526426882073) (lf 66526426882073)) (lf 3326211) (lf 9150566928849641881624))) (node (node (node (lf 13745036271623) (lf 1080977167783411752) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515699) (lf 1062960575552520266) (lf 1515699) (lf 1515699)) (node (lf 16175145191) (lf 990893079266000952) (lf 16175145191) (lf 16175145191)) (lf 3227993)) (node (node (lf 87970662170764) (lf 136352327729216) (lf 87970662170764) (lf 87970662170764)) (node (lf 1423205656265465884) (lf 747672310840082440) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 2007157) (lf 9150269686876188377104)) (node (node (lf 14698111123) (lf 1004423672310235144) (lf 14698111123) (lf 14698111123)) (node (lf 14832722061) (lf 8707709956493916209164) (lf 14832722061) (lf 14832722061)) (lf 9445872513900345131196) (lf 85772107743256)) (node (node (lf 100067236438150) (lf 1099000915765919782) (lf 100067236438150) (lf 100067236438150)) (node (lf 1567320846489067610) (lf 1098959680724140052) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3277077) (lf 1134992876326158364))) (node (node (node (lf 5033517067) (lf 1135043453861691432) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520901268) (lf 134148203995216) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1639371844329750628) (lf 1062952873400860732) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309923)) (node (node (lf 10182728842672787832836) (lf 8855446074954330406990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 7748479262460251439112) (lf 516151) (lf 516151)) (lf 16712130775) (lf 927820693310341136)) (node (node (lf 8117414157133615939724) (lf 1004411577950584844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 62128917192783) (lf 9003001976861882023948) (lf 62128917192783) (lf 62128917192783)) (lf 2023647) (lf 95667712540696)) (node (node (lf 10994736881380117200906) (lf 105015306551346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 8117414160427787976742) (lf 1827035) (lf 1827035)) (lf 3260711) (lf 8265006121918684200988))) (node (node (node (lf 1206980094170578948) (lf 8855446057362144362542) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737953558553) (lf 134153237332056) (lf 35737953558553) (lf 35737953558553)) (node (lf 16175194319) (lf 1044946171204403274) (lf 16175194319) (lf 16175194319)) (lf 3228021)) (node (node (lf 12282159251) (lf 138555109113976) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 8707908112678497615880) (lf 680003) (lf 680003)) (lf 113643749955257345633878072) (lf 8855256889685120040976)) (node (node (lf 1564815) (lf 1099000914021089292) (lf 1564815) (lf 1564815)) (node (lf 133605361344659) (lf 9002776801278559600660) (lf 133605361344659) (lf 133605361344659)) (lf 17249050849) (lf 9297996766251510611992)) (node (node (lf 3154468903) (lf 122608163618876) (lf 3154468903) (lf 3154468903)) (node (lf 942187) (lf 8560136024794692288562) (lf 942187) (lf 942187)) (lf 3506487) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 548869) (lf 819750793317302312) (lf 548869) (lf 548869)) (node (lf 855780147877691534) (lf 1044940129527726140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990891) (lf 8560199075189475590194) (lf 1990891) (lf 1990891)) (lf 3326269)) (node (node (lf 1187981) (lf 105565330604086) (lf 1187981) (lf 1187981)) (node (lf 35737953443865) (lf 1099000919389798492) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911023) (lf 120952453791824) (lf 16040911023) (lf 16040911023)) (lf 3375481)) (node (node (lf 1253401) (lf 9150666042126304673878) (lf 1253401) (lf 1253401)) (node (lf 12027664488512300269574) (lf 6936642381429482881036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9445854497302812360888) (lf 9297996761853464100880)) (node (node (lf 2214830097) (lf 1004411578487455764) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113170) (lf 801722103438393364) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 17248952545) (lf 9150449835259330035736))) (node (node (node (lf 4764803079) (lf 1116994970222805032) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1098987168514957382) (lf 1466419) (lf 1466419)) (node (lf 15503777959) (lf 846777890921480248) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 8707493781512778776584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852679251) (lf 138546786926627)) (node (node (lf 828750302635278484) (lf 860290892048072712) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12175256455500754599946) (lf 8707664920497642422284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9298289549712696230074) (lf 9150548910053085855760)) (node (node (lf 15101075617) (lf 860288695038050342) (lf 15101075617) (lf 15101075617)) (node (lf 104576584825608357357895706) (lf 891794095985967124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391755) (lf 9150666008041444212760))) (node (node (node (lf 9739988966106397196292) (lf 16107044904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16443138197) (lf 6376063056) (lf 16443138197) (lf 16443138197)) (node (lf 7315742795) (lf 8707908139066776682552) (lf 7315742795) (lf 7315742795)) (lf 3293533)) (node (node (lf 3422724115) (lf 9298239982621621616704) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 801715506368626696) (lf 12953559197) (lf 12953559197)) (lf 1675407238955417700) (lf 7600761199080276983824)) (node (node (lf 15944730714125) (lf 1098953083654496264) (lf 15944730714125) (lf 15944730714125)) (node (lf 15906611341) (lf 76971720179724) (lf 15906611341) (lf 15906611341)) (lf 115457138689183988937637950) (lf 9297861658262689251352)) (node (node (lf 3825541159) (lf 1004423674591936554) (lf 3825541159) (lf 3825541159)) (node (lf 14832853149) (lf 8560280123490093989908) (lf 14832853149) (lf 14832853149)) (lf 3490073) (lf 9297942725255005323292))) (node (node (node (lf 11476787339) (lf 105564793733166) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1044950569250971730) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1941739) (lf 1098981670956761148) (lf 1941739) (lf 1941739)) (lf 3309929)) (node (node (lf 10268876947) (lf 131955757547606) (lf 10268876947) (lf 10268876947)) (node (lf 1564847) (lf 9002857859474782650376) (lf 1564847) (lf 1564847)) (lf 16577781943) (lf 1116971880478474256)) (node (node (lf 1319063) (lf 122604942393356) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 747678907909849108) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 9445859000902036996286) (lf 6863008534118911098904)) (node (node (lf 15772115115) (lf 1099000916571226162) (lf 15772115115) (lf 15772115115)) (node (lf 106390194929471084095537184) (lf 1098969576328855590) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309867) (lf 8265069172313467502620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008901980485435432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461225) (lf 1004413780866187334) (lf 4362461225) (lf 4362461225)) (node (lf 7852630117) (lf 990889780731052082) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 5301739535) (lf 131953610063926) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 1099005867393450088) (lf 12953526455) (lf 12953526455)) (node (lf 70926084186217) (lf 1062970465587003472) (lf 70926084186217) (lf 70926084186217)) (lf 3187075)) (node (node (lf 48929945329673) (lf 9150666047623862812768) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503843527) (lf 8707529812508821061644) (lf 15503843527) (lf 15503843527)) (lf 1153058410180968632) (lf 9150449830861283524624)) (node (node (lf 4362346521) (lf 1004418175557320724) (lf 4362346521) (lf 4362346521)) (node (lf 1108007568553951430) (lf 9002812830075578630164) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 1008911876090232872) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 1004418179181199434) (lf 12282388627) (lf 12282388627)) (node (lf 66528037642341) (lf 9002857885863061717048) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 44531361882121) (lf 9150666026733141884986) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 666607517010395144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846332147) (lf 5756068777307456864272)) (node (node (lf 3959660571) (lf 1004413776705437704) (lf 3959660571) (lf 3959660571)) (node (lf 15772377291) (lf 828739303156154380) (lf 15772377291) (lf 15772377291)) (lf 68727329366109) (lf 9150666003643397701648)) (node (node (lf 1368103) (lf 122606687223846) (lf 1368103) (lf 1368103)) (node (lf 9224371956933029609626) (lf 909808494495481876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301) (lf 864776894657396764))) (node (node (node (lf 9740061028098951421956) (lf 1080981565829988392) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1515669) (lf 122610311200848) (lf 1515669) (lf 1515669)) (node (lf 16040943819) (lf 909830484728037436) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472861) (lf 6936804508817045258248) (lf 139101174472861) (lf 139101174472861)) (lf 16980582645) (lf 8855139796094808195088)) (node (node (lf 51131384569877) (lf 860280996711710732) (lf 51131384569877) (lf 51131384569877)) (node (lf 100949364644900102929432590) (lf 1098955282677628940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105567) (lf 927825091356852248)) (node (node (lf 57727112241161) (lf 1062972119015325738) (lf 57727112241161) (lf 57727112241161)) (node (lf 1135030266232520860) (lf 9003056024455457079316) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3359007) (lf 102265050841116))) (node (node (node (lf 1155085) (lf 119858445107246) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 120959097602136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072813) (lf 9003056046445689634876) (lf 2072813) (lf 2072813)) (lf 3244397)) (node (node (lf 3691192343) (lf 136354072559706) (lf 3691192343) (lf 3691192343)) (node (lf 869299194305118368) (lf 1062924286098538504) (lf 869299194305118368) (lf 869299194305118368)) (lf 70926621122665) (lf 7600842263873569800208)) (node (node (lf 1269911) (lf 122604942458892) (lf 1269911) (lf 1269911)) (node (lf 50033618214931) (lf 6567806583544469602324) (lf 50033618214931) (lf 50033618214931)) (lf 8658034801) (lf 8264961083723387158552)) (node (node (lf 1941675) (lf 105015709204536) (lf 1941675) (lf 1941675)) (node (lf 123709958095008) (lf 93464394596394) (lf 123709958095008) (lf 123709958095008)) (lf 3162419) (lf 123155772080156)))) (node (node (node (node (lf 9799024774) (lf 864791188308672552) (lf 9799024774) (lf 9799024774)) (node (lf 7583834159) (lf 108858027212870) (lf 7583834159) (lf 7583834159)) (node (lf 6912794663) (lf 1062947375842787378) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 11745239183) (lf 9150666024534118629430) (lf 11745239183) (lf 11745239183)) (node (lf 16711688377) (lf 6567671468958578475016) (lf 16711688377) (lf 16711688377)) (node (lf 7584161873) (lf 1099008059235991632) (lf 7584161873) (lf 7584161873)) (lf 3539325)) (node (node (lf 84628054252200188107210760) (lf 860264503768612872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 9002758782482003574796) (lf 127008023109831) (lf 127008023109831)) (lf 16980599027) (lf 9150512881256066826256)) (node (node (lf 10805813401) (lf 1044940126843371540) (lf 10805813401) (lf 10805813401)) (node (lf 9076798001593970114710) (lf 7305757411287486660628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 13825065000) (lf 13356032135) (lf 13356032135)) (node (lf 133602945163411) (lf 1004423676739420234) (lf 133602945163411) (lf 133602945163411)) (node (lf 13282160193960349040680) (lf 1044936275599687736) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359063)) (node (node (lf 720655664502898824) (lf 119859653066816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311931) (lf 9002677715489687502856) (lf 68723839311931) (lf 68723839311931)) (lf 16846315731) (lf 7895891089861657165840)) (node (node (lf 12550643867) (lf 1004418174752014344) (lf 12550643867) (lf 12550643867)) (node (lf 1810635) (lf 846753701665669132) (lf 1810635) (lf 1810635)) (lf 114852675792889672658288700) (lf 6715317487938654404632)) (node (node (lf 100617059360903) (lf 1044926379995160614) (lf 100617059360903) (lf 100617059360903)) (node (lf 53332555816989) (lf 990873288056635412) (lf 53332555816989) (lf 53332555816989)) (lf 3178773) (lf 1008892084880736284))) (node (node (node (lf 83572548509830) (lf 1135030259721961512) (lf 83572548509830) (lf 83572548509830)) (node (lf 2007229) (lf 129755190755408) (lf 2007229) (lf 2007229)) (node (lf 1941613) (lf 103359999246396) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 14161436819) (lf 8855401038958056620110) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 7305757404690416893960) (lf 1564735) (lf 1564735)) (lf 7986798647) (lf 819734300642836496)) (node (node (lf 6936696433977169445004) (lf 1004403881369075724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1071978770998050958) (lf 1098955282677694476) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2056415) (lf 1080947480969150488)) (node (node (lf 57728185999369) (lf 105015306485810) (lf 57728185999369) (lf 57728185999369)) (node (lf 778327) (lf 828753596807315494) (lf 778327) (lf 778327)) (lf 3162407) (lf 9297996768450533867548))) (node (node (node (lf 9887580933094851559428) (lf 138550143057966) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 129755190755416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449731119) (lf 111056580640842) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 10268893319) (lf 138553498501216) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620231119008) (lf 1098953083654438920) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66527500640313) (lf 9297942718657935556624)) (node (node (lf 1237135) (lf 1062954524816015372) (lf 1237135) (lf 1237135)) (node (lf 12470512453668770955282) (lf 765693306419363860) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8657838145) (lf 7084387477402337886232)) (node (node (lf 1941645) (lf 1004411581171810364) (lf 1941645) (lf 1941645)) (node (lf 942181) (lf 7453331380370105925682) (lf 942181) (lf 942181)) (lf 3326259) (lf 8265105201110486532124)))) (node (node (node (node (lf 1105927) (lf 1116992771199516712) (lf 1105927) (lf 1105927)) (node (lf 7583637521) (lf 1044943972181205062) (lf 7583637521) (lf 7583637521)) (node (lf 15638257831) (lf 8707908135768241799218) (lf 15638257831) (lf 15638257831)) (lf 3244363)) (node (node (lf 11745222791) (lf 8855301948771138011194) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487963) (lf 630578719991365640) (lf 33539064487963) (lf 33539064487963)) (node (lf 140753663541484) (lf 1099005860212703320) (lf 140753663541484) (lf 140753663541484)) (lf 3506559)) (node (node (lf 101715094446217) (lf 860280996443275272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1908873) (lf 801717704855011340) (lf 1908873) (lf 1908873)) (lf 16846315707) (lf 131951059927056)) (node (node (lf 12953329817) (lf 1099000914557960212) (lf 12953329817) (lf 12953329817)) (node (lf 66526963769369) (lf 8117414150532183326740) (lf 66526963769369) (lf 66526963769369)) (lf 3178761) (lf 9298140881439586730008))) (node (node (node (lf 22541129293831) (lf 1117005965339246632) (lf 22541129293831) (lf 22541129293831)) (node (lf 16443187379) (lf 1062972121162809418) (lf 16443187379) (lf 16443187379)) (node (lf 16712016103) (lf 1044936275599753272) (lf 16712016103) (lf 16712016103)) (lf 3277145)) (node (node (lf 87970662170760) (lf 138551351017536) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953559227) (lf 8560036922513145774088) (lf 12953559227) (lf 12953559227)) (lf 68727597867123) (lf 702640709391581200)) (node (node (lf 12550627467) (lf 1044940126038065160) (lf 12550627467) (lf 12550627467)) (node (lf 15906463885) (lf 9002857861673805905932) (lf 15906463885) (lf 15906463885)) (lf 9445872513900345000124) (lf 8043483061248158040088)) (node (node (lf 126456052433063) (lf 1004411579963850794) (lf 126456052433063) (lf 126456052433063)) (node (lf 1567320846489067548) (lf 990873288056700948) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3293461) (lf 6862972507520915324956))) (node (node (node (lf 80396297311661228071944203) (lf 100067235512366) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1499191) (lf 134155384815696) (lf 1499191) (lf 1499191)) (node (lf 1639378441600868458) (lf 1098981670956695612) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342691)) (node (node (lf 1243008891927830546) (lf 9150593980134220103758) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 516143) (lf 846751502642413576) (lf 516143) (lf 516143)) (lf 16712130743) (lf 9664004112)) (node (node (lf 8117414155484147122316) (lf 909832137485139980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 53331750412305) (lf 8707908114877520871436) (lf 53331750412305) (lf 53331750412305)) (lf 2023615) (lf 7895990173451506008088)) (node (node (lf 12550791339) (lf 1044940128856637490) (lf 12550791339) (lf 12550791339)) (node (lf 1827031) (lf 91265371340838) (lf 1827031) (lf 1827031)) (lf 3309863) (lf 8855301932278463594524))) (node (node (node (lf 1206980094371930116) (lf 9150593962542034059310) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524816023607) (lf 134155384815704) (lf 66524816023607) (lf 66524816023607)) (node (lf 16175194287) (lf 1062960569982320714) (lf 16175194287) (lf 16175194287)) (lf 3277173)) (node (node (lf 14429642899) (lf 8265123247394833252438) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 9003056017858387312648) (lf 1630279) (lf 1630279)) (lf 136905775554793) (lf 9150404794865009737744)) (node (node (lf 1826959) (lf 860278798225293332) (lf 1826959) (lf 1826959)) (node (lf 133055538446547) (lf 6936777493816350752788) (lf 133055538446547) (lf 133055538446547)) (lf 17249050817) (lf 105563317338136)) (node (node (lf 3154468879) (lf 1004418178241675324) (lf 3154468879) (lf 3154468879)) (node (lf 876611) (lf 8707709977384637136946) (lf 876611) (lf 876611)) (lf 3522871) (lf 9298167905236374257692))))))
set_option maxRecDepth 524288 in
private def p18660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d60d481b486530bec194422b835a08aa16cc2d9194d0bb616c82ec86eb0bf41ba430785f20c1a184c2f906110dce17e8372874f0f541d346058c1a18122ffc60d0bfd058e32a81628b9719542e545c78caa171a007c609001d181e30486068bdb18242f645b58c1216d22fbc6090bed166632485988c8f1924323462d8c9218b22d9c6490b65167633c859c8c4b19e431246398d1618e202fc69500bd197e34a86928cb31a6c32c45a78d36169a320c69b0c81180634d86008bf31a6c2fc465d8cee19fa322c6770c8918fe33b863e8c571a14315461f8d0a187a2f5c6850bd516be34285ae8c531a4431445d58d1e17522c7c68f0b1d18c634786308a8f1a742a3465b8d3e151a32cc6990a8d100632d84008bab196420045d38cbe10022e8c65d0801058e2ea81628b9f174c0b145a98ba2058a2d3c5cf02c5017e2d3805e8b3b16a402f400f8b3a003a2ccc599001d16562ca800e8b1f163c00742a585b60a92153c2db054d0e2e1eb838a869f0f641a7432785f60c9a195c2fb06550c9617d832486ef0bf41bb43e787a60f9a1f2c3d307c906560ca8d3887e70f6c1f942f7834e0bda690c2951a4133ee0c98cfa9a1b11346864d01834634021c3c4b9070d33a617c8ce88d0f0b9c3434cbd85c632f2104c2e704110d6e1f0835a87530f741d4435587c20d521a9c3e106a50d661f0835884e30b94138427585ca09d213bc2e504ed0ac617182b085570b8c15542a985c60aa21cbc3df072d0e561ef839487270f7c1c9427385ca09ca1c7c3df071d0e461ef839085e30b8417842f385c20bca177c2e105dd0ec61ee83b0875b0f741d643ab87ba0eaa1d7c3dd075d0fbe1ed83ee87db0f6c1f643f187b60fc267fc19b19fd332e1ef8cca99a30b946684d4988fe12826a3c1151a8b193c2e2c68b0b89082e0de81c30846082a6a1c207013e025c02b45fb8d1617ea311c6230451350623f849a9a7f16fc3404d3d806e109c18c4d3b813e026c00b4d3987a615dc1f34d3588f612625b3c12f02a52c4e0c5865702a6173630685cc87d70f4c1f5476996ce2f6c0a58b1288f711ec23c840884df0b9407c826e8e9b193c344c68b0d111d2e3b48d350e9a09fc3a54d3585160a1440b4769851a0a0c144876895672b8c552814b15652a5669a8d39029e054454a4d399562052c5514d37883e110a69acaad153605345704b1590661eec15a88268f0f12e458a47738f0e1dca699c57b08d614f25eec3df09ca0c4c1ca4b698342049a58ac0d70705222e5b48b1502962f72156c2e30559207e01780568bd318242f447878f0e0a1c13e881e8f0f20cc140888a8ee71dcc3ac827b0f0d34c60768d2f8026015a696c02f038534ae1ee83df06fd34a621284230acd08a60d682289a4f065c09148a78fe6229c15a88bc9a4b199c2d2c6490b49348e20f81be9a430b840cf82c905e50abe17182ae9a3f066404180bc841b0b9c1064d1d85c2066c1774d1b815a346636a86db042e1b9268bc2091a2b121c24184088b1706ac02c81dc87e7161c1f942f78b160bda689ccbb0b552a6605880b5153134462a985490a1915ae2b585368bcf0bec22685e71a19343e0b2816f024934360d5805d03b9342e0b2816f025516fe32485be9a130a3426245c18c121702658c4271961341e170858b034e0bca682c58b07e1340e2c581a705e9340604b80bc99ff0b3c67ec57f05e933ee1e9857506c60fa267cc1a305e933de02c8ce2996f103c65b4cf587c20f7c18c412d8b1604b2679c10f01c117be02e81da81831a3c2f740bb818205a405d46ed84260874376412d87b6069c1f941298252059c096438781ae0e1a133c2dd04cd33c600b8cb3046e09ca677c16b02fa02e22e4c64d0a331a542e444a3873e128a28bc5190a2e1022676c2e105ed0d5e1f080a306ad33ae30586538caa194a0b0c2cd0a79057e0af816502c1337e2008cdf08c133a620b80290615339e034840303d204ec00b45a18d221682287c47f093d142e287854b0a1518de31b869b0b853396297846099c70064057807899c3100466fc66b0d1e196266ec52f098d336e2488cd9888e117266bc44908b919be342866e99ab14c42634cd3892610da2cbc5970cfe131a668c4e9020a09ca667c49308b9333606480e2999713a408283928b7b19dc2de461b8c361a3c2d54cc989fe14042b34cc7829a01fa662c0f109a6045c27d868d8b8e19543464cc388fa127a343c47f0419128e16e80ef09aa09a427d85f90d361a1a231c3db07e509ae20f826b08bf00d40e143f588c60fd422f449d893a15342514cc1888e118265fccbf174a09445c84cbf84ae09245ca4cbd8a460aaa311c5ef0d1e19ea1abc48906ad1516173820a8a87150c2a48544800f001c00186228c2f0f841ab45e38c92185a2f0c5e30bc1183e347861a8b2316443074cbb8d1e178265cc6110c3932de29884608c6b165c31a4663800e000420983088b27164c33145f38b2e17ca308c5930c21188e22383288bcf0ca42cd85e68bc71a3c335420785ce081a2cdc59b0c4517662ec86910bc517c62b784f88baf1a3c2eb45e58be21a142f24cb581fe040c00b4cb3820203f400b40f781ee03d400b42f585c20bd2658c037038532be390871d07321c62623c497092a311a656c16702de0572655c16902e20572654c495092e31b2653c19505d9) (ReplayFast.packedGroup 6 0x51c4328da713460b8c2b18551127e277c4a68973068a021c0f984a114a22a2450380b5092a0a74381494d9346051c0e28a1d05f221944ef8da7127e06ac17382e5037a007c02c80ad129a16ac2d6858f0b42031c02489a7132d26ae0e9824f1245269e4d181d1049e27ca4d1c14705ca0b9c69149a1896210222f1c5e30ba117a622685e91a1916a62fd85a892ff088410c8866912309ec448486585c60b9417381bd037e004c432494d80b201e248ac2e305ce242e229806b03d1228e22485d4910b113419448699aca17f2432c4050475218606388178bea1f3669f86848c6b0e7c47f45f5881a17d230ac6350c291f061cd890a8e4b0e741cf87248e4f1c9c35e839b0e591dce1ec809102c517d625482628a5b158c2a884a102fa0d644b9895b12be0d3424b8714838b0b941738427006e071216bc41306090a8e248845c84cb11bc2a0426389e21312100c4b109a107fe17182e50293035c25c823a828f1564171855105ce0b840a381ed03ee07cc4d089b9135605244d38251047a26ec29e89a30a620a744148865041e228a0a4c14703e626ac0f689a103ee0b8c2b1855105ce0b841758149048a268c14e88611046084c24f889e829326ac17589b90ab2158c2a882e705c226ec29e853110d220d4109849f118d051e4a6888512fe00743e689a70f8226ac169824104ae07d40f582d1134626ec4dc89a1081e051c25480c7029208a42fa80c10b7e19ec070828b0989052613f827d1b61051e20780c7129a007448a82e305ae0b9417382e11b5e051c0a48d091046205c40588350546098c132820103fe14b43b94d098952031c6d982290bea03042df867b1a1203826d9c281050636c60708d3f098936be00e82e505c236ac3d787c90b620a043f1c5bd01b91f064d3897f129a05f40b5817305ce0b84159814b05d6055c3d787c1042202f436247cd910a25fc4a6855905c605ac0b982e705c20924128823d1356055c4dd89a3029636bc3d787cd0f820a7410989a10fbe07bc69987e3137136be4d582e305ce36bc0f789a1053a1eb410787be9b5f26ec4d585590aa20b9c4dc853d0a621f1c10787bc8fc714c43f1488584aa26ac12189a3049e269c12d82e30aa20b942af82e105d636bc6d881ef13420a7444282830a1222826d8c9ab134e26ec2ac855105ca157c17089b90a7a14c444682830a1223226d7c2551356090c4d1825b13761564171855105c2208c14e89a103de26e429e8531106936b62058cce9b57016403e458b8892162a1bac4ab01960dd26d4c4a90989369e17282e71b4b00bc0de4da385b6145432c4da186f60e5a29cc5150a7135ee00b8d3b1af5367e2a583949b3b05a430b44fd87ce1d3427e4d9b96a6052c5e04d99833e0bba66ec56d19b902560498095002d365e0978515054918360d3860c9b2b06942314d9385960bd2079c0f304d105561dd81548caf0eec42545ff8bfe195a117ccb3002e08bc1394d01810e34026c8c3b911ed35fe1428d7e9b1f0a1407784d504d136361ce88e49617053c0a88b0a9a9b06446a64d8b876a1d1a6c4c191022d361e26984f89aff03bc6b940d58266055a069c0d501a606026b9c57103220e7c6a648e1859233f246fc0a108fa35ca291c51f0a461022390c8d306be1c8238bc717121e1cbc1af88e08e2f1c5c1b1836111bd1c5e396835d0e2d122624480a306b1194604f81b70419172e2448d7e82a7172c0a946258c4a19426c2c08902ad360e08283949b0303ec1ca4cdd87ce337429b4d7f814608326bec32d0a9215341d781710c2d17362e681548b97172c3014d7b83c215126afc171075d0b061608d5e9af333741f34d7782e202fa188c31106a935d665883209ae70c441ac4d618b0e1a626afcd6103be0bd40b281691abd35c60b482f49adf162467c42a7825e0a9a6b6c133026a005a153c2b9054d33f60d18cfc9ad716d433a4d698b120bd26b3c54d0419359632983ea88eb0ae423a4d63877615b41f44d6183be15242a682af02e21a5a6afc6970aaa0aba153c515054d331e2c38cc69abb0f2c0ce860c9a9b0fac6a281168b8f0f242be8d4c85db0bb42e381169ab732cc13a469388da127223ac515025e0b6c1dd856d03160f4c325864d0c02146432f82a7054a054c0aa85390a6e1a4c02c84490952031c22e866b197603042ea81db0452135c23a8658856303e413942398a3e04ec11c82b08d2f077c2a245cd8b9a1a5a6acc16902ee04926abc0f904e9355601781c09aa7107c0e04d5181e2045a6a7c17101710e9e09883b90a260e9a305c18b0c1535360d383f0998f06746634d4b861a0d6469cc55b0729345e04b85448c1733ec2e481548b8f171c3054d0587820dfa679c47f0a8933c620f8d2c99cb05dc0954cdd8cbe193217bc2e105ed331e1e583f08bd317a42e94cc5833633b22ccc5990ba1329e0cf8cec8ee7058c32d474b88fa0d62376c01100ad100632e84008d3f0c341ca469d8ada1a6e1dd83e68d3311b4287469588fe0822302c6050cad1a4e29b840f0a711a461728cf08d1f0b9c68b468b873a3312342c01b19e519fe00e8cc68cf3103c66e4677881e3392251c2850945179e02e85e68cab1d2c3b94649843e1bb2306c3db1a0917be22685ee8c13162424f41dd835607720edc1ab03b50fa61e983e8860b0be4182430b85f20c2a134c2dd04d1)) (q (ReplayFast.packedGroup 6 0x153c24c8a550f0228ec0bf83db02da0f8412388cf11e60d341b08a210e7e1c72123c5610f3e115c2a7849914aa1e0451d824702fe05b41a3834d06ba0d7c510873f0e3d0d1e0bf816d07c223441b189310e250c0e1818a690f4a2a3c3cf84570f0228ec2ab854f07ba2a0429d83a50a5e23c2181c78114760f7c1ee83811a56004c2028cf514420c0c3a287a5151e1e7c22b87811476155c2a783e10ee625d41a18a810a7614bc46a430387ba0f7c1c080131a56101467a8a210f4a2a3c4908999070e278406384a9035a1e7c20787811476111c17d83470c42166c30f865d0ba219e41818a81068625d402d801d0b291e9649f8a75048e0d1c0bd816d0712288418e812504a7094c095479f95161e7c1a289748f4701bc0b6817507ba036c0a68159074a1fb23cfca8b0f3e0d04540479f8f0228ec02d87a50f4626640a6807d0b6216f43cf47a5803a26643d1c781124229a451d83a507b60f74475892d14a91e7e00e814d01c91e063c08a690f3e24844cc479f867625d400e878f139601641ef83dd0f0229a41c389e1018e0cdc540814d00fa1f8c2d847818f020cec4ba479d87b60f743fa88f1076e23da3c0c2470f022664075878113320ce4545833715021e743cf825514111e7e29a81510fe91e763c0899906720cdc2ab854f0f3709542a0478f87ba0f843c1c06b08a60cd23c0c0db048e0d1c0bd816d14ea04941c4831d14411d161a68a54848f091c2b0854f14aa1264125473f863a02e2125c3db07c21e443c5835d0f25091e1a0824b15020f6c1ee87450e7e091c0b681750f02094c0ad478184960934123424b8f0226645478a810e8a091c1258a090a661e5a3c0ca8107b60f743a2873f048e05b40ba80db0492056a3bdc3df07ba0e1a3a2c2471502155c2a7816d02ea092429f825302b60cfa16acd3f098d091e54085570a9e15741ee89f5048e141c3bd853f05aa0b243c087830f3a0edc3a2478393ea091c54784f514e91e061ed87a30f060a243aa477b95020f6c49483dd0f1d091e5408247067d1cfe39f877b0f360eec3cf477b876e0ee43d2433f87b60f743c78791076e1cf2123ca810aae153c0b6817507ba253450482f302ba056c1238921055a29a43bd8541067e28ec1d2878e8ef70f744a487810ef60adc3cf494d87ba0b543c7894987b624a63c883b50f2d0d1e1ef878d068e2a041ef83dd11c60f6c47283b70fd605fc0b68a550e320214498434787be0f6c47283e111960d1c49488e6868f0f7c1ed88e50ac205fc2a7816d14aa126438c834712611c661ef83e111960d7c38c49438ac2153c24d493f924e29a2498c055017124b61f18a7492530d7452a492187be0f744904927896234aa490c0d1070124663fa8917876a1fb23bbc52502860aba3a0c2bb05721dda39fc73f1b161d02393c1651a9d1c96392872684c7103413145e5805206d22c5c22b0bca162a318c0e30b7a16c21bbc0c9029a0e946d583770c6216aa48ac4f1074122ae29987f490cb13c421a47d7815e01fa3dfc05b00f11dce02d84470651038620980e083cb0c8c0a586810b7e333209fc1e5027e0aa22edc1b5044617ac2ed471583fa17ba332c7730cb5198e006822a8bef22ac45683b70fad174e32e86708a5b08ac2fb85d286b707f43df4323894e33520f4c2eb1061075e02d83a50655038601380e0838b124421b41478092349421b40e1869a0c2205fc11101c102de4d1814703d202fc05b89731b4e006449f40b7828e369c0f480bf06b6051c0e280b7003600644a4895b049e104c4aa81d7124e19943378dad0892111c48a40b7828e07a405f8917003a24640e2892906b626ac49886650cde36b422480b6817f14b41ad80bf0676198a05fc17d02d602fc19146638a5a0d6c22b89a3028e07142b1817d0aa205ac43287150cc624a2432c4571346158c0be855102d624b4331c4990cc602fc432471586b607a40038663934e07b44e04007869a001c65c86628a5b369c0a3435b83d2051c6d3835b0e2a051c6d389a3038a158c2a8833919de1284296893f1242245a296c9a3028e071400c852c8e2b25dc00c894286b7000c4d18147038a0cec1a28a57147a2a24511834d0cc6184c30f8329089a07b44e6432393460c8c19d8a388647158c0a381c502fa0c8c1ad85511346115c24d8a1d127e294424a834d016a1c5248ac94f122a257a498c413124f102c6694923882610da296c963016a14b2490c17d0ac60d644948931125a125c058834d0e29247e25080bd092e02c438a45e799720ca20f4c2e305ce051c17281bf080606f400881e91b4e268c2b185510bce272448f80b7010e07dc24d89c110cb02d44cb40b785c60b9c0a382e5037e100c0de801103d2268c4e48da71246247c0be816b08da02dc4dd45e7929a269c0a382e705ca0b8c0df8403037a00440f488651b4e268c0e2817d02d602dc491846d03ea26ec4948921124e0ce42f349bb85ce0b840ea89971a3602d44b1492382fa05ac05b81790ac61544172855f05c2126c0fc825704aa092409185070caa255449180ad132d269e0a388651b4e268c0e285630aa2021c0fb81f30936269c4948921124e0cec2f3c29d126224b41a685e6934f269c4cb80b513ad26e614e8824934f15641718551068615044cb80b514ae27e45258493053a14d4458499785ce0b840ea8d18929b) (ReplayFast.packedGroup 6 0x5b406d8127082610543c0858b02221574215854f0a1a13dc3ca45d587be0f844d88d3d1429165e1ef83e1125634f448e458b87be0f844f48d3d13510dbe0d587148197032c1a180cb000e252c1278957068225e412385610a9e15740e9849b0926096c283897d09e621621a3c1ab0816228a065c5570a9e032c1a3879b068e032c2c5825b0b2e2a4c543853506dd165e2cb852f0a661d322cbca830a620954502458b8196091c2b0854f093623ec24987a486e328fc1d28a6a83af075c4014347932a032c4cd80071296091c2b0855702fe153c0b681f303da021c4c285410a8a126c17a85350926231c44182150e61032e00380cb03ee252a065c1ef068e09540ba8557055e091c2a7855d04b6090c12785070a7e0d144a8895912fa254c0658956868f0d144b840cb8a660a7427988b2800f001c19c80ca8603054403e40cb8196264c00383370196265418080cb048e15842a783db0932263424883e311e5032e180800704b624843c7806f048e15842ab854f07b605b40ba83dd066e14ec24c825504860abc0ae80cb06e211241a389ff14ca276c298829d0bed0d1e20584a7068e32dc29884ab8b2e19c21a3c9fd068e2812065c9d114da28344f384ab0196162a1b8c9c713860d1e297849111f50cae0fe85da8603001c4cd878f00de0cdc54189cf0aae153c1ed816d02ea0f7412d8a930a76095412182af141605744f1829d0a6617da0ebc90d076e2442003c1d7068e0c041a082470ac2153c24d801912420cac1b88a2f126e0c7450a800714890dc6037817f02da0dc405e85d514910dc63a2816d02fe01bc05e840b003200041ed83df088e175449a8493063a333c509841307120dc448145d589221ca2195ca3f128a175452d4301848e15842a7855d06020cac25e871b093629ec28284f111f21e9624b8a5a8e9b0954505471b8682075a2cac34d0e990cae0eb834706020d04195436f84aa28321b6c5b500f10cae12d8a9286030d1c0eb82470ac2153c22b849b0e3624843d2832b09260c02195c25b14d90c06223805b05f6102c1ed83df07ba333c33586730cde183c2d9877306561efc03e80b1028a0f3c29486ab11ce0db41b7830119be1654208801f19ea284a3d2c25b14851c6e2b0854f08ae126c12381d7068e1c6c3a2c49300de05fc0b68a2d0e7f02f4394c0b10e3d1c6e25e82470816111c38d85b50cea333a38dc05b0a9e115c2ab83db07ba01f40a283cf04aa14f22c5c29d0b151a2e20a8025039e06d22eac92114d60c74512868b14f50d1e4c48347131a0d344c6806f048e15840bf854f02da0f8448f43718cd619b42c8859306160e6421a43479312075c1238987068e0dc41a0899a86e30f841ef8d3d13020c7448d8025039e00643a2898f0352016c17d873f0816111c1b88661038a26321b8c58f06e217521a3c987063a246c03782470ac205fc2a7816d07ba0d044c680b91336126405784910e51075e037816d02ea075c1a3899502b21c6a39fc3df07c2105420989811a7a261a38dc99f048e153c1ed855d13261414278871b11ea0edc3f9471b87ba23ba1a3c1d7068e1e9438d89210a9e15741ee85050fc61cfc1ed88f507c629123f6c937063a28523f1c3dd14c61cfe1d288ee8e370d1c0eb87a512420f6c1ef83dd0e7e29fc38d8a6c8e7f01bc12384f10e7e298a3d2c9210f491f062e1811686030dbc180858e8f030f7c1f089b31a7a286238dc3a511d60e64471471987be0f844de8d3d14510d1e123892114ca28dc1a38a7283af091c12d81d6868f293c02d82fb07be0f843c08719068e286a38cca4f00de05fc1ef816d07ba0f8469e831d136a02e449e81a9004a073c38c8019015e012438d859f06de163a3c0ca4f00de05fc1ed83df02da23941c48a1b063a02e43c0893c8e7f0e940bf83db02da0f741f088cd11d61f041f1834d06be286439f871a8f830f741ef88e3048e0f845248389142634f418e89af126a073c42147a580de05fc1ed83df02da28bc51a8a37145a0f8c4728389141e0c7405c8781125d075e493806f02da05d44ca898902b2263c1d287a51336102c22381d70c1e19ac66747a58f4a05440fa89848f4b0f743f6468b87120d3434546358f4a0f6c1ef863511d11e961ed83df0f3f0e7c6c64781815e1c721a3c389069a232a123c34704a20d1c123817b0a9e05b42ae89f50f0209cc12b8a0905e61e7c1408287110d1e7e175882c8f0309141a3474d8052105c1844347868e0d0c5408a8f0ac2155c2a783db07c229541a28a8b0a76126429788f711aa0d7447d4347848e153c1ed855d14ea14141a3839d0c6b0e6c47a4347951e0d1c53a855d0a9e141431a8a3b0aae0f6c1ef833706722a0452a8a8b0a760f8c29789048c6b0c7431a8a208d170f7c1f088ca8c6b091c1ef83e114aa0d34469839d11950d1e4ba8a8f0aae05fc2a7816d12820d1c51d8a5501720cdc19c80af15022a2c29d852f0e450d1e31a894112ea05fc0b68a55017202bc1a3868b150215842a783db0e3a0d741a084990e3d1d161ef83dd070234ac009840519e91a2e1d28a69048e24844cc810f14e918d64a0897502fe05b41f08a550172174605787128b37187c3b943878e9a13ea1a3c2470a9e0f6c1ef855d07ba29d428283470f8224021a3c3db07be0f741ce863486070a34345424786060d0c2b0879f08ae))) (q (q (ReplayFast.packedGroup 6 0x15340b0487b873621ea43cc39f073a21e2392c1070e49128e24b84a292070b44074815691870eec4a4413f858608b409f489d832224723eec7dd113a0ae446147a181a203b2210c907120610843d04903873e0e74481442187321e6218cc4210631260662e849318b5026604c835491b7236c24b84951939224e26984d51125227e46387df0572227a4bec2d3099a34ca4bbc1f70175018e04380ba80c3018c030818092eb0df41d6497387321e324b1c16f04e5257e00a80ec92b705946bb4959873e22e22e4c16712b105561dd85c902a9253e148894e87d7064c1af83ea84e30f041d6410184e609c408081c092b305dc05e49579a8a0f9a20cc419088525563c782b9025e054a240c4850901254e11982ac92a32f0c2498bc0846308c4139407b84fe01ea4a7c231056125060c8839f1282045c327494d996a0e524a5c1a107e524b61ca892d071d18de31b8d8887cb064407783e4831f03c40c749499af214e24a2c0f10ada35324a0c39f0ae20faa0d3c1a707e50f966a383e4927f15342ad8504822f03bc2e28689022e075403d43e996260fa249bc191031a1b8a2e4c5c907cd21461cd8850806300c41aa493587820fb2498c165075924be31b8116832b0eec15d8194925b03fc1c2426781de099a1c1c3af075204f41c148698ae221a21c5c4d3071521a60c88868925703bc08a45f98bf2170a434cd8f073e21a2494c39b11cd248626a828509f51a363468116923f0d746bf46598a6a14c4622452b8a56196248ec39f0ae2045c34684f8820b041413a45e5882e179248cc167072917e62fc8268920f243c3d3839b120d1b7637286dd121b0d743714909988e30e42498c368f0b0a343c242ed85da2b540e58ab885db07540e48bd884fb1d5c418827d1039063e0c782ec920b0f1429d48d791ae23e2477c0370381026e1cf86ba80cb026c03248dd81e203bc44948d78f260e7c47948d391ae234a46dcc890926322a46bc497092a2f32469cbbb09262ee2451c02f005a09da2ecc57103220e7c1f541b58bb206d21c3c39d1aa10196032820685b3351c1f54195832a33ac16c407f870e0faa03dc4d509f5000e03f800300f5210e04b8206833306640ab48378952031c1154437882a10da006c0e3001a01f2114c0c7045117a617d85e8862b138418a41c5881607120f2c40f03c91f5e00c87d68547102c15141558316055224cc18b09311f8e2058cda8f4b0edc6c844a38ae2128a3d1c58919d91e6e2708da08f1f0ae46cb47818316358a2f7c1ab0bdd0b662bb82d88e9b15fc690474582ca05c405e472980b211240ed4315996a005c18a83948e3713a46c146258336364a133c4d504cd0d3e1f48625069d06760ce83ee889f113c19a47198e3202d40588aa08e332bac0568b468e2b10540da463587c202640c04499876e0f9a240c48108110fc61e0832d1afa0fc40b28169075e155430b4371834a02f21a3c5ab00f108a6254822883d307a40b681750856249c1b8834712de298c00380db0c6a0564215800714e605342b0854f07b60f843d187ef0fca28d419c8a4909320d743f846358ac2153c1f0842b066e0d0451a8a7b0932188e31a8a48868f249c0f485610a9e0f8421583470c46299419b8341145e29ac24c8a450c6b0d3424888d08c4710ac283842b03d20e241ed83df07c2188c1a088cb11ca250c473835d0926296a311c42b01960dc41a383df02da05d44b881590fd6052c12b8a04868f07a41b8842b068e0e241d983db07be05b40ba86230fd6056406d800711ca0f8c4b3462387120f6c1ef8635076e23921a3c3b306e2249c1ed816d02ea10ac4b48007029a036c0ac834714890dc649381e90686188c19d85610a9e0f7c1f0842b068a12641b88a4f14ca28dc541856589220d341c488d686e315842a7842b09320f6c1f0871506e21c64517856514891c661ef8389074a239c2488a2c8e2b18d42b0854f085612641ed83dd14d6291424883e3121118d61ef83dd0712238a311c3430676249c0f483dd07c210ac51a8a7314c60e941a2894314f62924248834d11b517de42083991089175641b884506ba211a2cbc9190fdd162e46888f306be1c7a2b2c3e309220d3446e434787c61fba125c0c70952188c2fa41e9849610ac0f48320849710ac06581e907c20f7c69e80db0b2e15840bd854f07b605b43c08125135e043c3c883e3049626d41a0849883d30c74509831d068e15842a7816d0856128424b856513ee0bd4128858b03a607a22b2c257068f0c741a3450781b6032a262c3db07c218d447a879500aa1c821a3c9ad005e1c641a3858b0856032c11e85f7018e12a438a87810bea19ec33e80c10cde08ac394829d137d0d1e21580cb01b626b438c840d0a9e157413c84f30a0e159412e877b0baa0bf425384c50cf619f433783468acb15940bf817b0aba09040f5827304150d1e279842b0196036c2ed816d02ea27dc39489bf0e360d1c0ab81f714491ca63c781ef141e28942238cb68e3727dc0b682790a9e0bcc2ab8175055e074c58a40bf819202fa2fbc3df07c217da2edc413082a176c3c04715849227da2edc42b01961c6c20984150e2a1c64278855d0856153c28285db0822036c3ca817b02da0494148831d1a5a26b238dc55d0856153c38a85050c691c5612885db8856176c06545f793a634f44d245db82f6) (ReplayFast.packedGroup 6 0xc5c19388fe862f0c142be835109d60c5c268819c86a30c141a883d507ae0f4c47f858312010d461938304866706941f7431786660c5c1eb863c862f0c140ce84b10a9a152c18683168667067425883050a9a1524196835306a2185a18bc52106b10c160ce83ad060a12c418b830d0c390c5e1b983d507a60cb44754305875a14941e88481062e24c421a84090666185c0be83050acd14961b989e889c30cb418684e088c70c3c27043ad86e60de61eb83d311c90dce1b983d507ae0fc4471437388c6059c0b48d4a8287050c29282ac865f05a423143058aa60e341a8419d8c5e067449a8305033a18bc2a4837307de05940b383af075a2f741bc832e86e718bc1e0819c864f15342a5869e862f101418b8930860b0f641eb88cb033a0fc4317419d92f618bc1eb83d3033a0dcc1eb83d3137e23920cec3d707a625ec193819d060a184418d866711c918461eb83d306420dce18688e4860b0f641eb831d063e122450f8a6706e618cc308830519d210446aa89b6937f0de4498497b87b20f4c467496d827a005a197c32f081124e614c8508926312041a98359066605dc1d8c4e508110d460b883510761199e1c8838f02ee156c1ac462f87ae18bc31ec3d511c518be4f483d907aa18bc18688cc8c5f0f641ea862f02ce05a41ca855b06b22332317c4630a9615341ca89bf0c530f641ea88cc8c3b0d4c1aa855b0a4305dc1cb44e186a60d542aa8d5e886b1474290840886cf159c1b2c41b09c21022193c19d064e124420683d907a60d9c27883650c5218b43368667086a0fe422e4367833a0c9c24883d907a625ec1b28a330c520cdc3368a710a5e0fd2193c62f0c7a0d1419c896d14660c9c30e86110c520d9c49c831d12610d9e1ec83d306cd18f653c862f833a0f641e9862f0c790d9e05783668c870f641ea83d707a623fc18688d8877b0c9432183bc933b0fe422c497b87b20f4c1928365128f18a430e493185ae285a48ac01301d918f61eb83d3122918be31e862b13dd0c9e1ec83d5064d0dce1ea83d7094e0dca1dec3d507a614bc1de419d833a26741ec83d51262251c4f086270c5e183c2da89e312f602bc4f88327148127c619b867f1509278e1a28a91064a0cec520432587b20f54223832493c327844f88a8c93c324c44a383d907a62784309862b016a0d9a4f0c931128e0f641eb89e0926324c44f186270b220b5c18e8a2685af0f641eb82d693c727c4498c31f15190c9e02d83268c87183c321419d93c62a440ce8a411262189c1ec83d306ce0d14058897a93c727cc546819d14820f641ea83d7088e0c9430e8611063e278a4f0c31b13c127ce0ce8a411262189c4f8c3d907a627be24b836492630f641ea860f064a0c9c223805b15220d144bd419d866e0f641e989ef065a233c1f689d7033a0fbc2a487a1126127be1ea83d713d20fb44eb819d07de152c3d081670726238a4f4c3d507a623aa4f3c58707d9278e18d894713c3289c183c027060d277e2bf82f086070634022830293af06841f744e589ca0e520a9c12f02a60a9a25bc4b7096a159a4e8c4e10ace12dc1cb49cf883e070a4e6c4af095a159a4e5c0e91a7527262c0850e938f0ab406c85250a3e0dfa4e1c9f113de060226cc4db09b210224e0c585052e331234fc30d0d3e26fe0bb83588c371efc30d8772871703c41ce838a8a2f10fc28b498787ea35ac001404f89ba0e52026c37d076100060278001009925fe2c183ec8dab25fc4c34217937e088410b86d4937f202c10c86da937b005c69d802f041920ce41986e7044221624ddc4b106fd26d61e5819c936711bc2a1490382d205c40418903012926c614b82f0935f15542a4849a935b10f428b49ab8112057a0f4c2d30a8503962aa8549093d037e0f48246800b039400280de932f1ea43dc82170f5d1eb615b87ac92e70874107899712e526a63d788350572208a4b9c7d30fbb0adc40147d18fa21f724a7c20512e50c8e207832283cb00740f2423189c608c2133c28504cd23be2c18d9489d3138c4a7410589d20412213c42711dd1e6e07f879a8a5b06b429649a7850e0a243ca49a58ae20f9a4d1c1c703a62f8a456c8ad11e9267e63181cb17b5266e08d8180909b2154426839d0ea922de186871a90a3214447943b791721f641db88b692e700bc4b94999841e087443948958b6a19d41fa481984fe2062444c88904f60a2444a4997856a218a494cc3f03962f5a428c9290f251d6640a82b50f551d4e428875907321d4a428c39f10a126564ac8830918333dc6898728911323041418888905f20bc40d827f10a9221602e8884931f20344168217108d25ce21181c08017002c0234959904a0ad43dc44cd8aaa153429e84cd08f5035e25c80d6916722f44ac877e915b23a41cd87948f3f1e7c4b987908fa322b415b82bb0fa122b645682b50ffd2016043837081a3034425d46058f02181415347d5900a0adc15d87d4900b201415a88b28e031b0c38846c5965a02b4568468d81e21a346c3469b8ad20e7c34d46c38d861b1415c8700931b2f7420446c3856e0aec3614989892e1254652497f92fe22ec10a8872930f1c2438f82170de1261616182ae92fb15542a681f703e614f24b1c55512fa11ea03fc57109a60e6403f40d781ae0e124a4c0eb1a4d246611689630559241e48c8462869f15b41a741618aaa)) (q (ReplayFast.packedGroup 6 0x6ac2f4469189c61a4234dc1850d3501ee2b9807a913306744fd488d82ce0bca425c0f10ada0a34269891d1b1214cc4ab480f8a9a35c22cfc2a902ca167c15547958aa6152c15f880f05591b8637386e107321b8a195c027082e072419544db89b610a2385cb3518b205345cd4189831606240c3870a8d4721143d9882d032a212a34fc6a30b0b1a7c3ca86de869f16141a7447787b211da16cc19105b121366a289a4907b0ae45b3466585520aac0b2854905e511de23b8664906702243c841558ada0552408c5530a7909b613681c28f47156c104419f833e0a543d1480f82ca0bca2cfc54905e9012e2c7859f009514e615c85388877101421d8d348bff064434d85ff04cd2016162828f0a49200665885ca8fbb22bc48789130c0a2002189c31310a51f4e2c282c513610c4e3718219101d0c0618989a106011f2e1cf80ef050a36223a4c74904321ac23e4c46708111e5e398821b118d1e5610e87088f230b440af478d8fe222ec479819511f51e162a484ba8eff07bc68b47798ea20e7c424476b913e1dac3e982bb11611dae15a87dc8eb320f41af88528ea705a42a685448e7f156c2a6850c8e7b039c0934715858a0d4235ac8330d6a087c10e870e8d6b1cbc10d88c48d4b05a409346a38e3e211c10d88ba8d3f087c110882c8ccf09240fc46639952260231ec753109918de40882190dcd076e0fe84490e2a00240ed46338a6212a4317c4c70ba60fd230bc0b10296000a2e8c2950ba118464cc8867042622ea2f0c5e10422083c38445e190ce086c37845d1858a3662163c2c71a39026e04d872a81ff0c4c07f839306f61022250c57b0941173616285248b531b6c13f86d68b07020c3bf4559853a198c0ee453f873a03c4497838a86b70e6414680f10c6e0e2a180c4dd07250b8e2c084411a910a1e07c845e84c302b457341ff84aa07e20f2c1c31a4600cc2a241b381de16a4133417d88c21784686417382e61ba4110883482e7087410f871082bb02240ae415b82fa277414385cd140206cc537817d13ba15642a8816b02e6036c0a7815b048a29f429f88aa836705f44ee81b3048228020d9c34312d606cc1308a7d02fa27740ff8a6103ca0a1e121899084c305f42c141b3868229da0bec0b702f215640be855102d605cc172855f05c2173450081b304b6093c53e89c30a120984171834114ee14f4298828685c702dc0b5817302f205f40d9824f138609842af855104b6142453e85cd1402156417282e114de14fc29982879132223414488208367173450080b703521564171855102d605cc17282e71322031c1438a6f02b6053c1ad89c5121607bc0f68a3114ee15044b582fb00b614d400e83010f961f1c0d985aa86b702dc17182e706b50a1e1a189910b9a28040b5817312d6055c0a582870b9a280405b82e305ce17440f789c506b70a741ad45d194fa280405b85590aa20b941738a770a7a14c43de87cb03621f1a143c9910b9a28044b5814b02d605cc0ab80b702f20b8c0be82e505c209444e1812704c21cdc3e482870eb10c0602d83008b9b05e40be855102d605cc172855f05c2095c12a82491386049c28486548b0709144ee457d83fa1ca22b3c5870a6f11b424f4471812e20121b3c33b01310d3e16282f081070b140418795011716144d8408381161ad416284710f2e15fc29b879308d6340c3c8808306be330c3c5408381061cf416284710f2e15fc29b87931a061e4429282791ad205b40b4846b0ea2022c35a818705c20d3c3ae8d41085601fc3c6846b08fe35042a281e3135a0d9a238c2c508e2340c3c84471858a1d4404586b50a6e1e4c6b4852502d20a3c23882110eb911c63c9808b0d6a020c39e86a50d460b043438779196211d43a584708a6f1d44045821f0d6914962c482f088e31e2c1af8780869f022c10886b4859b147c4a942cb859a277a045c2cb01161e4a165c7511a02084c3ae408b858a35ba041c08313821e52041c2cb1a06066c04586b50106240c05e408b8f22066c1658d690f2633fc3cb862505de152c2a685370a4a09e41b181930ea210cc03f878d04be159c045817102ee272c051839502b61e2c17f83b308e20d3a2b3c545041a0784658894c8a6f066c1658d690f261d7410987508a4b0a3c3b5452185121e12283c7a7050e2312257c403088512b66258c57069a313a082c71b084e04121e8c4df04e506ce0d9858e80fb00740a5807c82b30f4428380cb048e293c2b0817f0a9e05b40ba84a1092e12b40fb80bd03ea25c40ac8a050162052c36744ad949e0f4412384970ac2153c25085070aae05fc0b68175095a07b40f98545140a150415782f502b6227c4b98958895b293c1e88247092e15842a784a102fe05b439f897087a3293c2b0817f0a9e05b41e8833b067225c454180bd093e02c41f8c4950e3d0f4651b83d115060c6c50d8a4f069a15842a783e1093e125446843d1868a0c6c50d8a4f069a05fc0b683e112e202f418f85d112790f0e18f8246836b06d40ed43058776062c66e42719206347a0cec30507b20f54466830507b20f5c1e188cb033a12b425884af07a20e4c0b7827087870f441f8857d07860fb21f8c19d07a213442c1893487a30f641e98305119d0eb60a0896c86e7095c12282ac862f173429b4305860a0c9c1bc83f1062d0d460d182ee862f0c141ea83d707a6) (q (ReplayFast.packedGroup 6 0x71c55e40338066070a009c011002512de3bc893e896b236c423439b8b0622d41cd88b8894f1b24384871d032a1c8a251c7f311ea065447e44a18e260d7438e449b89ce138c20444798da21c1439686050e6509963928264886b10d41d683ae88a3036469d4401894621a219fc113067d029603380a487bb0f742008c6f09ea318a200c4f309ee319a1f0c19702ad0b5616a80e287bf0bbc17881691acd0f766178c2b09e2309a0ccc72703310556097815487b71b3c381872b0bd21cc21d4c3a916690f0e2bd89ad0a790ea605880ad15b509b6212826c86ef15ec266849a86eb0524100825c867f04345ce4331899e15e429e4013802626f2194c87d073e1d8a0a3c025082a051a18bc523055d0c166b68110826304c42898316806300ac01842fd886a0ea2179c54b0ab6127a006c01d0b7e16cc00642a388f20cfa0d4c1510f8d01666388c5717be0be412b81f304aa07d40f582410352105c6468b47176a322c5f78c0d00b200742078449018e12a42cc4003803a18c4001417d889205f2131c435075d094e00e8376849b0cc41d54247817a1d1406c8094847f034c00b40fd81fa036206bc77701ad06060738d3a82ff0d944a6417b845a0afc3ca4035806a00cc08840a381461d2a034c069022105d628a82b90609001e003845082db001c4824159800e2742030c00700c1049e00384b681a7001c0694123800e34a2088c0070301037e3a888450736210205cc405096a355413b408387f20ca2025c02f1aa5001e02581590682020c18e804b02b20d0c19b80df000e286453d896f146a0d343b9860f0cd6111c0888082800f037c0258159066e020c18e8007024628a4521834d0171048e06f80070106153c2ae831f048e141427884c482230a8c1e140df8096056419b800714be296c5168a49081e111c08880df14890446041831d14260e241e1800714be153c1ef855d085613c428288e881bf020c18e8a1305f21dec25389d914920c7c0d682470bb6100413140bf86c620ea05cc0830a9e0f6c1ef855d07c2232c467839b07321e2c49c84c4800f012c0ac892701060f8418e834306820cdc18f824701be250c05c80bf000e286453d8623146902fe041803b0fda28bc5228a6b0b2a0d342cd8612800f020c0258159063e249c18e834306820cdc12389430172001c06d817b07b60f7c0b680bf14262894248885104a2049a05fc0830096056418f8927063a0d0c1a08337048e250c05c800701920bf400e80df03520f7c1f0812500520e241268619001e232c3ce85c100b608fc05f89ea81730f7c1f0896f12f225844b389690aca2572041c37502f60f6c1ef816d02ea02e40bf8123113e04440bd855d04a6090413980830ca9094e1ef83db113e280c175858282ff02e40ba837502f6153c0b6855d0486095413982f30256195205cc54f06ea157405c850882eb02e41ba817f02f6153c1ed83df02da05d42ae85090256227c4e140b987ba0dd412d8111132624ec12b8a0302da05ec091804b02b205fc0ba83431b0a25bc05c8a490296094a1eec04b02b20dd40bd83db07be05b40ba83dd0256227c12d8257099e36141e7446585121f521bac24f009605642ab854f04a20924232853d068605b4025815907b605d41ee837488cb012c1a0815886eb055c1e7433f88ca127a132c6b90d6e0e6435e4253815e1aba126c389024a18541ba411182fe05ec0b68175022107360f6854482bb100c6aa4125871233a2088c9c3127604344c940cb85122242025c0cb02f605b412981cd024a057429d804b0766155c0bf854f02ea044449d8993021a270c126826482230f6c1ef889f0a0604444c181131235044608781111249032e12980cb02f605b40e6812502ba14ec0bf8175067e24ec086825113850cfe0bd816d04a60734092853b00960f6c1ef84cf113d05760ae833e839b14ec12881cc874b22b446742598bee21220e6c561063e012c29d84a101be091c129817f02f6153c1ed83df02da05d42ae83e1024e143444f89c3149207342ea425381b6094c18f80ca84a7096429d817b02da094a12cc0db0a76249c02583b30aae153c1ed83df07ba0f842678259113e150419c8741074a23323cec9d513b20d344e94741868a25bc003831b146a29241a68a188a77153c2ab83b3009611bc29d404b82ba1e740ae83db07ba012c48b87ee80970f6c1ee83bb077223aa011c02300951cee0298016894f129425384a91a56276a0aec2d1076605b40ba815c874b28d41d28a628e731d0439c82b70e751e561478795123209cc2a4888c920b004403480570242266a456c35f06c223ca3bcc4cb081111ae2bd846b12c6127a33dc75d073e21d22b9c77910891566254840f0a621124263867b197603042ac451b8a3624120c7c573073a063a44fc79f115910fe21f84088143028400b41e783ce10222f1c361121914062f1830888a3107c2808cc9139a1144204467f8e8a01b233bc67f0a5e16c42da865d0cea131c324c3fd0ced14b606384a90a5917a60c5889e82ab062c0aa450f8ae217a210bc649042d04f62c4850e809b04f4026419d833a262a481c19d126524060ce8a5291cb067452648d1833a27b2463c19d12c923160ce8a589187067451548b1833a2972457c19d142122ae0ce8a46822f0a0408b43e983160fa244fc56d118517a614289408357) (ReplayFast.packedGroup 6 0x2e4485837f0692091c1e2876a83730144053831d05ca0c7c0f181e10912077c238849b002e16640e780fd11b6253c0dc8409094a0df409383350b1a14a41298c89193a31d45a9856118f9094e157824704a62652157cc8b18e231dc606840b05f2104c1574253848e229c218842d0fe2094c5a18b2116aa0bec157c447035a337a129c14b17862e9c2b08bae848f31946258b370ac2313a11dc81d10a635fc3ab41d78842267c5e08b53029618da04ac1d70c7a0dc404a895109262d540a58c6483af11e40e584330842267c3b4867e8133026436a41a989aa03bc44e41a58b92367c67c41a38ab6155425d8480817b172444f81a50666091c05c8d04813334bc3768057137a156c4514097880a110a00fc01f01320d3c3a7831d063e1cfc28580f30996119c19c87c900a2136426d81ef012e1434117409984a2007c14b874f063e24fc07988ef063a007c3a78297063e24fc07985c9009e0a4c0d180990179068e3a7831f127e1dfc079c6ed1a5e26f436a40bd84f207bc138809708de210c30886a28133184406f40598f9e1fd415b87d8803f026400f8715063e016204ac7b7076e1eea02cc09903ea007c67c854d0a961d3c47081ef047a04b412782511a020a3c6d281a3014e0b843a285c904e202f41238635012a030c18e842906720e5444f87c906820df43bb8059168e2ed462b8151000501662ea899f07ce14cc0eb8497042606a45a9401f8132115c3a7803b1a5e0fb417b82cb058a0b1c17882ef0a9615242a6818302ca059c0b4831d04a6110c20f84f3080a0d641ef82750dba128c02b81ef003e0abc11d80f30a4e02fc3a48c3500b22fbc6068285053a2052079c69d01e630d2129c31d01320fb416282ef02d2059c0b282f10a9a15242a582c705960bdc376874f1a62207c0f78d5b08520abc1ba8397113e1bac1ac87c906720d042528777017e2d1c5da8c8317de094c63b46eb934624a236ec4a3065218f2251c4e709451a76141828d0e6e1db43b787670eea0e642f443ed8132207c0fa805704a207bc6a1874f07d9157610c880687b71b3c1ed82b90e050fb6016846f025a34bc376824d07da227c18f834109f7267c3b183e70a6612b627d8213043e1bda1f3cc9f03962f9a126c31517ba1f22079c24d095a178c07984fb07760f9a27dc7310422220a079c0f307cf21f4108872a81e7224c1f3864f0b8a17ec344855d09f61dc43cc81cb01e519fe21986378e86200c3fc877b0ff9178e3f486cf06be1ff22aec8dd1b11149e3dc885b10a617a4412447988f2087c3ee44e789ce084c10f86f489cf2204108872e86530ca4109821f0dde1bcc375891f0d6512b6109821f0dde0d7437943298136084419444a38c6e21621f6c8470dbe086440640bf8dba02fc3ac43b78f621eac48f873486e3213c42d8853128a1d5a05fc6dd0bc602fa145cd15041908b61458858828319446bd40f7932e083c3e240b7845a0ab42a9855c8133026407b831d016e195419c8341066607bc04b8467028230c461a8c3317ae11345f541418b92014444f87250f36263205bc0f706820ccc2e48099046202dc13a84e70f9102de1a08231063a1c6c3a7802f0f9211bc23384e70b1a14ec11780b7045a1e1c0a08526812736541b8854b012608ba04bcda7005e369404b820a831f06e420440f78e9e015c01781ef1a861b5204cc31f013203dc0d2834107dd03de04c874f0682015c1f6802f0056153410686d48133128c0fa829b04f21d3c01d846f08ce126c07b81ef047a228c3a285c904e20aa40e7831d0e360ce41a08099031e0edc21a81b90c21063e32b84ad031d03de23380f68947166414d43b78f1a128c10e8433076e32622ccc31d0b31147e64e81cb17c914760b381568a1b024c33f40b9897202e2119c51f046509362b7850c835f062c34e414182820932026c51d009902de0d780b68ef70e6442543018602013a23bc2df08ed06ce16e81b2827704ec4e341538572054a1abc357084d1d3e236874e8eef2fc46398be1190e113463d476397c2072c64c40f78536126c14d86ed103e03dc0e747618e5a08523a7c31f0939032e0658887050622f23a3c589194d05b6033816c8e8333c4399c6870c2b060429142158bc220b436f8215101912ce25986148e5b1a4c18f80628e4b005c04a867e88b7174c22d471d909220b414587508e272b840ea8c688e0b212440c882c8d7b2f5c0e48ad28d732b3c0e48bd4846708cc15546b78f7e35ac66c46a59856075456746578d4a195a13fc823102a09fc41346a593520aec15a88288caf1ef43d687ae8c6332d41c9462388821a4a21dc581087517a615c85e88a8315ec2a046158962036222ac55308a917de0738016824712cc23d40b7816e048a2f3c40d028d0eb61d683aa8bb7195c3d943b182de01b4659415982b20ec2251c4a31179063e3a7882b107e063c41c459b8f761eac13f87ae839f09d411e827681ef32cc07b829a828f073c0a345998e36227a2bcc40509a115961a68369128e2212226c44d00ba0d342f385948ac30d343b9894706d1157e410883504fe21722aec22d04ed155e39c87468a9f15ec29e453b893609ca291c1770d4909ae0bb826b041903fe18a80ff0f35144e3b0887910fd14362b885691221140e2ad854d0a1113ce20e84e489c7157c0bc839488ab11541b244c583a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8b6103817102ee114209dc7a302750346104868f040e156c2aa8d3b019e0342107cd3b0a8904ee347820702ee04ec69d40a188e6196a04ec09d0141079e27881ce832b065435f41d786ba1b1a0dfcbc70373052c5ac41a58bb621120cac6e905721b620c5c299003d06262f186cd06c21f9a0c1c291003d035e06b81488197032c3824179815a2bc20b5c3a9016202d454d415b8af6133424f406983a2071c55d406780ce01a20a9c659189214cc62141418dc61afc37485e90db1049e0bb83b082071eec14287aa81d7064c0c586ae802b11b400a409382de05c401c4015893a00546b082f70ec101ee38e89a70b060a3445e401581d6024c00a80eb083e0a1c0958197030604a406d874702d609f4685842b0e5a0c6c081874b05e611ac0ca81270486095415881bf19e607b40a0807b0e32054c0e88ade82a71194380414184b201646578889045a074456d407b837e166c417855f19e60eec0d781d90c9e054c3448827104601ec40a4127802a342c075841f02520654396846b02d6040c143812b032e1d1c12a8127024701646578acf016a3092079c47f028103ae22080150252036c3a38d0b01d6048c18d843d01e606541798d571b02056c0bc81890cae0954613415b84b209540ad41898e8e1cb41798d570b3620bc2af8189077606bc3268519107a09fc0cac2c3059a079c18b4179898a1af20adc0cb00b21ae2091c01504b604a200ac4410029024e21d858113920bcc24f8d230202048c28440158126173432a872d05e6005410a4093812610ac5698c4102b61734396846b186a02d437186e70d621b6c37481950ada24dc35f82d1184e14d429884fc82b7024c56981c917ae049e21e815b02063104569848b05e630d405a81b91a7a30c40bc8c3d024e2fac2b28c33067609d40fc81fb04820872093c1eb03da309c06f8b2e8207040c0d2847f03ae152c1c6812683af040c14581d6802b11fc3288014812715cc44f843d0e5a1734459831b05e60e540eb81770d0e086c1078092824f049c38d810303c607920ebc71b03ad0a2e658803708fe005611780151af508b6390835f0732232a0bcc343066e2cbc1168c32824f10241b28127071d029e3e88179073e029a0bcc7390aae1e2415a877c814f1f5405340fb81f61c6c27281c282d705ac0bc812a84fb05a467242778b521b9a13acad3188230d45f588c1165d09c631c838b05fe0c82129c1d315e5091e23a81ae84772a643624237893609d20f2c41f03c908b60578560843b040469141d788be0e520e7c4c907ee130a0e0c3571a7906e621e88df03820c6c24441a5999632c41c78391084a117a081c105037a109c0df810309c9068e2408352831f195c3b5818f0866029e05388a1057223220acc14f161901660ac8059117e0ae444d418f8cae1dac21987d482c33194631849118ad056602c82bb056a22a2079c9ad05a6153a053c7d50fc100b60b7851c80570b9c17086d4803f0c7c00f802d00560d3c0168297005500b63a7802b01e61b542438483096d00ae015801f810e007a015c01f00ae00bc0b0812d00560d143a7818f0dd6056404a402b82c204b400f8057005600bc3a783450686063c016803b051e0b1412881ed0a86081c05384fa831f15cc25a4161803e015c015802f0e9e1b540f6820682b3350c0f583de827f1d243ab413b846e09da07bcd3902b102f662c8b4902962eda05cc92d113d02562b988d7043e084c049c67b0de501464008488809f2d440a58bbe8063078c0c7401f806201441a78031063a0c7c028850b099e344439f801f0e9e03cc02787450b9223bc05c88db0126091412b837304e20f443b5827d03a6318a049c74504ae0dcc138876b184d014618e831f0062007c3a78051012a236c38a82f70076015c016802f00560b1437582f110b2152c2a6827506b202fc11d4051863a0c7c018801f0e9e014446d8093186a2cbc6188c410162158461980bd04e20cdc1998c3d01be309c169878c81bf14d40a88986817b207c37586e480a31d3c18f8031003e1a7c02886551212235c2388611108d025618e803105ee227c16282f106a2152c376894c8127024c3ab822d1061024e290850680a3014401880930b3100c6128803104920c7c49f8095003e00c4198874f052e03cc18e831f04f209c4477804f0172236c3c640b990a20e6c10e80de813318444c7404f89ba013c4a685c90dd902562a985490a0900c61248279003e1d3c18e831f047a09441278099051e340c0188d0119fa06946d2889f11b6211c4cf83e70a3e14c447d40319a06007c18f874f00761bb4697881f00ae00b401580950946029c46d803119122f7c0e5823a8063236c015802d1a060c7405e80b901ee00c419683590702068a07bc0bf0bc6267c3b481cb1b3502e64a683911a960c542a580bf070a146c05c40bd9a0633fc312854d06b202fc05cc99f07ce147c29884ac814f128c44f85731a960ca204ac02b103e1bb468181f903b20c7c18e874f0076078c244801303be0a2c2ad854d02c203fc31282f5113e060c46d80a7012a3222053c717017e178c0eb81cb0ed1026600f8249049e07e411e831f063a1d3c14d871b0132029c02887450b9209c40dc80bd11b603dc05c80fd976a2d1c0a58c5681ef03dc3ef40b991b60c7405c8017027e01ac1238611132902e638d80fd0276) (ReplayFast.packedGroup 6 0xd340418308806705dc139803280a707cc0f6824f0486014c0dd810105de100c0b3853a80a7090c127805304b601840f681f703e606ec1638d030fa60b2c2cf838f05e21534037835102a6128c0828103051a0c54141821f0ee1040e08182b902810416251801f020a13d40aa806703ca01a20aac10302820554189410589462b9c0e88103028204fc189810502e906ee030869e82a70d0c0a941b585761b5a080c2f1071e090c2a5810080a7093c12181f31b32096c03081ed00a6039c36a82e7041d014e12d850b00a607cc6cc825b00c207b40fb8d0b04fa0aa436a86b50a8a0f74044820104b1014e04080530bed01860da824f00c200520dac24f0367007c00a402b80c600ac2b185510a6d054e0a98c2f185214bc616418384a208f4005415d800a34fc6d440d5832e0f8406a873b1a1d04762248ce119ad041614682790c7a0e7c0828380823304b41e740678d4a074c0e88ae280c3018c036811d0232014c2fb80610aa2158c24f406180c2019c0ff409187b203bc26a847701220a840d9412580ba06d2090c6e70dc61b841cf8d810d6104460e480be81f3060c69640d181f20572005c06302222b340688b2900162fd405681d10dbd046e0f086910061044602a831f1842002c5fa8c1909ee142c3a7816d0d69034604380fb1846002c5fa81ed03e62fa4600825d05d6036c0888bd301a2071c0fe880b0b9a04b416385d10596167c1a881410f5206ec29a8954822307b40f9800b04ba046c0888acc8237207c01780810bed04466008bf505d6074408880b51825044636d82c7059619940ca400b801603ee0fb8311005302ec036400b80522b341278249171e300407d8b291832052c00d810f182602bc3eb85b10b5a16f42d0800b01b903ee6098c23092a00a456680b501f630840f68be90636300c2b2811081f700a45668c23085607542498c1301a71274052c0b5012b018c372402980520c7c6104029803e014c6118063024230640148bd3014a07ec18e80fb0926102c6018095171e046c0c182950492070c60084231af6034c1018be903f2335c3358cbb0bde044619d8c0a81a72794088820b01a604cc0f68c1516520e240a587db0d96086c3da40a5830606f2014c31d1806104c249840b13ca00a40e589230cc232ec2c885d702620c2409285e517d20d2c60a81fb01490c4602a806c806b00d44e743018a96204217cc517066106460c882f885ab12a406382d485f30c34193832f06b10646186854d0ab6241a08ac39f0322213408a41dd88920772173c503083106d620b81b484df1cb403640b7816e0a6a126c3cd02bd08ce2a58784809f08cc585804e84672e7459b814d18c106661a283430a8502160428198836b07f401481b4840315342aa853c83eb03d439e41ef997a07ba0aec26f02ba14ea0f7c2330811076e207867683af05341df41bf891a14aa0ddc361126e1d520acc159037d0506412880904321b62093c9ad135d047e5a68bbb0296317204ac11f003d01b60fa846f08ce0504236806d03de09140fb825b012a132c3e98779087e0ce41a081270daa0b9c34781bb06fe082c0b8817701b20c044dd8d1107050256036825b03ee09140f78467028211b422b84d10af2080411983390682049c3c880950daa08b46968316812b341c6cc838f02da02520a0c25100db11b403640a78e32029c0b5406d828201b42e8869e828311b43e9869e8263072c0ed406380aa018a076c2f90a0103a62ad845481af0ee409840cd873a1a32036c34503de119c237801f08ae0ce403680d7049e090c48a80ed024e0334154869f025a0bc40eb838f0a9606f41ab889f0e320e44262814081af01b419c834108de007c22b869f025a0e3406b828f012a0d3c1b88d74812b02541a8871902820f6c10986f081af097417782f103ae0e3c0b281670a96152406b84a3075e0e4c3cf82e506b501b619c834108ce26d44d58cab195a01b4074824f0486093400b82c7024e227c1888655072102760d18355046a02721c8c2e51869035e3c3810501ad0b962c582e509410e3e178875305dd0e362cf823d05e20bbc2a4816513090b360d183550f3602720ebc2f105de15346ce4159952a075416681591675040e0818734824f126c09341898bc606241b181d687170e140a8814f1609075e2f181d703110b961b183a4817b0b9405e4385972230a40a68b2a824f049c139438190aa206c142875481d70644075437f9a760dd668a854486e719440db855b1ab50dc669b80970d1d0d9614482830df10d8649b80ea86bb1c043618707056a1b4a187cb39015e2b8209ac30f090a0d4a036c13500d90d6e6438b4718ae05442cb426184c22cfa18bcd371ae90b96172870a82e705cc3cb885a82f305e45a7423f8316106469b801f00aa0a540f7831682db174400f40a582da029411f435792be1e8431842af855e099410c842080ab015400f4351895a204c42d82190dd108e6347823905850d3e103880f04110c5e10486d4862b1aec10986b2855f144c18a82af0ec90c56289887910f5060610681811ab10b960a7815116110b86022835a859b05340a88ba0858734ec10342b7843e0ada0dfc713152a07540df42bb8aba207215bc7c504221ee2157c399073e1d7a148c57109f10a2e10f821110f909fe1e5815e84eb13c426042598ed6195c0b9821f0d85)) (q (ReplayFast.packedGroup 6 0x2de5ab853116a9011e0b68046815b053c0a58b5c808f0c7c03180fb008d0186031869e808f127434f402997b6315c6278bed089a312a013c0fb00520a6400f82930032009c128824f049208f45e6806100022f3455a8ba3171a07540238bb1016e0a740564047979a2ad40ea833b008d02de5e68ab503aa103425481ab015b2dec0f68047808e2c3a030c413082a2ea46588b6a8053009c12780fb00c200a455a8019179a12740ea88d30686093c0138249174609440008bc90a8614cc42d4061849e009c00c80fb179a00a455a8b0f03aa011e056849d0176234c3724029862200640138251049e00045e6816d00c62f0c278849d0d69006600c826f047e00a200cc24f004e006418d8ba88033094412480190786009c1278ba300020c7c55a8bbb09162f0c0238bc913ce02da023c343066e2c3c5d880af00b60d34030862706d10066128824f0002009c1248ba3008e0a6417c801f156a0c6c5dd8ba9017a0d0c19b8b0f17620064057805b00c20d1a05ecbbb17862f244bf80b78a660f8c47b4047849e009c023831f1569011e013824f1a6e110c20e8ba9004e093c5b5824904a22eec0238343066e2c3c5d88019015e165402d836d0c31011e5dd8ba3178600045e48543106614cc1f188f707de18344eb816502ce02dc02c4027808e093c07c82510002034c0138531081e05245844047808e044c128824f0002034c298845704920c7c19b854302da018c24e8172808f011c12780d302262abc0588495066e037c5584047808e0944127800101a6156408980f904a2093c00080d30a62115c124833702be150c082806b017604ec05e80ad0da504ee0af8457015e1b4c02784950dd21cc40ac82f30882279c18d894d195d04165bb8b7516f202bc08240478226093c069823d170a02bc24a80df066e2e22013c0f904a2093c00080d30a62103c11e83fd07f612a458184610cd619cc33885910b4a19740e78b8709e22e2c18f831b15562e0400c802706160e74056804682270944127800101a614c408984a90276000420784ab198104ee128824f0002034c08984a90a62103c263867d0cde0fd424a8bac822703e4128824f0002034c298840f047a2c0c5c1844708c219cc338866d0b6619742c9813b1716124c08983fb10ca2e1a089c113170d04ee02d831f1556338c5c2411d853a05f207cc1ed04a20cec127800101a614c411e811d01f20fd45b78b83170a19ac65d860f06de17bc4428b6303f60d342138b8081f314c4254855901f2111c5b9411d892a2dd42ac8b8481f3103c22d84c681a704ec124824f01a60cec5cc40d3849e092407c8aad02760944000840f088e07b45b880d31736125422e866b0c1e22141a6831b172d034e5d0849303aa115c0698b9a81f30924127817517320bec09d805504a2000411e8b7f095206b420781ed031605b45b8831d172e05dc08e8411082e03e45b241778916124c10b8371174105d619d813b827609241278b0704a2000422b831f174201545ce8b9b09e212440c5849d01621cba09dc251049e0004124823d16fe2ab45838019015a04ec5cc8337173e14bc254840f1736052624a862e8277103c35b84951735049630a820c813f101427481c280eb155419e8975089d01960448209090601942e5868f058601d41be8335040e027c1bd8319047204ec0a481f702ee05c42598695108607cc4be834f04ba062c20c812504b22e82092c18f16e22e8c5b28b97173211240e5812480eb1a3c16182350459002600c80dd0b7616e42d785a1008e002403a4155821e00120a9c0c90f9a0c8a07fc40701fd04e62c38cc281ef138c07b4113881a09d2080c3c9136503561878c5881a30e2c1c28b3102962e4a024c139065a118c13140018002034418f802992ee01b2000c00104f200a40688bbd063e2adc0248bd1016a12543728183197e092411e80bb12b607b45be82a9137100060688bc5063e2adc5ca811300522ef405a80010b4617ac06a80bb068a2f4424a822503e60bac5d240d581a22ef418f8ab7016a2f145ca811302521ac4014c0d1063e2adc01481d1172900a6068831b17562ef418f8ab700522c440f681f716fa2f4405a84950aca0352014c0d1063e01bc080802917a104060688bbd063e2adc057824904f232fc5e28105179612540688bbd063e2adc057831b17561584080410588ae01bc1d983e30a6a05440f4815f0da60ccc3ff40d1820a034455b4105820a2f3c0a98b11068a2f4424981d500921b940a980871621054e5e7806f02a62f4401d802882a7124c056806f03aa00ec02480bb0dc9012613780490939040619b8bb280930c6c5de80d1156e2eac0138101162202b400c826f17a2122c2b08bb3066e2f2c06f81530092168c31585af0cde0dac3eb83bb07e9054e0e88cbe8203034455b848b06762ecc5de80b502a62eac2b2810082a70c6c3494105816a2ef2080c1ed16f9035619d8bb281a3034407d8bd081a30c7c5e784570926040458880d103d62e9400f816d0206018c0ef81e1177a127406a80b10d9e1c0c15a870c820705b4031849d0da90346588831f179e124c205845716fa07e466b866b19761ca42be81fb16da00bc3338241037a034400f4101863e2f3c249840b08ae07b45be8cd70cd632ec02a816d093a1b5419d81fb0bde2eca041c0af0bcd01863078591004e) (q (ReplayFast.packedGroup 6 0x1034023823d000a2a7c54e8a970922111c22c86710cba17d455040058016003429888c7081a009c11e801b000a0b5458f400580160034298840d008e009c11e849100622c7422384590ce616fc01480048063009c006800b007a006c298840d0952031c24883f50cd619cc33a8671018216fc31685ed0c0e197441b822901ba0da41b582bd09820a7c0858577012200c2006c017008e03ec0138249047a003458d8a9b167a2cec59c80c7066e2cd459987e300bf19cc2df8685166d003602380fb004e092411e800d17fe2b940638c5d015e000a006c047004e092411e800d066e2fec06a80c7000500360138017008e092411e800d18b62ff457180af018e00240878c62801b003402f4075893a05ac05d86b70dca075456c405f8016103c013801d002e011c07d824915be315c627805d82c200fe05786b6801b002c0138249047a003433986810bea2fe43f18bf6806f111c02d8cb71ad601f2018c1d50445002e02f801701f609440058ca5093a021464b400b804e017c00d8251002e00fc03a814b012a02b45b0833708162d3c248800b162e02d40a3400b84a22d145a7823d00161f8c3358cbb0b2201740708b19168200dc2138cb1038209b40f080ff00610256013803f00ea053c02f801701f6094404b407580be005c07d824904a231bc24e866318be02d40ea8094807f094401f824900ea2cfc013805f047a002c063804704c200240878c6680eb005c1248251007e31bc205802700be006c11e800b018e03ec19d866318aa336433985bf01c500fe02f801701f6094401f8075012f0d0c24e8ca31922021605a81d5092e025203ac01701f6127403a805f04a2005c0238249049e025c04280a316c22d3c05a81d50dc9028e38f80af02f1025e03a805f04a2011c05d86cf016a05e203ac251002e03ec4c48493192900fe128801701f6092412783b30a6a150c03a803f02be12744c48802807f092407d82510766150c00b849d131200fa03ac24901f609441d985430a6a005c03a849d192a124c01f4075849203ec12883b30a8614d4127815f0fe9017e128804715e20944023801715fe03ec580849108160924573802700be2aa400e80b101be1adc57d833715d1017e1288047002e2bfc07d8b010922092457380270686066424e8afb029e14d401fc089100500f606384910a62006c20680ab016600fc06e8109008a00f402f86610cd626740e2405f8952031c0d68531081a030441b822905b60a7414f81630b9e17f402f84590ce219b432e8593098210dc6c7405f87fe111c2ce858e807f02ac25480c7035a1244298801b081a16dc2dd85b90b7e030433785930d0220dc22c84c105b60a8414e829f07f20ffc223844509da13bc0e28547007e017c2c7406b892222543eb405d853a01740ee405980b2053c0a58b5a80b32cf40a68c6a801f17042da80dd001e00f403b404d97fe052c593403998d2328c2988ca0805b00b40a7814d167500b60dc8c6880532c840878a96802f0c6c07d8027049208f4128802d002e00e414b82950886106c0f68d371a0602040438089129a0cec1a1889f026a1ddc014814f031204ca01cc017005a021c34f4017849e094411e8249004e03ec023802d03da005c13c815b011207b407282ab00b20204179894d010e0d0c4f38441012e08546798d59113e04dc05a8c56802f020414b828f052a35a40b2816702d233cc6918039002e03640ad80811ad205a40b38039002e05942c48cc3025a02241798609129a11ec44f837d00ea0d0c3bb8029029e165a016c04701f6092412780a700d61cb4220802d051e0a542c4812d017a35a409e8d230546059c07b889f0e321b2437d86f10dbe06c43b4402d80d603ec053810504a209240238027047a093c17983c308821cb40268145005a0f8413f83950536227c38c876101e6030c00180b70e450136396804d08fe0852026c72d042a127c2b3843d07861104333872d04f2028c0f081e302fe1024119804d06921e0c1be80f3053604ec38c84a6809b1cb42458337079e0134079829b02761c641ae8c4f1896319462b8561166d025e65784a680d7011c07d802704920944127806b0602150c1268101078a0be419b80971a6e068c4968201017602e438c889f052a060436a40b9817632bc36480fd0ed2044407c406b814e011c07d8027049208f4128824f0cce02ec0a48297051e0a5409680bd012e110c20c841b00d6050c08c80b90e32013c364406b8886025c257812d03b201ac0d180d30e32235c10f857281a702ec17280bb022603f465784e504d6034a089c6af0d821afc36886cd0312143a035c0bb066e01ac485817f0912227c38c804f0312044a0a4c04701761a7a05bc0b7166d04ee05d829907c201640b58cae826730346458c8d0ab22fba089cb47190e322c0ed8c8c814f011c05380fb0cce044c14b87270d3d044e0b8816f0886106469b8039041a339a053c17102ca011c07d8249047a0944127872d1ad211041e1843d0e96343c1f9829b0226029c09980f3042904de56f8ac715ee2bd42ac8ac0814f343c0b28d6905361c6c44f872d04f2029c2534113828604dc0f783cf0f060d22082c0fb049208f407282ac81f32b7c0a58aa081a7128c15784e502ce0bd42bf835101a604fc18a828b056e084410f860510c5034e087839f06520c4a05ec19b02ad) (ReplayFast.packedGroup 6 0x1062d3803f915600fc457804900820f5c1e9831d1206043c1d1863b068a0cec30788c5064a230a024c04d033900fe020803f063e240402482d6807f0104481803f00930d1419d8613118a01244614041809a231c0ce804f008223940a683d907aa0f5c1e980570fce1fec27087f680af0f641eb87e503221faa020c041033a0f641e9805700b21f9c0a582571131016619b804106f20c341a9861d0962120202bc3d507ae0f04314819111c5013e3c883d907aa0f5c1e98337078e0f2c46c88ff0c860b32026c25b0081012630f8324808301240208343118d012602088c711ca03ec46288b106760ef44614041916203ec462804111ca14bc026819d07b20f5412a88990a86054446a88f100921fd2026c52f07a6075c32286710c8e1a043248678808322c407d88c511560f641eb83d3066e230c3b986210c7e0e8427a800511a100fe1ec83d7060d00d601a87d3042900d603186f1006a00fc0c681930eba252c438403f8082219c01a803f033e1d7201fc80d009a2034083801f00c61bc4022803f000a2b42026c035009e21c4026886d007e21d403186f1008a14fc1c385c30c82015c435806d0271015e01a804110ce18341a685c7198e0f0443b87c3074e21ba027c04d10da041c01a887500c61bc42b8804f06be21ac46f880d06060b8421582ff00ae0c82027c04d10da03c443a803f0bb235cc03f864f007610ac138404d80c61bc4027864f0b8a0134022880c809f21d401a804110ce069c438839f0ae2018c37883eb134a21ac1d9847d061a0d4c196886f09320ed43e18877059e11a40938540809b00d40208867034e21c4026804110ce00d443a8d7f100a217a026c04110ce21d403186f1025a21c43e5835f10be22dc435404180c60ba410a403f808200fc3ae404190ea0a34406403f806a00fc0cf8866807f21d4144880c806b21cc03186f1043e2032015c02b0069001e0158205000d00f62cb87a511e20eec4754039844e12f401bc0db003100c60c2892a805b00ac0cb8304804f07ac6134017873e06bc327868908e6194c32583bb07a615bc14285ff09aa03bc20089211b4617c400b8115082a10bc288852c804b011c013802d157e071c012402d83a60092013c1d1004b00141764019800a0972004c06300122e8418f8019155a2e440e88b9b016a04a419f86b080132e6c07d8ba3092610ac031849d004a2d940e5802702da002436a80b1160e07b40324027804a2d940e580fb08562e8c2498063004e2ab2012c0fb08562e8c2498063004a2ab4014c1d5004f02d4004402581f610ac24e8063005e207c18e8103000a027c68a8d7b09122e440fa81d3034202fa010ccbb0bae04c200bc2df0141003e26a8290801b107c10e400b810e014a004c49d0dc9001612480fb04a200141d985430016009c127800d0a660022006c00d002e011c07d824918da2b9424e866303aa211a006c005001614bc006824901f609441d98543002e127433188fa801b002c297824901f609441d98543004e093c004c14f10661fd2002c0050012005c02380fb04920d0c24e86630e262b840528c58801300240028017008e03ec1a1849d001a323c0428af8801b03ec00b849d049209440cc800b0a62124c47d4009800a005c12480090016005c07d8249047a094419d8343194200e460d8c81081e04740f68bf280130d0c63440058016005c02380fb004e0924127800500122acc016801b001a2cec6368337081e316c62880af18da198c35b400d804e005c00580fb047a052c5928b5f081e2d2c24a8632801300140058027047a1034004800d029614c4007833700422c7c58e8491088e1164338865d03ce2c82010c00b081a124c319400f829610345a48b23092218ca006c0050012002c2068047004e092411e800d16362a6c59c8b35018e0cdc2488b3300be3362006c00b002e011c07d8027049208f4127800d001e2b8419b8ad8801f003c248801d081a020c010833700e900865fd888b0642013c658825f0495003e62c83371899003600e840d001a0084007886117f100865618adb0bea174c3f1400f892200fa006cc5700ba2b7a004c00b008e03ec0138249047a093c02c804d00122cf45728337003a047c62980af00b601e42d8865d0bea3192004c00b047a092401380fb009a031c023814b154e205c5aa4005801a002c00b804701f6009c11e800500122c945528b5f00360082004c017008e03ec013823d001e2bf46498c1f015e031c004810f1939003e013801d002e002c11e8037001e0086207853105a9003e60d8337180d0016006800b008e009c11e840d000a00740078531006e008403582d5181e0cdc6024021806e14c400e840d05aa2b2419b8ac4801f002c02380fb047a003c5658aef004216c432e85f515e9008630b8026801f03ec4628027003a002c11e80211822323c0d680c7066e31e417d805b001e1a0c2fa8c8a8043009c00e80fb047a02bc0108c1d066e302402d80770b6216f40aa8c16804302bc013800b01f609e40638009021e008463f8337193500860858109018e06b400e840d05f6016c00780770cd216ac060858f106e08a4012802100820b6c14f81630bfa09a46c784d708710016005840d008e03ec013823d000a2c9c5538b5509e2043c0ae4005918e011c11e8005066e2c8c5a4803115450016005800d0a62)))) (q (q (ReplayFast.packedGroup 6 0x3664032805b00a60a34009400780fa00f401c80071092019c2928008800f001c2948039005e01f400580510d2601344238d0305e20b1c6cc82ef00ea152c2a4804f00ee059c34d80170c96018c300891904e601e403782271b2d002e0038569005e01f4109803b1a0614941638d9900520034036805b00a61a6c024864f0572045c022817b001500ee3498610800f00e403e807f00d6184401d800680d714944ef806a80ff006c165804c80730ba43498098801f176432786890bf60e7c2b8828501de099c007803905b101f61628068807b188c01e406380c606d203dc063024101e6031814080ef018c09f407580c60c4a037c063032901b603180ea804f018c013406b80c612b2034c0630429019e03184e680cb018c251405f80c6099202ec0630b09016e031809a80b3018c2f0405780c624da029c0630d75014603186a0809f018c35f404d80c61b6a022c0630e0500d603186de8063018c384402980c61caa00dc0630dd1003603186ce8017018c37e400980c61c3a003c0630e21000e69b82368003013422b8005002a0004004800d159e211c0348d370116000c0038019001602ec0b581f90e1a008413d86fc800f000c20f8006801b001400486930089002656d84950099000e018800c8003090c02480fb00022b940048adb06862a6c00d816b066e2b6430d834d00690006004802915ba0324000800915362a540b58002805312e45728adb092a00041a48a9502be02ec0b586cf03f2114c0144001848a0002026c0fb15c9012634980fb008e0014331804580ce211a01fc94b003d00de023803680670744129400789fe132c003803306e900de0028014806b0c6c56b403189be348a00ec031003a1e4a018c84700c6013445d812d00c6211c02688bb0e3e0114083803f006e23ec01e88f9009e1fc44798031097a00d201fc03711f600f447c8847009e1fc4031871f0d56223c00e8793009a22ec147817b114a0ae40978515007e239c6688227054a180c329869b05ee23ca01fc12f05b60a340228569030e134c078839d070e0c0c29f80cd00b6170c2168431097e02340478601009203b422582a6806f00dc3a68060806f00f442380630f26013445d82c9007e223c01b8063108e013445d88f90a1e340c479403f851e00fa027c04f005622ea027c063009a211a01bc03d11f2018c38f84eb016217443c988f900c600dc2e388f305ca018c38f8059009e211a01bc5d10f2623e4031871f11f600dc6ae82c711e60b94423828f009f0144022888f009e00ba01bc7f100a612f409680318f2623e435586ad11e6235c123869b114a193c0bd82bf0b8a223c2ff82850062089c01b405391f215a4031871f0f26063435586ad00a623cc46b82470d362294327817b0d12223c02ac4d5050a0a42029c60d1a060f0415980d711d9013610d871e807f00fc16588ba807f0ba4030403d8fa6018201dc46906ed00d614281a8805f018c01a402d891e00fa010c005004100ae00282c6805310f42044021836e046a00ec5d100c1004e0148c3f186a00740098ad3092e01540368c41081600b45eb8025005610dc0f6866100422faa016c01315a6015400e802f103e05b436a809f1a2a18540e6802a803b007422b8029093900ae597801315a600a461f8c35092e02c4031801f063a1b94618802502da00bc07d809f0daa310468a84891af618542b080f501ce00b42a28c3316d206240f5805c8053004c18f8ad2802700ec0148013187d00a621580fb188230d424880630051004e61a8013063630c456980b5005602ec07d83f1188100ae0f681f717d6310424a856500c9004e569848b04de00ac5978c35063630c40f6801305e600041228beb016a00341958bd6805730d41378c41005630cc569848b015e158418d8c30805730d41378c4115a602bc037872d09160cdc61e89e701be309c0f5805705a60b14253401d88da310200dc01d00362a6a013c27706ca017a000c087063e00040028053025100060f98199068a0d0c19d8027063e0c6c0448081000a014c0f6801900561e1c02680010882279c2e6889f007a01ec61e400186860c7c000860d0d3d00060298199068a0d0c1728001007a2edc6428c8f190e2bb40a98c58809b01341d583ad083e024a026c43505fa24543c38018805703a44a6402783e6009c18d805300320cec04e402786360d9a000c34503e6002c00083431922001461d831f15e2043464b81d118be0bac2a185350eb6366441a401383661a642a5847f0e66107c0098651004e0ac2009c6990b12004c17180ca8027004c0d986990af616242c3854b05c611fc396804d00d609f4685868719e61a5c0158cb1032e360409181f1047632ba035c741036501360d986990a9611fc32882b11aae107c013c04d0a4633cc0f081e308fe1944348840880271a642c48013186a06cc2bd847f0e5a049430a841f050e33cc34b81e3081208c46788ad3129202d41ae8026802706cc39981b30c2a11fc03580130d32152c67981e1045e33c2035c1b30d3215ec2c482e308fe1cb413e868719e61a5c20f82870256065c09480530e320d740f1840903d608c456f81d104ed019619d8c3280bf1b9c387827b0dfd017619b80d080b701043e04059851e0b2a02bc2d103f1013e14684d50f9603bc0d885f8809b033c6bd403f807e06fa024c03f1b45) (ReplayFast.packedGroup 4 0x182c1f4864b00e201cc01180008033007c1608002802b00d43a8802900ae03ec00f8007007a000c10c8849058221141dd83630032005440a802d858a0014005802107bd00a6096801e803b001400e40278f6e00bc00787aa803b0b2c003801d044200d200ac36300290046008803d004e000a008c1eb007a00a4002801f07be000a006c00d051a0a0c008401d905a007410f8030804702a40208109018a008a00cc7810c9a197c28c864b0c020eec28a82b90f1e20f42b5822701b612f41628018802b21a426a82dd19f6193432f864f0d1217ec2e2864b0aea0e7c14282670f960f9402a89210952031c021842f0d16177c2ee85bf0cba17cc07184c7045600b429c400b801607e2006c00d05020052017c0070f6e0d8c027401d806e0072014c0371a6d009e01b8370803f00dc0304017806e108200ac0370f4d004601b8770801b00dc44b400b83da07cc0028037003a000c1c7805c8003007c000400980220dca001c0050005001e01b8846800700bc001807d04220864423852500d1000e017807d007a001c004884900a2002c1748d030a4a0b1c6cc82ef00fe01d442384af009e01dc0b380170006018a005c09908da0024003803d0016007c18e803f00960bcc03d8d57004e004a005c0150131002602c802f042601f401e8d030a4a)) (q (ReplayFast.packedGroup 2 0x7c00080fb0059000600f87d30ea221240008029003e0b1401580268003007400a8001056600a400d800710ae0d8c07d801f0ea2000c3e9800b109207840078821051e0bc4004854b045d000600e8029028a007c0d282c5003a005400c8829025e0b6c003801b0052215c1b185750d4e1aa43a8805719f6) (q (ReplayFast.packedGroup 1 0x7c00282f7058a001c17782f10006059c2a58cb1072a002410f805f0066004a005c5d1003d002600680170025000e0108002800f0e3c00140018006) (ReplayFast.packedGroup 0 0x22011c00f87d300160004012800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18660 : (runProg 6 (evenMask 217) (s18660,get4 s18660 0) p18660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h98 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s18660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5190,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1133 24),(R Z6514 u108 108),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u49 Z2524 49),Z7587,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5506,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1402,Z6692,Z1402,Z1402⟩,⟨(R u127 Z2846 127),Z7812,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩,⟨⟨(R u79 Z555 79),Z5855,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1783,Z6883,Z1783,Z1783⟩,Z3108,Z4838⟩,⟨⟨(R u79 Z757 79),Z6108,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7098,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3295 127),Z5007⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5246 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1202 24),Z6592,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2632 113),Z7631,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3666⟩,⟨⟨(R u79 Z344 79),Z5661,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1454,(R Z6726 u108 108),Z1454,Z1454⟩,⟨(R (R Z2910 u88 88) u104 104),Z7849,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z3983 u84 84)⟩,⟨⟨Z608,Z5978,Z608,Z608⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6966 u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u127 Z3164 127),(R (R Z4887 u42 42) u106 106)⟩,⟨⟨(R u79 Z791 79),Z6234,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2263 u36 36) u42 42),Z7125,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3352,Z5051⟩⟩,⟨⟨⟨Z149,(R (R (R Z5292 u42 42) u84 84) u106 106),Z149,Z149⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6627,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u100 Z2690 100),(R Z7680 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3733⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5748,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u86 Z1528 86),(R Z6788 u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R Z2987 u26 26),Z4755⟩,⟨⟨(R u79 Z659 79),Z6020,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z7008,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,Z3227,Z4917⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6322 u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z2376 102),(R Z7164 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3420,Z5091⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5443,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z6654 u108 108),Z1343,Z1343⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7723 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3793⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5835,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6835,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3056 127),(R Z4778 u84 84)⟩,⟨⟨Z723,Z6072,Z723,Z723⟩,⟨Z2040,Z7035,Z2040,Z2040⟩,(R u127 Z3260 127),Z4962⟩,⟨⟨(R u86 Z1052 86),Z6440,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7388 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5210 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1177 u88 88),Z6524,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7610,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3613⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5604,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1412,Z6702,Z1412,Z1412⟩,⟨(R u127 Z2852 127),(R (R Z7824 u104 104) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3860⟩,⟨⟨Z567,Z5863,Z567,Z567⟩,⟨(R Z1788 u36 36),(R Z6894 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3120 u108 108),(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R u15 Z761 15),Z6140,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2191,Z7103,Z2191,Z2191⟩,(R u127 Z3299 127),Z5011⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5257 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),Z6600,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2645,Z7639,Z2645,Z2645⟩,Z3690⟩,⟨⟨Z354,(R (R Z5692 u42 42) u106 106),Z354,Z354⟩,⟨Z1494,Z6730,Z1494,Z1494⟩,(R u49 Z2921 49),(R Z4251 u84 84)⟩,⟨⟨(R Z615 u108 108),Z5994,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1894 u38 38),Z6970,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3177,Z4895⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6248,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2342,Z7143,Z2342,Z2342⟩,Z3366,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z6636 u104 104) u108 108),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u49 Z2707 49),Z7687,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨(R u1 Z415 1),Z5752,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1539 90),Z6814,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R Z2991 u26 26) u42 42),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z682,Z6030,Z682,Z682⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7018 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3248 127),(R Z4922 u84 84)⟩,⟨⟨(R u24 Z976 24),Z6338,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z2388 102),Z7168,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3452,Z5116⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5463,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z6664,Z1366,Z1366⟩,⟨(R u102 Z2793 102),Z7727,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3800⟩,⟨⟨(R u90 Z491 90),(R (R Z5841 u42 42) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1606,Z6862,Z1606,Z1606⟩,(R u127 Z3063 127),(R Z4783 u84 84)⟩,⟨⟨(R u79 Z744 79),Z6080,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7064,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3265 63),Z4980⟩,⟨⟨(R Z1075 u81 81),Z6460,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2478,Z7422,Z2478,Z2478⟩,Z3525,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5220 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1188 24),(R Z6575 u104 104),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2594,(R Z7616 u104 104),Z2594,Z2594⟩,Z3644⟩,⟨⟨(R u15 Z320 15),(R (R Z5636 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1423 90),Z6711,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2871,(R Z7829 u104 104),Z2871,Z2871⟩,Z3868⟩,⟨⟨Z581,Z5870,Z581,Z581⟩,⟨(R u100 Z1798 100),Z6900,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3126 63),Z4858⟩,⟨⟨(R u15 Z765 15),(R Z6150 u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2237 u108 108),Z7107,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318,(R (R Z5038 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5265 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1265 90),(R Z6610 u108 108),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2662,(R Z7655 u108 108),Z2662,Z2662⟩,Z3697⟩,⟨⟨(R u24 Z369 24),Z5706,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1499,Z6744,Z1499,Z1499⟩,(R u113 Z2946 113),(R Z4734 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z6002 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1906 102),Z6978,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3195,Z4902⟩,⟨⟨Z922,Z6272,Z922,Z922⟩,⟨Z2347,Z7150,Z2347,Z2347⟩,Z3376,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5301 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z6642 u104 104),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u113 Z2744 113),Z7709,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3761⟩,⟨⟨(R u65 Z441 65),(R (R Z5820 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6822 u104 104),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R (R Z3012 u106 106) u114 114),Z4766⟩,⟨⟨Z691,Z6044,Z691,Z691⟩,⟨Z2016,(R Z7027 u108 108),Z2016,Z2016⟩,(R u127 Z3252 127),(R (R (R Z4930 u42 42) u84 84) u106 106)⟩,⟨⟨(R u24 Z987 24),Z6348,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2401,Z7172,Z2401,Z2401⟩,Z3463,Z5134⟩⟩,⟨⟨⟨Z249,(R (R Z5490 u42 42) u106 106),Z249,Z249⟩,⟨Z1389,(R Z6675 u108 108),Z1389,Z1389⟩,⟨(R u63 Z2814 63),(R (R Z7777 u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3814⟩,⟨⟨(R u15 Z519 15),(R (R Z5846 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1654 u88 88),(R Z6868 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3085,(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u79 Z748 79),Z6088,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2102,Z7071,Z2102,Z2102⟩,(R u63 Z3270 63),Z4988⟩,⟨⟨(R u86 Z1110 86),(R Z6476 u108 108),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2504 u104 104),(R Z7479 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3557,(R (R Z5175 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1192 24),(R Z6584 u108 108),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2621 113),(R Z7626 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3651⟩,⟨⟨(R u79 Z335 79),Z5652,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1436 90),Z6719,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2906 u104 104),(R Z7843 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3880⟩,⟨⟨Z593,Z5958,Z593,Z593⟩,⟨(R Z1817 u97 97),Z6945,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3152 127),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨(R u79 Z786 79),Z6160,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2248,Z7120,Z2248,Z2248⟩,Z3325,Z5044⟩⟩,⟨⟨⟨Z139,(R Z5286 u84 84),Z139,Z139⟩,⟨Z1280,Z6618,Z1280,Z1280⟩,⟨(R Z2671 u36 36),(R Z7671 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3719⟩,⟨⟨(R Z401 u104 104),(R (R Z5734 u42 42) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1510,Z6767,Z1510,Z1510⟩,(R u113 Z2958 113),Z4747⟩,⟨⟨(R u79 Z648 79),(R Z6011 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6988,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3201,Z4909⟩,⟨⟨Z961,Z6286,Z961,Z961⟩,⟨Z2358,(R Z7155 u104 104),Z2358,Z2358⟩,Z3413,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5310 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1333 90),(R Z6647 u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2774 u38 38),(R Z7714 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3765⟩,⟨⟨Z455,Z5828,Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6831,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3045 127),(R Z4772 u84 84)⟩,⟨⟨Z719,Z6060,Z719,Z719⟩,⟨(R Z2028 u104 104),Z7031,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3256 127),(R Z4935 u84 84)⟩,⟨⟨Z1023,(R Z6424 u104 104),Z1023,Z1023⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3500,(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5495,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1394,(R Z6683 u108 108),Z1394,Z1394⟩,⟨(R u127 Z2834 127),(R Z7801 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩,⟨⟨(R u79 Z544 79),(R (R Z5850 u42 42) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6879,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3094,Z4827⟩,⟨⟨(R u79 Z752 79),Z6096,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2121,Z7078,Z2121,Z2121⟩,(R u127 Z3291 127),(R (R Z4995 u42 42) u106 106)⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R Z6506 u104 104),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u49 Z2514 49),(R Z7581 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572,Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5191,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R Z6516 u108 108),Z1167,Z1167⟩,⟨(R u113 Z2530 113),Z7604,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3595⟩,⟨⟨(R u86 Z287 86),Z5507,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1403,Z6696,Z1403,Z1403⟩,⟨(R u127 Z2847 127),(R (R Z7818 u104 104) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3849⟩,⟨⟨(R u79 Z556 79),Z5857,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1785,Z6888,Z1785,Z1785⟩,Z3112,Z4846⟩,⟨⟨Z758,Z6124,Z758,Z758⟩,⟨(R (R Z2133 u97 97) u106 106),Z7099,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3296 127),Z5008⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5247 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6594,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u113 Z2633 113),Z7632,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩,⟨⟨(R u79 Z346 79),Z5662,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,Z6727,Z1465,Z1465⟩,⟨(R (R Z2911 u88 88) u104 104),Z7850,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R (R Z4093 u42 42) u106 106)⟩,⟨⟨Z612,Z5982,Z612,Z612⟩,⟨Z1871,Z6967,Z1871,Z1871⟩,(R u127 Z3165 127),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨(R u79 Z792 79),Z6242,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2264 u36 36) u42 42),Z7126,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3353,Z5052⟩⟩,⟨⟨⟨Z152,(R (R (R Z5293 u42 42) u84 84) u106 106),Z152,Z152⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6628,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2695 u84 84) u114 114),Z7683,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3742⟩,⟨⟨Z406,Z5749,Z406,Z406⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6807,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R (R Z2988 u26 26) u42 42),Z4756⟩,⟨⟨(R u79 Z660 79),Z6022,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z7011 u108 108),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,Z3228,Z4918⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6324 u104 104),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2377,(R Z7165 u108 108),Z2377,Z2377⟩,Z3432,(R (R Z5095 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5451,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1344,(R Z6656 u108 108),Z1344,Z1344⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7724 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3794⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5838 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6836,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3057 127),(R Z4780 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z6074 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,Z7055,Z2050,Z2050⟩,(R u127 Z3261 127),Z4963⟩,⟨⟨(R u86 Z1053 86),Z6444,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2465,(R Z7389 u108 108),Z2465,Z2465⟩,Z3519,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5211 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1179 u88 88),Z6528,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2542 49),Z7611,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3618⟩,⟨⟨Z300,Z5606,Z300,Z300⟩,⟨Z1413,Z6704,Z1413,Z1413⟩,⟨Z2859,(R (R Z7825 u104 104) u108 108),Z2859,Z2859⟩,Z3861⟩,⟨⟨Z576,Z5864,Z576,Z576⟩,⟨(R Z1789 u36 36),(R Z6896 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3121 u108 108),Z4855⟩,⟨⟨(R u15 Z762 15),(R Z6143 u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2214,Z7104,Z2214,Z2214⟩,(R u127 Z3300 127),(R (R Z5029 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5260 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1260 u26 26),(R Z6603 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2647,Z7640,Z2647,Z2647⟩,Z3691⟩,⟨⟨Z360,Z5701,Z360,Z360⟩,⟨Z1495,Z6735,Z1495,Z1495⟩,(R u49 Z2932 49),(R (R Z4661 u42 42) u106 106)⟩,⟨⟨(R Z616 u108 108),Z5996,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1896 u38 38),Z6971,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3182,Z4898⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6250,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2343,Z7144,Z2343,Z2343⟩,Z3372,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5297 u42 42) u84 84) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1326 90),(R Z6638 u104 104),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u49 Z2713 49),(R Z7700 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3758⟩,⟨⟨(R u1 Z426 1),(R (R Z5817 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1540 86),Z6816,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u90 Z2995 90),Z4762⟩,⟨⟨Z688,Z6032,Z688,Z688⟩,⟨Z1977,(R Z7019 u104 104),Z1977,Z1977⟩,(R u127 Z3249 127),(R Z4924 u84 84)⟩,⟨⟨(R u24 Z977 24),Z6340,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z2389 102),Z7169,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3456,Z5126⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5481 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,Z6668,Z1375,Z1375⟩,⟨(R u86 Z2794 86),Z7728,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3810⟩,⟨⟨(R u90 Z497 90),(R (R Z5843 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u24 Z1617 24),(R (R Z6864 u104 104) u108 108),(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z3071,Z4800⟩,⟨⟨(R u79 Z745 79),(R Z6082 u108 108),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7066,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u63 Z3266 63),(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z6464,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2479,(R Z7429 u108 108),Z2479,Z2479⟩,Z3547,(R (R Z5172 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5221 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1189 24),(R Z6576 u104 104),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u49 Z2597 49),(R Z7617 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3645⟩,⟨⟨(R u79 Z328 79),Z5640,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1424 90),Z6712,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u24 Z2872 24),(R Z7830 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3874⟩,⟨⟨Z585,Z5872,Z585,Z585⟩,⟨(R u100 Z1799 100),(R Z6927 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3127 63),(R (R Z4876 u42 42) u106 106)⟩,⟨⟨(R u15 Z767 15),(R Z6152 u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2238 u108 108),Z7114,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3320,(R (R Z5039 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5266 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),(R Z6611 u108 108),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2665,(R Z7662 u108 108),Z2665,Z2665⟩,Z3699⟩,⟨⟨Z371,Z5707,Z371,Z371⟩,⟨Z1500,Z6745,Z1500,Z1500⟩,(R u113 Z2947 113),Z4736⟩,⟨⟨(R u79 Z645 79),(R Z6003 u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1911,Z6984,Z1911,Z1911⟩,Z3196,Z4903⟩,⟨⟨Z934,(R Z6276 u108 108),Z934,Z934⟩,⟨Z2348,Z7151,Z2348,Z2348⟩,Z3378,(R (R (R Z5066 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5307 u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u90 Z1330 90),(R Z6643 u104 104),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2745 113),Z7710,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3762⟩,⟨⟨(R u65 Z447 65),(R (R Z5821 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6824 u108 108),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u63 Z3024 63),Z4767⟩,⟨⟨Z694,Z6052,Z694,Z694⟩,⟨(R Z2024 u104 104),(R Z7028 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3253 127),(R Z4931 u84 84)⟩,⟨⟨(R u24 Z988 24),Z6416,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7331,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3464,Z5135⟩⟩,⟨⟨⟨Z258,(R (R Z5491 u42 42) u106 106),Z258,Z258⟩,⟨Z1390,(R Z6676 u108 108),Z1390,Z1390⟩,⟨(R u63 Z2815 63),(R Z7787 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩,⟨⟨(R u15 Z531 15),(R (R Z5847 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1655,(R Z6875 u108 108),Z1655,Z1655⟩,Z3086,Z4809⟩,⟨⟨(R u79 Z749 79),Z6090,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2104 u42 42),Z7074,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3271 63),Z4989⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z6482,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z2505 u104 104) u108 108),Z7483,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3559,(R (R Z5176 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5243 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1199 24),Z6588,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u113 Z2622 113),Z7627,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨(R u79 Z340 79),(R (R Z5656 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1445 u84 84),Z6720,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2907 u88 88),(R Z7844 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3881⟩,⟨⟨Z599,Z5960,Z599,Z599⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6960,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R u127 Z3153 127),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R u79 Z787 79),Z6164,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2249,(R Z7121 u104 104),Z2249,Z2249⟩,Z3326,Z5047⟩⟩,⟨⟨⟨Z141,(R Z5288 u84 84),Z141,Z141⟩,⟨(R Z1287 u81 81),Z6620,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2678,(R Z7672 u104 104),Z2678,Z2678⟩,Z3725⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5735 u42 42) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1516,Z6768,Z1516,Z1516⟩,Z2961,Z4748⟩,⟨⟨(R u79 Z656 79),(R Z6012 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6989,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,Z3224,Z4910⟩,⟨⟨Z962,Z6290,Z962,Z962⟩,⟨Z2364,(R Z7156 u104 104),Z2364,Z2364⟩,Z3415,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5311 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z6648 u104 104),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2775 u22 22),(R Z7715 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3771⟩,⟨⟨Z459,Z5829,Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6832 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3049 127),(R Z4773 u84 84)⟩,⟨⟨Z720,Z6066,Z720,Z720⟩,⟨Z2029,Z7032,Z2029,Z2029⟩,(R u127 Z3257 127),(R Z4936 u84 84)⟩,⟨⟨(R Z1046 u22 22),Z6428,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7348 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3501,Z5142⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5497,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1399,(R Z6684 u108 108),Z1399,Z1399⟩,⟨(R u127 Z2837 127),(R Z7808 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3842⟩,⟨⟨(R u79 Z545 79),(R (R Z5851 u42 42) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6880,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3096,(R (R Z4831 u42 42) u106 106)⟩,⟨⟨(R u79 Z753 79),Z6099,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2125,Z7080,Z2125,Z2125⟩,(R u127 Z3292 127),Z4997⟩,⟨⟨Z1129,(R Z6507 u104 104),Z1129,Z1129⟩,⟨(R u49 Z2515 49),Z7584,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3575,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5192,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1168,Z6520,Z1168,Z1168⟩,⟨(R u113 Z2531 113),(R Z7605 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3596⟩,⟨⟨(R u102 Z288 102),Z5587,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1404,Z6699,Z1404,Z1404⟩,⟨(R u127 Z2849 127),(R Z7819 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩,⟨⟨(R u79 Z557 79),Z5859,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1786 u36 36),Z6889,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3118 u108 108),Z4847⟩,⟨⟨(R u15 Z759 15),Z6128,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7100 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3297 127),Z5009⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5255 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z6596,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u113 Z2635 113),(R Z7636 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩,⟨⟨Z349,(R (R Z5690 u42 42) u106 106),Z349,Z349⟩,⟨Z1470,Z6728,Z1470,Z1470⟩,⟨Z2912,Z7852,Z2912,Z2912⟩,(R (R Z4095 u42 42) u106 106)⟩,⟨⟨(R Z613 u108 108),Z5984,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1892 u38 38),Z6968,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3166 127),Z4890⟩,⟨⟨(R u79 Z793 79),Z6244,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2300,Z7127,Z2300,Z2300⟩,Z3357,Z5053⟩⟩,⟨⟨⟨Z158,(R (R (R Z5294 u42 42) u84 84) u106 106),Z158,Z158⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z6632 u104 104),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u49 Z2701 49),Z7684,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3746⟩,⟨⟨(R u1 Z408 1),Z5750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6810,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,(R (R Z2989 u26 26) u42 42),Z4757⟩,⟨⟨Z671,Z6024,Z671,Z671⟩,⟨(R u102 (R u98 Z1969 98) 102),Z7015,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3229,Z4919⟩,⟨⟨(R Z969 u81 81),(R Z6330 u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2382 102),(R Z7166 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3434,Z5099⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5453,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,Z6660,Z1345,Z1345⟩,⟨(R u102 Z2782 102),(R Z7725 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3795⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5839 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6837,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3061 127),(R Z4781 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z6075 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7057,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3262 127),Z4964⟩,⟨⟨(R u86 Z1057 86),Z6446,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2476,(R Z7390 u108 108),Z2476,Z2476⟩,Z3521,(R (R Z5165 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1180 u88 88),Z6532,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z7613 u104 104) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3620⟩,⟨⟨(R u15 Z305 15),Z5607,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1414,Z6707,Z1414,Z1414⟩,⟨Z2860,(R (R Z7826 u104 104) u108 108),Z2860,Z2860⟩,Z3863⟩,⟨⟨Z579,Z5867,Z579,Z579⟩,⟨(R u100 Z1796 100),Z6898,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z3122 u108 108),Z4856⟩,⟨⟨(R u15 Z763 15),(R Z6144 u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2229,Z7105,Z2229,Z2229⟩,Z3316,(R (R Z5036 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1262 90),(R Z6604 u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2656,Z7641,Z2656,Z2656⟩,Z3694⟩,⟨⟨(R u24 Z365 24),Z5704,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1496,Z6737,Z1496,Z1496⟩,(R u113 Z2940 113),(R (R Z4663 u42 42) u106 106)⟩,⟨⟨(R Z617 u108 108),Z5998,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u102 Z1899 102),(R Z6975 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3188,Z4899⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6260,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2344,(R Z7145 u104 104),Z2344,Z2344⟩,Z3373,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5299 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u90 Z1327 90),(R Z6639 u104 104),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2719 49),(R Z7705 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3759⟩,⟨⟨(R u65 Z437 65),(R (R Z5818 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1541 86),Z6817,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u90 Z2998 90),Z4764⟩,⟨⟨Z689,Z6038,Z689,Z689⟩,⟨Z1978,(R Z7020 u104 104),Z1978,Z1978⟩,(R u127 Z3250 127),(R Z4926 u84 84)⟩,⟨⟨Z979,Z6342,Z979,Z979⟩,⟨(R u102 Z2394 102),Z7170,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3458,Z5127⟩⟩,⟨⟨⟨Z244,(R (R Z5488 u42 42) u106 106),Z244,Z244⟩,⟨Z1376,Z6672,Z1376,Z1376⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7730,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3811⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z5844 u42 42) u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1629,(R Z6865 u104 104),Z1629,Z1629⟩,Z3073,Z4802⟩,⟨⟨(R u79 Z746 79),(R Z6083 u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2095,Z7067,Z2095,Z2095⟩,(R u63 Z3267 63),Z4985⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z6467 u104 104),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7439 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3551,(R (R Z5173 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5235 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1190 24),Z6580,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u49 Z2598 49),Z7622,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3647⟩,⟨⟨(R u79 Z331 79),Z5648,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1432 90),Z6713,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u24 Z2875 24),(R Z7831 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3875⟩,⟨⟨Z588,Z5891,Z588,Z588⟩,⟨(R u100 Z1800 100),Z6928,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z3128 63),Z4880⟩,⟨⟨(R u15 Z768 15),Z6156,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2240 u108 108),Z7117,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3321,(R (R Z5040 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5267 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1271 90),(R Z6612 u108 108),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2668 u36 36),(R (R Z7668 u104 104) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3703⟩,⟨⟨(R u24 Z372 24),(R (R Z5732 u42 42) u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1503,Z6746,Z1503,Z1503⟩,(R u113 Z2952 113),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6004 u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1923 u97 97),(R Z6985 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3197,(R Z4904 u84 84)⟩,⟨⟨Z940,Z6280,Z940,Z940⟩,⟨Z2351,(R (R Z7153 u104 104) u108 108),Z2351,Z2351⟩,Z3380,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5308 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z6644 u104 104),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2750,Z7711,Z2750,Z2750⟩,Z3763⟩,⟨⟨(R u65 Z450 65),(R (R Z5822 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1545 90),Z6826,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u63 Z3025 63),(R Z4769 u84 84)⟩,⟨⟨Z695,Z6054,Z695,Z695⟩,⟨(R Z2025 u104 104),(R Z7029 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3254 127),(R Z4933 u84 84)⟩,⟨⟨(R u24 Z989 24),Z6420,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7332,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465,Z5136⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5492 u42 42) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R Z6680 u108 108),Z1392,Z1392⟩,⟨(R u63 Z2824 63),(R Z7788 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3817⟩,⟨⟨(R u79 Z539 79),(R (R Z5848 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1656 u88 88),(R Z6876 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z3087,Z4811⟩,⟨⟨(R u79 Z750 79),Z6092,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2107 u42 42),(R Z7075 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3272 63),Z4990⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),Z6484,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u49 Z2510 49),Z7577,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3560,(R (R Z5177 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5244 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1200 24),Z6590,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2623 113),Z7628,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663⟩,⟨⟨(R u79 Z341 79),Z5659,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z6723,Z1452,Z1452⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7846 u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3882⟩,⟨⟨Z602,Z5968,Z602,Z602⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6963,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u127 Z3162 127),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R u79 Z788 79),Z6167,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2252,(R Z7123 u108 108),Z2252,Z2252⟩,Z3327,Z5049⟩⟩,⟨⟨⟨Z146,(R Z5289 u84 84),Z146,Z146⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6622,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u100 Z2679 100),(R Z7678 u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3727⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5736 u42 42) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6774 u108 108),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,Z2965,Z4749⟩,⟨⟨(R u79 Z657 79),Z6016,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1959 102),Z6990,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3225,(R (R Z4914 u42 42) u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6292,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7157 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3417,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5312 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1337 90),(R Z6651 u104 104),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7716 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3773⟩,⟨⟨(R Z480 u26 26),Z5832,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3050 127),(R Z4776 u84 84)⟩,⟨⟨Z721,Z6068,Z721,Z721⟩,⟨Z2038,Z7033,Z2038,Z2038⟩,(R u127 Z3258 127),(R (R Z4959 u42 42) u106 106)⟩,⟨⟨(R Z1048 u22 22),(R Z6430 u108 108),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7349,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3503,Z5144⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5503,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1400,(R Z6686 u108 108),Z1400,Z1400⟩,⟨(R u127 Z2840 127),(R Z7809 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3845⟩,⟨⟨(R u79 Z550 79),(R (R Z5852 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6881,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3097,Z4835⟩,⟨⟨(R u79 Z754 79),Z6100,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2128,Z7081,Z2128,Z2128⟩,(R u127 Z3293 127),Z5001⟩,⟨⟨(R u24 Z1130 24),(R Z6508 u104 104),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u49 Z2518 49),Z7585,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578,Z5187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5209 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1176 u88 88),Z6522,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2534 113),Z7609,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3604⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5601 u42 42) u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1411,Z6700,Z1411,Z1411⟩,⟨(R u127 Z2850 127),(R (R Z7823 u104 104) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3858⟩,⟨⟨Z565,Z5860,Z565,Z565⟩,⟨(R Z1787 u36 36),Z6890,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3119,Z4848⟩,⟨⟨(R u15 Z760 15),Z6136,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2135 u97 97),(R Z7102 u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3298 127),Z5010⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5256 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z6599,Z1235,Z1235⟩,⟨(R u113 Z2636 113),(R Z7638 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3689⟩,⟨⟨Z353,(R (R Z5691 u42 42) u106 106),Z353,Z353⟩,⟨Z1471,Z6729,Z1471,Z1471⟩,(R u49 Z2920 49),(R Z4249 u84 84)⟩,⟨⟨(R Z614 u108 108),Z5986,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1893 u38 38),Z6969,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3175,Z4892⟩,⟨⟨(R u79 Z794 79),Z6246,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2319,(R Z7140 u108 108),Z2319,Z2319⟩,Z3363,Z5054⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1324 90),(R (R Z6635 u104 104) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2706 49),Z7685,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3747⟩,⟨⟨(R u1 Z414 1),Z5751,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1538 90),(R Z6813 u108 108),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R (R Z2990 u26 26) u42 42),Z4760⟩,⟨⟨Z676,Z6027,Z676,Z676⟩,⟨(R u102 Z1970 102),(R (R Z7017 u104 104) u108 108),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3247 63),Z4920⟩,⟨⟨(R u24 Z975 24),Z6336,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z2383 102),Z7167,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3437,Z5101⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5457 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z6663,Z1364,Z1364⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7726 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3799⟩,⟨⟨(R u90 Z488 90),(R (R Z5840 u42 42) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6838,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3062 127),(R Z4782 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z6076 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7063 u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3263 127),Z4979⟩,⟨⟨(R u86 Z1058 86),Z6448,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2477,(R Z7391 u108 108),Z2477,Z2477⟩,Z3524,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5218 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1187 24),Z6572,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u49 Z2546 49),(R Z7614 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨(R u15 Z309 15),(R (R Z5635 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1421 90),Z6708,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2870,(R Z7828 u104 104),Z2870,Z2870⟩,Z3866⟩,⟨⟨Z580,Z5869,Z580,Z580⟩,⟨(R u100 Z1797 100),Z6899,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z3123 u108 108),Z4857⟩,⟨⟨(R u15 Z764 15),Z6148,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2236 u108 108),Z7106,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317,(R (R Z5037 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5264 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1264 90),Z6608,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2658,Z7642,Z2658,Z2658⟩,Z3696⟩,⟨⟨Z366,Z5705,Z366,Z366⟩,⟨Z1497,(R Z6741 u104 104),Z1497,Z1497⟩,(R u113 Z2943 113),Z4733⟩,⟨⟨(R u15 Z621 15),Z6000,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1905 102),(R Z6977 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3194,Z4901⟩,⟨⟨Z917,(R Z6268 u104 104),Z917,Z917⟩,⟨Z2345,(R Z7147 u108 108),Z2345,Z2345⟩,Z3375,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5300 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6640 u104 104),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u113 Z2738 113),(R Z7707 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3760⟩,⟨⟨(R u65 Z440 65),(R (R Z5819 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1542,Z6818,Z1542,Z1542⟩,(R u90 Z3004 90),Z4765⟩,⟨⟨Z690,Z6042,Z690,Z690⟩,⟨Z2002,(R Z7021 u104 104),Z2002,Z2002⟩,(R u127 Z3251 127),(R Z4929 u84 84)⟩,⟨⟨Z980,Z6344,Z980,Z980⟩,⟨(R Z2397 u106 106),Z7171,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3460,(R (R Z5131 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5489 u42 42) u106 106),Z247,Z247⟩,⟨Z1388,(R Z6674 u108 108),Z1388,Z1388⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7731,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3813⟩,⟨⟨(R u15 Z518 15),(R (R Z5845 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1653 u88 88),(R Z6867 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z3082,Z4805⟩,⟨⟨(R u79 Z747 79),(R Z6084 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2096,Z7069,Z2096,Z2096⟩,(R u63 Z3269 63),Z4987⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R Z6474 u108 108),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7469 u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3553,(R (R Z5174 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z5236 u84 84),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u24 Z1191 24),(R Z6583 u108 108),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u49 Z2610 49),(R Z7625 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3649⟩,⟨⟨(R u79 Z334 79),Z5650,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1433 90),Z6718,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u24 Z2878 24),(R Z7832 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3879⟩,⟨⟨Z590,Z5954,Z590,Z590⟩,⟨Z1808,Z6931,Z1808,Z1808⟩,(R u127 Z3151 127),Z4881⟩,⟨⟨(R u79 Z785 79),Z6158,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2241,Z7119,Z2241,Z2241⟩,Z3324,(R (R Z5041 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1277,Z6616,Z1277,Z1277⟩,⟨(R Z2670 u36 36),(R Z7670 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3716⟩,⟨⟨(R Z400 u88 88),(R (R Z5733 u42 42) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1504,Z6747,Z1504,Z1504⟩,(R u113 Z2955 113),Z4745⟩,⟨⟨(R u79 Z647 79),Z6008,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z6987 u108 108),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,Z3200,Z4908⟩,⟨⟨Z960,Z6283,Z960,Z960⟩,⟨Z2352,(R Z7154 u104 104),Z2352,Z2352⟩,Z3412,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5309 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6646 u104 104),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2753,(R (R Z7713 u104 104) u108 108),Z2753,Z2753⟩,Z3764⟩,⟨⟨(R u65 Z452 65),Z5825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z6830,Z1553,Z1553⟩,(R u63 Z3036 63),(R Z4771 u84 84)⟩,⟨⟨Z718,Z6056,Z718,Z718⟩,⟨(R Z2027 u104 104),(R Z7030 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3255 127),(R Z4934 u84 84)⟩,⟨⟨Z990,(R Z6422 u104 104),Z990,Z990⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7338 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3498,Z5137⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5493 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,(R Z6682 u108 108),Z1393,Z1393⟩,⟨(R u63 Z2826 63),(R (R Z7798 u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨(R u79 Z543 79),(R (R Z5849 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1657 u88 88),(R Z6877 u108 108),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z3091,Z4812⟩,⟨⟨(R u79 Z751 79),Z6094,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2108 u42 42),(R Z7077 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3274 63),Z4991⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),Z6500,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u49 Z2511 49),Z7580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3561,Z5179⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5245 u84 84),Z88,Z88⟩,⟨(R u24 Z1201 24),Z6591,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2624 113),Z7630,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3665⟩,⟨⟨(R u79 Z343 79),Z5660,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1453,(R Z6724 u104 104),Z1453,Z1453⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7847 u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3885⟩,⟨⟨Z605,Z5970,Z605,Z605⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z6964 u104 104),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R u127 Z3163 127),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨(R u79 Z790 79),Z6168,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2261,Z7124,Z2261,Z2261⟩,Z3351,Z5050⟩⟩,⟨⟨⟨Z147,(R Z5290 u84 84),Z147,Z147⟩,⟨(R u90 Z1318 90),Z6624,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u100 Z2681 100),(R Z7679 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3729⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5737 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1527 90),Z6776,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2966,(R Z4751 u84 84)⟩,⟨⟨(R u79 Z658 79),Z6018,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1960 102),Z6991,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3226,Z4916⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6316,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7163 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3418,Z5090⟩⟩,⟨⟨⟨Z218,(R (R Z5436 u42 42) u106 106),Z218,Z218⟩,⟨Z1341,(R Z6652 u104 104),Z1341,Z1341⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7717 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3774⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5833,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6834 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3051 127),(R (R (R Z4777 u42 42) u84 84) u106 106)⟩,⟨⟨Z722,Z6070,Z722,Z722⟩,⟨Z2039,Z7034,Z2039,Z2039⟩,(R u127 Z3259 127),Z4960⟩,⟨⟨(R u86 Z1051 86),Z6438,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7378 u104 104) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505,Z5145⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z5504,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1401,(R Z6688 u108 108),Z1401,Z1401⟩,⟨(R u127 Z2841 127),(R Z7810 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3847⟩,⟨⟨(R u79 Z551 79),Z5853,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z6882,Z1765,Z1765⟩,Z3099,Z4836⟩,⟨⟨(R u79 Z755 79),Z6106,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7096,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3294 127),(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u24 Z1132 24),Z6512,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u49 Z2519 49),Z7586,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3579,Z5189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18660 ok18660)
