import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s22976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212853215260) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 9150422815860589019164) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076869) (lf 846758100181942292) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018041) (lf 8707908119275567382548) (lf 17249018041) (lf 17249018041))) (node (node (lf 11476885643) (lf 13691543636) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 837769591886659638) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1044936275599810616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 8560181066288524214332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691175943) (lf 13690585104) (lf 3691175943) (lf 3691175943)) (node (lf 1423205656064114716) (lf 123152819290176) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990891) (lf 108856349065224) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 1008889885857529880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328519692063694914) (lf 1008926170815397978) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 1044912086343516172) (lf 16980484325) (lf 16980484325)) (lf 3506553))) (node (node (node (lf 1335435) (lf 10939269166) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 8043708243428550230044) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 107764957872164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 972886377069330468) (lf 16846315739) (lf 16846315739))) (node (node (lf 13758603405) (lf 136352529055828) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 100063075008566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766861) (lf 1062957271447494724) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 8560262135479863541828) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188949) (lf 981886979388424208) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564859) (lf 13691125844) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 909824986230177800) (lf 1941733) (lf 1941733)) (lf 3277117)) (node (node (lf 8117414157133615890572) (lf 981868287690801176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 130305886871749) (lf 118760074371160) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 7969876222341210996748) (lf 1990771) (lf 1990771)) (lf 3539327))) (node (node (node (lf 10000375941) (lf 100066497790006) (lf 10000375941) (lf 10000375941)) (node (lf 1941645) (lf 9298275991627431346204) (lf 1941645) (lf 1941645)) (node (lf 6510288981) (lf 945860936248999974) (lf 6510288981) (lf 6510288981)) (node (lf 16980599021) (lf 8117414160427787976742) (lf 16980599021) (lf 16980599021))) (node (node (lf 3422740499) (lf 1117015865977405536) (lf 3422740499) (lf 3422740499)) (node (lf 136901614297241) (lf 112162669199418) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 990910678095855704) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 972865490711134356) (lf 113255335444496) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953940565910645915652) (lf 981897974504915022) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 972880879511109640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227987)) (node (node (lf 1269911) (lf 927825093638864920) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 111057050353672) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072825) (lf 1062930883167944724) (lf 2072825) (lf 2072825)) (lf 13691805712))) (node (node (node (lf 1677860873) (lf 113262784528448) (lf 1677860873) (lf 1677860873)) (node (lf 11289920815357025861650) (lf 13691125806) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117015867454570648) (lf 846774592856358962) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007727) (lf 7969876246530466807864) (lf 1007727) (lf 1007727))) (node (node (lf 10182981044251920580612) (lf 83570400100368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 136353133035584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 990868890009567240) (lf 942181) (lf 942181)) (lf 3522847)) (node (node (lf 12550627475) (lf 136347495825424) (lf 12550627475) (lf 12550627475)) (node (lf 860231) (lf 1117010363385823316) (lf 860231) (lf 860231)) (node (lf 15906726059) (lf 1044946171204288520) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 6510092321) (lf 1116976278525575192) (lf 6510092321) (lf 6510092321)) (node (lf 925713) (lf 882810539720867852) (lf 925713) (lf 925713)) (node (lf 16577880247) (lf 7969840197942238478356) (lf 16577880247) (lf 16577880247)) (lf 112163273506840)))) (node (node (node (node (lf 155659) (lf 107212853379100) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1008892084880932892) (lf 56628540203047) (lf 56628540203047)) (node (lf 12544200349672429617172) (lf 972882532805312532) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 141303956054201) (lf 846770192460890148) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944059559947) (lf 13691543664) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239992635415) (lf 100061195796534) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 891820484734795844) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 7969939299124273365052) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893319) (lf 7516569616) (lf 10268893319) (lf 10268893319)) (node (lf 16980091067) (lf 138546787516480) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 120952453365768) (lf 1990819) (lf 1990819)) (lf 3195187)) (node (node (lf 121506572230797) (lf 918834389742698520) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 9298276025712291807322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 8560036924712169029644) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 119857706909742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 981870486714220572) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798001593970114710) (lf 115461539381284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 990907372917112868) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154239495) (lf 1008923977362178134) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 9150566945342316298294) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890863261) (lf 972888583004946506) (lf 123709890863261) (lf 123709890863261)) (node (lf 3285391) (lf 7748542346939895201862) (lf 3285391) (lf 3285391))) (node (node (lf 31338296188937) (lf 5637668880) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705601592) (lf 1008923977966157910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 846777889042399240) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 778273) (lf 1134990677303099416) (lf 778273) (lf 778273)) (node (lf 130306960629957) (lf 105012755791880) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023667) (lf 8560235083095773691916) (lf 2023667) (lf 2023667)) (lf 13691543619))) (node (node (node (lf 1006706695) (lf 107214866481210) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 100063074762798) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973385241) (lf 1062954526560845862) (lf 5973385241) (lf 5973385241)) (node (lf 17249050861) (lf 7969822195638356869162) (lf 17249050861) (lf 17249050861))) (node (node (lf 10403094675) (lf 136352529055856) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 8043744288718243676218) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1044956066809110620) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 972878685320454292) (lf 117653516222480) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1026932878448541828) (lf 8043744299713359953998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121098345) (lf 891820483057057800) (lf 8121098345) (lf 8121098345)) (lf 3424599)) (node (node (lf 1564823) (lf 1008889885857841176) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 120959097602056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 7969759133148945661972) (lf 2023543) (lf 2023543)) (lf 119857706909712))) (node (node (node (lf 1812045835) (lf 117658683621440) (lf 1812045835) (lf 1812045835)) (node (lf 16308953267) (lf 136347495596078) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 972882534818578482) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 7969903268128231079992) (lf 909407) (lf 909407))) (node (node (lf 10268876947) (lf 837755296490422288) (lf 10268876947) (lf 10268876947)) (node (lf 7010609527555859234970) (lf 981897974504865856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 765693303332175880) (lf 942187) (lf 942187)) (lf 3260709)) (node (node (lf 14698373275) (lf 702645109048705048) (lf 14698373275) (lf 14698373275)) (node (lf 7047012361) (lf 123152819290196) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 1062964968028782600) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 123156108116120) (lf 85766202310684) (lf 123156108116120) (lf 123156108116120)) (node (lf 102158438002440724053245970) (lf 945860934504169484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 7748515297854340235284) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877532842246168)))) (node (node (node (node (lf 1204357) (lf 1008895937198424092) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 927853683893977116) (lf 15503515783) (lf 15503515783)) (node (lf 65426780905495) (lf 1044940126843371540) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 972878680487821348) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094371930122) (lf 1008919579315667022) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93696104730989123407855654) (lf 1135007169977516086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 945863680263340100) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 8560280145480326545468) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 927841584031383568) (lf 14429642899) (lf 14429642899)) (node (lf 2072765) (lf 981897982155374670) (lf 2072765) (lf 2072765)) (node (lf 7047258181) (lf 828755793682972680) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 103914386137229) (lf 819738702581776408) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221707) (lf 105012756471820) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 6936804511016068513804) (lf 7449731119) (lf 7449731119)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 136350381572142) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 8043744272225569259548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882133) (lf 129755190755364) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889492541) (lf 1062968266563715108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 113259295359110) (lf 1008926176385433690) (lf 113259295359110) (lf 113259295359110)) (node (lf 1405189058732695606) (lf 1135007169977909302) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1135030266232520860) (lf 1062960575552520266) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 8560280150977884684358) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 136347495432208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 1135026966556016730) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 972878680487821320) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 188431) (lf 981896879154085912) (lf 188431) (lf 188431)) (node (lf 1062970472097464516) (lf 105014500835336) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 8707908114877520871436) (lf 16577880275) (lf 16577880275)) (lf 89620666875920))) (node (node (node (lf 13355835527) (lf 963872585778118714) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 102262098051118) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 945860936517435434) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980484317) (lf 6936804531906789441586) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013756563) (lf 837753097467133968) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232307) (lf 9298167921729048674362) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890961569) (lf 666609712007053320) (lf 123709890961569) (lf 123709890961569)) (lf 3440925)) (node (node (lf 3959644179) (lf 136347495596048) (lf 3959644179) (lf 3959644179)) (node (lf 1035945575865442498) (lf 981897975981359182) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 1044942872669356040) (lf 136355080093924) (lf 136355080093924)) (lf 3490139)) (node (node (lf 2214830097) (lf 8265105198911463276568) (lf 2214830097) (lf 2214830097)) (node (lf 794703) (lf 129755190755336) (lf 794703) (lf 794703)) (node (lf 7986896951) (lf 7305739396888977145876) (lf 7986896951) (lf 7986896951)) (lf 138549404860432))) (node (node (node (lf 2885902347) (lf 123156241842240) (lf 2885902347) (lf 2885902347)) (node (lf 12416606357) (lf 1117012562409111598) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439179) (lf 1044932977064927282) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 8707836081472738623544) (lf 2105583) (lf 2105583))) (node (node (lf 10268876933) (lf 981870486713761808) (lf 10268876933) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 7516880960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 909808493555515400) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 33537050976269) (lf 702645112269930520) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047159877) (lf 138546787516500) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930661) (lf 1062970465587003400) (lf 68727060930661) (lf 68727060930661)) (lf 3285391)) (node (node (lf 352291) (lf 6863008536317934354460) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 1044912086343737356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259286072) (lf 8117459186528457113620) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 107212585173016)))) (node (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 1908921) (lf 112160655933468) (lf 1908921) (lf 1908921)) (node (lf 135804250415315) (lf 105014769303588) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 945863679390810148) (lf 16980599027) (lf 16980599027))) (node (node (lf 13758472331) (lf 119857706909780) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 1117004869988712502) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 990899676537126980) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 8560181070686570725444) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 1116992771199516688) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 1135020369486250062) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1044928579017981960) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 9297996766251510611992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634004080183119200394) (lf 105015709261880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211053) (lf 7748479264659274694668) (lf 7584211053) (lf 7584211053)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 107214598045750) (lf 4630618117) (lf 4630618117)) (node (lf 12684976269) (lf 9298140883638609985564) (lf 12684976269) (lf 12684976269)) (node (lf 53332287348761) (lf 860290894061338662) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227422780) (lf 6936777503711955402790) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1204243) (lf 1135026963804553306) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 1008908577555349562) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 990907373118521426) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8707836095766389784658) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 117661435084816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630403) (lf 136353133035632) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 882808885621522440) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 1319067) (lf 1135019266484961304) (lf 1319067) (lf 1319067)) (node (lf 8707854107422429315212) (lf 107758515421192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980582643) (lf 945837291111481364) (lf 16980582643) (lf 16980582643)) (lf 102265520603152))) (node (node (node (lf 891803995751956615) (lf 1116994973108994106) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 63225878470707) (lf 7516717102) (lf 63225878470707) (lf 63225878470707)) (node (lf 136903762043033) (lf 1044940128319766570) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056891) (lf 8560280139982768406578) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 83568521052176) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 13690896448) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005191840) (lf 846753699786227720) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408159)) (node (node (lf 10537361555) (lf 1117012562409111568) (lf 10537361555) (lf 10537361555)) (node (lf 581701) (lf 9298276019115222040654) (lf 581701) (lf 581701)) (node (lf 7181262891) (lf 990900775847247880) (lf 7181262891) (lf 7181262891)) (lf 3440993)) (node (node (lf 4362346521) (lf 9150566928849641881624) (lf 4362346521) (lf 4362346521)) (node (lf 6510206993) (lf 860278797688422412) (lf 6510206993) (lf 6510206993)) (node (lf 16712130791) (lf 7231970434992514236436) (lf 16712130791) (lf 16712130791)) (lf 837759151089598488))) (node (node (node (lf 10403029131) (lf 136350381572160) (lf 10403029131) (lf 10403029131)) (node (lf 1548473) (lf 136347495825454) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 972882535221231672) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 8117450201319434911804) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 1134992876326060048) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 1008923970718318656) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 97859890610184) (lf 1925351) (lf 1925351)) (lf 3260715)) (node (node (lf 85835946946058649289785356) (lf 83567179055128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 729097) (lf 9298140915524447191126) (lf 729097) (lf 729097)) (node (lf 1639378441399517284) (lf 6936642381429482881036) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375481)) (node (node (lf 1466531) (lf 918836589034422300) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 105013292859412) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130793) (lf 8707809040083765051412) (lf 16712130793) (lf 16712130793)) (lf 819744752848519196))))) (node (node (node (node (node (lf 155653) (lf 112161126055964) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 112160655540252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076821) (lf 882810540257738772) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712016089) (lf 801731996492808228) (lf 16712016089) (lf 16712016089))) (node (node (lf 13624500363) (lf 13691805780) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 9297996782744185028662) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 882810542942093372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 7969903270327254335548) (lf 2105473) (lf 2105473))) (node (node (lf 5838659591) (lf 5637521424) (lf 5838659591) (lf 5838659591)) (node (lf 1423205656265465884) (lf 1117015860944044096) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925315) (lf 111055640756232) (lf 1925315) (lf 1925315)) (lf 3506479)) (node (node (lf 85837127663781805736230924) (lf 83570400280600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676941) (lf 1062926485121433612) (lf 15906676941) (lf 15906676941)) (lf 3539321))) (node (node (node (lf 1597579) (lf 13086752814) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 8265069172313467502620) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191327264458147414166) (lf 107758515421220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 1044943972181000228) (lf 16846315707) (lf 16846315707))) (node (node (lf 918820095354028164) (lf 138549404860500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 1116992771199762486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733389981) (lf 909835989198389318) (lf 121510733389981) (lf 121510733389981)) (node (lf 3219847) (lf 8707836088069808390212) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 1135009369000722448) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 136353133035604) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 990889780730806280) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 270363) (lf 1008889885857677336) (lf 270363) (lf 270363)) (node (lf 112713566560397) (lf 120959097626716) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 8560172032700990390284) (lf 7986896947) (lf 7986896947)) (lf 10939293712))) (node (node (node (lf 13221601413) (lf 1116999922186387510) (lf 13221601413) (lf 13221601413)) (node (lf 15906349197) (lf 100059853537326) (lf 15906349197) (lf 15906349197)) (node (lf 66526963769429) (lf 972882534013272102) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599005) (lf 8707709970787567370278) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422773267) (lf 1135030262339436640) (lf 3422773267) (lf 3422773267)) (node (lf 1515673) (lf 1117004870257147962) (lf 1515673) (lf 1515673)) (node (lf 1827035) (lf 1044953867785855064) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 7969822190145161576596) (lf 963883575726948368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125358017388738) (lf 113257214541902) (lf 125358017388738) (lf 125358017388738)) (node (lf 1908841) (lf 990895278289027080) (lf 1908841) (lf 1908841)) (lf 3342675)) (node (node (lf 1269903) (lf 9150512885654113337368) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 115455096930312) (lf 113813078204559) (lf 113813078204559)) (node (lf 2040037) (lf 6936723450620822208532) (lf 2040037) (lf 2040037)) (lf 113260637044752))) (node (node (node (lf 9739988966106397196292) (lf 10939433024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031319406406267060242) (lf 136353133035566) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136354006220952) (lf 882810542271004722) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007711) (lf 8560172056890246201400) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 1116976278524854288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 138552156323904) (lf 103916399648923) (lf 103916399648923)) (node (lf 827459) (lf 1044912086343319560) (lf 827459) (lf 827459)) (lf 3178789)) (node (node (lf 14698111123) (lf 702645107840745496) (lf 14698111123) (lf 14698111123)) (node (lf 581641) (lf 1008926169741606996) (lf 581641) (lf 581641)) (node (lf 16040943819) (lf 1062960569982205960) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 10805813401) (lf 1134990677303492632) (lf 10805813401) (lf 10805813401)) (node (lf 7584096273) (lf 882782499154460684) (lf 7584096273) (lf 7584096273)) (node (lf 16577781975) (lf 8117414150532183326740) (lf 16577781975) (lf 16577781975)) (lf 927848735823216664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963859940924637212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 85769423683612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761367) (lf 972858889748545556) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 846774590507466788) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15944059559941) (lf 13691805808) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 981884780365217846) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 909834889686761540) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 8117513251714218213436) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282175639) (lf 136347495284752) (lf 12282175639) (lf 12282175639)) (node (lf 12685107357) (lf 1135043453861691456) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 127550328438792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 88521223348365) (lf 7600878297068635340824) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 1117015860944175200) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 8560054939110678544396) (lf 7584211023) (lf 7584211023)) (lf 3391869))) (node (node (node (lf 1089541) (lf 123156241842222) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 1008892084881096732) (lf 12550758539) (lf 12550758539)) (node (lf 1777753) (lf 118760074313764) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 1044950569250865188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 117658683834454) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 1008906379606097974) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 972888576562495562) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 8117513257211776352326) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846089) (lf 119852807749648) (lf 48932092846089) (lf 48932092846089)) (node (lf 96718788228421268288241696) (lf 117661435297878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 882806686598234120) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 221207) (lf 927853683625541656) (lf 221207) (lf 221207)) (node (lf 121509793800333) (lf 105013292728328) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056435) (lf 8117540246923703418892) (lf 2056435) (lf 2056435)) (lf 10939662403))) (node (node (node (lf 2617319431) (lf 112162669617210) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 1116992771199516718) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426865689) (lf 882810541734133802) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050845) (lf 8560136020396645777450) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013707411) (lf 138549404860528) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8265105217603160948794) (lf 1531963) (lf 1531963)) (node (lf 6510321753) (lf 1062970471157170268) (lf 6510321753) (lf 6510321753)) (lf 3277083)) (node (node (lf 1269787) (lf 119852807913488) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 963883577471844430) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 909834881834975240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359067)) (node (node (lf 1564815) (lf 83570400591896) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 120952655151112) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 6936777493816350752788) (lf 8121147479) (lf 8121147479)) (lf 123156241842192))) (node (node (node (lf 2885787659) (lf 117660831105088) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 1008923970718318638) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 972875382422962226) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 8707773031077955321912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312403) (lf 85766202163216) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 1117005965339246656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942147) (lf 828743699054886920) (lf 942147) (lf 942147)) (lf 3309861)) (node (node (lf 1286173) (lf 918820096091324440) (lf 1286173) (lf 1286173)) (node (lf 729157) (lf 1117015860944044116) (lf 729157) (lf 729157)) (node (lf 15772246187) (lf 1044953867785797640) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 1335331) (lf 1008892084880785436) (lf 1335331) (lf 1335331)) (node (lf 102158438020455122562727954) (lf 972882532268441612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 8117450179329202356244) (lf 2039929) (lf 2039929)) (lf 1008895936929988632)))) (node (node (node (node (lf 1335429) (lf 1008913529384468508) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 112160655704092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 1044916484390510612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 972880879511109668) (lf 8255332411) (lf 8255332411))) (node (node (lf 1206980094170578948) (lf 113260637323342) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 112162400534582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 972885284470063172) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 8707908141265799938108) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159239) (lf 100061195714576) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 1008919579919646798) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 846770192460890120) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 121506572181645) (lf 837753097870065688) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206375243915) (lf 105013293342740) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 7969822179145682452492) (lf 16040943823) (lf 16040943823)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 138549404860462) (lf 4630585349) (lf 4630585349)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 860280998456541222) (lf 48934106603545) (lf 48934106603545)) (node (lf 68726792364093) (lf 1044956066809085988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973581) (lf 119854284357667) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262908952) (lf 112162668806202) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1135028616763637916) (lf 972892981051457618) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252196339615170568) (lf 138546787123216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 614467) (lf 123158993436768) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 990893079265738760) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 778263) (lf 1008918476918358040) (lf 778263) (lf 778263)) (node (lf 990904631520952460) (lf 105014769303560) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 828743699055018004) (lf 16577880243) (lf 16577880243)) (lf 85766403489808))) (node (node (node (lf 11208417415) (lf 981886984287633466) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1116994970222805038) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901657) (lf 972882534281707562) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 8560136024794692288562) (lf 16980484285) (lf 16980484285))) (node (node (lf 14161240211) (lf 83567178874896) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 1135009369001164858) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345441441) (lf 76968229961736) (lf 141302345441441) (lf 141302345441441)) (lf 3490077)) (node (node (lf 3959644171) (lf 138546787287056) (lf 3959644171) (lf 3959644171)) (node (lf 963883583311200390) (lf 9150566958536455831630) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1062957271447273480) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 4362346525) (lf 9150548914451132366872) (lf 4362346525) (lf 4362346525)) (node (lf 925775) (lf 129749620613128) (lf 925775) (lf 925775)) (node (lf 7986798647) (lf 7969822183543728963604) (lf 7986798647) (lf 7986798647)) (lf 878287699444989976))) (node (node (node (lf 5033385995) (lf 123158389325888) (lf 5033385995) (lf 5033385995)) (node (lf 1515699) (lf 123152819290158) (lf 1515699) (lf 1515699)) (node (lf 138003542139091) (lf 1062954527366152242) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 7305793462074738245692) (lf 2105535) (lf 2105535))) (node (node (lf 10537312389) (lf 1008892084880637968) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 136347495596096) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 990873288056143880) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 51129237020685) (lf 9150287705672744402968) (lf 51129237020685) (lf 51129237020685)) (node (lf 5973254153) (lf 8265123247394833252438) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314408036) (lf 1062977062656868360) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3482023)) (node (node (lf 417827) (lf 819740898383806492) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 1044940126306500620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872496543862660726840) (lf 8560181044298291658772) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1116999920173121560)))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 1335431) (lf 1335431)) (node (lf 15570763942) (lf 1117004868243882012) (lf 15570763942) (lf 15570763942)) (node (lf 135804250415303) (lf 105015306240036) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 972885277557686308) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537246853) (lf 123158389325908) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 1135019268498227254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977997) (lf 1044942878508122180) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050849) (lf 8560199085085080240196) (lf 17249050849) (lf 17249050849))) (node (node (lf 13745439023113) (lf 1135007169977434128) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 117661435084884) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 828760191729549320) (lf 15906709733) (lf 15906709733)) (lf 3473723)) (node (node (lf 8117414157133615939732) (lf 112160387104792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058123378647646346) (lf 105015977697340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 7969840193544191967244) (lf 70926084186217) (lf 70926084186217)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 112162401181750) (lf 2483200005) (lf 2483200005)) (node (lf 15906201741) (lf 1008892085954936860) (lf 15906201741) (lf 15906201741)) (node (lf 8120901719) (lf 882810541465698342) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 6936804525309719674918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1543675923) (lf 123156241973344) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 102262098100282) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 1044950575089516626) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 8707908156658962727000) (lf 3326221) (lf 3326221))) (node (node (lf 119307817394325) (lf 123158993305616) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663171) (lf 138552156323952) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 891816085010481160) (lf 16577781959) (lf 16577781959)) (lf 3293515)) (node (node (lf 1319063) (lf 927825091759816728) (lf 1319063) (lf 1319063)) (node (lf 1062970472097415308) (lf 108864469516296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040051) (lf 972858889278357524) (lf 2040051) (lf 2040051)) (lf 10939269136))) (node (node (node (lf 13745036271623) (lf 1135009371618508858) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289668611578869858322) (lf 136347495432238) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930329) (lf 1044928579018416170) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056887) (lf 7969840217733447778360) (lf 1056887) (lf 1056887))) (node (node (lf 46731190542357) (lf 963853888912556048) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 117661435084864) (lf 67623924883483) (lf 67623924883483)) (node (lf 1153045214564941984) (lf 882782497342062600) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440927)) (node (node (lf 10537361547) (lf 123152819290128) (lf 10537361547) (lf 10537361547)) (node (lf 7047012421) (lf 981902372551442516) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 1044943972181000200) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 6509830169) (lf 9298140881439586730008) (lf 6509830169) (lf 6509830169)) (node (lf 7583948817) (lf 860280996711710732) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 7305757411287486660628) (lf 16712130775) (lf 16712130775)) (lf 89620398735384))) (node (node (node (lf 11476770955) (lf 136352529055808) (lf 11476770955) (lf 11476770955)) (node (lf 1515669) (lf 138546787516462) (lf 1515669) (lf 1515669)) (node (lf 9224371956933029675210) (lf 972878680957845560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 8560172059089269456956) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 100059182383120) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 117655261069376) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 101158828146696) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 83568521232408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 860169) (lf 1008923971792142422) (lf 860169) (lf 860169)) (node (lf 1639378441600868452) (lf 7969660049559096819724) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408249)) (node (node (lf 160531180961796) (lf 837755298235498524) (lf 160531180961796) (lf 160531180961796)) (node (lf 51132995625029) (lf 860278798225293332) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130777) (lf 8117540251321749930004) (lf 16712130777) (lf 16712130777)) (lf 837759151358033948))))) (node (node (node (node (node (lf 90119) (lf 927831143905607708) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 927827290380304412) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 909832138022010900) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712016057) (lf 846767993437601828) (lf 16712016057) (lf 16712016057))) (node (node (lf 7453250302387237781643) (lf 117661435977814) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 112162400370742) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 972882535489667132) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 8117477222917199183932) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 119852807602192) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 1135030259721961536) (lf 1548475) (lf 1548475)) (node (lf 1925283) (lf 115454224138248) (lf 1925283) (lf 1925283)) (lf 3522863)) (node (node (lf 86322065875085) (lf 1116976278525034520) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 9298167939321234718810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484301) (lf 6936723446222775697420) (lf 16980484301) (lf 16980484301)) (lf 3187075))) (node (node (node (lf 1335443) (lf 13691543598) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601250) (lf 927827292662120476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9076798002144061571222) (lf 108864469516324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 972888576092618788) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 981902377450422358) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 8043744286519220420662) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1044943978019749958) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 8560280149878373056580) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 13690732560) (lf 48929945329673) (lf 48929945329673)) (node (lf 70922862567481) (lf 138552156323924) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876165) (lf 1044932977064558600) (lf 1876165) (lf 1876165)) (lf 3375425)) (node (node (lf 270359) (lf 83570400428056) (lf 270359) (lf 270359)) (node (lf 121509793849485) (lf 127556167467103) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332403) (lf 8560181039900245147660) (lf 8255332403) (lf 8255332403)) (lf 89620667195420))) (node (node (node (lf 13221666949) (lf 1135007172595253302) (lf 13221666949) (lf 13221666949)) (node (lf 129754989936780) (lf 112162400288814) (lf 129754989936780) (lf 129754989936780)) (node (lf 53332287332377) (lf 990896932522786854) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598973) (lf 6936777505910978658346) (lf 16980598973) (lf 16980598973))) (node (node (lf 5570453523) (lf 1135030264486920288) (lf 5570453523) (lf 5570453523)) (node (lf 2039993) (lf 102262098264122) (lf 2039993) (lf 2039993)) (node (lf 1827031) (lf 1062968272133914712) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 972878684850667668) (lf 1008919572671741968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1026932878448541828) (lf 1117005965339295822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 1044938474622779400) (lf 8121032807) (lf 8121032807)) (lf 3424597)) (node (node (lf 1564827) (lf 9298086838244058185752) (lf 1564827) (lf 1564827)) (node (lf 131405532684431) (lf 118760074313736) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072805) (lf 8117315071340380995604) (lf 2072805) (lf 2072805)) (lf 10939432976))) (node (node (node (lf 1138699) (lf 5637693504) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 1117005965339246638) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007576) (lf 882803389875388466) (lf 136354476007576) (lf 136354476007576)) (node (lf 974959) (lf 7969885253729721565240) (lf 974959) (lf 974959))) (node (node (lf 10182981046451145187332) (lf 1134990677302771728) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 113255335444544) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1062926485121237000) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 12550627467) (lf 6715317487938654404632) (lf 12550627467) (lf 12550627467)) (node (lf 7047159879) (lf 119854284357716) (lf 7047159879) (lf 7047159879)) (node (lf 16040943787) (lf 990907372917112840) (lf 16040943787) (lf 16040943787)) (lf 3309923)) (node (node (lf 15100813469) (lf 9298275989428408090648) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 891817738975625228) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8560136008302017871892) (lf 16577781943) (lf 16577781943)) (lf 107212584943640)))) (node (node (node (node (lf 1106053) (lf 963877533110681628) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 1116978477548437532) (lf 12282290311) (lf 12282290311)) (node (lf 48934106587207) (lf 990896931314827284) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1044932977064558628) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 136353133650040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258007) (lf 1008906378532094006) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605909) (lf 909834883244310596) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 8117540273311982485564) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429659287) (lf 138546786975760) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021021) (lf 113263388557390) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 129749620129800) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 121506840682645) (lf 8043600154838469885976) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509478091) (lf 1135030259722092640) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 6936777489418304241676) (lf 7584210991) (lf 7584210991)) (lf 3416479))) (node (node (node (lf 872488965) (lf 123158389325870) (lf 872488965) (lf 872488965)) (node (lf 15772115115) (lf 85769423847452) (lf 15772115115) (lf 15772115115)) (node (lf 53332287348821) (lf 120959097602084) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 990910671452045348) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 1117010368419266646) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 9150593966940080570422) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053652125) (lf 1044946177043005514) (lf 139103053652125) (lf 139103053652125)) (node (lf 3318163) (lf 8560235114981610897478) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 123151745286160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601568) (lf 1117010369023246422) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 891813885987192840) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 221199) (lf 112160387268632) (lf 221199) (lf 221199)) (node (lf 130305886822541) (lf 81370235961352) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990867) (lf 8560262104693537964044) (lf 1990867) (lf 1990867)) (lf 138549404860483))) (node (node (node (lf 2617434119) (lf 927843788759089210) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 102260219002926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120967257) (lf 882798991828877354) (lf 8120967257) (lf 8120967257)) (node (lf 17249050813) (lf 8560172049193664806954) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161191059) (lf 702645106632753168) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 981886980865081402) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 1062977068226936936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375389)) (node (node (lf 3959660571) (lf 123151745450000) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 9150548944137946316878) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 972885277557686280) (lf 16712016103) (lf 16712016103)) (lf 3391835)) (node (node (lf 8191210140627507527822) (lf 1116976278525345816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 127556167467016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 8560090972305744085012) (lf 8121147447) (lf 8121147447)) (lf 10939662352))) (node (node (node (lf 5033271307) (lf 119857706909760) (lf 5033271307) (lf 5033271307)) (node (lf 16308986035) (lf 1008926169741606958) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 990896933328093234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 8117540271112959230008) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 112160655245328) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 1135020364117164096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 846758097832804360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 18143888187405) (lf 7600761203478323494936) (lf 18143888187405) (lf 18143888187405)) (node (lf 860229) (lf 1135030259721961556) (lf 860229) (lf 860229)) (node (lf 9224444023324234301610) (lf 1062968266563715080) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397)) (node (node (lf 303139) (lf 85769423536156) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 972854491702034444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417176) (lf 8560172037099036901396) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 89620667564060) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 963882480913006620) (lf 1515687) (lf 1515687)) (node (lf 103367511432038939215052822) (lf 1062954525352886292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 990895278289027108) (lf 8255266875) (lf 8255266875))) (node (node (lf 1206980094371930116) (lf 1117005970372755534) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 963882482657837110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 972885278027612228) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 7969885260326791331908) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 1008906378532012048) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 113263388786766) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 882798990016725000) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 121508719730829) (lf 918836588765986840) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314800843) (lf 105014501302310) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 8117396131735627300876) (lf 16040911055) (lf 16040911055)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 837769597188259894) (lf 1409392645) (lf 1409392645)) (node (lf 1400973) (lf 8265123215508996046876) (lf 1400973) (lf 1400973)) (node (lf 6510288983) (lf 860285396503117862) (lf 6510288983) (lf 6510288983)) (node (lf 14020102025499227553884) (lf 1062977062656868388) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140957193) (lf 119857707090010) (lf 1140957193) (lf 1140957193)) (node (lf 1405189058732695576) (lf 927843783054721082) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1135030266232406172) (lf 972892974609006674) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3178765) (lf 8117540281008563880010) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210760) (lf 113263388508176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 680003) (lf 1117015866581385312) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044936275599491080) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 778255) (lf 112160387498008) (lf 778255) (lf 778255)) (node (lf 1062962225558880396) (lf 105015977410568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315731) (lf 846758097832935444) (lf 16846315731) (lf 16846315731)) (lf 10939121680))) (node (node (node (lf 13355901063) (lf 1008908582051905594) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 5637668910) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 972870984376451114) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980353213) (lf 8707709977384637136946) (lf 16980353213) (lf 16980353213))) (node (node (lf 14161436819) (lf 112160386777104) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232299) (lf 9298276008120105762874) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564942040) (lf 801717702841434120) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522845)) (node (node (lf 6107389979) (lf 981902372551442448) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 9298140911126400680014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 945864778902454280) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 6509830173) (lf 8265123213309972791320) (lf 6509830173) (lf 6509830173)) (node (lf 647185) (lf 860268902083624972) (lf 647185) (lf 647185)) (node (lf 7986667575) (lf 8117396136133673811988) (lf 7986667575) (lf 7986667575)) (lf 89620398587928))) (node (node (node (lf 5033517067) (lf 10939662400) (lf 5033517067) (lf 5033517067)) (node (lf 1548467) (lf 1117015860944044078) (lf 1548467) (lf 1548467)) (node (lf 138003542139083) (lf 882810542673657912) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 7748515319844572790844) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 85769423388688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738222026781) (lf 138546787287104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1044916484389896200) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 51131384569877) (lf 9297861658262689251352) (lf 51131384569877) (lf 51131384569877)) (node (lf 7046995977) (lf 981902374027870294) (lf 7046995977) (lf 7046995977)) (node (lf 1639371844329750628) (lf 666609713080860684) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3539313)) (node (node (lf 1368227) (lf 9150404801462079504412) (lf 1368227) (lf 1368227)) (node (lf 51133264076883) (lf 1044912086343999500) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 8560199058696801173524) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134996726496591896)))) (node (node (node (node (lf 1597575) (lf 100066497314862) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1135019266753396764) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 105015708942372) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 990899676335603748) (lf 16980599003) (lf 16980599003))) (node (node (lf 112710479093893) (lf 7516880931) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 7896134305132256542774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 1044942872669577284) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 8560235113882099269700) (lf 17249018081) (lf 17249018081))) (node (node (lf 31337759301641) (lf 102258876825616) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 119860458373204) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 846774590507466760) (lf 1908965) (lf 1908965)) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 927825091357048856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478159274122) (lf 107764958093380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 8117414146134136815628) (lf 7584194665) (lf 7584194665)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 107214598209590) (lf 4630683653) (lf 4630683653)) (node (lf 1548429) (lf 9298167905236374257692) (lf 1548429) (lf 1548429)) (node (lf 5973401625) (lf 891817740720455718) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050138345532) (lf 7231970444888118886438) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3422724115) (lf 123158389456992) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 1116994970222854202) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 1044950569250971730) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 119309428007061) (lf 13691125776) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 1135043459230433400) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 909830483788398600) (lf 16577781927) (lf 16577781927)) (lf 3342667)) (node (node (lf 1319055) (lf 7896134288639582126104) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 108858027065352) (lf 1695823) (lf 1695823)) (node (lf 2072819) (lf 990873288056274964) (lf 2072819) (lf 2072819)) (lf 13086752784))) (node (node (node (lf 13745036271621) (lf 13691543616) (lf 13745036271621) (lf 13745036271621)) (node (lf 11289920815357227327522) (lf 138546787123246) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 136354476007638) (lf 1062954526829281322) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056863) (lf 8117414170323392626744) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 981868287690473488) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94902964506261946789871642) (lf 123158993305664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564909216) (lf 909804095508938760) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473695)) (node (node (lf 12550643867) (lf 1117015860944044048) (lf 12550643867) (lf 12550643867)) (node (lf 4765294601) (lf 1008923970718318676) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 1062958370958917640) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 4362346513) (lf 1008889886931681304) (lf 4362346513) (lf 4362346513)) (node (lf 925793) (lf 860285394758287372) (lf 925793) (lf 925793)) (node (lf 16712130743) (lf 7453331363877431509012) (lf 16712130743) (lf 16712130743)) (lf 107212584779800))) (node (node (node (lf 13624254603) (lf 138549404860480) (lf 13624254603) (lf 13624254603)) (node (lf 1548437) (lf 1135043453861691438) (lf 1548437) (lf 1548437)) (node (lf 8191345281055680184474) (lf 1004421476508172344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 7969885255928744820796) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 102258474074128) (lf 5838675991) (lf 5838675991)) (node (lf 1423172670715281436) (lf 119854284357696) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1892547) (lf 103358119837704) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 85837127663781805736280084) (lf 963853888912736280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047159817) (lf 9150593984532266614870) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 8559955859918876213260) (lf 16980484331) (lf 16980484331)) (lf 3424633)) (node (node (lf 160535408844834) (lf 8264979100320919928860) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132995624981) (lf 860280997248581652) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018089) (lf 8560262109091584475156) (lf 17249018089) (lf 17249018089)) (lf 89620667170844))))) (node (node (node (node (node (lf 548871) (lf 89620667334684) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 85767544635420) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132995510293) (lf 945860935041040404) (lf 51132995510293) (lf 51132995510293)) (node (lf 16711884985) (lf 1044926379994693668) (lf 16711884985) (lf 16711884985))) (node (node (lf 1155085) (lf 123158993854560) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 927841584031465526) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817045) (lf 990895278490615868) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 8560199080687033729084) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893331) (lf 123151745138704) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 136347495825472) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 118753161674760) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 121506572230805) (lf 819738699360550936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519691862294538) (lf 1117012562409291866) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598604) (lf 8117315066942334484492) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3219847))) (node (node (node (lf 1597587) (lf 10939433006) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 9150512887853136592924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061472918) (lf 111063492804644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 1044946171204288548) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154239499) (lf 1008923975214694486) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558553) (lf 8265123229802647207990) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 1044943972181205062) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260675) (lf 8707908145663846449220) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846101) (lf 113254932676624) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 981902380201885782) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 1062947375842476040) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 270351) (lf 1116976278525181976) (lf 270351) (lf 270351)) (node (lf 130305886871693) (lf 129755190755423) (lf 130305886871693) (lf 130305886871693)) (node (lf 7718199347) (lf 8560199054298754662412) (lf 7718199347) (lf 7718199347)) (lf 10939293760))) (node (node (node (lf 107762072780933) (lf 102265520652346) (lf 107762072780933) (lf 107762072780933)) (node (lf 25841409253391) (lf 1008906378532012078) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901717) (lf 1044940128051331110) (lf 8120901717) (lf 8120901717)) (node (lf 139105067049149) (lf 6936804527508742930474) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10134659219) (lf 136350381572208) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1135009369000935482) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 1044956072647655516) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 972878685320454294) (lf 113257214492688) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 125357547602052) (lf 1135020364117213262) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121032805) (lf 1062952873400696840) (lf 8121032805) (lf 8121032805)) (lf 3359063)) (node (node (lf 1237135) (lf 963853888913047576) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 118753631862792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110080740) (lf 6936741465019331723284) (lf 138555110080740) (lf 138555110080740)) (lf 117658683621392))) (node (node (node (lf 1006739467) (lf 13086916672) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 7516880942) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 945860937054306354) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 8560181064089500958776) (lf 974943) (lf 974943))) (node (node (lf 86321931657363) (lf 85764994203664) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 963883575726948416) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 81366276538376) (lf 942183) (lf 942183)) (lf 3227941)) (node (node (lf 14698111115) (lf 6862891440528599253016) (lf 14698111115) (lf 14698111115)) (node (lf 5973270537) (lf 1135026961187029076) (lf 5973270537) (lf 5973270537)) (node (lf 16846250187) (lf 1044950569250865160) (lf 16846250187) (lf 16846250187)) (lf 3342691)) (node (node (lf 15100813465) (lf 819740897712652316) (lf 15100813465) (lf 15100813465)) (node (lf 50033618231379) (lf 909832137485139980) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 8707709960891962720276) (lf 16577650871) (lf 16577650871)) (lf 963859940656201752)))) (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1134992876326354972) (lf 15503646887) (lf 15503646887)) (node (lf 65426915254343) (lf 990873288258060308) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 846777889042399268) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206973497100812292) (lf 138552156643452) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424633159703) (lf 100063074844726) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 945863686705791044) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 8560262131081817030716) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159251) (lf 100059853537296) (lf 12282159251) (lf 12282159251)) (node (lf 1548445) (lf 963883583645859918) (lf 1548445) (lf 1548445)) (node (lf 7315726437) (lf 882796790993436680) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 121506840682637) (lf 8264961083723387158552) (lf 121506840682637) (lf 121506840682637)) (node (lf 113813212455051) (lf 1135043453861691504) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960495) (lf 8560090967907697573900) (lf 7449960495) (lf 7449960495)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 10939662382) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 1134992876326518812) (lf 15771984011) (lf 15771984011)) (node (lf 5973401685) (lf 127556167467044) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019261) (lf 1044953867785797668) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892706439) (lf 1135024764781297750) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271937331224) (lf 1116992771199991862) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1008927827197264028) (lf 1044946171204460618) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326211) (lf 8560262136579375169606) (lf 3326211) (lf 3326211))) (node (node (lf 84628054144109948558278664) (lf 7516717072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 1135024767532761174) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 909828284765110280) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 778267) (lf 963882480644571160) (lf 778267) (lf 778267)) (node (lf 130306960629901) (lf 12818087944) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990835) (lf 8560280119092047478796) (lf 1990835) (lf 1990835)) (lf 89620398407696))) (node (node (node (lf 11208351879) (lf 102265520816186) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1008908577555300398) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510288921) (lf 909832139498405930) (lf 6510288921) (lf 6510288921)) (node (lf 141304224522429) (lf 8560262121186212380714) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013723795) (lf 819738698689216528) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487963) (lf 9150566947541339553850) (lf 33539064487963) (lf 33539064487963)) (node (lf 141302345474265) (lf 1062977062656868447) (lf 141302345474265) (lf 141302345474265)) (lf 3391773)) (node (node (lf 6107144219) (lf 7516880912) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 9298122896727891165262) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712016101) (lf 990899676335603720) (lf 16712016101) (lf 16712016101)) (lf 3473755)) (node (node (lf 2214830105) (lf 8043744270026546003992) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 127550328922120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896983) (lf 6936804515414115024916) (lf 7986896983) (lf 7986896983)) (lf 136350381572112))) (node (node (node (lf 5033287691) (lf 119859854393408) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 119854284357678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 1044940128856637490) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105591) (lf 8560262128882793775160) (lf 2105591) (lf 2105591))) (node (node (lf 10537345173) (lf 85767544340496) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150619963546) (lf 123151745450048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 882786895388639240) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 33537319477269) (lf 8043483061248158040088) (lf 33537319477269) (lf 33537319477269)) (node (lf 565257) (lf 136347495825492) (lf 565257) (lf 565257)) (node (lf 1941613) (lf 1044956066809085960) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 319523) (lf 1116978477548290076) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 990896930777956364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417144) (lf 8707745989688981749780) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89620399128600)))) (node (node (node (node (lf 1138823) (lf 1116982328255512604) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 1008918477186793500) (lf 1908903) (lf 1908903)) (node (lf 119311441748167) (lf 105014500835364) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 1044938474622779428) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246859) (lf 117660831105108) (lf 10537246859) (lf 10537246859)) (node (lf 100617327796375) (lf 1008918478931623990) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 990899682979577924) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 8117459212916736180292) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429905047) (lf 100063074762768) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1117005970976735310) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 972870983906312200) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 9150422813661565763608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 105015306608690) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 8707691942095406694412) (lf 131407344877774) (lf 131407344877774)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 100066497396790) (lf 2483134469) (lf 2483134469)) (node (lf 1941675) (lf 981870488190664732) (lf 1941675) (lf 1941675)) (node (lf 66526963769431) (lf 860288695038050342) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227553852) (lf 6936741474914936373286) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10035172900632860393480) (lf 119854284357699) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515703) (lf 102260219052090) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 990907379560972370) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8560262138778398425162) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107194376) (lf 13690896400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1614019) (lf 1135030265090900064) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1062950674377408520) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 1117004867975446552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1062970472097464460) (lf 107764957872136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 882786895388770324) (lf 16309182643) (lf 16309182643)) (lf 100066497314832))) (node (node (node (lf 13356032135) (lf 102265521045562) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 123151745286190) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709622509721) (lf 990896932791222314) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513899808129212) (lf 8560172053591711318066) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 927825091356721168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 113263388508224) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 828739301008310280) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359007)) (node (node (lf 85232590957988797898440714) (lf 1008926169741606928) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1035945575395639430) (lf 1008919573745631310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 972886377069330440) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 2214797329) (lf 981868289167409176) (lf 2214797329) (lf 2214797329)) (node (lf 7584096335) (lf 105012755988492) (lf 7584096335) (lf 7584096335)) (node (lf 16712130803) (lf 8560117993903508357140) (lf 16712130803) (lf 16712130803)) (lf 878301993096364056))) (node (node (node (lf 9597722763) (lf 13087146048) (lf 9597722763) (lf 9597722763)) (node (lf 1466517) (lf 1135030259721961518) (lf 1466517) (lf 1466517)) (node (lf 121510733373595) (lf 882806688410271800) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 7969876248729490063420) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 1116978477548142608) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 981902372551442496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1062930883167813640) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 51131384569869) (lf 819738698689396760) (lf 51131384569869) (lf 51131384569869)) (node (lf 860249) (lf 9150566962934502342742) (lf 860249) (lf 860249)) (node (lf 1639378441600868458) (lf 6789068428839538032652) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3252619)) (node (node (lf 1400995) (lf 837755296893321244) (lf 1400995) (lf 1400995)) (node (lf 48933972369477) (lf 1062954524816015372) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070709319761976) (lf 8117513229723985657876) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 89620667023388)))) (node (node (node (node (lf 1204363) (lf 102265520603182) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 7896134290838605381660) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211661586583) (lf 105015977410596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1044942872669356068) (lf 16980598971) (lf 16980598971))) (node (node (lf 13758472325) (lf 7516880963) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 927841586313281590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 1062957277017636932) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304157634784) (lf 8707809066472044118084) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 18143619751945) (lf 112162668757008) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 123158993305684) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 882803388063301640) (lf 15638241477) (lf 15638241477)) (lf 3178813)) (node (node (lf 8117414155484147122316) (lf 83568521379864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 121509793849541) (lf 115461539487826) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323242088) (lf 8560136003903971360780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1008906383028650038) (lf 4630814725) (lf 4630814725)) (node (lf 1941693) (lf 1134992876326748188) (lf 1941693) (lf 1941693)) (node (lf 66526426882073) (lf 909832139229970470) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025498287898684) (lf 7453331373773036159014) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 5570207763) (lf 1117015863829921888) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 1008918479200059450) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 1062964973599031378) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 828750302635278484) (lf 136353133035536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1613893) (lf 963883575726997582) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 945859281344233480) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 1564833) (lf 8043708241229526974488) (lf 1564833) (lf 1564833)) (node (lf 5302214727) (lf 111063492804616) (lf 5302214727) (lf 5302214727)) (node (lf 16980582629) (lf 1044916484390027284) (lf 16980582629) (lf 16980582629)) (lf 13691543568))) (node (node (node (lf 1677795333) (lf 13691805760) (lf 1677795333) (lf 1677795333)) (node (lf 11289920813158002606098) (lf 123158993305646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123159866687640) (lf 828760194346844210) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007735) (lf 8707709980683172020280) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046451145187346) (lf 1008889885857349648) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550665754) (lf 13691125824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 972854491231649800) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 14698127515) (lf 1135030259721961488) (lf 14698127515) (lf 14698127515)) (node (lf 729159) (lf 117655261069396) (lf 729159) (lf 729159)) (node (lf 15906726091) (lf 972888576092618760) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 6509830161) (lf 9150593950447406153752) (lf 6509830161) (lf 6509830161)) (node (lf 794641) (lf 860288693293219852) (lf 794641) (lf 794641)) (node (lf 16577880279) (lf 7748479269057321205780) (lf 16577880279) (lf 16577880279)) (lf 112161126023192))) (node (node (node (lf 11476787339) (lf 138551552344128) (lf 11476787339) (lf 11476787339)) (node (lf 103366442500244) (lf 837769590544482358) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029675162) (lf 1044940129259290680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 8117459208518689669180) (lf 1958079) (lf 1958079))) (node (node (lf 3691175955) (lf 4295344144) (lf 3691175955) (lf 3691175955)) (node (lf 1423205656265465914) (lf 1117012562409111616) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892515) (lf 107756703219720) (lf 1892515) (lf 1892515)) (lf 3440943)) (node (node (lf 85837127663781805736280076) (lf 981868287690653720) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 972854491231846412) (lf 15906726093) (lf 15906726093)) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 837755300114546716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734814781461) (lf 860285395295158292) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018073) (lf 8707836061681529323540) (lf 17249018073) (lf 17249018073)) (lf 85766403784732))))))
set_option maxRecDepth 524288 in
private def p22976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca618c8328864f0c64193434186620d021f4c33507d10fb619a83ec88db12ec23646d78e5e1b5a396c72f0e591c163978704836f1d740db46d38eba1b4a391c75d0ea11af63ae86bc8d931d74364400b8e46002a376c7230dd91aee39186ba8e1f1c8c38746ab8ea61aaa35cc7530d711c063b987008e8b1dfc3a247498efe1d223b8c78d0f151d363c6874c8e331e3438c47618f2e1d82357c7970d5d1d2e3cb874a8e8f1e5c3a347178f2e1c5a0abc77102ad1c863b887208e2b1dc438a47398eee1ce235bc7770d6d1b863c286e08d431e14350473f8f0a1cfa335c79d0cd51e563d0866a8ecf1e6433547658f3e19aa3b1c79b0cd51d863ca866a89db1d8c27646e18ec213b236fc76709d91b763b284ec836f1b7c0db46db8dba06da36bc6e1036d1b2e36d81b68d5f1b5c0db41578d96055a005c6af00151aae355800a8d4f1a9c00546a58d4a002a350c6a100150b7618d82dc85bf0c6c16f42e186360b82237c4bb08dd11ae25d846a882712f42094415897a10521c1c33307050e1e199838687030ccc1c043eb866a0faa266c4b9099937de2028df68e1b0cdc3864f4583c23d1270cc3211c313b762618edc9ddb0cdc7764f21898a3c826e2c1f71b8936f61908dbc9e6b0cf479a4f078d2e3c1a78ec5591e393c2e19d8f0a9e9b145c1014efd86363bf2786c33b1e19068619b81a09e97147c1a34ed586423b52765c4a51d950f3e26383ce9d7b0cec75e447b898611ea1a1c33706850e7619d839c8793131c1e443c7898e0f1a1e6c4c707990a76191829c85430c8c15042a386460a8a1f7c33d07dd0bc619082f085d70c8417542e986420ba2109c1f504250d5e19c8356885313142144427898a109a212c4c508490a6e191829a853f0c8c14f426f83f209ba118c1f704610d5619c835486a30ce41a8435386720d4a1ccc33b07310e6e19d839a87e70cf41f94421898a1082211c4c50845136626084d88907130c241447f898611fa23ec4c308f9120626184809d8b0cec76244d78982135a26ac4c109a9136e26084da9e8f0b047a34eeb898a3baa77ac3231de93d260228ed08d8f1dfc36346d98db206da388c77f0e211c36291870c9e8f0c8c2ee810b053d3d1625c869709993d0e17a8f4087e30cf41f84f41892a390279fc14d02f91b5639786d49c8307847204e1d82aa185c1f3846a9c33187c1754db99b7238646db83fd1c393cf6191810b05351df63bf877c99e712e40ea849509992bee57d8af095fb3514671817119e92bee57d83e715f9334679e8cf302ea05dc6684cf399e605c46704f3d99da33640b98d4287e316dc1f84f3b82b6025c0cb43f181aa0fc2720c4b90d2e1334784832c9b8b0cec2b5850a9b0f37146c381711c813bb60218eec85db0c841764f398372070409f4349873e0d2279bcf3303c607040cd4f35819a0fca29ec53d0a721a0212fc1f304bd3cce0f1813e9c530cf406683f09b7b187c1764db99c5236e41fd8dbc9c53101c1ff8e289e630cf41f84f2f867214cc1aa4f2d814a094a358c52d0b460a2c276820b0d621d9a177c32105dd3cae0ae819c9e5307c403582289e4f3c9c75083691d293c9e1ba835d1d5d3c9633a866d0c153c8e34386389e43043421246fb8666156437d8f1c9e3f0c842d585af05d53c760f8807504511cce3a987329e3706e40e081468d871d4c36146c58e461b12315c4f909f618aa78cc58d063e02941284f178d160caa75fc0a1012e3afc02780289e2b01ac77f47078a2e155c0f8806b0406089c76b86e282931e143834145828a06ec0a44293863a0a4a783c3191e0d3c4e1f183d712693c4639286fd8f2e1bf2367c78d0d9d3c3e08681468c33186c30c850a9e1b01f41cc4f0b80fa0e6a784c72b0eb71d743ad4f0783c20cba77ec61702aa0b7a1a2c4c3064218a434041a1808a0d120cfc19f037206823c3c4ed1dfa15e2100c51304011ace37287870d653bbe7828e6f0a3e3bbc7304f0586f634c2781c76d0dcd3c06020819301453bfe01680b5011d3bf63b587850ec107f60f681fc840707b401b82029df715542ba4ef98aae15d23b6c7770ed91ab639986ad1def1bac0ff4ef58bce045c14f4ef38dc607fa778c59d0ae93bbe1b78d309ddb0eac1a44eeb8bce045c2124ee98dd21b063b886c08e6f1cdc3c286b49dcf17e42fe86809dcb05cc04a4ee38bea3b86364875d0f013b7630e847e89bb130426e457b86763b722bbc57b09be15da76fc5550af13b762b5808307313b5631382ea8193032406381cc9d7f06140c58097039a031c0fa80a3005206140c58ebe8de7042c15c813e8797131c1e546b18d621bca37aced50de93b6e3c287369db30cdc1a44ed1866e3b4276bc7850de91da608681cc8e1b0ea41a446a38d461da2354c6a90e191c2639c87770e810d1e19b83468de31bc43c387088df70e1439d86fa9dab1e143b54ed38f0e1bc2768c52506911cee356873a8ddf1e14377470b8e161bde3bb86f69d9f044408a8028821f044c08780289d9b042408380289d9718740af847e9d931c5c3cb8788865b0c641964ec7837607040ce4ec582b6057c1cd4ec386b60dd41b88d5683ff07b40ff4ec18ce619b40ae82ec9d7f014c0e64ebd80863af26fbc3f7080237da6bacebf1d8200b40188d749d833afc673803719a13afe01780350076334a75ec3a30691) (q (ReplayFast.packedGroup 6 0xc3c0df81c5032e3bb40cd4a0f982e145c6248519187614345078ff70ce606fc622849309b62822389cc17056a145c6248519187614342c28342856b305c08e803b03fe1bac374872120361c4c15a8a5506060c4461c4a55982e00ec0ff86e70eda3f3461c8175188a194452a4fcd8ca629566248865a00615e2389c6c32032305c01d81ed172a0c8418b832301c2038c0e78af5156e295454488650b82053407d8af31f9a1c4c0db80a9014e1aaa80dcc17023a00ec0ff86eb0d86406431682b501c6406c1908323156e2a2417c8259187209d461a42b58a3a305c08e803b03fe1ba438a86eb0d8640648128c3b204e310c2019015188a037477682b4a04f04748128c3b0a3a305c01d81ff0dd21c5437586b90642180c2e383470a02003c021823117b20ad48058c32a04b147420283ff1886310430190238b5a171a810c3cb1e5d0ad65ec851d023a036c0b88c3904f230dc80f8c4307f231042d685c70bd60ad280fc51d0c0640762e384fb0aa1406e60b811d007607fc37586c30dc6052480c80e101c6406c5ec8171187209e413a8c37186a049c12f8c430556180c579501b86422adc17c823d1871090e61c824317b1406605f80bd1882404461a50178a3e0d0a80ac1251761404e0918bb0a0230c84191900f81aa16dc137500d8abe161a08ecbfb04fa047413b8c34a01301147a550038aae4024619470b8eda15ca382c1fb0db7400c04742cf875a3b62127c001000608a43858260823b305c5d880311872047411a82411866312416685170aae07fc37186e91dae05243908f1d04520bf417f8c3f001205ac316863304c231142d383a5188211c4259411d97622f6408e832117b22ec405a891c823b305c0188c39043207ec61b86e90e2a04742f58603056a04ac621411d982e00c40fd86e70eda1ba438a82cd18660b441678323023a093c157cb0705562a3a127cc17046e269462480ef0a2e40242b982f9141504765ca8317023a0ad415785cd0d1a093c05a88fe849f1634094c24f0e0a1e5208ec317023a04a480682ab14b61b6c498500d862e0c8c521890f0db7029478c87010db51aee35d8092a01701ac04950098642154c2aa8231010630fa803c2cd200b155c79450038d6e1b9a800c37517613ffe11f8c389ffb0b3411b8c329ff715d4272854a9ff3148c7fbc3a9068530f620b836918793fd601d80e11fe73ba40ff4e29882e38a27f8c4171fdf14cc1ab4fed839206fc0a34feb80622ec27f4c5ad1e690c6e18d86110ec13f9e3ce872d0f293f96308863a9fc700ec0fd4fe18b9610ec2f64fdf8382120a7eec10d02811ace35981fe9fb705a4314847e8eff1a243bf4fd38d3a3f4a7ecc1e71f171a6c7c5479b8f360cba7ebc14d1fab184416f4fd383ca13627e8c49702fd043e087802904ce0a7a7e7c491091e2db2512c3dd07a228927e6c2ab01f6173414a4fcb9f96277c21d89d09f9710f42298b7c9f93113422089cc9f8f05d40bb8d7a9f87113c7e14fc5822e10a27e1c44d086a274a7e0c5cb0be12b36308860f15993efe0ae8307032d3ef6307848d1e453eee190815d03993ee624f84da9f0b01847c24fb7892611147204ebf815a3afa7dac7190e4d1e660f087989f6702847d94faf9f5e24fa7d9c3150b0a12b4122819f076e09dc041856b04623ec60ae8dbc9f5f2cd41f18b389f5b077478c86950dfa1c941974fab8096082a7d4c06102693e9e33a85e10bce38a423f4fa581420c2c7954fa38926076c222877f899a1dfc31c4fa1867a0cec23e4f9f82ba066a1c8c39102ce12027cec38b1f313e6e08285d50eed3e66336867109023e5e0e183ca9f2b1b540bf46cb8d8e1b2a7c9c6d50c713e4618d87170d5e0b7c07b8255053d16ce19085b29f1f1b1c394832e9e9f18747a74f8d82be127c0ce4f8b894e136a3abc74d0ead3e26369872a9ee305347b84f8782b2056c0144f7185f23dc27c2c0fb02693e0e2d68e289f0319bc33a86568d771aec3b74f7f846209127bec69b0c3e195a7bdc5df0d0116ce31182ed0b661a0239dc73b0db93de631382ee9eef187424e86569eeb053417a817e9eab0bec7aa4f73894e195a7b8c61105c13dbe29283468ed313143b440ed8ee21c9a073c0ed01ce00a2787c4571e1d12ae34d84aa9edb057c7a74f6b80863b427b4c1c7027d3d9e0f384d89ecb0cac3cb81349ec7043c1504f618c52120a7afc10b053d3d7602080a28dab1b543c94f5b82aa185c1704f5982160a827abc52306853d56345832c8957079425584da9ea7079425484da9ea314fc1ab446d829e1244307846c8f231c8c3c84f4f87161202796c5171e2f3d34772cf030af13afe1c780849c3b0e2c0b4862909011e8606d817c8f3f074c3cec69506591e6e35e872a8f331a5c19647758e5a1dd23cbc6c90e551e360a7860f07ce11aa3c5c60f08d51e160e381468eff1dc43ab4777836e1d923b9c0411d7d1ac60f786b08ebb00d477247538976387237dc0750df50d2619d83488ea30c7c796472f86323c5a100c1ed0401096e0f9825a83f707b40fd432f86320cba128c31f04a108960f88224845307c4114422783e2089a1c4c33307110a5618e8294841707bc1054253863e094a126c31f04990e16199838485230c74148424f863e093a111c1f10445098e0f9826284c307cc130425d83e60972195c3190655) (ReplayFast.packedGroup 6 0x3840918bcc80f701ec01f90110d5a10141ff8603196501ee01f901120520ffc2038cb70a3a16bc2e3862d0ca207fc65f86e70eda15e42a9855700f63142814c03f0d59409e27d84f30aa1406e6089011180e16bc01f81ff0482305411a8bfd0aae1474373876d0dd61ccc1a0857907ee18b480d8c08993702e464d50258ca2406e30185c6a03309dc5f08c030482327c80c823d1905406601d9011191e0c8419181ff0dc61bac3738ed70d861db42d7827304de31d4008801f203205ac0ba80a3192e0e94645901b203f08d4625501b8aae15e417c8f1ca03302fc06e901582462eda4bbc2a9055a25da03dc32100f5404e1b690128757004400f80a2874f0e9c1d5501386f62eda2b0c3210ac201ea652c469070d2fee2ce8555141f15d4294ca0f0edd04765fd836117f60474294837b17752fee5fd8bcd17f6047429483631949400e0368384a0030b341274be797b630d45f34fff801a0d1a5cac03b172a2eaa7fec5ad1e613fde3198a809fd714041184fcd8c06154264dc321064631262d7826e983702f405f8c1b202230a2623c06b00da312c61a8c8a988b311428985111841311664d8519185d310e27c85868a971a8c2a54c3d8a4230f2620c031176d30fe7708130987b171c28085869877148432885c680f701ec1184c3980d6023a61bc4f9042530d61908c338ad6020c11842018062080260bc6e70eda15d25fdc21702392f662ac8384976326dc563cac715312e56018802f17f12b1e15382ab15c12a8e25f80ab036d295646782a911a51ffe35586ea8a530c8c1d6c53f00ae084a1d5c55f1e15047608e8bfb0ffe30ec7a48c171fd61ffc61d83ab188a14a462483ad07422f6461f806d14aa1bac35c809302ee3ffa52ac1fb182d14a63ff8c3b182e29545ec83a3187e14a4540c51703fe3c0c76f45298756311408e852917f529568018c170a2e0eac622811d17f63d34373876d0af214a63198528949b005c05146ad8d5a0d02507c6ed03fd0eae1d587ff187514a613e8c38875704745fd80450e1a31241d58529188e167480181a10a1a305c4bcc5750ede1bb40fe43ab823a2fec60b87ff18760114386839f0756312461f8bd90a2e400c01b8f4d00da219637186eb0dce3b6c35c876d070a023c1ed85748fff0dbc5d847639f1205f2294c51f03410b4603682438dd61ae4049412988e23c2a08ec1292032305c01d80d9039219e433981bf038a0b4408e8c45080e30ec29282430dd61b0c06e817502e612542478c3917b209e475e813f0902136c4ea411d85a2406460b803b023a090c37186eb02921b0c06e87630ffe14a413c82730c0e30e461a82f505f6098427085a114aa171a3ffc51d0a4a311c8008c3a8a5304a406c852918760ffc620901104fe1954812821a8a53090c37586b90e2614a23b1c2430dd61ae40948c43080a30ec38985250a532f645d88343073e30fc0368efe85a30b4480a8c42860701b404942d185a209e461c8273186a04a406d8c170cf219cc3038fe30dd21c841818c45080e0ff461d8c410a4a16b42e3862d0cae3ff4180430385a20c0c10c8c46860704641688607182e09e461c8fe30dc62ec418186e70eda05241398c350252406408e85291882169c13082f70ec60ffc1668c4918763f346194763982e144c43245298b5a30f42e38461093a0fba181c51d0a4a311c1ba8c3a85a3404c61b4129a032305c01d811d064604a462282430dd61b0c07082d11872195413c8c37054e0ab455185c306050b463ff901904861b8c0a48c1700761bac36180e301c20b442948c4920061b9c3b6811d172a0c8418b82f505f615cc34a8979186e09cc61a825b0b4a168c07d82950e2229342c6876292f340641218c1700761bac36180e1023a0c8419182a715011ffe80c82430dc6052460b803b0dd61b0c07180e105a214a462490030dce1db408e87ff18720bec2bc47ff823a09e413a8c37186a0a9c12f45298252311429086510605149e17a82fb158d0c0e5d88c170076406412186eb0d86038407186e3029204740918125186e310c13c82730c0e30e461a85c705ea168413042d1982e04a4622850d0a32145c61d8ff7189104a680c8c1700762ec412186eb0d86038c0708175024604a2121cfe3182d04a661c8279186d047660b811d188e144c121803b03fe1b9c3b681291892400c77841299ffe090c06c8321037e07141798979186a283c5ec819702e227dc1668c33046e25e461a824301b206fc0e282f3141e065c1908bd902e227dc16682d1064627cc12c8c17023a311c289803b03fe1ba439083030ffe27a437181ed172a0c5c62490030c621b84293852902513f3619085610e1a003c1184a0f92f230d47e682cd141d3f3612180d905e625e413f8c17023a311c289803b03fe1ba4390832105fa2adc06d8a438586264a507c235186525e608e827304351c4e2928eec84872fec13d82428d83290c15589788487086c08ec11d2032305c01d871304860ad607186c10dd23f8a121c713182e0ad428b8c490a3230ec08e8243188a0ea456c424382e605d41214713982e0ad428b8c49023a1c4c50786510ca631140ba8c38941f05ac60b85171892146461d811d0ce606fc5078c450752407c26e84b4941f305c28b8c490a3230ec0b9849915c60eb45ec4713982e0ad428c8c3b0a1a047406c8713141e))) (q (ReplayFast.packedGroup 6 0x1ace1b683591ab5018e35980628fd3076409847e78fce1fa4285502583a607740ec88cc97ff10dc5ff501f897212f45be44a58ad6020c25684a50735406e2c9850aa033126c1c58f9d09b606e40de84810cee0f2a80ac5af0b8d404e766813e9fe707540bf4f7583a63dd27e2c2a9054e277a5ffc68f1f81122605f8ff485fb00ec17e4469891228aa1f5c46907d62ffa7a8c03b03fd3d1605e825e9e13010c1a34ef782ee024a5b1c49716c509760a4825c9997169c141825e997f078434b832f1e123d1265dc523068d32de04383b2994b144c1014c97859a3c72167c0430a460b3a649c6a50e720e1263fc52518d906861d48523034131ce2918c6d808a0d1a633c0830ad60e7262ec0ed0c6d315e14f82a104d23146107850a989f023c35b86a4988b1a541944a2981da18e220ac41506d217d2244ca2f091228a260ec62902d20bba4c9c2fb05f2264a606c0571ea1301e1848dbc980b0af41504bff80da32921f5c4e907d52ff60ff886580da15544324bef8d723bda5f4c73f0d7d2f9e292834297bf05c417e4bdd8abe0e625edc9ad08a22c7a5eac56b07350236162846480b7016c0464ba7816a02525c8c06d011d2ade0af848294bb11942ed845e94a71554778438580da15541c24a438a563eaa4f4c5e71f891cce115816505d1181606282610c0a07fa127c24f09c207f43718ed702921cca127c25d049e1aa437481fa8df300ec16680bd04521be476b86a90dc6098427081fe92433b4c37247358b5a11c479a473384ba096c2748009045118c634885a586560bfe54185f082af055c17f85a48c0b052437145a5847a2f8217fc1570a2201ec08e803f0a3208f45ee8bd5017a09e417f8bde8683007c11842ff850607fc37186ef0292097c273820b00962ea217ecff301c5089628c816f807e07fa0abc15719060dbc5da41578a2201ec0df81c502de2f845ee8bd5032e00fc28c80bd03fe1b8c37586e90dce1bb40a486c30e661c843b6827f044a09842d0815717ee0bf4303860517d60dc45f942fd8a4230ec2e38bef0c5a05d41804157829202f413085a109d2096c76b8331172204740f7832102ae2f6c5f38edf068215d4316840517d6181c2e384f10a3a08c45f980650a921a841038a52844b02f41988323059a2f6c5f382fd01c60ffc203840517d22fbc5f585ad0c0e30ec5fb8edf05ee27a411289f285fb0b345f38bdb017a0cc4191817505f20bd45f78edf17ee19445488a5d044b096408e81ef0642082410386df0d42154c032823082df144403d82fd180600ec6318b9d04fe090464f851703fe1b8c37586e90dce3b5c0a486c30eda407c0abc721054a02f408e8317059a155c0b7826104b6089411486310c5e168c1448249048e01c43b28a43036e073c0ab416f817a047418b82cd0aae0894114826105fe0c0412d85730492091c03885a30b4a1a540b782890eed0bf601f851904fe07fc37586e70e661db417e8bff0e6a0d041ff8407080a319c6368c690b5a181c4908c1d0b8d248628e836d18dd1cd601f851903fe1bac3998c4506810bf601f851903fe1b9c3b686e90e421b8c0a48ed70dda30a439a82fd046a2ff217ec2cd05fa089411184e90012098217ec2cd0662090460a855705fa08a4004825a85fb0474104828b0512091c12482cd172607bc18b855704521b7c03885a505fa15cc17f83010d2a074c3bb42fd859a3c746028ab705fa1a2c08e820905160a241238249059a3c746028b9303de0c8418b85570c6618bc11486df181a1d9403885a70e4606dc603846f03ba11c44904ab78642126417d8c0d074a2aca0abc2cd0e420bf40ec868b065e1cac39281b70ec2030c038860f02ad1cd601f851903fe1b9c3b686e90e421bac36186e302923b5c152811d06420c5c05e83ff080e101462282cd04b63c74130828909d216841128229048e01c439a82c5156e171c28e8ba70c62290c06d82fd03b20cbc394872b0d8e06dc09a83751749290e19080dd05f6290a5d3c30101b60b0c4cc4735974e0b1439a85c6974f13c42908ccb196204a465f4735854a18b418080db02de1cd45d18651174d311601f851903fe1b9c3b68235080a101c1ff851918a2315c62985ad0c0e31142e3862d0ca231742bc85530aaa04a46274c458a3a0db462c4c298a3240a260ec62d0ca215846394ab78c5a15e2541c72d0f0514462888c2082530e940944a7f8d22265e2f887830e5a0cba39ac11d06420c5c14481b70e560b0c4c989970e631a4419746c589e214042e346ad86420c8c53f8a8305f627c22b0c5570af114461b78bae81c3139c12f407ba02201ec0708c2117ae30a413b827517f2326c1ff824117f2307c11a8c191862155c01e832106821cd439886c50eda038c2bc82fb09c70be455b40e180f640441908323184216bc1378277017230a45fc83ff007a144428a850d09c2138c08e81ef0b5e09cc13a8c1f185e2f5c6188c1d0ac2306407086bf0e7e0fac23383a7184e01d4350804b175d038607080e3024e05d46159025185901ee808807b0a1a311428c8517191e327c13982770b5e31d4601803b19363f8c37586c30d5a0ff41fc8c97204a324a356d01501c101ee808901304ee406401f807b17d22f5405f83ff04e62f7c0ff86eb0d8603840918ba880f7406c03d901119760ffc05f803f04e631fc0ff86eb0d86) (q (ReplayFast.packedGroup 6 0x43421450cd87ba2222865c2f5214d34566f6836f19e9337e66f8d1506da346266fc37b19bd34e68658d4506da34e2865c37b06de39ea864cebb06f635b2863c5170a1e38ba862cdbb02463842855cecd028d16de2db90aa8e0b01ac38250c3807633ba860c51703fd42fe32a827ea17b0ab44d9509394320f4c508507995c22b64501899b15be2a1434680db039e27d6155908a92cb25944fa4fc99f922cd2838c1d9055a42ea822c21904fd315e822909318ad3f264d9844b163d3dc63488f71065d259615689649f8b19ec29b90791f952ab60f081d90fd5263e7e28aad055a263a4efcfc920e2272422389dea1771a541974c5798ae268a7e1c4271f8542e615482ad13110a462e68290a15f2aac15389dc8197032c07a4cdf86de393262bc443133d1dd60928dce8b3f1a542cf87750f393146009802503f242ba56ac2b72092315a32dc2b72092045c827865b18a12b461bd8cde8dab1b5417b82fb13f91b5656882f5147918ee308814d0daa18ea4fac9f5054e25ca556cfc51559290652082f705f62802520ca4105ea2b5285bc8e9126542d60d582de9ee32a0c2f9491d88a63e123d0c4990f4123a647488eb05f22472764cec91ee123a617b82fb11d13dce2c28f72a16707640e788eaa1630c1417750af81ea09fa856c5810a1542ae06a83f2a15303bc799509b84ca426c17650a78b9a0aa45574f738cee19c41888f7294ab0f8c56f49199232295415682ab121d246649888e3054e2462852c1b909b5428e1a68058a133079426e508785f62aba838c453213140fe0098021014529360068a4ca07b19dc33d907092cb25a415489649af70c141328732960b1194777432b8d220caa55cca0915720be458240cd819a03d2557c691207908e633b823905da4282017c02d005e35ea4c8c99105522692157caaf055d3abe348903e9aaf3abc1bd83611aad3abe6b583631d5d39de7eb810e96c312f484349d393a60dc41be8d3893a739ec1b98d44939b3a3c73b83751a81271e4e3843d08a611245b049c7938e273421789d2a1431594118509f8a3a41f27e5c53706a12aee5848a0b05f22aea7e1cfc31f950d760a7814d159d01e6758835d1d4901de03c80770399420e43f886110d620044248685097e172c8414f3781de0b0c79b509d84ca301c84dc1c1053d4266227844916d5425e1ba8cdea12b007c07a509388a2112c577504383ee07e44369043108d42468248836882b0ab420a4fe5855a4242764cec91fc94246225908ca11f03dc1514f65858605122fbc2b90bed37e60e982fb0e5e2a0c6fc441581fa172c22981d90d220bec3978f650e521d243be84148263073c098832aa11b036c0ec82fb09321cbc098c7290e561b1c3698130a11703ec2e68c3ea11306ec212506f893241ba843c5cb0635421613282eca09307d40fc829c8263412409850838636184417c90818f1218e283fc4bd0f1a183c3a68766a0fb14bc2a8501b8b2a406a136c26d05d937e634285f09bdf37e41fb8dee812b152404a507b808203d283cc425084204541aa5077867a0ce4210465b84d20a7a04ac2a9012917de1348f5e8be717dc32d85f2a0eb0bdc3088638a0e707544755063884e418c210507189060704214506f8c721b5636a817ca0db0adc8344c3f987e17c2835c01f003202c2834c2651de9419e08b82a2a0cb04142094aaf855a0a9c557506382220fca830c265180d417e1328c0720bb07041514e9581f63a5282dc48108f6058c79850599e6a3c823bdc7710ef5415e07d81309e4f12742404ec39e4e3b0a82ac6cb0261404e27b84f52025414e0b4816107e541461f984249dc304d477085f0a09f045c150504d88aa182a825c031006e33925f7c4470bed1c2e38586e6834b06ec26e41a383a60bec39741838e9a1c9a0c0c03717de30e2048c03717de024209bc1810346060a099c137034a04ca824c1ab02f9411e5b78af105522a824e3c43b088e271a7b2c1d91ec9386e70d837906d633fa70dcd0706de386a81dd03b13c22dbc2228b8aa08b269c581844515e5410e0b482f0a083341c1bd8e2e9dc717347718f84a07f076481ec32b150617d281dd03b13ba110c4e5503b88a2112c5b44ec39ad63b0c6a64fc9889e3f2281cc5cd01f61dda81bc02f19fd02562e685f48123025400080908ee707d43b940638062018a4bcc51712f118162d38604a06701ac77b4bdf806e2f7a5d3c02d174d3bc62878ef09fa307547e84fa38d123e8a7c2c1d71f0940ae297903294a7143c5294aa3863e2a8a7e7c48b1f9d1e36247878c9faf044c8154c05821630127dcc2f91fad3e360f28fb89eab074c7aa4f6d83ca3e327a7c4a11e9d3c3e0f38f0e9d97128c7b644c389863b2a814d029206e216c17a881aa06f0bdc17d87faa053211c43e82f90ff9101e28c84072051089e0358557044d016e199806d00b61a8281ac38f015a0f22756c52f0a621a0274ac5cd052535560af847e96af079426b495b92b60dec1b08d5492b73ab41b18d66928f251c1b783631d29251e6ab83591a9925164a3894507aa0f845ab4945928e25141e9895aa067156c28d850a928f0f7c1ee83d1128d40c602881cca05f40bc1ef83dd127940be49d83e1166540ae10682a08d6740ac81786b306c23542817d02f20570dbc815502f8d663522816c3631c4540ae1bd83631d31) (ReplayFast.packedGroup 6 0xf041a24545896e42b42e386810a3a11d4664836d1931017e4db8a1b167a017c56140758e7608e403a854507960f242c983392226157c459c525068e004c285455f88aa427c2a3c55f0a8d151603a873b224e15123a0c51d0b8d1cee2ca834b0799151611c89570e720f341a585448e730f0484f8709994e0db41b08c888a8f442c64e45458abe08e44ab8545070632722a2c23912ae0dbc5e783838a3a154209acc8106da31da03ac23900ea16ec88f865d036606a425d86670b5a16bc21584b7026a15142328547215a0f04888909f13d206ec26d8383187e275c2a489b1073e329a1c1c383055a177e1558a8a8a8f16b42d785a1097612f408e8b9f172e2e4c06283ed04f61d0c5cc870f199515162d685af097612dc25c8457021a44448568323023a2e5c5c98aa7050604f45cc41358b5a13cc25b8135021a44448568b9f07fe0ff45ce9103174504d625d85af09e614042158465026a0e0c4d8866709763d4c4b785bd13b637e44d04383854a3bd44c682a9134104d606c84bb01b604d415282ad05563bd454541358cce12ec0d481b30cba17c43c086c9026a3ea41b788f103ca3d4c1a18f0b1d8a31dc13c819680eb08e41e584f321660e0c25d84b908422e0445988b708aa2e1c1bd85470a8a01d42d08bc10aaa1cec1c0407589e642cc1c1837b00ea2f4a1c1c5ad0b5e16841c140758b5a16bc2d0836d06f601d2210c5ad0b5e16841c1859d06da0dec5e980758842319403a8394884316b4279834706860ea45e1804517960ff45d64395897612f46468c9117c603141f6870918b501d625d84bd046a0b3c6468c91189a03141f6870900e90e0e25d84bd195e31c465e80c507da1d0439c838100ea316c5fa8cce847312fc25d84bd09720e542ef867b20c616842d785ad0842109479083c1038206ec26e89d5089232ac65a8c6b018a0fb43a0873900ea0e0c62d8c5500ca08e45f650638cf6164c8318bc70a4a0d1c0098ab88bbf12dc1e583cd0bbe0d2c5e39127867614941a383430026449a1c4c33b0a420e222efd0ad0b5a44f21cad12f22760f341a583cb072a0e2c19d84b7097244d4899850b0bbe44f62d481c9084944d619d85ad08e2142c26a8886a25f44ec89785ad0cf641dc2c98595226a142a89dc5250a3a44e66618c9506ee3272661c36d06d6330a89bcca106da333a897c67b225e108289ac4b9226640647cb513391120f843df45dfa10e1a041e585df072a142a898c38b16510b1e1638144978f44c464a836f178d44c61bc836b177144be33b83c11fbf3f7c212512d871640ba895c1c30786120a210c4230842071c33d83cc9dc70aac77150898912176c8444b27894e2c9a894c4bb221d449e1c6850aa24b0f1c1e4867b2247071c214512189422ca27cbc7cb07c222ea7b0c47b08fa19dc7cb405f81b6017a611c1691ec1017e0d781a90366197417c863b00be05f24a6cb6907c22532368d019165d017e36886c7025e0dbc02f8c8d07021cf461186ed21813c9e34d8f26a23f12ec4ac4f27893a4294793511d92960f845b250878c4218942854b4b8cce06a44d68ad9164a284c1569086927312f449c83e11655250e25e84bf12860f845a5511b91ba0f844eb4959970e0f844ac4ca7994e0d6464e4957897612e422a89570972446c25d845507c22e0288dc4bb097a2dd425d84bd07c2255288cc4bb097a2c9a88bc4b91651445683e85510a660f32889c4bb0972443a888c67b078210a2887cb8107c2255a886c41d07860732885c36f179d42560079094a2070e7c1a1455f86da440a2acc69d09a90e262af850a80eb12fc25d80750ab20e22884c69b09a9441e02180a2a203006407a4c5b897e12ec8804bf597ea08ec62d510586de0db45e7510386f62ee21c0c4bf097615541c0510180da0e0a87fc5a704bd09761fd8c28849f0a0c0fd824f0dc613a412e45bf8b7216fc80d50fd864617743404ee388a63b8a5eac08317a943de02b90f6a1f7079c26b50f996420f8449b50f78a7e0d52235c3e508d516c62da85b10d0143d60e781d111a942b62d585a90d0115ae0ee90f285df3c2c313856b05dd31f65bf82f7159531e663e8c790399146e28d85508baf17642eb850a9f0b07741538f8f1f0915f62be90ac8583042c0f38f47058209dc0a150f38b9629fa7d4c1d71f5143c60218f4a813b03cc04e819e9f970d447e590ef8a761a02876cead0aa132ee1db8cbb076543ae2778346a1cf028425490e6a1d3077419650e7861e03bc0cf4ee9807607fc77480dca1cb07747b8405180a20f1a871c5330aa117d62a485f4a1c312a45ab50df885e228285ac35100a30d5c02883ca85271ca439287110e2e42d414950dd857a3d7a86dc2c304fd43660f3845b09131a7426e40e58a320ffc24440df81ca000c06f50d783da012c3ffc7ff03f542ce2978fcca09f148c1d4858695730ce486b4ab5940a2ad417c8aec8dab0bdc51f422b8daa2ae20b2c22b02c9165e2b28596819b064c0664fb183ae42ca793c61d1e4d3a561558e948bef17842fb430d8bce413a02dc30d1f6100b6016805a822f045c22f50d78a6e142a382c0370e09435656f8ac105ea28623cbc1350f2e0c9a0b2c1652161434e223843b16bd274e1328e188b2f14e42cb413181b604c24e6c9d3139943462e0846497b301d45ec40cd80820332867c46508ba)))) (q (q (ReplayFast.packedGroup 6 0x2f9c32586730ce219b425b84b50a8a3b9c89c454582d600ac2d685af0b4212f44ef80f318d632d464a8c0b017a0ffc1f48be901c5039e32586730bfe133c07384b4872b448c1e640e7a21a078c232405f8972017c4a680e700be0f841ca901916410e5602f84bb2239039e02f84bb1296406402f893680eb26b433381a90366197456c8b4b055a0dec770405f81ce0e5402f84bb097a01d424e8b2680eb017c03a83950bd6135426d81e708c5108625d84bd15ee0ab44e740e7897a039c02f839509761b445bc40e7872a017c2a28f8d075e01d42f580e70b8e16a42d685ab0b42405425d84b7097a1084340811d173e2e5c06283ed0e861c3c12f826105060be45cc82791735151e1548df888430e542a2901900be12f4595867f00ea17ac07385c70b5612dc8768be70e7210822a2c075072a017c33386630976197425e85471ea60ebc24c85448a8f017c88c454596ea151426e842b15ee0bec3bd4545897612f40f38af71fca273a286cadb165e3f944d743af897612f4518901914290e5603a85eb00be12ec25e84b916e614341ca83af14660f142e385250a422ca41c583b0878b16ac2d68d54875f12f425c8b7f093212f425c84bb16e6198c0d781a916f62ca45bf838b1c3a3d8456585ad05f2171c2a28525196d0e5602f84bd097214345bf84bb16e601d42f586670cc606a432e8485078a15bc61d86350b4216b43c787890efa1c5c2a38a33096a0e2c1d483af18462b2c17c863b1f722dec1ca84050a9217b22a3c5ab097612e425e8b731d9630f21e2c05f097a12e42868b7f09762dcc33181af03520f142928b7b1652109e242838b09460ed451980870a8a0bcc17c8acb02d2308c1f884268a8b3e5479143c5890a01d42f5850d00be12f425c8b7f09762dcc33185c70b5a2ca41c584a3184628cc56582f916f60f14791450d897612e425e805f16e6448425d84b9097a2dcc30e913120b616b47b044c382d2109e31482ec878b1e4c3968f5515f101d603a84b900be12f480f88a7115212ec5b98663035219742e08b7f0b8616ec80d8af9078a109c23ac7930e5a0cb2213c6390c6e12142b78b2907160ec478483b6878b12f425c88a7115212ec5b982f318fa307411685d7068901d602f84bd00ea40641e28b2d00be12f486c89ae878b017c80c8be7178e046423186030a8d0e0630e849d0d0206fc26d423985f625ba03ac05f097612f44aa805f097612f41f08b7480bf12ec03a81bd00be08e488984dd08aa256211cc4bb0972017c88785eb00ea06f426d8239070214945f3839f094e408c892438184720e045dc835917790e061b78363191108e603a81bd09ba136c2f581cb096e0f1420d90ad0d02190c09ac5c701cf149428e854680bf01d40e581bd0cce198c25b81af035206cc32e80e7215a04d411c84dd1f1a115c22a84db093a10ac5f384850b8e14741c083c708360d1402f89d512ad0f0e47683e114310e065f383c30e110d361978a830bdd08e6817813580ea072c25b80e7215a02b40e381c309720e2c80c8f4f078e0ce41a58135047211642ed8681084a189423988b3076214847cb850a8473171c28684f10a4a148428e913b082e308c1189137220a323464e8c4d0702167476d876b1df104d6073807503863d3c80c81cb096e42b409a89df0b8e1194292851d1986325209ac0e707160f1c1a5833900ea070c7a781cb096e42b433181af0352197425c85db068a1a0431288b3178e0d2c19c88b320320e2c20b86031ec2128c4d8850b0a420ed4115823d1a71039e03a81c70cf616542c983c5084e10a419e85ad026a180c0734163813e0ed209ac67b00ea071c1e284290b5a0cf42c98595213e039e459870880eb151403a873b047212dc25c89950672105c20d834d026a0f2c1c58397110e2f9c073860302c62e7464e90ad071232842ce8b3282c712dc1b68cbd174a0fec34084751991039e25c8345157e2f9c443842b08ca2cd40b184c302be078c07387690abe2e4a261c4b9166e285c25a849905f232e464c8c8707fe09f4607416389720d1455f84b7035218742618681142e0c8c5ce8add152e0db48654135847201d42a28995069a107420b8135205e119433b83c10906058c0b381b91ec20ce425088f1005203c4161813e826b01d433b82390a8a265420b83c10906058c0b38c231ec22adc2c9834d06721cec33181af0352197425c84590b7e12844d881350b7622ca4d8c8c30fd620444d88854826b0ce4014860308b2181c25c8135013e0ed42908ab90b5e108477a89dba15e2c022dfc8870b7e12d24cac3c9079a0e2c5f387390c061c22478c4f70a12171a45bc5210b0d157e5cf83ff1739151611c88f1116e115c03a8f8d203210ac2a283c9082e3d8461184850abd255e4dc899512d626d417c877b8a923c8c3bd85ec8abf06a432e89db137226544b5899b136a0be483a80ed0f39151611c845511e222dc03a901917ce115c7c6842b0cce255c1e6841b0abe276c4dc896b133612646fc90b9064615124edc6670cc606bc0d481b30cba27564ea8a1d13f2280c15682f713af3b841bd8eae93ab036c61f82ad15c625bc17c8ab292df12644b749b189320be44b7cf930f41255e80c8be70e7123c603a901904722f9c22a849d1e4e136c0dc8edd082e1ce41e648b7847201d480c845516720f8449f455f8836) (q (ReplayFast.packedGroup 6 0x8e44e14421826a0d3422b8399093610ac02f8667097e06a40d9865d084225b42a2c2ad1dc20dec7b84421826a0d3422a84570856017c33384bf035206cc32e842113762d1c15682fb13ad10863338663097e06bc0d481b30cba08e44e282fb1bf2151c24c82a51316321c13a8ef4847308e42104477826a0d3423084b70d360e647c581b9083e10641c0cf730701118602f89428733118423b813500be0e640f284ab1f1a057c1e2866d0902171c2788f0d1eda09f40cc439988c211dc09a805f0cce12fc0d481b30cba151434d84db03ce28444d58b0d15ae0e6458b4545826a0d3402f8663097e06bc0d4865d1272115c2a24477869a04d402f84bf097a11545874461826a017c24f9093026a12741a6893908ae1182210cb4716b22bb41ccc2ad03690d3609a8bc7069a0ebc24d8398875f134c29284d709aa06e434e902308410e6609a834d0b4a134c5e3852500be198c25f81af0352197425e839915ce287c23b855f03ce0eba1cccbc70a4a04d41a68ed9001e017c2d484dd075e19bc33685010b5a0e647ef45a9826a0d342d284d300be198c25f81af035219740f38544869b2f1c292813500be198c25f84bb035e06a432e84bd16920d345888b4115d2129c2548b55144216a411c84dd091226fc33785c70b5a3c822d4c1e7137e0794510823916810d3625f805f097604d457486630352197487d8b5709aa26fc510869d0d362d4c5a8834d16a9118609a805f0cc612fc0d781a90cba126c2304477826a134c02f8663097e06bc0d4865d097a11da2d2c49f16ad157e5a78b3f093208e417d89bd21b22d342fb80ed05522a722a2c4611421134e34d849d09a911de59f8ae7169e08e44de446195ae2c644d582391619108623f866d09a9107e24e8edc875f137426b84890c96171a1c8c4a107210e2630190e2836b036c2258c3e826b017c4a240e788ea18da03ad0870712120202fc1b5227601d4817805f075e01d409a80e70ce619c433684b709723e741c58ecb0c960f1c1e584770b8e107c0e181bd1dce18044a68421171a0f844af4421897201d402f84270cda198c0d781a90cba108406c827704fa41bc176822a884312e403a81b5084e050c21083fa884f28ec1f088f2884306d406d8c0b06ee304a1fdc9dd07c2237a1d7c1b500ea04d4073805f0ce219b433181af0352197425e84b9075e0fec7ce838b1d96192c1e584771466171c5bf8b5d037a071c7c1860102862be411c89d087f712f403a9116875f01d425e84b900be148429281a9035e198c09a8b291f3a192c5bf842716f506d603a813501ce017c338866d0cce12f425c842b0bfe06d47ce838b1d96192c1e383cb08ee171c0de80ad082e38a4519846116fa2dfc798801120260a946fc8af8872b149428e8708836b40bc03ac13500be06d426784d30856406434d869d01ce19b433181af035219742e385250a3a0e5422b83af0e12105c7ed842100ea0fec59d8adf14323f944da4421967a26dc5708b23148225bc50d43fb8a9201d464e8cc907f632f21d7c1b500be19b433980e7026a1a7434d84cf09a63e641ca85c70a3a149425b815f221a1c221cac5c70a3a406425e8b2d16562c6c1ca83af02be35547c1830f03350e5625e8b2f09321524664434d855a0bec1a68c5d065506d602f869b0d3a0e5209ac05f22261a6c0da85eb01ce04d21a6c667035219742ce834c872b039c21041b581ce017c8898395054a151433786690cc612ec0d781b50d3a1a6c5c48aff0abe27641538aa91dea0c348348255040a2b3c53882f705be1c6c38082528abf115c08681e720b2050a2a2c4bb097a12e45b9869d16ed0e561ca805f0ce619c433684bb096e12e45c185ff1dce1804640837718f5108689d85c6872b017c34e911e81cf017c25d80e7072a1a744ac83950a8a017c2d780e70d3a1a6c215842108ae12ec2af82a51dea169415682a9131916962ef89a08abf017c1ca869b0d3a15142d780e70856108422b8667097606cc32e85f10f021b242af89a11f5224aa210c66f0cce12ec0d4865d097a2de457b8b770b56169425e84bb15ee0a942df84208a8b017c1ca869b0d3a039c2d7866f0cc612ec0d4865d097a15145bc8af716ee16a487d84850b5603b415285bf85523d7c55245ab897612f417982fb05ee28c47608ac881db18e4076832a8b5312f425d8b7715ee273c21084bd0976157c2258b5a8abf199c0d4865d132d151602f83950d3a16b427984fb0ce219bc21285510376071c26b83cb227214361cf8be6872b12e489480e781ce017c33686710b5a44b423b40e780be19b433885ad08ee0e2c0738fdb1aaa11fc0dc866f0cce06a434e869b09ae10ac1ca84570a1a287450c896b13f2280c50d8549055a0bdc557450d89e610ac1ca85070a02196c21581a90cba41e42868b2513722cf454d80db055a422a286c663035e06a432e82fb0a1a1514591896f136d151621586670a8d14365498a991fca26221cac667097a2c6c5978b2d142a2b6c28685470bee2a52073c05f0cda19c42d68477071612f425c80e7072a2ca223bc3c722560f2a1cac0e700be192c24284bd2032127c5978b2b0cc606a432e84bd142a2b6c17d832d01da3c8a073c05f0b5a142428384f309f619c4336866f096e0e5489583cb08ee0e5c1c58be701ce3c842128ecf0a8a1a742a891388a8b) (ReplayFast.packedGroup 6 0x19e6346868f1179199e3468fc08cc7198c24c84971135198e4048493102519763a587891e4518ee08684228c6b176c83b460186720cf42e685cb107227a443545f58882219a2f7c5db08aa41da2efc8490c1e308c43745bf867a11042248447085e1fb44608261115116ae0f384da8b5342947d045a586d23a5a2d1c4510872168c45085db112d168e215843920ee225a2b9cfb51df9157e307878d0d0a1d2c840415982b203ac0cd455b83c63eea23cc499142d08ee3408479047515562ad855d0d0114662c1857f0a151456187819e89bf2aec26f89ff05f62b4a26fc2f50da911fe0c98b5686931a7484c411182220d22238c5ad07e50e1e33d86710c150d262ed84248663079c26e4317a02a09fa17fc69b094e135215ac0972129098608685db08b2109212ec5e720cd093e29f82151dea084a11dc5b107e5089e15c827e82df172c21d85f481730bd43cf407b8af21bd478e4039829a0be40bf400780f631a400382771811001e615807b18d24044659800719820ff401c8c8502ea02fc01d82b4800f01ec634800702420c8419187130a4a16bc5f5826f185600443868349198a096c654407b985600e46428007024201ec629816f044e302401d871317d601ac05c84df0df1089e003812103421c4c122416f82de33040df867309b200e4642807b18a60b3412a811d064207141918c0904fe066c0ba82a513ee27c44fe828b03c21a5c162832f05fe28020b7c16f00622f120b7c1bf0072321403d8c53059a04740e481cb038a089a03dc07b006e08d45f5407b864230cc654823700f633120abc06d1ded01ee01c8c850a2e3fdc0ff8cc10dd61ae428b800702421c4c5f5806d08420e1c6044039847e33141198c53185608f45f58f4d0dd61ae478a8bc4800f001c662823f185600e4634803f0a32001c6628c8502ae05bc03d80b983fe1b8c0a48ed700d60b3411486051e3a13a46598ca904c216b423880b907e5055e615803918d232140038cc5007e0cfc08e81c9039606fc0e28beb02ae08ec62982cd044f093c13d8c7882df3304615803f0a3219e40e281ff04ba101c3758cb318121ae47f49033090230d4629407b846e314a01cd01119660cfc03d851904ee302464d83ff04ea2f7c6424007800e31a48088277185632cc60483ff1851001e61580071dae1b8c28a816e800f30ac1988c530a2a00fc0ff86e70eda001c043833f02ae158413e8c85059a18cc3028f1d198232cc39a8ca8800f0cc46298beb1856119c642806b0072155c28a8ba1023a07240e58317037e07147798ed7200a089c16b82d904923d3478b86eb0d72024c13c8c790506001a233c47f200d0cc6198803f18550cc61198c85064230cc6548515066208d45f58c2b070f01b42aa8f4d1e2e1b8c3758edb0d720e1c049846705f23fa43028cb2866308cc6428321186632a419f8c09017a0cc4043815686630cc408e81ef17d601b40b880930d6a1a840258bc4898b13147bd454f89e6161a16ec14d05b9151615789e085db0704176426d8c4609b2239c5dd0c150fbe23983ee84b7145c12d44eb90be217401444e78fc21f7c01444b7826611de0ec8f8e88c3031487f43f98a2607f219ac54d0a9e142a158c1f70489096e01b8bfc8447141427b8586830313e4278855082db177414f4007806e07ec3718ed7044e091c2ab85170dce1db40a486ef0dda07bc0c08ef903a21a1c0b6820b000e013423086de82db139c296825f0eca03040db41218446320c1198c4b047e327c2ab823d17c2311c6108f4d0dc63b5c11486e70eda1ba438a8149023a1c1c12382490a2e00dc18881ef173a0c5c191827504fa09e46318c0318ea0b5c16c80bd0506097c27585a30d42013412d816d02423ba212dc1b70e561d9412d8a910f3a15ca12dc68b0d0a0ac2111cc21023a0c841118c4b186608dc11a8c8b193e2f842aa85171e9a311c01b8f170dd618b435c84210126300c0b582f904f609dc35683f918e9088e610811d06420c8c11182cd18c6403c03d8c8f188e00dc19a8277180602fc23b422386460c8412d8c63201e323c19a8c2100f600dc623811d03de07ec37186eb1dae088c11484e5096e081c35580b9189112de610807b006e04740fd86e30dde3eac5db425b84b6308462081fb1841096e610811d0dc6052412d84b718e9096e141824f0006096a25bc6e3096e3b5c794827b02ad12de371814909d2098405e827b180511fe76b86e31e9911de86b8bb688c3168c3bb4421806a05c404944058a2e305c7a643f98506318a1e2c3c51bfe3a8c1ff8eb8878b37bc20283f91d3d0e660ec81dd11bd0e565098b25092e2c7a0f8c1f100d61a821c0c603219d0d3605a81808473148c80641b38746441a0d4c15f03ca127c0cd412f80c204ba09ac27d04f2050a02fc4bf0472017c25d8ae9026a0d3425e84bb00be12fc11c8b4908aa2d4c22b89bf0856199c0d481b30cba151211cc13507320d3402f8667097e12dc0d481b30cba118422b8455047226745758ae5072a28140da80db054a0aac54385e71dea41a413a827718022ad434d8380872b04d41cc849b069a118422a84ab1f1a057c1e2866d08fe171c20b8394847304d41a6846108aa0e6424d823909560f142e385250a4202841dd4239826a0d34230845508ae017c3338663097e06bc0d481b30cba11dc2108b45144e))) (q (ReplayFast.packedGroup 6 0x21c0bc844d0faa0f8c7ec882a89fb0c5441284f58b0a028415844cd904207e40fb82f31c32207c17a87f70b8220c441384cd0faa03bc86d44cd90420ab422587b50a924392241c3110489113e0fb856f048a0284412444d81b6209a178c16905e111060fc81f70612386221dc499104d10e631f86590c7910de2298094886b17ec2ff86808867064c03e8f5c86531a2c51483288847251c1b5837906be35221adc48f093212545c2433b83aa074c0e8892c85e307e40fb862905e10ce60e981d10f750b0622d82c0866f17541ad4015802a133419d860306720cdc35943b39db62f6219ec5dd05410cee1d9801506761174266433b87660ce419d833d224a25121d9c4230766222c1f087c0885f124c65f4413882606ac3c544238a0e13d42e3440f8b9a0aa42f8440d88f60fde0dc866d09b50fd634683d78a923b8a1e8c0fb05561b2c48e41318d220ab409843b3866e0cec25383d086b70f9c832430785523c1a09acd4f1ab20d6c6b7410594523d52013c30504ca09fa011c3071f3d007617c8f3e802b10ac211842b003a00541fa83b3004e008c44d8135118a198c45e83d7020a1a1c0dc840f1f4222c209ac5c107e90416215801d002a0fd41d9802707ae226c011881308720cf433181050d0e103c4588fa1038204d420683f71d15103e013842b003a00541fa83b30882008c409843906720cf41f3907f081e3aaa1fac015003a10ac87d8027090610e2013c4350871008e2158023003a3f4c2c5842f085600747e984351135008e21d80150c6a22a48738884802b0074215850709ea140c27e843300461f9c45480151fa610da00ac023101a140c27e84f50a0e1f9c00e8027066e005419e889701ea036c6fb8deb07ea37a221dc43b21bd108e19c833d084606ec83b866f09ba113221bc8ad0896225a216c1c10285007600e842b0b7e10b431a85f5086e111422744378b461f92216c42d086e228231ac897088622b22dfc01d099210ac31a84350b1716fc44b44338992141c27a850309fa10cc44b84450fcd007600e85bf1135139e1bb8e9889071b7c4604441863e20b21ebc58d105906960f386d8803b0074011842f087643644504023887a10bc3f2401d885610e431a85f5003a008c35686f48047008c0d286d10fd9069622587068047230436a87f2803b0ce421590770cf60cec19e8423038e0f3c0e0867509061a242fa863502d600740d280230cf21104460889507ae2322220c1cf06720cec1e7831d08a222c444888bd118a12ec0a7858b0c1e40e4055882c80471fb43f183d70fe1007621585f5004e007401180150882129c27386f91105110621585f50c6a110432e87078b46226a37cc42b06720cf421181c1067641dc33a84830cba12ca227c4430fe511362158635089a113c22988c0889b10ac2fa863508831fb422687f28873225c28384f50a0613f421c84490fcd10e621c88a9112e111c86c88ac8873110444b44338866226c21c87e4886710b421987ec8deb2064254888c8dbf10c444d46d98d361372206c33706720cf473a840d1ce51b5e3b190e88dab11142d146d188861f92356c42b20ee19bc2fa86ad004e007401180150fa612a427346ad8896220c7a98808834b10ac83b866f06720cf40d284228d1310ac19c833d0bea18d44f487d71086112c41e465d885618d422584451182129c446463b83a6053c0be46018c1e1a2c31c45f586720cf431d45ef9f6a3ee22efc5dd053916a60ae82e8820b0bec08245898062157e28b8a0e899b0cdc19c894685db099414e829b0cea0bb2208c21304350ece34e8f66820b041443f833706760ecc42f83d18b0a0ec21d9c8770f7a0ecc1f188728767041443f84a710bd041643b810510e60f8c3de4105820a200419b833b10be12a405083b2820b04140e887bc820b17bc1e8887b0d0a16a442f858910460c7c30084cd10e617d43b387191f7209543ca814d08220cec19e86d70bbe21ac07e81050fba20e42af886f093611ec33a90dc8abf208c18f83d110f6180434285a910be162426688730bea1e542f7814d08221b5c2af85df059605ac31684912105157e26688730bbe21ac2f782f907a221ec42f901910de12442af88668beb12ec25f886f203221822f7c4cd10e617d40e787dd0bde21ac08686ac8bdf0f4443d86850b12208c18f8601067a0cec4248c230bde21ba2fac5a9067a0cec4248c2310de053c1e8887b0d0a1804411831f0b1212ec3ca84cd10e6104436b85df10d617be83f88668bbf03dc19c833d13d21ab441c80fb0fb916a619d833d0c22177a266c58907a221ec342860110460c7c19d833d0972075424b85f5099a1d543ad87650636177a2c4c82306720cec2c48591078e2182208c823014a1ef21e8c41110e6125c0ea833b067a219c2d48c2310920be430883d110d610b43bf43d1867a0cec19c85db207a10a40e383cf07a221822d4c867082221cc24b816b0c5a009c19b801506720cf443784b10b5221ac13087dd01ea036c6f883591bd516a624b81d50d1210b43c687570999104642f88770bde21ac43385a910de10443de45a98d3a126c2d444118922183c0a784bb03a2208c052858d0d0e0c7c19c833b067a1e341f3907f0e9e1d3432e86d90e020be42088f1907b61bec75446c988be297421446ad86720cf422b84228cf319e446086931191) (q (ReplayFast.packedGroup 6 0x6b425c81f903ea0974082831f03aa05fc35786cf01ee1c9c14d8799057a21a407e87da84c71b343928ff30f321ff209bc2a3090a3e02061c137018621c440881050f9622ec78c8f110171030e09b80c3035f1eec1f188748187030c0d6c7b107c62052061c071020a07e40fa81f705ea053471b8e450f321c9437e871705c2198430b86150c26094405280a9014e1e8c3e480c31c8e1efc141858509421edc7c0829c826f07e40fb80711c3221543dc83e310ad04b613f8f3d01e9030e0fb8e0903f239140fa8e3703d608647258d130a56144c01886dd09da1aac76982571f5501c603888cb07c21f42038c12d026e01c40ee81d905861eba038c1f903ee01c4306860f0c220bac42988570f720f6c1f1884b109a406442a4071825a0b0c09b868b025a0a94197872500e2030c1f082b71081030e08281f903ea1f343db858d04ba17d432c87c70f722d843e74071826e1a2c09682a5065e01c4394877d0e56030c0a987cd0f5e0b1421b87ce82a70cbc3928105063e017c2b8876082a3017c0db40c3820a0c7c334858d0f9a1fbc05280fb036d01c63948711026e04b4152810503f207dc0d5814b05d201c4332858d10ae1eac17b815102a60adc42082950492382432e8d1280e307e40fb814b05d206bc0d687250dfa04dc345812d0432041418f825304a21d84296807105e217542e585cf04c6030c21c82d71a3a3eac49083d6887320d432c8858818707e467e8e0b1f561bc4061426385ee0adc41a40c385ae030c13143d7806207ea178c7250dfa06b4082825103f207dc0a582e90f8e214417888aa80e31c9437e81ad020a0944038825303f207dc0a582e907ae1e8c3dc82f702a20b5c705865d1a390f5e0fc81f504ba1c9437e81ad020a094c18f868b035e1d840fb814b05d20f8442088570fde0a2c17b80611a390bc617b82d71a3a394c05a859d1b1a090472a413783f207dc3dd8875026e052c1748847029a05543fe886d0c6e3db43314137825a0bc443a8687020a16343dd80a5026e0c7c0fc81f507ae20dc12e8659057a21a443c87db097a172c07e877687af04b443a86870f760b0c16287db07ae21e2178c7bb03ae0b0c3ed41378c1a183c3089042825b041418f81f9004a07dc009827f09ee04b443e87bb10ea211c052858d0d0e0bc417582e90bea11344368fe90c1a052c41b87fd09760ce47cd886901ea0984478412d89ee07e413f8105026e04b42c3858d0d2a07e40fb902905d2052c175860d04fe0bc47f485f5020a0c7c012801301ea23c431a82610872168c0e982fb0fa222bc0528f9a8b47041418f87b1101602940ee8f9a8b0f205417d88ca8ae31c9437e872b063e02940ee8751051f0a3c0db4439897a12ec452412d81b207e40fa844d01de1ee442b87d911e207742ef8835054e03ec85d87290d8e0184096413789ee07e413f81f7026e1134077885b0fb2213c4788fb70b46215209bc4f703f209fc06c813711961f4442d881b11461a5487482f10e5622e4369848f0c7504de282872b0e4e1b4c3b88571099a04dc24c884f05e2226209bc1f7087216fc09b45718ff6205440382f11f7a203a282c68b21d23d543d844f783f209fc06c810503ea07dc27b887d11961f442c6869503ba1414874872b0da615c440d814d02f2021c122856f0b3e150c10d4571820a13dc3e888cb10fa1a540fc827f0a0a43a439286fd1e32087c2c680a504a61ca436381dd0f5a03640fa80ef0fea23c42ef884501f60a9c7288e0f025a095c32e450590fa077408280a505960c7c0fc81f5205203bc3fa88f10bbe211407d82a71f5a42ec16682d30e56317c0db44f7859613dc28281f70ae21eec43a85a9205223c431b82450b0e18f4331c3e310e118f60f284a90c7918de050885c8b5315c443a86870c2207e413f80d90b521ff419c814d20de218a2d4c1f904fe07dc07787db10c623c47d188710b47079431e81930952088c122457183f209fc06c868b05ee198c2b887930e5a43a419687b103b203bc3d7457183f209fc06c866305ee1a2c30881f70c7218dc2b782450cda1ec440a857103ba021c08282f70d161ec402f88150b1a02943d28611065a1cac39286bd0dfa1c5c2d180b7101e094c025831b02aa0b7e16f85a905c119b624280ef0142062c478863d0fbe22047db88868c7b1a7426d45a38b461ec440a863d20320f6c402466385ee1a2c30881f703a63d540a6872b0e4e1b4c3b881790b7e18da32ec03121ad18d60fc884504fe03bc31a465983f207d415f85de8c7f2ab443881db0fb518f64088493100d169e2d390010c0918d641b82fb0ff117d60fc81f503ee0bac174867520b916fe2b78087048916a611086b08b4713dc28281f70b0e40fc122458b85ae141e16c828905161dda281c5c9054513f640882f510a9113e3dd87b905ea1ec221dc1dd2175107e798841e85630bdc874410590420ac4419810505f60bdc3fb844d103d041641782b11066208434a81050fee1134187881f089e184431b87930e5a311441081f903ea0a9413f80ef0faa23c415385df1039041615888331042041441484fd09990416410882f056220cc34a82f1103e184421d810489fb1e4c3968f54899b1244300444d83f207dc18585a885630c4427e882f0f6a1fdc4128821099a1a54874872b0da607e40fb8e19103e05340e985850562) (ReplayFast.packedGroup 6 0x229c07b80fd05360ae43f540a780c607dc03880a707c6221c05085850489029e03184ab00e1018e0388063014e02ac3d887fd043202a462887f91e1e1704403880b102e0aa4218856a8157029c3d88105014a02e405581f903ee01c470c80a70ff60c7c05487fd102a1fe40ee858d0d2a1e74392805f0dfa3c642c58750817302ac05387a503f207dc0388e190ff6041418f81eb03ea31847228e0b1c72394c1108513049214ac0fe86e301521b843fe88150f621fe430985d103ba1a547f340ab83f207dc0388e19014e1fec3d887fd102a02a43fc8695020a16340ee81f504360a947d682d505a6054a053c105014e1f342c680ab03f207dc0388e190f72053422787bb06721a5405c872b0e4a1b4c06180d902f2021c12285850f7d030e0fc81f700e238643dc814d0f4609fc16180c30f5e036c3e240c38e2e041418f81f903ea07dc6e38c011b96370c6da8de519da0b64289804b05be1d82055c0ab020a029c3e6858d0a86018c03881f9004207dc3dd83390b3e08642b78c5104fe09147ec8f5c8157029c0fc81f700e2386422740a7820a030c05381d1014a01c403181f903ee386418f81f5015609740bf816f10ae22ac0a684bd026e1abc39281ac826f07e40fa825d026e22aa0b7c1f903ea097408281d1014a01c40fb8e19063e1424012858d0d2a1e74394872500be1df437e8f190ea205bc357814b029a107c429416f820a16340fc81f504ba0a040fb80711c320c7c07b829b05460a942e485dd0ec206bc0b78858835f07e416c8e0b0432394c68e8a43124208020b7c1f903ee01c470c816e82ff07e40fa80ab04ba041406180a703a2029403881f71c320c7c25d814f02fe163434a879d0e521cac392877d036e03dc14d82a3054a17242ee87610c2e21640b7c16f10a105fe08280a503f207d40bf81ada1d20c9c34882a50bbe231a0bfc1f903ea097445584bb020a0c7c39581b7026f03dc07e829b057a1fba055c1050186029c0e880a503f207dc0388e19063e07d409b817f0976053c1f088571082231c30b869105521734874872b052606dc07d8289015505fe09b80c3014e018c1f080711082231c45a86910552173487487290efa17c421584d2826f1704038412d8d363dda061c0a703a20414052807100c61a6c0fc81f71c32069c43a80c3010e090481f84a70cae3e04306861d10da12ec0968837026e170443c413790da12ec082858d063e1424012868d0b9a40e47cd87770fb621a407b845720a104b60fc81f504ba04dc32c829d180a21a43c08879054a1f6c21f8666818701c40fb81ad0489029e05382f500e2018c0618fd910b9030e05382f5015220dc43a81d10fb603ec62882a5058a21e434685cd036a218a054c1f9004a07d400980a8814f07e40fb80711c3200940fa8013014e20d4054c2b70259029e0fc81f700e238644238063014e1f6407d82a710ae04140e880a503f207dc0388e19063e42ec392805f07b61abc425884d029e406442940a783f207dc0388e1900c6079c7c5884a80c7018c054887080c702a443a806303f207dc0388e19014d02a603181f903ee01c470c84fd0152029c40a40a983f207dc0388e1900c60bd427e8857014f0f8c2274063814e3e5c031884107c61eda031cf9700c607e40fb80711c32215c0fc81f700e238641f187b880c73e5c0ea84b90186041418f81f903ea018c71c82d70152163412588750f321cac0db80fb050a02ae71d82c30fdd02a60fc81f500c638e406182d905ae04141108f9703aa12e418f80a90156094c0bf87030e0206dc146866a815701c405581ad8b0a2172055c1f5020a030c0558e0500e218b401081f7048a390c28b85790ed61dbc76d86ed17b2089471f81b31c7902a60fc81f500c638e412b825901860b6416b8105043e08847cb84b9063e1a5c3cc81ad0e561c9405280a90da61d842e981af1c8607d470285171f2e075406180710c5a07ac3c387a504c61ea20d7c1f51c0a01c40f585850482361401b87a9189d06b63cc80ff9e22094a031c0c3020a087c1108f9703aa12e4038862d063e07e40f58249048e08241418e0b035e1a5c3cc872500c606b40a682db0b0a1e943b08e550ba2145c3c340638f321cac0fc8e0b020a081c0ea84b900e20c7c0f581b701f603fc1438e5100c616141208d8d043200dc7298d1d04021b8c3d486a080c707e47058e550a2e347403183e30b110a0e0828247049212e418f82d702fe141a0eac1e103aa1ff20bfc6970d2621d2053c0a710e2204444381f903ea097445384bd03a607dc0388e1910aa05340828585048a021c3e580a5026e1cac87483270d220a942ef88be826f01c4082831f03f207d436981b702fe03dc09b40a783f207dc0388e19014e052c0d682830ff61ec40aa83d9101e3d3c4024283829607e40fb80711c3205340a787b910a60f647a7884c835b07e40fb80711c32212c0a68802834f211c0a687fc814f04140d680a50f7604140d680a50f62041406181ad0f321cac3698247014e02a405281a704c6041405287be84c707d470281f91c7201c431681eb03ee16141228e43010e155c28b81790f4615e405e803b0eda1a920d6c071035a161486641ad8cb212e40fc81f504ba01c4082831f03ee091404381ad090a3e04151829d180a03dc152863f0d5e1c943bc879910d22ffc43c41ad84c6))))) (q (q (q (ReplayFast.packedGroup 6 0x398a2e7cd2b06da34d22dfcbdb164516ce27784fb0b8d16c61bd8d008b530d841b18d0a8b4f169c759837b1ab9169e1b083631ae5168e69d835f1a81167e7ff8f2e8b2300944ba44c79762131c85c899a898f131c5634127824e04ac674458b801a3cba2c4c51d0c8a113a2c3c5e704b915f631186270561072633e81c91f86001a2bcc5d9042511362268f30871f0e3c1e5457180aa0d5a2a3c5cd0a8d159e32385668adf155419644c5898a178c11c450b951a142c58141db83b6234a2b5c6270471146628c8cf7024e35b22b3c64f0659131e26382ab1509156e57889cb054e2a822aac5e50bc208e22a2c5670659142e15589a28a13142c09585088a87292c15389848a7b150c29e8d448a8714f41b18e808a7b0d841bd8d3a8a6f36b484b8da08a5b245c153892e8a3304ac0918dfe8a1733b40938d408a13048c6f045079a521dd472d45059a2e048c6e445039a1a0dec71a44fd89fa33fc1bd8e1e89fb0db41b78d0a831f063c0c481cc87270f2c4a240858726021227bc247085113d614a847a8487090c0fd42af855e26442a2433d867a0a84298855089db00dc5c844eb987207c435a42e385c60b9412244d987a6288a1cec5670739134e319857680f7155c03d41a7806e2a02071c0bf02e600d40d386bf01c506de03681b6899b058401444c7854e0ab454c44c1837a3da225fcc1d0b6d12f634d849d09b10c6e24c831a8977014c02781cc89730c341f8425d856e0972250c4a1097204ac0928db2897333ec0938ce68943431468340ff8a2e07f202ac0ff00a90b5607f82d4886b03fc21a446d81fe155211dc0ff0475118607f855a889f03fc876407781fe01da226c0ff0b6110fe07f90ac887303fc7e5441f81fe43f21f7c0ff1d590fae07f85b2876703fc29e424f81fe093a1ccc0ff1dcd032607f80c8865b03fc34041cd81fe073218dc6850c710a8e06d808f889627d2004c0ff00aa0d52001c0090006023a147cc070b8d07ae1d986e2836f3d3401b86da834f3b6c39f83ea820b0b342d34101945628b41f188ee81ff1304263894481ef2c4c1ed8b328177110c67940a989523f4a044c0a1033d01362ca8593004100964c9896705ee25a2010c5c30b7608e200ec01d12f61144534401d888611144c2401384de09d460e400b80c6002c00983110fa1004e005839900c60c3c18283110026216c40d88cb029a077408280a500c60bcc18f81f903ea163434a879f0e561c9444786fd0e2e1d4478c801d117212ec77e8617036e141c3b080f70a06211200ed01907c6230a009c063062221f2005c06305e6002c3e687bb061e0c143d885050f721c9c30887710f7e3c8c1cc849709221f2c80c87c88017004c1cc806305e60c3c182800b10ea205442b81dd0d160cb430887270ee2007445a90191176125c31c401d8d160cb439387710c220072005c0630732004c182830f077a0bcc082800b0ff6211c3cf83e30e561c9442a87230dfa406478c88530df611b2005c687020a16340318399060a0c3c05283bd05e60c7c0fc81f50c22008400581dd0f3a1cac392872d0dfa1d44012880f097605540db8761051e03dc2e482a30ff100960ee8025009a126444c404d83ba018c179879d0e4e1dc401cc6111e45009603182f30f3a1c9c3b886110d0e0076248863880171a1c08280a500c60bcc18f81f903d607d43d387fd034e21b40e884bb092200943698723036e00e400e846d0f1602ec044808b01521cf438786ed001607ec026810108c2380a054cbd9070a3b22012c6110d0e04142c6831f0e061c743b287511f7217241458837056e4242010c0630732004c18782f32032107c010872b0f3a198a010c0630732004c1879019083e04142c680a505e6198c3ce80ff00c60e64009830f2032107c3088687020a163405282f3063e1e7439683e31022053402f81b7051e02a441f4013820a029403182f3004a006c010801311120c3c182858d0d0e200c275884b03a21e7c0a6872b0e4a1cb437e875100be1844082831f03f207d418d81b707de0a3e1478794886f1ad4805441f83be074440843d78d3a0f2c1e381bd09ba11541ab439987ae018c4498875061e0c4418288151196215c308814d07310fbe2e4908f10750f5e1f083d30f850e9e25383b687331f3440a81d1020a164425f806305e60c7c0fc81f50d161414395872515461d8407b85c90ae20a8c42043398492050202ac05520610cd60b48629060a4212193c3a70736159c32b430983c63ce40cb42f1815e00a2170c22d05bf171411c42db8136025c12342d9a0a636f20f6c1ed0ffd0b5e18a819e85ab14dc8774015802a1462169c0150af90ac600a8334853b00544594075802a01d214ac015210d0a4e00a8f86851b00542eb4287802a3d8a142c01521550a0e00a8ad484c7005432d425d802a39da12cc0152035095e00a902a821f0054087424f802a1dca125c0150c31092600a8ecc848f00547674029802a00a211cc0150a1508862a48fe0841340b4685420783f207d415c8f3c83ab07643cb41b583ba0cba0d9c68b056106be17d84cc835b015c127417f8a3a42ca0bcc5b507dd05be2898f5082a707841cc413780fa06ca061c455211102e61d0823881570c244e940a7839e1e8204ac691012901c63428bee80c7018c3df80a71112018e03184f500e102a60fc81f504ba) (q (ReplayFast.packedGroup 6 0x190432485e880af07d402b80288e67187482d44c5898a10a235fc6f11fde108a347c21b181a1aca346c1711be9104627d84f30aa2104233acc0d043504162ab810486cb1a341be83651a01076e0a981da83bf054c0ef81d71259035e0e380d70449077e0a989a303b7077c0ed4659a04a25a2313c3b30425133651b8a2d091a28fa05bc1dd0f3602da174c2e90e66133217ecde51b6a371c6768d790a260d3207ac0bf07fa0bf2058d095016203d22c4cc3d116e17fc2fd846c8a5b14b447042e583ea1a3a040c08105c90aee15d865888630ab421845418b2a1502243c69d0d7d08b6313822c822f0aec08b4059801a0162220c64d0b110c9e03e832685c3110417040758a4201d2234c469090e19d23b3c00b0d9d1d9603682428ec7028483d45438a86296a0bbc75702ee05d46bb4243806e090a3adc29303391d5e6e78e5d02e636423aac4a9033d1d4604f8046849f081408e824e898b19bc262474f83be41ca2aac10b05071554141474d842e0c323a1c20f05411cf61f083d500c2270226fc4df07c21ce685b88e912460bd447c45a38e1a168a39acf5703d51c764f1897105f6269238dcd3f016a3662370c3c7079219c437047199b3a02d46a1470f839619fc1e5470d86ee0de46a2422b89be0f74115470b87960f242ca83568e0f089412c83ca8e07123c59846fb985a05cc5fc438f805208941c741cd810207320cbc1e5032d1bd6090835906de2eea370c1bd09b51b763208649089d1b5e0b981771bc91aae0f284a91f4912560f284a9033a3cac24a4033806600f467346a5812e026c014468f8c8219242de86f48c47081408e86a48ba7303477583ac8783070c0de819685e329544924225815a0bc20f5c2c5046e08fc37d82250a42171c78f8219187a408c31186e10846386c66f868f0ba63f141e083bd03d60de436e46238d3e43844e6868f09c6111c31142258c921bec32884d504320b0c35541eb8dae07ac11246fb847e08dc29086fb0b8e3c7c10c827b187a10ac12082a50e0e0b0c2328f530e051c260b88dbe8e0f10ac152869f099e067c16187039a72188c26f80250a923ec47b883e1216d1bee10c86490c82194411f80630b7a0b0c169846509b606fc16a86b28df3173453f45418696150237ac3b305a51bc636f868e8dc30484003837306e22f3236fc37906d61b761bb8d508db724a44a982fb11dd0ca617b83288db3269c4f282fb12e51b5e1b6836f1ac11b56090836f06da2f32366c0b5175d1aae4ef868e8d0328b41f088ee8cfb05c46d743f785d60fdc174467b858602322dacc1d0b6e0bac17485b520a519d651e848d1469131633a867b0cfa131225fc4bf201d11e613285d50cea0baa184c6cd0611091e1238479166d0fae1f586ab0d011b3e36a86ce8c53403c31485b6839b01540e6807f00511b3e18786ce8dab03bc36646d18aaa3d62367c0ef06111b3604d809704923cca340c3eb0d011b2e2bb8f0301fd1afe2ed904c8a6f14dc35f8ce306e2336a35fc37306fa368a35ec8ef129612444a944198892111c4db423b883208ea35ac34b08bd1ac61e58639015e0d5a073c68b01cd045608a86b08abf155c2af46b1815e428a155c96513e625a41558a0c8a1724641ef850a85df130c17746ad95ba42f459a45bf8b7e3f242228443136d0a1e04d8097050d028e03b80a2845b08b485845918b22028a355c22d04711a96075824e8b2301f4117856c819327ac52782f514ad02c605880c8804b00942c889a905ea2662311ca410c451a86292902283ef07dc33480208d270fbc11c468f8d1e35ac1b68d4c8d1f0dec1b78ea08d1b341c1b48e208d132b446d646819ef208e21cec07d073919e663683b48bd30cb416a85e88cdb003488046698aca15a41cc44b98972403a067c0cf04dd18e612c83c68927360c0b88dc0890f0d6c24984868c47188c55e82f91615149e3168f2c89c7149c31c84e315e9183630683568c572b0456f82f71675149e29386388a8b133c2a284b28c472904506460d8c560b52191c6490c820c8a0e0c1c10c45158e2ce84d2819f033c3064545852a0cb2239c69d08e50e6e1cd83d98ac6151207bc0f71e2624f41ec8b148ccf23544da83e3136515be2778c4286470c8c2b746639b5605c46fd42e585ca196e7f5826e8cb3177408740f781ee24ea327cbd5098630ca323cc33076918fe289809089b3289426c8a3a8c772c0451d89dd211a2e3231cc9fb145e0bdc5034637837e065a31ac2590799153e24d84cf0c560eca280c5010a9d188e0dd81968547073c1514619837a1e12047c685011d10c60ec84308c2f145c2b0440f8d22103a009c5af00250886346822084c7179c13140bb8d1e02ea219c3a5086518560058028876708141d9461383a21b5a218c43121e504c62258130821f412408740ed8d0a03b2143d049050d142e4c7850a8c1b03440e645f581d2050a2f8c26b05d112560408230848f132424a4059848e105c02c4495872a124c24a8a1c898b131419645e381d603cc01445a39a820dec74740f181e203a4014416d8b460de41b18e7c822f09d408b816c8bbf1c2c0ff43b3823a0eca2b8c2d50ae1038e6f08e8d1d12366c74183fd01c5175e29085c68bab099486e45d3887e171a273cec306d60d7c27345418bc615022e8cdbf07fa38ca243c4871471173e2e7837b06de) (ReplayFast.packedGroup 6 0x66410d81a1005a001c63f852503320c847848bcd172a2ea428981ff0dd61ae40358bb3186608cc090406b800e31fc5d5806b084209e45da402d84e6001c2928f0917ce0dec018811d000e31fc0cc81ef064230446378bf3017a07ec37186eb0d861ae41df8cc702e6402c06e802d18b230cc65643bf8332001c1d4839f199a096c65641cb98da13cc71441c5858a24c20dfc4770fd106860cc8c2f06f62eba0ccc555000e06640df857903422ea45e883bf073e096c5df41a1837e001c0d081c50aaa001c28f867f03960f2c1b1859f17c907160cc85670a2e06fc2aa81c51aea001c28f867f03963d341df8865073e0d8c1a383cb0b16328a2b3c5790aaa159c5fb4579837e3fe40034567833206fc0e28007016a0efc1d4839f182a0b5c65843bfa02e001a0dfc007202e06fc33984db0016001c28f867f039625141e683cb222a0e342998020838b402400341a1873e405a0ccc1990aaa001c19081bf038a2f5c61886cd047e307c3c987390c6e06840ce41998aaa001c28f811d03de19fc0e59009068e06645fc8d7517ae2ebc00683cb184e306c0258f2f09d60efc61244eb866601b46494199864230cc2aa80070a3e04740df81c518da405c5eb86cd175e30645fc8d75073e012c60d81990df61ecc2754555a1e2001a1c4c2b51f621962003c0070da904865d78bb517562efc0b882d0800f1474090836b0dea0e24003454f817a03721d9c6430c960eca1f7c3ef0c15152e20b8ffc823f08941e4411b823e046c3bb45458a8a05d40b98d9e8a8b19f474844e3804a036c271453b83a61cc20e3cd1506f6071a03dc2cd00f511361cf864e840f08e4125846d0cad041628b81048037005c00d41df840e15520edc2a500b505860b085f081a3077c26481da81030344040442783c21d3a20ac54509690fae12c86b0847708ec226405980c60faa00dc01b00b10f1e031875a86e7129c2a743618d3a182c2398578869f0adc01342b5839e07440e988d2841308242d485b0851f0a3c73383631a690a3e1b0837b1a5905de0bb87571b2a05c46ea4231859e07aa0e3ccf506da33ba0a0c54b058a05020dbc0b51b5905062ca83cb037a071c0a083c706960d3c29984f909de271c35f81b709ba135c34d904f2192431c7768d75208207fc34488651abe0dec75b41b78b2a0f1c299834b079606f40e381410a96271c29d870f046208f411f90c905e60a9481783b7090a159c1b9830f084e0a3c31d83e10b3a06da147caef13922d745b6841516d508c62ca84ef0796152c05681c309f613e415a823104e60a3a15ac4ef0b2a0f1c1a7834b0d7e1c3c27f84fb09f20ad42b0cf090489152e2ca83c70a6614fc10d4511934a13b61f088d2872b2bc41f0892886e70f7c1ee8e41125d091e1238394856b0ad42eb4323876a40ba15ac3230c91063e79283870ad9014e102811d149a013c029818e81470dcc78080410326028c15a411382260a6a1b9c27b06e631fc08e820504363fb428e86030aa214cc37a437398fe0474102867f03960dcc0c9866d043610cc81086f48803136c817437398fe048408e82050a22086c37a851d0a661544301800706e610045e444e58ec640ba185cc3704610926224908c83c7083c36841438a421b7209dc1e301de04ec164814303c6002c1858fbf1e76026c12444619df601b435d428580160a1209dc0ef03c6002c1858fbf1e76026c12484610c0e130209cc13b09ca0bd409c892489cb43541f0891e827723b409cc3e121a9028e09d8139014512b62928f08894b14cc1dcc51d1f99037e201817501bd0b5e27686b90dd63f8a0d6c1ad18190a867a684050dca13942a5429f80d61bdc35b876d200a024c17c8560850f147430186930e81069e1438ec70541016e3cc805b0b8203dc25581a708ca277c7088dd31cc2101c73641a780b60c5416b809b00c6025c3cb8f8104ba02242e084c680b7072402d86230435016e3cb879904ee016c18a8f810b8203dc255862d1d8e091414f8c33077216fc2638465034d10762c2902e81ef1e4c07b85250f1d03de2568525062a018c20e819f07823b64122800f094a1e6c18a841d01ed1e6e29283cb04b242842d7805a895b0c547a480a1095a09dc02d83b7186609120d3ce711c2239a40d38d9284df237c4d189811f5a277207bc4ab01ed00a6014820d04dd1a6657783e31251054e0a9832e8393072434c8797062a1474031854d0496195c3ccc4ad0f29072628e83150f32072416b8797095603cc13b8347048a016c61983b9205d072628e85510a66427c0c0806309561a4c31b80ef21a207223ccc4ab014240ba3cbc5850f2b12ac81747938b0a3d5a31bc1c50c6d1a4e3258643087e1a4a3c7c0a101363b623c6c9df1609177e28b85de8f1324941f08ade8f0f170423142d1806e0b44101443d81fa10f47d44785809a0f322f7c5ef1ea913de2ed84f68a23048461485108f03147480e477f9fde19d220ec4ad033d035e0e180d687eb2bcc5448af112520fd44cf41cd80ae10740e6477b9a4618146b2436786ca0d9c68546638ef63f1c331477b9bc2366c0b98e8c8eeb2c8c22989ac8ee7342c0928dbe836f3aec0db8dac86cf0d9c71145f5845e0912083c1070be9151e2238546836f06dc717476985aa0d5a0dbc1b71d6d0d4e2778c6c86a30d4c1a8800d21d517ce2a485f28c93))) (q (ReplayFast.packedGroup 6 0x16147fc827304f208dc1fb82c520460adc1618c7f054a1354038c38909be048403884cf19a101c634080710e360ff438c407191ea23ac47c88f70a9201c228fcc6d033d146e28f90e2879f079c22b8fdc80ff01fc04183ce899f0dec2a241f783ee157c267854d0b65133e28d85bb099d157e11f80628aab03bc0a241f78b0a07da284c0fb0b41026e04d80970575141e0a6866a89cb0294279447f8e0a0f842af447787c20f4c49388d7054e2442214c40107be0f844ee440191c20f7446f43298c4218942b343098a12141a16dc61106510af622b81a483eb08643a6419181de0c220c5c30f01de07040fa4185830a03ac23f80ef09c90616162818501de118a0c2c19100c6064c0c5809705b6100415e8185085219bc26d42bd81de119405082bc8803028420b8f6b04321aca15ec18b0326182420040718e5e1ca43be842b214e01c448941f98aaa17520fac2c3215104fe28b8ef88213042409f40078bb2001a0f6c69503d900fe01f85f083c70af40f140b18cda02c2014c1f9005107360fa81cc86cf147423b42e188560d9a14dc265053502ae05585e50bc20b822aac5e50aa9054e34b8cf30ebe1cb426481528c830f0c3208703164919ae7aa82fb1f12029a334c5bd213a02ac2f282e08ccf26d41f088d48307060c7aa4125824a13ba178c6671f5e0ab417886ac8cb30f74496464f922a0f7448b464d87be2c02324c1e509523caa322c21b075a1aca320c49909222c7231dc5bd05a5047e005811e8b6f16dc06142fd85fa2c541ea893c88eb1a2c23a86008b73171410342a18a2e0a821e4c5b704fd035e31c83c90b5a16bc06b45018c06405c1dc85330a6216cc09b90ce87670ecc2d9447d833e33441e1434d869a276c1ef852c869b0f841ee8915125a0a9c46f42d7884e0cec5044199833234c2111d0d9128907de11190270b7214020ccc1991e0a39bc878836f1cc106660fb82d706de066473041f79c22364c7828e6f1dde39c428b834d06c63924732853303ee154216bcd931c220dbc73080b51cd20b5c63f84ee881b2dbc57882a5208e0ab44e581e30aa2085c79e8265158a09542bc8a2d0bde17145b840a987be253a01ec455015100ce01f8032807700f401d903683db1a443458b8e80df103423e4049809201bc0f6463780763fda318cd0506f638aa157c91907c20aba070c6ef029203847d54623876a0f0a2bec51705a113be675837b1bae0de41b18dd3094a37420f1c00b09de13e40f142578bf20f6412b45438c86192c1964113841a044a25bc54312ee1b021ebc57d1e4902be1e580af07ad114e3488453096d10b60dc842c8c371a6c7b3460d83ba18c2303c6270435106620c87748be300c486145e98136011a2d5c4630b561172227c26303be118a0bfc60302fe060481382868837106c22745b1862a09dc13981d780c60c2402d405f80be075a08dc05f023516a602f87768b43017c82a459f80be3e422c5c05f0d5d15be02f866a8abb1934322832c87d316f42e2825884af14741f48238817f048c05f83fd1fe9088e11186530aba018c12b4223844615bc267455d828619041cc44cf84ae147428d855d047110fe26784d1087d162639b83028abb15741cc40df824a037a2bcc00b05861b3a2b8c0ef1ec915ae2c287348acf0ac47924555862217dc170847889e7299c1f08902874f15a421a41378a4a3c241d384a70d3616141888f81001616f42928207025a12ac09b84d50b56136c12281bd18ce1cec3c343a78b0a0e9a0ffc5171dca07fa25dc61b0c8a3dfa247c00d0e150256223809487df36043848e16800f001c1f74207800e081a067c007019d050e003814288ef001c3494287800e0a1a236c0070ed1073600381cc88d7001c2c440b1800e02c211dc007047511a6003860c889f001c2f44415800e10520fbc00703ed110600386688737001c1cd43d9800e0f6221fc0070ae110e60038440886f001c25d4009800e002202ac00700a90b5600382d4886b001c21a440b800e11b21f6c007089d01de003807687d3001c21f43d1800e10e21ccc00707310cb6003832c830b001c0c285e3031601521dfd0d909610d6e2348fcf06b62d8c5b34395827a1bc20e7c1cf20ad0c8612a8e9483a707440e9892485bf16f416f42fd87c20f4c49a42e982720482166c1e70de508a60f8843683af075c1e841ef869e35ec07841a1858a0c1408e4001859a145c319855706021c7c3908ed70dd208a400081fe824307bc6f281a11bb243c46bc8ced1b6a04846f38f4d0dd61ae40908de71e2a371c6da8517006e21946ee80b500062e9c371873f034237640f78de50a3e0de46f083631bb614cc6e285a11ffe07bc6f281a11bb23fbc7f8840b1bbe0fa41f6848f202e0e7c6f141ef86f633b2090c121046e090417e41a186de33b2090c12119d906663c980b882430484003860302861e02090c3791bc1047603185dd05da426c10785c30b7615aa06ec3d507c22d0a035c06b129e0f4c06e406ba1b23f6487383e107aa1a045a18b7116de40643428b650922183c1ca806b05f628a206ecfd921ce23bc4a0895320321af44a5814f0c1e03744a48457021a0cc4035866f0e561094391846a81bb253c481858d063e3f644a990d912a21a1487388ef00be172c3b087251eaa24a2035cf55072900b60318235013e0ba2003c11d040a) (q (ReplayFast.packedGroup 6 0x86400d851d03ea0cf41f581bb0912251206ec5fd0bf21534005802107b20d340268476815f049c28240ad861e091204fc2190036027a031c0630992002421440638012018c1fd82f30a9a17e42fe80090036156432a8559090a0d241c4800b00420f6402686670936144405689e307a62712026c00b009902b623a911a80c702b403180dd0a9a085c2fc85fd0012086400d851d091206ec19e80e711c200841ea83d91382013602680ae81cf1564242834907120f8446684770cce406446988dd05fe239417d847481bb086400d819906f202a2056c00907f5027e05481250331002610c801b028a027c2fe800b0432006c2a680ad00120e6412b83291fd2098485a4009815a027c2a6821900363c6c05b800903ce251205bc00b009902b604f82190036002c30c90d90f0a251204fc51d0016086400d81810aa2409c83e87810a6618641b3861b001618d44a2407f99f2349c66a825b1a41006e3018781043207dc00d8603087204b4005817f077214d40c084a50a3a02b200dc3b90a62006c2528380803707dc00d86030a3a16b48118311013e402479a807f025a02da04fc51d0c06408c18881f70016006c04f90f1043204dc0bf83c9076e02de1c58944813f14743019023062207dc005801b016e3e041dd8099013e097411a84bf208902de005817e80ff07dc005801b02fe0ec201dc03b1b6d006e301801b077214bc298855d0b65006e1dc86030b660ee430181430a5e13fc0c084fb050e14d4252851d00fe086400d857b1e1a091200dc0b70c3a3c9c240847b0e6611940e181671e72006c07840b7a05e02b67be869b09b616ac0dd84c509723fa413f407f84320ee430181430a5e13fc0c084fb050e14d4252851d015a3df4096869b07da01fc19386e080ff12ec03f8244815b117423281150c6a02b405b40c5853242fa05bc0f1098102a60548be7016d02a605b80c5015203740fb83b681bb02dc63f84ef018a335c0548d3302e603740cc84cb08060d7c696851b0ab2253206ec51d0c063dbc2808011204611c407b813707161362062d0f1016d030613b8d1a816f34ac1b583590332129469640a999ae405c1d4839f1a6e34bc045c25b19f501ae2518088806b2bc401a806b01f200d4035894f03b6156a01ac03516de02a4869803516de1a4405b87290efa02a47e08b5e806b03e40458b6f0b8200d44e580a916be28b44a78b7103461ca4363843c8117272c18c8035145a02dc394872b0e22022c07380c116e102a618c8035145a03144e580a916de02dc394872b0e22037404580c081bb02a45b780b70e521c4439580c513960c645b880e70117253c01a8a2d03a2022c15b80dc81cf272c4a78035145a0744045831101de037655080fb01ce0542054c13b058a253c0548b6908aa1a7401a8a2d03461c9c3b885db0016121c2dd82b1035e2d94194832d0b26037207cc0a921b22da2062c0f903ce031207cc0c508ae04341618146816f00d429d8a2c806b253c0f58af10af2272c07c8b710d1605ac4a780dd00c243e431e84a916de0ab427980a5036a114c05b87290e561c9406c86c70e461c5c044823f006903e625580c581522da201aca2d09562dc40f28087113e1aac2549019158a2b3426b83b716ca0bdc215837f02aa11bc7ad8fd503aa04cc06280f9006a08a2077caf109e60c7c4a781dd014a040c4e585c116de0ab4398872b00b628b407e80ef02a1040e0f18af1057218b400581f90c762b142e0806b032228b417a8e5f0d96383a07ec14b029a418456240ef96de0ab40ec81b1035603f45af830d20d2179c10284f3158a0bd419587250dfa167c330825281cf13944a740c18e521c4439582fb129e077418c808b01822a84272815101fa2d7c83485e704622b12060c72503ba0c6407d84e50b15022e0a6814f158a2d94182833509860c84550406b81de28b41528b6f081a411c15682a90d22272c085894f09e60d6c5b8806b1e7a0a6c12a82ce80d72dc47aa87250dfa1cac36982fb014a078c0ee8319113a227c102820d049a094c10e86610b1e089c1828ac50bde053410f859f02a2179c0608b5f020601ac04581f10d4e1dac354825f09c215d4073406ba1f2053417d8fd100d62da2113cb710bee002c23c8ac50bde095487c8227002a03c404c824486b702942fb81e303ba002c18881f905a62b1417a814d21d21cac39286d30dfa086c102824d04a6087433082450b3e021c7c084851ee90b3e2f78ac483b7076c27282ce83b70a9408590a903b628b2167c2a50ab6272c1568b6f0bba03bc0d08a2d158a053417a813b0463077430881b30b3e1c920edc1a11e8e2b1412a85ef027717045b840ef95e203bc2bc855a81df0c3c4a784f3014a03bc56281dd00160a940c889cb03b60ab45b88b6f027606cc30885dd0e4a3f5c2cf809b02aa2d947b681ea81df0c3c077413b85e60bec17b8a2d158a03be11880ef02760d3c8234231854a156c4e5811d055a2dba0f5c3df16d1038e16785231ff2147a038c2c303d63fe463f82cf0a42002c038856b011a02e4162851504f2408c4ef85b30cc613d41ad8e2d1b561d9475a4071846207ac63f8ff90a2a1cd40f583a11ff231fc2c2823103ee148415282c3058a0adc1398279204608dc1fb84cf0cde01c426b81bb084a137c4e380e280e331fc03844cf8e6a14840fb823103d6) (ReplayFast.packedGroup 6 0x8c2062c0c5042503462308d0281831e241e182fb0aed02a6161800902320244090827f1c2a16bc0b786e31db602a47b781470112010c1b48d9d1cfe14fc87b829d077a449c2a990031d0902a600480911cf20dc40728e8d1d1603542a58e7f06d2022201fc03f0aaa0342045c50f17f501ee045823300f5022e0458cd7047a01ea045c0a919f605f469580b91a6e34442ab8d350b3a101203dc17d1a5602e469b80f71a5e022c699808900f613bc31b8cfa80f705f469580b9011603dc0d28d37015234d42878d2f1a66022431982351a2201ec06041a5876e3d2423e40f78112022c699817d1a5602e469b80f709de06941d18cd7038634d4287859d09a61dbc376820319f5070e0be90091a5506960be8f491a5503de07b80a91a6903de044808b1a6605d40be8d2b017234dc319859d01ee0e8c66b84d30ede1bb46528cfa81ef0f0c07b8b3a811705f4695808b0a1a34ba045c17d1a561c4c66b80b9011634da0bec33f0152173a0b4c5930ad90156161805482971a54309405580aa006c7a486b31e1e19d202ad0fb0af23c3c0d284b300aa3d2421140558662079c25e805506ae1a742d9405586621a0c2bc83c303a6079c3c4800d002e015414281c3029605a415280d902720cbc39586d302fa121487d42398a9a1764305412f889204ba0a9c11902a5059e182816682670be4099423180e20912005c315001502a610c80a8809300c40244153888a054a114c16b09c500b611e802c80bf0c7402f411d857e04720d1c3a700410146004902f083a014409385830afe098c1d6814c80a3002420e805100e21a3a01fc33b084e00fc16b40af815e0f8432c416784da08b40c041158346239a057c64d125d00fe0ee88f2807700fc2e0803b0586118a01fd02f0956293434d85c10b7a171401d84dd09aa06f405781c905f900ee3ca8114806700cc01f803a822b16f42e2821904f63dac81783ab047a01c409683f3022a190c10a82290302154c15b869b02ce170431682fd0b26150c2c8802b21f213f411c82310bbd08e610c8071078a106c35942318b3a04e404841158b7a08f48178219022a0854114c54105f9059e139823d0c3e08d4175400b8016059a08ac00b0229035e00580d6844f002c1eb422580161a920c8c00b0321088e00583e8843f002c2f142078016081a078c00b01e1080600584c483fb002c27b41f58016161a0f8c00b050507be005838e83d7002c38341e3801608920edc00b07d50756005863883a3002c20a41c9801618d2010c00b0041070e0058338802b002c00a4075801601d20ddc00b052906be0058292834f002c12e419b801609620cac00b04950606005823882ff14a430b41738276022207cc0f921f105b647080db11e9022667e800902e608d404881731a7202e46a3859d0a26336401b8be702da0a8437388650bd61db469e857718660e7c3168d430a4a31fc811808919a23f6c26641739a7205cc05c8d4682e7024468985570b3a25e20b6c5130402080c66c41678322016a0afc30f03ca057c24f81671f4e066a0b3c30f033a066c0ac824f034d05561d8839d077505460048486829b014435941478012086a0a1c31d0a1105062ce8ffa827f149418b4135826a384c1bc8cfc82770dec0484135803602441bd8cfc8123024474980b91a71024670b8d450062145c69c813f1b3e04d405a8f4d0122219409d8be6827f12b469c413b824215141cf8e86826b31fc73d836f1a8904ce308831a822b0b4c7c0869b0b71044e22184f281fb099408980e3801607ba026c31103163cdc2d8804c80f304d403c83750b4902e63c9805080df193c1ef83e11555014605c800b0a4601c47ab8c73022a01bc4a2857f0b5e0a7412c863902820d2c02886b480df3fe429183470022003463981151eae038c05c800b00e215fc099901504ea01bc2388021051a15642db869d0856006c26d81bb037a1c2c1a880fd051e256c29e84770e3a2bec29683251f0a0f5454f413380e2051422d823f062d038e11f80e2824f01c410d4115847e0452037c06f075e408c22a8ffc822b01c413f411198fe09fa085c2c902163dbc006804502223d1c0a284c1022a1164111877f0799045633b86710c0d04467b7804500360512085c10b0b8631b2085c2c708b2002c1398f6f0a4a16bc00684c104461dfc31a41038592040c63f8144820711641118c7f09822f9c7b7839f091d01461e5805106a6130207ec2bf0e8503e633380db078503be004847281cf0d941708e2e81bb16cc10940af8b8e192c321846c80c71e44300404d832a064c13f400f80160b7a004c0090036147402685510a66108a004c04d01ba018c00d80af05fe07dc0078217001208640e4818121e2277c21c8c7f1efe066433182ed05550376031851d01b902be031851d015e0376321804d0c960fb2057c01b00c6442410c80af0332013400485be815f006c0319109009a00241784063809a1e02007c063001e006c7a58422813f18741c84063809a14cc1c1404d8a9a002c010806304fa09dc2208ed50bfa17e41ec85bb0b8231fc0fb80090036147404f804d069219b426f8f2f02d9027e005902f128a19e41d883eb019a04443b1406380c615340fb80090432006c250809f0a32145c005802103fa110437380af0eda039c06e813e81cf17f42fc854d001600841ec85bb042e)))) (q (q (ReplayFast.packedGroup 6 0x3ac08c80bb011e297c4838061001641c4394877d00a2028427980ad089610c42078a6b148e03648368a6d1866128c1db408f80c20f8404740d9856e41b477a80cd04aa0bdc2b981b2811f0764075890b055a13cc7f288e7011e2414307848d01da0bdc47e86ab1201023e18781a91eda03640c2808f02be23ea063c07501d6018448589ef14fa077453183db14ca40640638a708017002c53a40b1816229da05dc0bb016103ae03083dd00c20f840758907120218f407890d9007903c647384f304920a9c47d81a10a0e0332075c5c1015f2434053c3e100c3018453d807514e61704057804d0175018605389ed061e03ec05389ed01d6260c48481dd09e6018453c82ad089603c407980cd0c220bdc076860d091a1734537815f149103ce3558a6081e303ac4c1806109e629e422582ad1212077415b86f91491018627980eb130624240788a490342033417b8061011103c607589830d162424074c4491f09029e48480f31eaa1cac36987290d8e0bec48481dd01d2029c53c40eb81e215e407589ec81e303c45248909058203ca078c11314f203c42794113a1b203ee48480f387be29ca078c5470af227b2075ca7901d313cc7aa87270ee224240ee80830266151c5378a51066a2922053c07514f6242486c898309e6036c05381ab025d038e7f284f2813b0794254809d078d033652883e111f9031e04184f2815f1704005c0af001502ee00583e314f2260c5308a59055a3ecc4f6815309e50136058804d09e6110c06389ed14b202ec3ac877d081e29240fc8f4314a1031e1f1800a809b0b0c02640b1801602c41f18a7a8017242c058890d022623fc00588e7018e23ec15b866911fa3d0c279400b91fe13cc22180c711f60adc00540c783c217341548a7e81630f7c48588ff016200f41568451085e13ca058c3df120202c447380a1031502c61ef890b11fe0bec27984431e8102be1f18a78814702040b3865a81070bec24c847480df04ac092405787c6254a016c27b043600b402b8944805b061c0c68437043e03cc075802d00de3afc817807508d60912037c1e30106047c0e6870a80af12a417e404187120a94020805703da0cbc39486c700de0f8438e8f85156101be01e88f9039e246a02bcb0907c224ca020c389054a01041fa80570e3a2c1c0478a8e80af0f8427681c5011e243a020c38903da0cbc17d87290d021d14204402d895a064c0518041027a09c410c866d005a34e433d807509bd01060048193046a086c02b907b02c2064c83d80c70cda010406580cd0866028c0d686c909a20dcc058806f224a118a02bc21b0146026402084ad01d2015c359406fa12a010415d821280c705c42c4838480ab04c409b806301f601541618f0f0efe40d40784063858640bc057806300a204dc09880c503220534154806f01c617dc00486b31a72086c26f81ad0b8a099c0ef819b071a058c0f7414d818a052e00485ce826f006400b800d018a002435980570586051a098c945018a03ec0988219072904c6787812d80121a3a093c075029903ee00480c5079e0b0c34740c598fe14941618111028a130418b85af00ea11744a2822303920d2c89383ca80fb01f43bc40c3989209fa00ed03b18ae3eb400e40ab80ea16ca025c04b017a07cc2754063818a2e2c1ef8960809f013c109403d818610a403a88e511a600f4055806311ba23340a781830f15030e21488d901f6018c46e83e507ce030c46d40fb91c6234c03188dd007a233407d88e500ea237c46c80bb08861d643a48f43024e234446d8337119e0adc334412780ea237c01e88cd088602ec3af872d1e862344183906d119d03ee01e88cd11a60bec03188dd071211d4055c06311ba00f4466848b0922237c03a88e480c710a433388e120320f4c46b403d88520c3c33380a111b2234c03a81e5095219247b688e5033a027446888dd00c6056c246803d05b607d448c40638156234407d88d311b6199c050806311ba0c3c7b64063891a018c3a940ab815610a207dc40111a60bdc46880ab8d56199a04fc3e31349021e0048f2480fb0f9c3a3874b082501d603a865100ea161434d84db037a0bf42c085c1222a0b940934075825a027c03a869b0b7a171403e8643010e0af405581d505f902ae16a81db07a1021e0968643013e43e425583c30b820c4424280750d36199c87a8131010e03ec055909b042a417a07dc78916721a5487c866701b6131c54c80fb083206fa043c78901b617142de82ad08961cc43488a7f0e561c9415181bf0b92199436986fd036206ac196817b0336021c241821d0b2e094482f8a4482630f0c06d8789027204c459c893f06ba052a096c09f0d36442426d81bd062217042e28657032a16ac39d82fc813f17047c581bd05fe129c09b80750d360c442de85c50cae3e0410381550e7616aa03ac075062204b203ac09f0d36127426d81bd03723c9c3298075072e0bf204fc69b093a136c0dc81bd1e4e027c18880758c3a195c2de80750b0a2f742ca82d50799034e2a5841701a611740bc843e82fb084c0a3416f86f60d8c75840f7816e165a072c22702c9035615b830c818b0f841ee895c80fb031403e84af0b6210cc01d90be80fb01f4253849d018b2f54328848280fb0354253849d0956192c219807d149a3c2c1cd84f9018a051a06ac4a70076129c24e865517aa) (q (ReplayFast.packedGroup 6 0x1cc08d85a9056a153a00ac27b001209e41bd8215003210ac001c2c3033e0e2401881fb0dd61ae43718091054a02d400a8eff174e000c01e806900ce1b5c6c381710286038200cc517006207ec373876d0dd21c840048091001e36bc6c786331dbe185c6d38d8b18660b2c180860506c605d46d48da5039635f200ac00f06f602d46e6875d1cb1003e139800f017209dc00f804d0332003c03d8009043609d40a2806f0a4a00640158561001600f4052820504aa0874040824d002a1bfc37e84f904221c44392803905ce189c34181b5134e0a444c3402b801e002410d802b0086016c04c8ed08057003c292824500560c5a00cc00f04ea149400f807b009a066403781450012086c102805300323c2413580e5048a028c10e821104720d84341803f009d014e0078009009a3c941c382750a4a007c03d819900de051410d8205052e03bc20f81f1007e1a0c027821d048a3af40c7404f801600f4052824d04de1bf4392832f013d013613b8275001e12b4122801f00f600c40fd86e90e42002410d852500520c5c316802b0102005427c83b302ee00e41658301027500e61a080c2805718b4007852500f600c40fd86eb0d72002410d826505320a5c0f88c330aa615942a1817703fe365c1818e6a8053091407b8028803f09d400f802b04ee003c004821b028a149401c804d1e12003c292800904360b8c00a80ab0a1501360078525003100e60078525007201d418b4039801e002410d82970a4a07c414c820d04ca099c0a280390086089403e805a807314941228c330aca15a4196869f0a860edc1a1402b84ee09d40078525003e0c5c03a80c508c9007e0078009043609d401c8f250b8609dc00f834f04d605947848245014608441b081450699007e0078009007209dc2e18387043609d400c8267041a03bc01582250782091461983928033030c00f80191e120c2c122402b8072002413b81450b8609d42e085eb04360a041068299052e03bc0f881e9009a043c01581fb0dd21c54159822b061100e613a800f0012086c256824501ee09dc014c245086a068c1738569041e3dfc00f80c2801f09cc0074023806a0f8436d400f84ee00240a380230052003c2f4814702d6099c106805b044a0194121853680530eb427340238b5e003c01c80230bae008c00785e904ea051c0298077012e00a40f2804f04d6057421b8614809f07942d780c3019e05641d9804e8053003c01c802304ea014c03b8097032217a40a385af0a1601e4014861502ba08b4108878d030101e600c80dc80ef09d40078191048a02040cb846480a709d400785e9028e099c132820d035e08940cb824518660c8a011c00f007209d4011805104821d54235402384ea170c00785ff0bf606442f4814700ee0eb403c8235012e028425f8083035207941cd808504d6008c0298614810b16bc06180cf01ae41aa041c275028e003c2f485fb0b8601dc1d6819100f2025c0fe845e80f309d42f485fb0b8601dc1d682450382020407b8197086a18a43644077852e069c0f880970be9018602880750bad01760938050801f09dc007404d80ee17d200ac21302ce0064061400f8012003c322401384d6004c07b8344801f002400782750b5e051c00a82650272273200ac20f04ca09d400a875100c2016a007c04d00ba051c79c84c1041e003c03c82cd205d01e63a8805b045e0264042405d84ea051c02682cd04ca017402d902f00a2018604c86470489017613a8751048e12d409c80a8809b09d40a3820f04ca013411b82351866011c02d822f001e0ed4311805d04520ba2026c04d04ea051c14b82650b5e01e402d806100ea0b94241807d83d201da030c5d7048a0264030407984ea09943a880618272017607c8120809b051c107804d01ee068a026c275028e083c01082990bfe0f6420585c3041a099c13285af048a013402d809903d60bf2026c0090ea20bf401085ff07b2102c2e185c1016e05a40e881bb0c8240bc026807880b70a640d34059867e1aca003c1e70d3a116c16085c3085a041c04383870186001c02c404d80ea1a74243846880730c4c0eb400b801629641f088fe80170174075800b00b6013403084f3007202c403e8083019207e45238907055210ec394877d0129020e02e80eb001600e4058831100c200242a4809080730174075800b00b6013403e89eb120e07741618f5505f61c9c3b8803909e6020c24c813314da033419a8305148e0aa472e403980ba03ac005805b009a018403e89eb1eaa1c9c3b882fb090a00e4066862d09e612c419a8547148d01f62bc805b80ba016c07580bb1301017602e805b01d626142bc80c680bb13cc02e805b00c201f422383e10be600f43c185790e5a045203ec4f3088e0aa4279805d01d6018403e84b70af2152405389e680fb0a94279805d00b60184047803d0a92029c4b1815f12fe123406c897d0b9601f411040a78d2a3d5417d80a6811f0a94279805d0af2023a053c7290e4e1df43b885ed0cbe0c6a047c0a711ce3d543938771026603f4066405d80ea02ba02dc061011e016c03a83e11219016e07581190176241c030800b20e21c9438b87290efa023c0588311055a0144279844b0862103c5358a47056e41b402d8ef500f6033406489eb04aa017472f8e0f05ba145c0bf408f81d6046405d808f001603b407189ea81db) (ReplayFast.packedGroup 6 0x243228027045605ca019c075006500e606280158006005400481450436116401acc0d005500567b280350622000c0048275028e06b400a86b2806f0eb40154035862200ce00181e702120b342d9817c800701c410c8002801f003c01a894d07c61b6a000c00101cd00c600081348057000410440238002128200fc00109f900760008db88037000471740198002341a00bc0011afd00460008e24801f253408080350d32390424b805680170004673837d1b7500160008d0d1c6a0df471840038002001416280030586002c23284a917ce13f2005c001058a000c002800b09fa12b40cf8f4918da19ec006c4f1013a192400b8f7e80170b1418780038002000c25684fc80070004281800109fa000413d8d7504f209cc16182b7042a001421582a5067e3dbc0468525026a003403a85b3204608241aa8245077a002c10e802300060044242844d001e143c020859d06f6036c0688cd280230004318801106f6339c1fe8d08802300042e8400f800236046858dbf1c0e38340258e26800b09ec00c8005001e15c416282a50022028433340118ae200f418780ad0a2a087424280110eaa09bc00e8cbf013d00462b88666801f000416182c5002208f400780052081003e000801f1c26003c00d401f8e1a006c03a89de803700f41f0871c80230b0c13c8011000a006600090408023091410e800b056e0b1415285a30006003e03a8428800b00041bb87728007000418f803d00061b6438e83ef0926166c2c68fad1e3226a44c387010c5e17342b74003807a25a47d689708003000c000800f000a002410d81ad09cd0016000800f028e06b4001801b0d65000e0008003001e08f408840038012000410d800f035a0174000821b002200140018d5706be0ddc6ad40058d6631fc00240158a4a1194350845d0d8a04341004005800a0004007827f0bd608cc6ba81fb0dca1a8c373876d0006169c28b814119c611fc68c4003800607dc000821b001e06b402e80028023003c0d64003800600440008147042e1bc2008c00f0002006c0a38011000731fc001801506f600040a28019001e007c13f402180121bc200fc03d001208f41bc81b6803301bc0918198802b0dec001800906f237f2001c0030002006c0a3800f035a169a001c0030002003c00d8147002306b435940058002003c7b7800d0a4a09fc18885c70d8a113c20840038002003c00d8147000a06b4147800302460004007814717ce0e7c0d690bf0a4a004408185bb007a075439e40119ede003429283b30d8a113c1094005895a00045f383b71ede004428b801b028e001400c85ff0bf60f6401085390a7e08ec00a828e8033000400780050a2e051c0d68001001e006c13f828f06221a8400ac95b017e05ba002c001001e006c0a381ad00070d8c1bd8df28003000c000800500e208641b68d72800b0dbc001c00300e200046a9821906f63a9a000c27b000600040028219003100160008005000600cc86086e70eda086413c8d51011216745298d4b002a00ec0448015001e134c060862b1a9e06241774015874a134c6a7400186de086400186df0006007c00a837b1d42000c002803321821b8c76b82c3058a08d40078e570122393464b81051d363a7423285b500ea1b14114812900023a9200fc23d00090056001821906f637b2002c0050006086400a80198032101c61483ff0de20864162836d1ade359c069805880330db467a401586de001600a800319b633bc0078d1f04f202240b8803321821bac361854f0432354410a8d0f0a56336c0b886e50d461b9c3b686eb0d721b8c3778517084218fc0a080b3000a01a402f820a802b0064001803321821bac13c8219038e1ae41bd801501210066001821906f6368a001c4ad04f6000c004801900e235cc13c808919c6003c69284671a322bf42be8d61089a00240388d7315fa338c07f86e90e421bac35c80370a2e0224162801e803309ec00180710032339413c8513011233dc0b8802b1ae22f9c1cf82d11ac500ae28980710006006467282790112003c67b817120960fe437586b9058a055c12280f51ac635a461985ad05b21a8200cc27b0056006401b803104f2000c1fc8513001e21941bb8231089a357a018c00f04f200c413d8019006e01c400183f90dca1a8c373876d0dd61b0c37181490a260224161859d10ca3bc45f38141006a15dc2748553073e1a14118808d19e201fc24a81710a9e3d140b680e9141500c613d802b803200dc13c800307f21ba439086eb0d72144c04482c519a2007e00f82cb006e0b14038809300ca3dfc2a985270d89007e00783010c5a18cc350877a8033000c00c827b1aea022c5f3839f19b9006613c800307f21b9c3b680890ac63382001c27900620dec0fd86eb0d72000c03880091b62024413d8e01002b05c45d3400384f60dec0048279012200540018019006207ec3738517053e1bac35c800f06f200240488e4f1bfa1084036844d1d6d006600483791b59000e13d800904f20dec048803103f61bac3618015003208541bc8002803336b46d7827b01be35f200ac00904f20dec0488215002a09ec28b803103f6006437586b900122f9c4328ba7073e1a3200cc517006207ec373876d0dd61b0c37180090586003c6c78d8917e235f405e8be701c20e7c14582891b4e0ccc77d8edf0092197434385990c5e))) (q (q (ReplayFast.packedGroup 3 0x9dc5f3811d08e2008c0358024803b004c0038003085209f4011401584360eb400040138012000c10d8037002605cc001821b00a21704003811d041a08ac04d845f048a3bd46198029003e3d24022802d1975004e001821b006e045c003c009000e042c00f400780aa09f4003400f843606b40004007800600540048027000e01447b285ff04fe11641f881730bf610ac2e087670436003c1158029023a004c25683bf0039009e01c8003002a09fc2d78009028a1d9c10d8061006600ec2e2845d0c8a009c133820d089e00f40b9803f0c2a1d44817403f813204e201ec245008e08bc0fa403b8066000c00a87670072) (ReplayFast.packedGroup 2 0x4b2000c013000e000c007801d0012044410d84650002005429f90f704d20ef4004805108ca001401889df003600642568c7f224e002c017801700c60042007c0030012008c13a800e8047001c0098464803b0024003801308ca1bc2009c01d002600242e080070006086c0008173001e1bc400a85d304ce)) (q (ReplayFast.packedGroup 1 0x31cc0064009801200ac0048003043609d40d6400b8012000c10d800102a200d2002c021000a001c001801f042e118c06a82af02950016001800102a2) (ReplayFast.packedGroup 0 0x5000201d40038003095a002c0048111027e3d240228c6d0196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22976 : (runProg 6 (evenMask 217) (s22976,get4 s22976 0) p22976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h68 h84 h86 h88 h90 h104 h106 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4148 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5136,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2147,Z6127,Z2147,Z2147⟩,⟨(R u122 Z3110 122),Z7170,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4594 u38 38) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R Z5591 u106 106),Z1341,Z1341⟩,⟨Z2345,Z6483,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z7702,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5747 u96 96) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3540⟩,⟨⟨Z696,(R Z4962 u87 87),Z696,Z696⟩,⟨(R Z1892 u38 38),(R Z5863 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2797 86),(R Z6914 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4326 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5167,Z1038,Z1038⟩,⟨Z2236,(R Z6194 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z7260 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4668 u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1392,(R (R Z5635 u106 106) u120 120),Z1392,Z1392⟩,⟨Z2382,Z6563,Z2382,Z2382⟩,⟨Z3317,Z7760,Z3317,Z3317⟩⟩,⟨⟨Z577,(R Z4844 u72 72),Z577,Z577⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5799 u38 38) u106 106) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6810 u68 68),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3602⟩,⟨⟨Z723,(R Z5007 u96 96),Z723,Z723⟩,⟨Z1956,Z5935,Z1956,Z1956⟩,⟨Z2912,Z6996,Z2912,Z2912⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4458 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5192,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u36 Z2253 36),Z6270,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u122 Z3208 122),Z7349,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z420 1),Z4716,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1430,(R (R Z5677 u38 38) u120 120),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6674,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨(R Z613 u68 68),(R (R Z4876 u72 72) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1737 u38 38),(R Z5818 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,(R Z6834 u68 68),Z2645,Z2645⟩,Z3701⟩,⟨⟨(R u79 Z747 79),(R Z5033 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R Z5999 u68 68),Z2015,Z2015⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z7051 u82 82),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,(R (R Z4016 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4524 u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1260 u26 26),(R (R (R Z5478 u38 38) u87 87) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2291 u106 106),Z6407,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3238 63),Z7647,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4748 u72 72) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1471,(R (R Z5723 u38 38) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z6727 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3467⟩,⟨⟨(R u79 Z656 79),(R (R Z4901 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5841 u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2733 113),(R Z6860 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩,⟨⟨(R u15 Z768 15),(R Z5054 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6062,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3057 127),Z7123,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4088 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4164 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5144 u96 96),Z935,Z935⟩,⟨(R Z2162 u58 58),Z6150,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3116,(R Z7191 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z249,(R (R Z4610 u38 38) u120 120),Z249,Z249⟩,⟨Z1355,(R (R Z5601 u96 96) u106 106),Z1355,Z1355⟩,⟨Z2351,Z6535,Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z7718,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1533 90),(R (R Z5751 u96 96) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2538 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3555⟩,⟨⟨Z706,(R Z4982 u38 38),Z706,Z706⟩,⟨Z1897,Z5868,Z1897,Z1897⟩,⟨Z2806,Z6929,Z2806,Z2806⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4350 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z5173 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2241,(R Z6210 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7279 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4680,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,Z5645,Z1401,Z1401⟩,⟨Z2389,Z6610,Z2389,Z2389⟩,⟨Z3324,Z7770,Z3324,Z3324⟩⟩,⟨⟨Z582,(R (R (R Z4852 u72 72) u96 96) u106 106),Z582,Z582⟩,⟨(R Z1628 u24 24),(R Z5803 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6818 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩,⟨⟨(R u15 Z730 15),(R Z5011 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1967,(R Z5954 u68 68),Z1967,Z1967⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7024,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z3939 u38 38)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4472 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R (R Z5440 u87 87) u120 120),Z1142,Z1142⟩,⟨(R u36 Z2257 36),Z6286,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u122 Z3214 122),Z7429,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4724 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1440 84),Z5693,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,Z6691,Z2454,Z2454⟩,Z3437⟩,⟨⟨(R Z617 u68 68),(R (R Z4883 u72 72) u106 106),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1763 u106 106),Z5823,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u36 Z2664 36),(R Z6839 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3719⟩,⟨⟨(R u79 Z752 79),(R Z5038 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),(R Z6014 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z7077,Z3018,Z3018⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4530 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1265 90),(R (R Z5492 u87 87) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6430,Z2300,Z2300⟩,⟨(R u63 Z3244 63),Z7662,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4756 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1494,(R Z5727 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z6733 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3493⟩,⟨⟨(R u79 Z660 79),(R Z4910 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1828 36),(R (R Z5847 u106 106) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),(R Z6872 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5091 u87 87) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2107,Z6078,Z2107,Z2107⟩,⟨Z3068,Z7131,Z3068,Z3068⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4174,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z953 84),(R Z5157 u38 38),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2209,Z6158,Z2209,Z2209⟩,⟨(R u63 Z3128 63),(R Z7233 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4636,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1363,(R Z5607 u96 96),Z1363,Z1363⟩,⟨Z2358,Z6547,Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z7727,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4830 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5791 u38 38),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2544 49),(R Z6781 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z714,(R Z4988 u120 120),Z714,Z714⟩,⟨Z1906,Z5879,Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6971,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4362 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u87 87),Z5178,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2245,(R Z6226 u82 82),Z2245,Z2245⟩,⟨Z3192,(R Z7285 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4696,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5651 u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6622,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3328,Z7791,Z3328,Z3328⟩⟩,⟨⟨Z588,(R (R Z4857 u72 72) u96 96),Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5810 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6824 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3635⟩,⟨⟨(R u15 Z735 15),(R Z5024 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1971 u104 104),(R Z5966 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2952 113),Z7034,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4490,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5451 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,Z6326,Z2261,Z2261⟩,⟨(R u122 Z3220 122),Z7567,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4739 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1454,Z5704,Z1454,Z1454⟩,⟨Z2493,(R Z6713 u68 68),Z2493,Z2493⟩,Z3454⟩,⟨⟨(R u15 Z630 15),(R (R Z4887 u72 72) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1812 u100 100),(R Z5829 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6845 u68 68),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3739⟩,⟨⟨(R u15 Z760 15),Z5043,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6022 u68 68),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u63 Z3031 63),Z7109,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4538 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1317 90),(R Z5501 u87 87),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2326,Z6439,Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z7680,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4763 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1499,(R (R (R Z5735 u96 96) u106 106) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6740 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3500⟩,⟨⟨Z688,(R Z4918 u120 120),Z688,Z688⟩,⟨(R u36 Z1832 36),(R (R Z5851 u106 106) u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2764,(R Z6879 u68 68),Z2764,Z2764⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5115,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),Z6089,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3094 u58 58),Z7141,(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5162 u38 38) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2218,(R Z6174 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R Z7251 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4654 u106 106),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1382,(R Z5623 u38 38),Z1382,Z1382⟩,⟨Z2367,Z6555,Z2367,Z2367⟩,⟨(R u127 Z3291 127),Z7738,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,(R Z4836 u72 72),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5795 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6790 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3591⟩,⟨⟨Z719,Z5001,Z719,Z719⟩,⟨Z1920,Z5907,Z1920,Z1920⟩,⟨(R u40 Z2862 40),Z6986,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4428 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1110 86),Z5186,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2249,Z6250,Z2249,Z2249⟩,⟨(R Z3200 u58 58),Z7321,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z406,Z4706,Z406,Z406⟩,⟨(R u90 Z1423 90),(R Z5659 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6659,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z7835,Z3378,Z3378⟩⟩,⟨⟨Z595,(R (R Z4870 u38 38) u72 72),Z595,Z595⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5814 u38 38) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6829 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),(R Z5028 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1975,(R Z5991 u68 68),Z1975,Z1975⟩,⟨(R u122 Z2992 122),(R Z7047 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4506,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1248,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1248,Z1248⟩,⟨Z2278,Z6338,Z2278,Z2278⟩,⟨(R u63 Z3232 63),Z7627,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R (R Z4744 u72 72) u106 106),Z459,Z459⟩,⟨Z1465,(R (R (R Z5718 u38 38) u96 96) u106 106),Z1465,Z1465⟩,⟨Z2503,(R Z6720 u68 68),Z2503,Z2503⟩,Z3462⟩,⟨⟨(R u79 Z645 79),(R Z4896 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5837,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2719 49),(R Z6852 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3760⟩,⟨⟨(R u15 Z764 15),Z5049,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2039 40),Z6038,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3049 127),Z7118,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4546 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5506 u87 87) u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2338,Z6474,Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7693,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4767 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,(R Z5739 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3522⟩,⟨⟨Z692,(R (R Z4955 u87 87) u96 96),Z692,Z692⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5856,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6890,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5129 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,(R Z6102 u82 82),Z2140,Z2140⟩,⟨(R u122 Z3099 122),Z7161,(R u122 Z3099 122),(R u122 Z3099 122)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5139 u38 38) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2149,Z6130,Z2149,Z2149⟩,⟨(R u122 Z3111 122),(R Z7175 u82 82),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4596 u38 38) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z5597,Z1343,Z1343⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨Z3264,Z7707,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5748 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3542⟩,⟨⟨Z697,(R (R Z4963 u87 87) u120 120),Z697,Z697⟩,⟨(R Z1893 u38 38),Z5864,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2798 86),(R Z6915 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4328 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z5168,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2237,(R Z6195 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7262 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4670 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1393,(R Z5636 u106 106),Z1393,Z1393⟩,⟨Z2383,Z6570,Z2383,Z2383⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4848 u72 72),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5800 u38 38) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6814 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R Z5008 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1957,Z5939,Z1957,Z1957⟩,⟨(R u49 Z2927 49),Z6998,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1122 86),(R (R Z5432 u87 87) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2254,Z6274,Z2254,Z2254⟩,⟨(R u122 Z3209 122),Z7351,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z423 1),Z4718,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5678 u38 38),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6679,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨Z614,(R Z4877 u72 72),Z614,Z614⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5820 u106 106) u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2647,(R Z6835 u68 68),Z2647,Z2647⟩,Z3706⟩,⟨⟨(R u79 Z748 79),Z5034,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R Z6007 u68 68),Z2016,Z2016⟩,⟨(R u122 (R u90 Z3006 90) 122),Z7057,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4526 u96 96) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1261,(R (R Z5479 u38 38) u87 87),Z1261,Z1261⟩,⟨(R (R Z2292 u100 100) u106 106),Z6410,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3239 63),Z7649,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4749 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R (R Z5724 u38 38) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2512 49),(R Z6728 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3488⟩,⟨⟨(R u79 Z657 79),(R Z4906 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5843 u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2738 113),(R Z6861 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩,⟨⟨(R u79 Z785 79),(R Z5055 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z2050 40),Z6063,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3061 127),Z7124,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4166,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R Z5145 u96 96) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2189,Z6151,Z2189,Z2189⟩,⟨Z3122,(R Z7216 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z258,(R (R Z4612 u38 38) u120 120),Z258,Z258⟩,⟨Z1356,(R Z5603 u96 96),Z1356,Z1356⟩,⟨Z2352,Z6538,Z2352,Z2352⟩,⟨(R u63 Z3268 63),Z7719,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4811 u72 72) u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1534 86),(R Z5752 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2540 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3557⟩,⟨⟨Z708,Z4983,Z708,Z708⟩,⟨Z1899,(R Z5869 u120 120),Z1899,Z1899⟩,⟨(R u63 Z2814 63),Z6943,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4354 u87 87),Z35,Z35⟩,⟨(R u86 Z1057 86),(R Z5174 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2242,(R Z6214 u82 82),Z2242,Z2242⟩,⟨Z3175,(R Z7280 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),(R Z4682 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z5647 u120 120),Z1404,Z1404⟩,⟨Z2390,Z6611,Z2390,Z2390⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩,⟨⟨Z585,(R (R Z4854 u72 72) u96 96),Z585,Z585⟩,⟨Z1629,(R (R Z5804 u38 38) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6819 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u15 Z731 15),(R Z5021 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1968,(R Z5958 u68 68),Z1968,Z1968⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7027,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4478 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,(R Z5441 u87 87),Z1145,Z1145⟩,⟨Z2258,Z6310,Z2258,Z2258⟩,⟨(R u122 Z3215 122),Z7441,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4726 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z5694,Z1447,Z1447⟩,⟨(R u40 Z2465 40),Z6694,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3446⟩,⟨⟨Z618,(R (R Z4884 u72 72) u106 106),Z618,Z618⟩,⟨Z1808,(R Z5825 u120 120),Z1808,Z1808⟩,⟨(R Z2669 u20 20),(R Z6840 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3733⟩,⟨⟨(R u79 Z754 79),(R (R Z5039 u106 106) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R Z6015 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z7096,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4532 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),(R Z5495 u87 87),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,Z6431,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z7665,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4757 u72 72) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1495,(R Z5730 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2521 49),(R Z6736 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3495⟩,⟨⟨Z671,(R Z4912 u38 38),Z671,Z671⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5848 u106 106),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2745 113),(R Z6875 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨Z811,(R Z5098 u87 87),Z811,Z811⟩,⟨Z2108,Z6082,Z2108,Z2108⟩,⟨Z3071,Z7133,Z3071,Z3071⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4176,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),(R (R Z5158 u38 38) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2212,Z6159,Z2212,Z2212⟩,⟨(R u63 Z3137 63),(R Z7243 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4638 u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R (R Z5618 u38 38) u106 106),Z1364,Z1364⟩,⟨Z2360,Z6550,Z2360,Z2360⟩,⟨(R u63 Z3272 63),Z7730,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4831 u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1545 90),(R Z5792 u38 38),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2545 49),(R Z6782 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z715,(R Z4991 u96 96),Z715,Z715⟩,⟨Z1907,Z5883,Z1907,Z1907⟩,⟨(R u127 Z2846 127),Z6977,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4366 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5179,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2246,Z6234,Z2246,Z2246⟩,⟨Z3197,(R Z7287 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u40 Z357 40),(R Z4697 u120 120),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5654 u38 38) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2399 u106 106),Z6654,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3352,Z7794,Z3352,Z3352⟩⟩,⟨⟨Z589,(R (R Z4858 u72 72) u96 96),Z589,Z589⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5811 u38 38) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6825 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3639⟩,⟨⟨(R u15 Z737 15),(R Z5025 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1972 u104 104),(R Z5970 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7041 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5452 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2262 36),Z6330,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u122 Z3221 122),Z7585,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4740 u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1455,(R Z5706 u120 120),Z1455,Z1455⟩,⟨Z2499,(R (R Z6714 u68 68) u82 82),Z2499,Z2499⟩,Z3456⟩,⟨⟨(R u15 Z632 15),(R (R Z4888 u72 72) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1813 u100 100),Z5830,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6846 u68 68),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u15 Z761 15),Z5045,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6023 u68 68),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3036 63),Z7113,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4540 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5503 u87 87) u120 120),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2327,Z6442,Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z7688,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4764 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1500,(R (R Z5736 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6744 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3506⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨(R u36 Z1833 36),Z5853,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2775 u22 22),(R Z6881 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),Z6090,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3095 u58 58),Z7142,(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5163 u38 38),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2223,(R Z6182 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3152 127),(R Z7252 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4660 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1388,(R Z5624 u38 38),Z1388,Z1388⟩,⟨Z2376,Z6558,Z2376,Z2376⟩,⟨(R u127 Z3293 127),Z7745,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z567,(R Z4837 u72 72),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5796 u38 38) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6806 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3594⟩,⟨⟨Z720,(R (R Z5003 u38 38) u96 96),Z720,Z720⟩,⟨Z1922,Z5911,Z1922,Z1922⟩,⟨Z2870,Z6987,Z2870,Z2870⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1112 86),(R Z5187 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u36 Z2250 36),Z6254,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3201,Z7332,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),(R Z4710 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1424 90),(R (R Z5660 u96 96) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6662,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,Z7846,Z3380,Z3380⟩⟩,⟨⟨Z604,(R (R Z4872 u38 38) u72 72),Z604,Z604⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5815 u38 38) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6830 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668⟩,⟨⟨(R u79 Z743 79),(R Z5029 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1976 u104 104),(R Z5994 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z7048 u82 82),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨Z146,Z4510,Z146,Z146⟩,⟨(R Z1256 u26 26),(R (R Z5462 u87 87) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2287,Z6339,Z2287,Z2287⟩,⟨(R u63 Z3233 63),Z7638,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z472,(R Z4745 u72 72),Z472,Z472⟩,⟨Z1467,(R (R Z5719 u38 38) u96 96),Z1467,Z1467⟩,⟨(R Z2504 u104 104),(R Z6721 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3463⟩,⟨⟨(R u79 Z646 79),(R (R Z4898 u72 72) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1821 36),(R Z5838 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),(R Z6853 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3762⟩,⟨⟨(R u15 Z765 15),Z5050,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2040 40),Z6042,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),Z7119,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4548 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5507 u87 87) u120 120),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2342,Z6475,Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z7694,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4800 u72 72) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R (R Z5740 u96 96) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3524⟩,⟨⟨Z693,(R (R Z4959 u87 87) u106 106),Z693,Z693⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5857 u120 120),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6896,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3859⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5131 u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2141,Z6106,Z2141,Z2141⟩,⟨(R u122 Z3100 122),Z7163,(R u122 Z3100 122),(R u122 Z3100 122)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4158,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5140 u96 96),Z917,Z917⟩,⟨Z2151,Z6138,Z2151,Z2151⟩,⟨(R u122 Z3112 122),(R Z7177 u82 82),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z244,(R Z4600 u38 38),Z244,Z244⟩,⟨Z1344,(R (R Z5599 u38 38) u96 96),Z1344,Z1344⟩,⟨Z2348,Z6514,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z7708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4808 u72 72) u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5749 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2536 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3543⟩,⟨⟨Z702,(R Z4964 u87 87),Z702,Z702⟩,⟨(R Z1894 u38 38),Z5865,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2799 86),Z6921,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4334 u38 38) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),(R Z5169 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2238,(R Z6198 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z7267 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4674,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,Z5638,Z1394,Z1394⟩,⟨Z2384,Z6590,Z2384,Z2384⟩,⟨Z3321,Z7763,Z3321,Z3321⟩⟩,⟨⟨Z580,(R (R (R Z4850 u38 38) u72 72) u96 96),Z580,Z580⟩,⟨Z1619,(R (R Z5801 u38 38) u106 106),Z1619,Z1619⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6815 u68 68),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R (R Z5009 u96 96) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1959,Z5943,Z1959,Z1959⟩,⟨(R u49 Z2930 49),Z7006,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5434 u38 38) u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2255,Z6278,Z2255,Z2255⟩,⟨(R u122 Z3210 122),Z7412,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4720,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5690 u106 106) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6682,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨(R Z615 u68 68),(R Z4879 u72 72),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1761 u100 100),(R Z5821 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2655 36),(R Z6836 u68 68),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3710⟩,⟨⟨(R u79 Z749 79),Z5035,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2022,(R Z6010 u68 68),Z2022,Z2022⟩,⟨(R u122 (R u90 Z3009 90) 122),Z7064,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩,(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z4527 u96 96) u106 106),Z194,Z194⟩,⟨(R u90 Z1262 90),(R Z5486 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6411,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u63 Z3241 63),Z7655,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4750 u72 72),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,(R (R Z5725 u96 96) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6729 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u79 Z658 79),Z4908,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1826 36),(R (R Z5844 u106 106) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2739 113),(R Z6870 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩,⟨⟨(R u79 Z788 79),Z5056,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z7125,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4096 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z951 84),(R Z5146 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2191,Z6154,Z2191,Z2191⟩,⟨Z3124,(R Z7224 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z268 u22 22),(R Z4616 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1357,(R Z5604 u96 96),Z1357,Z1357⟩,⟨Z2354,Z6539,Z2354,Z2354⟩,⟨(R u63 Z3269 63),Z7723,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4812 u72 72) u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1536,(R (R Z5789 u38 38) u106 106),Z1536,Z1536⟩,⟨Z2541,(R (R Z6762 u68 68) u82 82),Z2541,Z2541⟩,Z3559⟩,⟨⟨Z710,Z4986,Z710,Z710⟩,⟨Z1900,(R Z5870 u120 120),Z1900,Z1900⟩,⟨(R u63 Z2815 63),Z6960,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),(R (R Z5175 u106 106) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2243,(R Z6218 u82 82),Z2243,Z2243⟩,⟨Z3177,(R Z7283 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4688,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,Z5648,Z1413,Z1413⟩,⟨Z2394,Z6618,Z2394,Z2394⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩,⟨⟨Z586,(R (R Z4855 u72 72) u96 96),Z586,Z586⟩,⟨(R Z1630 u24 24),(R Z5805 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6820 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3619⟩,⟨⟨(R u15 Z732 15),(R (R Z5022 u38 38) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1969,(R Z5959 u68 68),Z1969,Z1969⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7028,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4482,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1150 u24 24),(R (R Z5447 u87 87) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u36 Z2259 36),Z6311,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u122 Z3216 122),Z7450,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R Z5699 u120 120),Z1452,Z1452⟩,⟨Z2477,Z6702,Z2477,Z2477⟩,Z3451⟩,⟨⟨(R u15 Z621 15),(R (R Z4885 u72 72) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z5826,Z1809,Z1809⟩,⟨(R u84 Z2682 84),(R Z6843 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3735⟩,⟨⟨(R u79 Z757 79),(R Z5040 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),(R Z6018 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),Z7104,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4534 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),(R Z5499 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,Z6434,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7678,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z496,(R (R Z4759 u38 38) u72 72),Z496,Z496⟩,⟨Z1496,(R Z5731 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R Z6737 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨Z682,Z4913,Z682,Z682⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5849 u106 106),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2750,(R Z6876 u68 68),Z2750,Z2750⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5099 u87 87) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,Z6083,Z2109,Z2109⟩,⟨(R Z3092 u58 58),Z7134,(R Z3092 u58 58),(R Z3092 u58 58)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4178 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5159 u38 38),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2214,Z6162,Z2214,Z2214⟩,⟨(R u63 Z3139 63),(R Z7244 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4644,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R Z5619 u38 38),Z1366,Z1366⟩,⟨Z2361,Z6551,Z2361,Z2361⟩,⟨(R u63 Z3273 63),Z7736,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4834 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),(R (R Z5793 u38 38) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2547 49),(R Z6783 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3585⟩,⟨⟨Z717,(R Z4993 u38 38),Z717,Z717⟩,⟨Z1911,Z5891,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6978,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5183,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u36 Z2247 36),Z6242,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3198 u58 58),(R Z7290 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4698 u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5655 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2400 u106 106),Z6655,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3372,Z7808,Z3372,Z3372⟩⟩,⟨⟨Z590,(R (R Z4868 u38 38) u72 72),Z590,Z590⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5812 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6826 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3641⟩,⟨⟨(R u15 Z739 15),(R (R Z5026 u38 38) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1973 u104 104),(R Z5986 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7042 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4498,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2274,Z6331,Z2274,Z2274⟩,⟨(R u122 Z3222 122),Z7586,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4742 u38 38) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1456,Z5707,Z1456,Z1456⟩,⟨(R Z2501 u104 104),(R Z6718 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),(R Z4889 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1814 u100 100),Z5831,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6850 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3758⟩,⟨⟨(R u15 Z762 15),Z5047,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6030,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3037 63),Z7114,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4542 u96 96) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5504 u87 87),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7691,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4765 u72 72) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1503,(R (R Z5737 u96 96) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6745 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3517⟩,⟨⟨Z690,Z4920,Z690,Z690⟩,⟨(R u36 Z1834 36),(R Z5854 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6884 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5125,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2137,Z6091,Z2137,Z2137⟩,⟨Z3096,Z7149,Z3096,Z3096⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4318 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5164 u38 38),Z1023,Z1023⟩,⟨Z2224,(R Z6186 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3153 127),(R Z7253 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z291,(R (R Z4661 u106 106) u120 120),Z291,Z291⟩,⟨Z1389,Z5626,Z1389,Z1389⟩,⟨Z2377,Z6559,Z2377,Z2377⟩,⟨(R u127 Z3296 127),Z7756,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z573,(R (R Z4838 u72 72) u96 96),Z573,Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5797 u38 38) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6807 u68 68),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3595⟩,⟨⟨Z721,(R Z5004 u96 96),Z721,Z721⟩,⟨Z1923,Z5915,Z1923,Z1923⟩,⟨(R u40 Z2871 40),Z6988,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4444 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5189,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u36 Z2251 36),Z6258,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3202 u58 58),Z7343,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4712 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1428 84),(R Z5661 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6663,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨Z607,(R (R (R Z4873 u38 38) u72 72) u120 120),Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5816 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6831 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3670⟩,⟨⟨(R u79 Z744 79),Z5030,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R Z5995 u68 68),Z1977,Z1977⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z7049 u82 82),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z4518 u38 38) u96 96),Z152,Z152⟩,⟨(R Z1257 u26 26),(R (R Z5463 u87 87) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6342,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3235 63),Z7639,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4746 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1468,(R (R Z5721 u38 38) u96 96),Z1468,Z1468⟩,⟨(R Z2505 u104 104),(R Z6723 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3464⟩,⟨⟨(R u79 Z647 79),(R Z4899 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1822 36),(R Z5839 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6854 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3763⟩,⟨⟨(R u15 Z766 15),(R Z5051 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6050,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3051 127),Z7120,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4550 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5508 u87 87),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2343,Z6476,Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7700,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4801 u72 72) u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5744 u96 96) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536⟩,⟨⟨Z694,(R Z4960 u87 87),Z694,Z694⟩,⟨(R u36 Z1838 36),Z5858,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u86 Z2788 86),Z6898,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3860⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5134,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨(R u122 Z3108 122),Z7164,(R u122 Z3108 122),(R u122 Z3108 122)⟩,(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4162 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,(R (R Z5141 u96 96) u106 106),Z934,Z934⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨(R u122 Z3113 122),(R Z7185 u82 82),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z247,(R Z4606 u38 38),Z247,Z247⟩,⟨Z1349,(R Z5600 u96 96),Z1349,Z1349⟩,⟨Z2349,Z6519,Z2349,Z2349⟩,⟨(R u63 Z3266 63),Z7709,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4809 u72 72) u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1532 90),(R (R Z5750 u96 96) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553⟩,⟨⟨Z704,(R Z4980 u96 96),Z704,Z704⟩,⟨(R Z1896 u38 38),(R Z5866 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2800 u120 120),Z6928,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4342 u87 87) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z5170,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2240,(R Z6202 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7269 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4678,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1400,Z5643,Z1400,Z1400⟩,⟨Z2388,Z6591,Z2388,Z2388⟩,⟨Z3323,Z7766,Z3323,Z3323⟩⟩,⟨⟨Z581,(R (R Z4851 u72 72) u96 96),Z581,Z581⟩,⟨(R Z1627 u24 24),(R Z5802 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6816 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5010 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1960,Z5947,Z1960,Z1960⟩,⟨(R u49 Z2932 49),Z7013,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4470 u96 96),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1141,(R Z5439 u87 87),Z1141,Z1141⟩,⟨(R u36 Z2256 36),Z6282,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3213,Z7423,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z434 65),(R Z4722 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1436 90),(R Z5692 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6690,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨(R Z616 u68 68),(R (R Z4880 u72 72) u120 120),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5822 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2661 36),(R Z6837 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3716⟩,⟨⟨(R u79 Z751 79),(R Z5036 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z6011 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z7071,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4528 u96 96) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1264 90),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7657,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z486,(R (R Z4753 u72 72) u87 87),Z486,Z486⟩,⟨Z1491,(R Z5726 u96 96),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3491⟩,⟨⟨(R u79 Z659 79),Z4909,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1827 36),(R Z5846 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2743 113),(R Z6871 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩,⟨⟨(R u79 Z791 79),(R Z5089 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z7126,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R Z5147 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2197,Z6155,Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R Z7227 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4618 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1361,(R (R Z5605 u96 96) u120 120),Z1361,Z1361⟩,⟨Z2355,Z6546,Z2355,Z2355⟩,⟨(R u63 Z3270 63),Z7724,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4827 u72 72) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5790 u38 38),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2542 49),(R Z6769 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3561⟩,⟨⟨Z712,Z4987,Z712,Z712⟩,⟨Z1901,(R Z5872 u120 120),Z1901,Z1901⟩,⟨(R u63 Z2821 63),Z6968,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4358 u87 87) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),(R Z5177 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u36 Z2244 36),(R Z6222 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3186,(R Z7284 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z344 79),Z4690,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5650 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2396 u106 106),Z6619,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3327,Z7788,Z3327,Z3327⟩⟩,⟨⟨Z587,(R (R (R Z4856 u72 72) u96 96) u120 120),Z587,Z587⟩,⟨(R Z1631 u24 24),(R Z5806 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6821 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R u15 Z734 15),(R Z5023 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1970,(R (R Z5962 u68 68) u82 82),Z1970,Z1970⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7031,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4486 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),(R Z5450 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u36 Z2260 36),Z6318,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3219,Z7480,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1453,Z5700,Z1453,Z1453⟩,⟨Z2492,Z6703,Z2492,Z2492⟩,Z3452⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,Z5827,Z1810,Z1810⟩,⟨(R u84 Z2688 84),(R Z6844 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3738⟩,⟨⟨(R u15 Z759 15),Z5042,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z6019 u68 68),Z2029,Z2029⟩,⟨(R u63 Z3030 63),Z7107,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4536 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R (R Z5500 u87 87) u120 120),Z1287,Z1287⟩,⟨Z2321,Z6438,Z2321,Z2321⟩,⟨(R u127 Z3249 127),Z7679,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4761 u72 72) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1497,(R (R Z5734 u96 96) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6738 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨Z683,Z4916,Z683,Z683⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5850 u106 106) u120 120),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2753,(R Z6878 u68 68),Z2753,Z2753⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5100 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),Z6086,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3093 u58 58),Z7135,(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4182,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5161 u38 38),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2217,(R Z6170 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R Z7245 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4652 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1381,(R Z5621 u38 38),Z1381,Z1381⟩,⟨Z2364,Z6554,Z2364,Z2364⟩,⟨(R u63 Z3274 63),Z7737,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4835 u72 72) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R Z5794 u38 38),Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z6788 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨Z718,Z5000,Z718,Z718⟩,⟨Z1912,Z5903,Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),Z6980,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4426 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5184 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2248,Z6246,Z2248,Z2248⟩,⟨(R Z3199 u58 58),Z7296,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4699 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5656 u96 96) u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2401,Z6658,Z2401,Z2401⟩,⟨Z3375,Z7809,Z3375,Z3375⟩⟩,⟨⟨Z591,(R (R (R Z4869 u38 38) u72 72) u106 106),Z591,Z591⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5813 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6827 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),(R Z5027 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1974 u104 104),(R Z5990 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7043 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4502 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,(R (R Z5460 u87 87) u96 96),Z1247,Z1247⟩,⟨Z2275,Z6334,Z2275,Z2275⟩,⟨Z3227,Z7594,Z3227,Z3227⟩⟩,⟨⟨Z455,(R Z4743 u72 72),Z455,Z455⟩,⟨Z1464,(R (R Z5717 u38 38) u96 96),Z1464,Z1464⟩,⟨(R Z2502 u104 104),(R Z6719 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3460⟩,⟨⟨Z643,(R Z4894 u72 72),Z643,Z643⟩,⟨(R Z1815 u100 100),(R Z5832 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6851 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩,⟨⟨(R u15 Z763 15),(R Z5048 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2038 40),(R Z6034 u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3045 127),Z7115,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4544 u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5505 u87 87),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2330,Z6455,Z2330,Z2330⟩,⟨(R u127 Z3254 127),Z7692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R Z4766 u72 72),Z512,Z512⟩,⟨Z1504,(R Z5738 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R Z6746 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3521⟩,⟨⟨Z691,(R Z4953 u87 87),Z691,Z691⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5855,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6889,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2138,Z6094,Z2138,Z2138⟩,⟨(R Z3097 u58 58),Z7159,(R Z3097 u58 58),(R Z3097 u58 58)⟩,(R Z4130 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4322 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,Z5166,Z1037,Z1037⟩,⟨Z2230,(R Z6190 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7254 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4663 u106 106) u120 120),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1390,(R Z5629 u120 120),Z1390,Z1390⟩,⟨Z2378,Z6562,Z2378,Z2378⟩,⟨(R (R Z3316 u96 96) u120 120),Z7757,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z576,(R (R Z4840 u38 38) u72 72),Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5798 u38 38) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6808 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3598⟩,⟨⟨Z722,(R (R Z5005 u96 96) u106 106),Z722,Z722⟩,⟨Z1955,Z5931,Z1955,Z1955⟩,⟨(R Z2881 u24 24),Z6989,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5191 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2252,Z6262,Z2252,Z2252⟩,⟨(R Z3203 u58 58),Z7345,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4714,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1429 84),(R Z5676 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6666,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨(R Z612 u68 68),(R (R Z4874 u38 38) u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1712,(R Z5817 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z6833 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u79 Z745 79),Z5031,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1978 40),(R Z5998 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 Z3002 122),(R Z7050 u82 82),(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R (R Z4014 u38 38) u72 72)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4520 u38 38) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1259 u26 26),(R (R Z5477 u38 38) u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6403,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u63 Z3237 63),Z7641,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4747 u72 72),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1470,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z6726 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),(R Z4900 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5840 u106 106) u120 120),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2732 113),(R Z6858 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3764⟩,⟨⟨(R u15 Z767 15),Z5052,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6054,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z3056 127),Z7122,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4086 u38 38)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4552 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5587 u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2344,Z6482,Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7701,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5745 u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3539⟩,⟨⟨Z695,(R Z4961 u87 87),Z695,Z695⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u86 Z2789 86),(R Z6912 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3861⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5135 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u122 Z3109 122),Z7165,(R u122 Z3109 122),(R u122 Z3109 122)⟩,(R Z4147 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22976 ok22976)
