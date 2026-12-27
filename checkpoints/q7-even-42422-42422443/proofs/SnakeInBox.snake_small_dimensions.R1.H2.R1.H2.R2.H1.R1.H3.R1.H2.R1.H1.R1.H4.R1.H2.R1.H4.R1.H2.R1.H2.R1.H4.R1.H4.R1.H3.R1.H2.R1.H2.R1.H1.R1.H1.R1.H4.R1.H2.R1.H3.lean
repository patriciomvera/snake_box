import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s19366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756683907872915472) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 119860592590926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103972048137830297584173080) (lf 1044957723861254236) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3293453)) (node (node (lf 1206973497100812292) (lf 7516618776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524279119897) (lf 74773166129160) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890896033) (lf 7674647256766074994708) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 5838675991) (lf 8043708243428550230044) (lf 5838675991) (lf 5838675991)) (node (lf 13222035588) (lf 1004418175557320724) (lf 13222035588) (lf 13222035588)) (node (lf 16577896691) (lf 9002947954557074407474) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 1564815) (lf 1008908577555300404) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 122610042732604) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 9003002015344788996178) (lf 16846315739) (lf 16846315739)) (lf 107214598537270))) (node (node (node (lf 873778601320824964) (lf 864770298930003984) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 92487031319406406334308386) (lf 123159932829786) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825608357357895706) (lf 8560036922513145774088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359007)) (node (node (lf 9346855575561) (lf 14630469656) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665770) (lf 972852292678778888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16242229442) (lf 990873288056471572) (lf 16242229442) (lf 16242229442)) (lf 3490135)) (node (node (lf 84628054252200188107194376) (lf 783718701655769128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12175328519691862294538) (lf 936839988334166054) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 112434676543674628493180980) (lf 7969939296925250109496) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107214866432024)) (node (node (lf 12953329809) (lf 1008919572671742004) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056095482002) (lf 1044942872669577284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1007711) (lf 14362894422))) (node (node (node (lf 4764803079) (lf 8265105194513416765456) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286613) (lf 8265123242996786741326) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 7969939270536971042824) (lf 68725718605853) (lf 68725718605853)) (lf 3162419)) (node (node (lf 1204243) (lf 1117012562409111576) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 107758515421196) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 8117540251321749930004) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 51129505521677) (lf 11275206696) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535523139655) (lf 134155384815658) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781975) (lf 1098997064119550012) (lf 16577781975) (lf 16577781975)) (lf 1008913529384468508)) (node (node (lf 127005875364007) (lf 7896134305132256542774) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610133) (lf 1004418179181199434) (lf 64327403610133) (lf 64327403610133)) (lf 1827007) (lf 136352529055828))) (node (node (node (lf 9740061028098951421958) (lf 92362466721816) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 9076653868811560468630) (lf 8265123247394833252438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 118753161871372) (lf 778319) (lf 778319)) (lf 3408193)) (node (node (lf 46731190542357) (lf 819740899725983772) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231119008) (lf 134148203995148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 909828284765110314) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 221207) (lf 123156980039726) (lf 221207) (lf 221207)) (node (lf 8781650092566125265038) (lf 936849883938816056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956283577) (lf 9003002007648207601732) (lf 141303956283577) (lf 141303956283577)) (lf 13086916660)) (node (node (lf 11342766217) (lf 117660629778496) (lf 11342766217) (lf 11342766217)) (node (lf 8191327264458147414166) (lf 1044949469739343952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371) (lf 756683904919994384)))) (node (node (node (node (lf 155659) (lf 8264925050528321617936) (lf 155659) (lf 155659)) (node (lf 4362461201) (lf 13825441870) (lf 4362461201) (lf 4362461201)) (node (lf 15034163414) (lf 1099005867393450088) (lf 15034163414) (lf 15034163414)) (lf 3277077)) (node (node (lf 3154255887) (lf 12214255640) (lf 3154255887) (lf 3154255887)) (node (lf 66524279021593) (lf 1004393985495842824) (lf 66524279021593) (lf 66524279021593)) (node (lf 9445746397716005191840) (lf 7453313349478921994260) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342667)) (node (node (lf 14429642899) (lf 1116978477548601372) (lf 14429642899) (lf 14429642899)) (node (lf 12027736546106338197510) (lf 1004423673115541524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880275) (lf 936849882932019256) (lf 16577880275) (lf 16577880275)) (lf 3539327)) (node (node (lf 2214830097) (lf 1008911876090232884) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 891820484734795844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68727732084829) (lf 981891933633462330))) (node (node (node (lf 4630585349) (lf 113259361976336) (lf 4630585349) (lf 4630585349)) (node (lf 133602945163411) (lf 136354475212896) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 7674674271766769500168) (lf 120410684874907) (lf 120410684874907)) (lf 3522847)) (node (node (lf 1140957193) (lf 1015832) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688242) (lf 1044957718224109576) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892455) (lf 7748515297854340235284) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 85232590957988797898440714) (lf 92366493351976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14027415749) (lf 1044957720237375526) (lf 14027415749) (lf 14027415749)) (node (lf 2007282) (lf 9003002001051137835064) (lf 2007282) (lf 2007282)) (lf 13086916632)) (node (node (lf 352291) (lf 8322187316) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 909835982755938374) (lf 48933972369429) (lf 48933972369429)) (lf 2105595) (lf 16644595832))) (node (node (node (lf 9597689991) (lf 1008885488885170192) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950966136882) (lf 1117005965608026190) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718556701) (lf 81367887151116) (lf 68725718556701) (lf 68725718556701)) (lf 3359031)) (node (node (lf 5570256915) (lf 136347495825432) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 111057050353676) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 909818389160345638) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 51131384569869) (lf 819750793317351470) (lf 51131384569869) (lf 51131384569869)) (node (lf 43435743043599) (lf 1004410480989077554) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 9002902928456405270596) (lf 66528440393833) (lf 66528440393833)) (lf 878301994572759086)) (node (node (lf 1384489) (lf 864793390553235514) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 1004423676739420234) (lf 64327135043605) (lf 64327135043605)) (lf 8658067569) (lf 117660831318102))) (node (node (node (lf 756683911430455428) (lf 1116985074618007576) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772813337) (lf 1008923972597448790) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 1098993765584617484) (lf 1827023) (lf 1827023)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 105563585773596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 909834881834975274) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 778263) (lf 1008901980485746734) (lf 778263) (lf 778263)) (node (lf 53331750412305) (lf 1004421476508172344) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303956185273) (lf 9002956972751445442630) (lf 141303956185273) (lf 141303956185273)) (lf 13087146036)) (node (node (lf 128104447402121) (lf 136352327729216) (lf 128104447402121) (lf 128104447402121)) (node (lf 1777753) (lf 1004421478253002834) (lf 1777753) (lf 1777753)) (lf 3293443) (lf 79170474541072)))) (node (node (node (node (lf 1138821) (lf 864770297587728400) (lf 1138821) (lf 1138821)) (node (lf 7583834153) (lf 917588) (lf 7583834153) (lf 7583834153)) (node (lf 16644833497) (lf 6789068426640514777096) (lf 16644833497) (lf 16644833497)) (lf 3424537)) (node (node (lf 5301985295) (lf 102260219002904) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184553) (lf 122604673794056) (lf 136902151184553) (lf 136902151184553)) (node (lf 876645) (lf 8117396136133673811988) (lf 876645) (lf 876645)) (lf 3244369)) (node (node (lf 31337759285257) (lf 981870488190664732) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575865442498) (lf 1099000914557960212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224480056519836713138) (lf 1044936275599523896) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087408144)) (node (node (lf 4362346521) (lf 688180) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 936856481008582724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 14020102025499227619388) (lf 107214866972730))) (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (node (lf 133053122240658) (lf 16644014200) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029609626) (lf 972852292208787464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411)) (node (node (lf 114908697059465) (lf 113258019799064) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738222026781) (lf 122605478772748) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 9002902902068126203924) (lf 7047274535) (lf 7047274535)) (lf 3539291)) (node (node (lf 14698127515) (lf 9150404808059149271080) (lf 14698127515) (lf 14698127515)) (node (lf 1663173) (lf 14965768234) (lf 1663173) (lf 1663173)) (node (lf 8121147447) (lf 972886377069330492) (lf 8121147447) (lf 8121147447)) (lf 136352529055768)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 64327135158341) (lf 990900776048754758) (lf 64327135158341) (lf 64327135158341)) (lf 2105535) (lf 981897981551394894))) (node (node (node (lf 13355835527) (lf 783712100156669976) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 1117010363385823316) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 1098959680723648524) (lf 123709890977949) (lf 123709890977949)) (lf 3359035)) (node (node (lf 12013707411) (lf 783712102706954268) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 115455096930316) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 8560118003799113007142) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342691)) (node (node (lf 121506840682645) (lf 9150404811357684154414) (lf 121506840682645) (lf 121506840682645)) (node (lf 114912858300615) (lf 1004418177570586674) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926621024345) (lf 7969930296323065118788) (lf 70926621024345) (lf 70926621024345)) (lf 981891932828155950)) (node (node (lf 31338833174537) (lf 123157785346106) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106488855) (lf 1098989367538212938) (lf 48934106488855) (lf 48934106488855)) (lf 8658034785) (lf 1117012567442522202))) (node (node (node (lf 2885787659) (lf 1116988373152940056) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 119855089844314) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555800609) (lf 747678906030800916) (lf 53332555800609) (lf 53332555800609)) (lf 3293509)) (node (node (lf 85771907383428) (lf 113260167282716) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 1004410478975811604) (lf 1663171) (lf 1663171)) (node (lf 7584161873) (lf 1098997064119549994) (lf 7584161873) (lf 7584161873)) (lf 3219847)) (node (node (lf 1319055) (lf 12214255668) (lf 1319055) (lf 1319055)) (node (lf 1513262256791076880) (lf 107758515421244) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9445854497302812229816) (lf 9002956974950468698186) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 13087719478)) (node (node (lf 1044936279962468488) (lf 105560633147456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 66526963769431) (lf 1098993765584617535) (lf 66526963769431) (lf 66526963769431)) (lf 3211529) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (node (lf 11216124835161132302352) (lf 123159664394326) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51133398212635) (lf 7748299118475156291592) (lf 51133398212635) (lf 51133398212635)) (lf 3391773)) (node (node (lf 11745222795) (lf 1116998268757737496) (lf 11745222795) (lf 11745222795)) (node (lf 136352328261800) (lf 909801897895477256) (lf 136352328261800) (lf 136352328261800)) (node (lf 106994141370981130044981282) (lf 891794094777925652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227987)) (node (node (lf 84626873552489231146975240) (lf 85770229383196) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489704943750) (lf 882796792805621798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528305913909) (lf 8117450199120411656248) (lf 66528305913909) (lf 66528305913909)) (lf 107212048400400)) (node (node (lf 6510092321) (lf 917556) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 972885278027612228) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1056891) (lf 1116999922857476160))) (node (node (node (lf 13221666949) (lf 7896134284241535614992) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 8043744299713359953998) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 9002893888271801679880) (lf 68725987057755) (lf 68725987057755)) (lf 3178801)) (node (node (lf 114358941237384) (lf 136347495596056) (lf 114358941237384) (lf 114358941237384)) (node (lf 68723570860061) (lf 122607492284428) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 9002947938064399990804) (lf 15638257831) (lf 15638257831)) (lf 3342685)) (node (node (lf 14698111115) (lf 864783494948585512) (lf 14698111115) (lf 14698111115)) (node (lf 1810641) (lf 120952655151146) (lf 1810641) (lf 1810641)) (node (lf 16712130775) (lf 1044949469739221052) (lf 16712130775) (lf 16712130775)) (lf 878304192388087836)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672078421) (lf 1098987168514957382) (lf 64327672078421) (lf 64327672078421)) (lf 2023663) (lf 117660831105108))) (node (node (node (lf 13745036271623) (lf 1008892084880637976) (lf 13745036271623) (lf 13745036271623)) (node (lf 7010591510958326464662) (lf 123152819290196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 101159096745996) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 14161436819) (lf 10469408796) (lf 14161436819) (lf 14161436819)) (node (lf 106115624272032) (lf 120952655151116) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638249640) (lf 8560172046994641551398) (lf 15638249640) (lf 15638249640)) (lf 3342697)) (node (node (lf 120956816408724) (lf 8265006131814288850990) (lf 120956816408724) (lf 120956816408724)) (node (lf 131405532684431) (lf 122607895019576) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554793) (lf 9002956971651933814852) (lf 136905775554793) (lf 136905775554793)) (lf 107214866432052)) (node (node (lf 7046897705) (lf 9150566947541339553850) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748167) (lf 972891875097378896) (lf 119311441748167) (lf 119311441748167)) (lf 8657838145) (lf 136352529055856))) (node (node (node (lf 5033517067) (lf 5637570584) (lf 5033517067) (lf 5033517067)) (node (lf 35737953542169) (lf 122608700391487) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 81367887331348) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227975)) (node (node (lf 85771907383428) (lf 123155772080156) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459212463387459588) (lf 1004413777510744084) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852679219) (lf 1098976173398392882) (lf 7852679219) (lf 7852679219)) (lf 3441021)) (node (node (lf 1269903) (lf 1116992771199516724) (lf 1269903) (lf 1269903)) (node (lf 14027448465) (lf 122609103093820) (lf 14027448465) (lf 14027448465)) (node (lf 8389615707) (lf 9002956978249003581520) (lf 8389615707) (lf 8389615707)) (lf 981891933365026870)) (node (node (lf 3154468903) (lf 1008911877969543232) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1044953867785855064) (lf 53332287332377) (lf 53332287332377)) (lf 3326217) (lf 756683905725431824))))) (node (node (node (node (node (lf 90117) (lf 756683909751963664) (lf 90117) (lf 90117)) (node (lf 4362461225) (lf 123159127523406) (lf 4362461225) (lf 4362461225)) (node (lf 12691900403601495457816) (lf 1098999263142862940) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3326221)) (node (node (lf 1206980094170578948) (lf 136347495333912) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737953443865) (lf 122604673400840) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622460577) (lf 828743699323617300) (lf 123709622460577) (lf 123709622460577)) (lf 3244363)) (node (node (lf 5838659603) (lf 981870486714220572) (lf 5838659603) (lf 5838659603)) (node (lf 47834057990151) (lf 972858889748545556) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846332147) (lf 9003001997752602951730) (lf 16846332147) (lf 16846332147)) (lf 3408255)) (node (node (lf 1826959) (lf 102262903357492) (lf 1826959) (lf 1826959)) (node (lf 50033618231379) (lf 127558314950716) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315707) (lf 9003002018643323879512) (lf 16846315707) (lf 16846315707)) (lf 13087752250))) (node (node (node (lf 1089541) (lf 8265006115321614434320) (lf 1089541) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 136354072559706) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 909801896485928968) (lf 121510733439179) (lf 121510733439179)) (lf 3408159)) (node (node (lf 1140973581) (lf 15033171992) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 1004421473286946824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1044916484390223892) (lf 7852597349) (lf 7852597349)) (lf 3211609)) (node (node (lf 3959660571) (lf 819747494782468136) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 1004418176765280294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16645005554) (lf 8117513249515194957880) (lf 16645005554) (lf 16645005554)) (lf 107215269134360)) (node (node (lf 15100813457) (lf 119852807913524) (lf 15100813457) (lf 15100813457)) (node (lf 51133264076883) (lf 1044957722250641476) (lf 51133264076883) (lf 51133264076883)) (lf 974959) (lf 14631329882))) (node (node (node (lf 2617368583) (lf 963849492611383312) (lf 2617368583) (lf 2617368583)) (node (lf 64325524332597) (lf 9150593980134220103758) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057749) (lf 9002956938666584981512) (lf 68725987057749) (lf 68725987057749)) (lf 3326259)) (node (node (lf 1812111379) (lf 119855089664024) (lf 1812111379) (lf 1812111379)) (node (lf 11658900736126696718364) (lf 122608700391436) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15503777959) (lf 9002983966861419020308) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 33537050976269) (lf 136350717116456) (lf 33537050976269) (lf 33537050976269)) (node (lf 61028331806795) (lf 1004403883919212594) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781943) (lf 1044956066809086012) (lf 16577781943) (lf 16577781943)) (lf 1116999920441557020)) (node (node (lf 1035923583082487942) (lf 1116992771199991862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045637) (lf 972888576562495562) (lf 64327672045637) (lf 64327672045637)) (lf 9445859000902036996286) (lf 13087244372))) (node (node (node (lf 9740061028098951421956) (lf 819747494782369816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1515577) (lf 9150566962934502342742) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 945863679390810124) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 29138736029701) (lf 7084387479601361141788) (lf 29138736029701) (lf 29138736029701)) (node (lf 1597507) (lf 134155384815628) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 972878680487821354) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 221199) (lf 11677859886) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1004417078461595704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641238745) (lf 7969903275824812474438) (lf 136905641238745) (lf 136905641238745)) (lf 117660831105076)) (node (node (lf 15637749927) (lf 119859653066816) (lf 15637749927) (lf 15637749927)) (node (lf 9076798002144061571222) (lf 1044957723055947856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075) (lf 79168327057424)))) (node (node (node (node (lf 286739) (lf 783705507516235792) (lf 286739) (lf 286739)) (node (lf 7583834159) (lf 14362001492) (lf 7583834159) (lf 7583834159)) (node (lf 136354476007638) (lf 74770817318920) (lf 136354476007638) (lf 136354476007638)) (lf 3326229)) (node (node (lf 5301739535) (lf 100063074762776) (lf 5301739535) (lf 5301739535)) (node (lf 106115288719529) (lf 122604673646600) (lf 106115288719529) (lf 106115288719529)) (node (lf 9445746397716005126304) (lf 7674674278363839266836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490127)) (node (node (lf 12282159239) (lf 85770229153820) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504384708614) (lf 1044916484390510612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 945857082320977976) (lf 16846315731) (lf 16846315731)) (lf 1597475)) (node (node (lf 4362346525) (lf 105560632983604) (lf 4362346525) (lf 4362346525)) (node (lf 102157552558725185994768402) (lf 1004411581708681284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 70926889558109) (lf 1008913531397734458))) (node (node (node (lf 1409392645) (lf 9664364560) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 15033401440) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 7969822176946659196936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407)) (node (node (lf 44531361882121) (lf 963883575726948376) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998078618) (lf 1098953083654496264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449944167) (lf 7969876226739257507860) (lf 7449944167) (lf 7449944167)) (lf 3391835)) (node (node (lf 10537361555) (lf 7084369471799921393704) (lf 10537361555) (lf 10537361555)) (node (lf 14832771275) (lf 1098969576328912934) (lf 14832771275) (lf 14832771275)) (node (lf 2031861) (lf 972885277557686332) (lf 2031861) (lf 2031861)) (lf 117660831105048)) (node (node (lf 417827) (lf 1008923970718318644) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 1004413780866187334) (lf 51132995625029) (lf 51132995625029)) (lf 2105591) (lf 1597564))) (node (node (node (lf 10134560903) (lf 9150593946049359642640) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 981902372551442516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861204) (lf 882786895388639244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3424567)) (node (node (lf 5570453523) (lf 92369446043676) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 122609103093772) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 9002812839971183280166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195235)) (node (node (lf 85835946946058649289785356) (lf 11677368366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100949364644900102929465358) (lf 1004411580500721714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621122665) (lf 7969903274725300846660) (lf 70926621122665) (lf 70926621122665)) (lf 13087653934)) (node (node (lf 3825541159) (lf 864793391358541882) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 1044946171204460618) (lf 1761367) (lf 1761367)) (lf 8658067553) (lf 117660831416406))) (node (node (node (lf 79174032212100) (lf 95661001654296) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524279136309) (lf 1008926170815397978) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 990910671452045324) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 83418980732527781374738436) (lf 864776895999770652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 680003) (lf 1004403881905946644) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 972886377069330474) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 86441664369572614215221262) (lf 1008901981559586862) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62127843434513) (lf 1044957721445335096) (lf 62127843434513) (lf 62127843434513)) (node (lf 136904835801273) (lf 8117540278809540624454) (lf 136904835801273) (lf 136904835801273)) (lf 13087244340)) (node (node (lf 12416524425) (lf 12885917760) (lf 12416524425) (lf 12416524425)) (node (lf 53332287348821) (lf 990907373118521426) (lf 53332287348821) (lf 53332287348821)) (lf 3318163) (lf 1116971880478343184)))) (node (node (node (node (lf 1204357) (lf 9664102416) (lf 1204357) (lf 1204357)) (node (lf 7583637521) (lf 16643981396) (lf 7583637521) (lf 7583637521)) (node (lf 1794139) (lf 666607515668217864) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 9731956875) (lf 12885426200) (lf 9731956875) (lf 9731956875)) (node (lf 105565532897448) (lf 882780300131205128) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 8560117993903508357140) (lf 876647) (lf 876647)) (lf 3342673)) (node (node (lf 48929945329673) (lf 981870488995971100) (lf 48929945329673) (lf 48929945329673)) (node (lf 963883583311200390) (lf 1004400584578973734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 1098979471933276216) (lf 2007157) (lf 2007157)) (lf 107212048072720)) (node (node (lf 6509830169) (lf 14362001460) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 1004417079266902084) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672658288700) (lf 12885426211))) (node (node (node (lf 1122437) (lf 9664593936) (lf 1122437) (lf 1122437)) (node (lf 133053390676114) (lf 963883575726997582) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 990866690986704904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244331)) (node (node (lf 114909770817673) (lf 117653516222488) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723839311931) (lf 122606686879756) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 7969903248337021779988) (lf 6912794663) (lf 6912794663)) (lf 3178845)) (node (node (lf 12550627475) (lf 102265856147496) (lf 12550627475) (lf 12550627475)) (node (lf 1810635) (lf 122608700391466) (lf 1810635) (lf 1810635)) (node (lf 7986667575) (lf 1098987168514752572) (lf 7986667575) (lf 7986667575)) (lf 13087244312)) (node (node (lf 88859811120685952419553314) (lf 9150449851752004452406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734814781461) (lf 1004423676470984774) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 1008919579315667022))) (node (node (node (lf 13355901063) (lf 864776894657298456) (lf 13355901063) (lf 13355901063)) (node (lf 93694038668630720082395158) (lf 1008926169741606996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853149) (lf 972868784883023884) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 122609640030220) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 972868784883204134) (lf 136904835915945) (lf 136904835915945)) (lf 3178857)) (node (node (lf 87971467575444) (lf 7084387489496965791790) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912858267791) (lf 1004423675128807474) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500640313) (lf 9002947964452679057476) (lf 66527500640313) (lf 66527500640313)) (lf 107214061568046)) (node (node (lf 57728185999399) (lf 12483166266) (lf 57728185999399) (lf 57728185999399)) (node (lf 103367511432038939215151174) (lf 1099000918181838922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8658034753) (lf 119859854671962))) (node (node (node (lf 5033271307) (lf 100059182432280) (lf 5033271307) (lf 5033271307)) (node (lf 31339772715033) (lf 123153624727648) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537232) (lf 7969741118750436147220) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3342661)) (node (node (lf 85771907383428) (lf 10469670940) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 891794096455729172) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323209296) (lf 1098999263142838314) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375485)) (node (node (lf 1564833) (lf 100061195714612) (lf 1564833) (lf 1564833)) (node (lf 12396716473473078771728) (lf 122608700391484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9187586568371679461560) (lf 8560262138778398425162) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 927848737836482614)) (node (node (lf 10994736874783047434250) (lf 963875880890449984) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348761) (lf 1099000918718709842) (lf 53332287348761) (lf 53332287348761)) (lf 3227913) (lf 702640712344371216)))) (node (node (node (node (lf 1597575) (lf 9150404794865009737744) (lf 1597575) (lf 1597575)) (node (lf 1369155863667081232) (lf 14362214486) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 67626072694859) (lf 9002677715489687502856) (lf 67626072694859) (lf 67626072694859)) (lf 3440925)) (node (node (lf 11745222791) (lf 13825064984) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 936823495659749384) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 909808493555843092) (lf 1990887) (lf 1990887)) (lf 3342675)) (node (node (lf 84628054252200188107210772) (lf 6715398561528040243240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727329169461) (lf 9002893914660080746552) (lf 68727329169461) (lf 68727329169461)) (lf 107212852920344)) (node (node (lf 10805813393) (lf 16643981364) (lf 10805813393) (lf 10805813393)) (node (lf 981902380672499858) (lf 1004421477313478724) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056887) (lf 13826023502))) (node (node (node (lf 1613957) (lf 927820695592353808) (lf 1613957) (lf 1613957)) (node (lf 33538661834773) (lf 8265105228598277226574) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 7969885227341442498568) (lf 53332555816989) (lf 53332555816989)) (lf 3211569)) (node (node (lf 114359947894926) (lf 1008923970718318616) (lf 114359947894926) (lf 114359947894926)) (node (lf 35738221977629) (lf 122607894986764) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 7969939277134040809492) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 14698373275) (lf 9150449844055423057960) (lf 14698373275) (lf 14698373275)) (node (lf 1810629) (lf 122610311200810) (lf 1810629) (lf 1810629)) (node (lf 16712130743) (lf 972892974139195452) (lf 16712130743) (lf 16712130743)) (lf 13087506460)) (node (node (lf 127005338443943) (lf 12214730806) (lf 127005338443943) (lf 127005338443943)) (node (lf 51133264076821) (lf 1099000917913403462) (lf 51133264076821) (lf 51133264076821)) (lf 2023647) (lf 119859854393428))) (node (node (node (lf 22541666230281) (lf 85769423388696) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651925158) (lf 1117015860944044116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 972878680487821324) (lf 794719) (lf 794719)) (lf 3326269)) (node (node (lf 7748434236364146507923) (lf 85767544537116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922744) (lf 122610311200780) (lf 140750441922744) (lf 140750441922744)) (node (lf 16644907176) (lf 9002983976757023670310) (lf 16644907176) (lf 16644907176)) (lf 3285391)) (node (node (lf 120957017759892) (lf 864786793483468846) (lf 120957017759892) (lf 120957017759892)) (node (lf 8781650092566125297862) (lf 882806688410271800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775554777) (lf 8117540277710028996676) (lf 136905775554777) (lf 136905775554777)) (lf 107215269134388)) (node (node (lf 7046766601) (lf 1008908579434659898) (lf 7046766601) (lf 7046766601)) (node (lf 135804250415303) (lf 1004421478118785104) (lf 135804250415303) (lf 135804250415303)) (lf 17249018081) (lf 13087244400))) (node (node (node (lf 13624369291) (lf 117653515960344) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023605) (lf 107764958093380) (lf 66524816023605) (lf 66524816023605)) (node (lf 106390194929471083827036192) (lf 909808493555695636) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293511)) (node (node (lf 10470203524) (lf 10469900316) (lf 10470203524) (lf 10470203524)) (node (lf 1459221259480481796) (lf 936830092729516052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896979) (lf 7969876243231931924530) (lf 7986896979) (lf 7986896979)) (lf 3506557)) (node (node (lf 1826971) (lf 864793387331960884) (lf 1826971) (lf 1826971)) (node (lf 123709085573265) (lf 114355585286204) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389615675) (lf 8117540284307098763344) (lf 8389615675) (lf 8389615675)) (lf 1008913531129298998)) (node (node (lf 104465350049934) (lf 105561438683200) (lf 104465350049934) (lf 104465350049934)) (node (lf 66526426865689) (lf 1044957723592818776) (lf 66526426865689) (lf 66526426865689)) (lf 3178765) (lf 6715371526736136437776))))) (node (node (node (node (node (lf 286725) (lf 7084333429808762830864) (lf 286725) (lf 286725)) (node (lf 3154452497) (lf 13825343566) (lf 3154452497) (lf 3154452497)) (node (lf 136904298930391) (lf 1099000919389798492) (lf 136904298930391) (lf 136904298930391)) (lf 3178773)) (node (node (lf 1206980094371930116) (lf 8321925144) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524816023593) (lf 666607518017028104) (lf 66524816023593) (lf 66524816023593)) (node (lf 9445746397716005191888) (lf 7231952420594004721684) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260747)) (node (node (lf 5838921751) (lf 1008892084881096732) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511682) (lf 1004421474092253204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662547) (lf 9003056040948131495986) (lf 16443662547) (lf 16443662547)) (lf 3441023)) (node (node (lf 8191210140627507527822) (lf 12885426228) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834460741651) (lf 134148203995196) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846119099) (lf 9003056061838852423768) (lf 16846119099) (lf 16846119099)) (lf 927848738104918074))) (node (node (node (lf 872488965) (lf 864770300809052176) (lf 872488965) (lf 872488965)) (node (lf 92487031319405306755432466) (lf 14630748250) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 6789203534629336137736) (lf 138003542139091) (lf 138003542139091)) (lf 3440927)) (node (node (lf 1140973577) (lf 917528) (lf 1140973577) (lf 1140973577)) (node (lf 94905178124558541550600218) (lf 990866691188293640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 1098959680723976212) (lf 7047258181) (lf 7047258181)) (lf 3227993)) (node (node (lf 6107144219) (lf 864783491727261736) (lf 6107144219) (lf 6107144219)) (node (lf 14698537163) (lf 1004421475300212774) (lf 14698537163) (lf 14698537163)) (node (lf 16645005554) (lf 8117540271112959230008) (lf 16645005554) (lf 16645005554)) (lf 1597464)) (node (node (lf 15101075617) (lf 123151745450036) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369477) (lf 1098986069003329604) (lf 48933972369477) (lf 48933972369477)) (lf 974943) (lf 15033983072))) (node (node (node (lf 4764917767) (lf 9150548910053085855760) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 1008919574550937678) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767837) (lf 9002983960264349253640) (lf 53332555767837) (lf 53332555767837)) (lf 3375413)) (node (node (lf 3422724115) (lf 1117015860944044056) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 108858027065356) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 9003001981259928535060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 51129237020685) (lf 11275305000) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028331806791) (lf 122607492366386) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577650871) (lf 1098999263142838332) (lf 16577650871) (lf 16577650871)) (lf 107212853706780)) (node (node (lf 1035927981128999046) (lf 105565599039546) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132995510293) (lf 1004421477716131914) (lf 51132995510293) (lf 51132995510293)) (lf 2105473) (lf 981902379597906006))) (node (node (node (lf 92918464454791) (lf 864783491727163416) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737953558581) (lf 981902374833176662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 1098986069003108364) (lf 1827035) (lf 1827035)) (lf 3506497)) (node (node (lf 46732801155093) (lf 102265050841116) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 111055640952874) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 778267) (lf 136351119769646) (lf 778267) (lf 778267)) (node (lf 1712209) (lf 1004418177973239864) (lf 1712209) (lf 1712209)) (node (lf 136905641238713) (lf 9002920943954426413126) (lf 136905641238713) (lf 136905641238713)) (lf 119859854393396)) (node (node (lf 101716168335497) (lf 123158187999296) (lf 101716168335497) (lf 101716168335497)) (node (lf 9076798002144061472918) (lf 1098992666073096272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847) (lf 819734300642705424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783705508321542160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583686673) (lf 14630469716) (lf 7583686673) (lf 7583686673)) (node (lf 16644776150) (lf 972852292208394248) (lf 16644776150) (lf 16644776150)) (lf 3375385)) (node (node (lf 5301723147) (lf 1116992771199516696) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184567) (lf 1004400582565707784) (lf 136902151184567) (lf 136902151184567)) (node (lf 9445746397715736690848) (lf 7748461254658811691028) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178833)) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 1044957719029415956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315699) (lf 972878680487854136) (lf 16846315699) (lf 16846315699)) (lf 107212047581200)) (node (node (lf 6509830173) (lf 1116998268757737524) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 909834883244310596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329235005) (lf 107214866874426))) (node (node (node (lf 4630618117) (lf 117657408552976) (lf 4630618117) (lf 4630618117)) (node (lf 102266796662930) (lf 16643981424) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191345281055680184474) (lf 8560117987306438590472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943)) (node (node (lf 5435957261) (lf 1008919572671741976) (lf 5435957261) (lf 5435957261)) (node (lf 137451705688218) (lf 1099000913752653832) (lf 137451705688218) (lf 137451705688218)) (node (lf 7986815079) (lf 8117450179329202356244) (lf 7986815079) (lf 7986815079)) (lf 3440987)) (node (node (lf 10537361547) (lf 100066832859176) (lf 10537361547) (lf 10537361547)) (node (lf 1712331) (lf 1099000915765919782) (lf 1712331) (lf 1712331)) (node (lf 2023543) (lf 990899676335603772) (lf 2023543) (lf 2023543)) (lf 119859854393368)) (node (node (lf 1384581) (lf 123153624596532) (lf 1384581) (lf 1384581)) (node (lf 64327672045651) (lf 1004418178912763974) (lf 64327672045651) (lf 64327672045651)) (lf 2105583) (lf 113262784577614))) (node (node (node (lf 11208302727) (lf 79173159616528) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950966136852) (lf 1008923970718318676) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12839366271999406669852) (lf 945837291111350284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3506487)) (node (node (lf 10134659219) (lf 783712100559470620) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 114355585286156) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 828753594928267302) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3228003)) (node (node (lf 85837127663781805736280084) (lf 95663149187118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100949364644900102929432590) (lf 1004413779524010034) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306077785) (lf 8117477227315245695044) (lf 66528306077785) (lf 66528306077785)) (lf 927848737299611694)) (node (node (lf 2751782921) (lf 12482936890) (lf 2751782921) (lf 2751782921)) (node (lf 48934106587207) (lf 1044957722653294666) (lf 48934106587207) (lf 48934106587207)) (lf 8658067521) (lf 1008926176385433690))) (node (node (node (lf 92368171745412) (lf 819750793317302296) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737953558569) (lf 9150593986731289870426) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555800657) (lf 1098997064119549964) (lf 53332555800657) (lf 53332555800657)) (lf 3227973)) (node (node (lf 83418980840614172431630340) (lf 8265006121918684200988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1614019) (lf 122605479100436) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 945866977925742634) (lf 16040714415) (lf 16040714415)) (lf 3506553)) (node (node (lf 1319067) (lf 95665834033198) (lf 1319067) (lf 1319067)) (node (lf 62128917192721) (lf 1098979471933562936) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445854497302812360920) (lf 7969939306820854759498) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 878304194132918326)) (node (node (lf 15637881001) (lf 7896134310629814681664) (lf 15637881001) (lf 15637881001)) (node (lf 66526426882133) (lf 1004423677276291154) (lf 66526426882133) (lf 66526426882133)) (lf 3326211) (lf 79173158895632)))) (node (node (node (node (lf 1597573) (lf 79170474770448) (lf 1597573) (lf 1597573)) (node (lf 7583834129) (lf 1015892) (lf 7583834129) (lf 7583834129)) (node (lf 51133398278219) (lf 7231790284410349322248) (lf 51133398278219) (lf 51133398278219)) (lf 3244315)) (node (node (lf 11745239183) (lf 105558753935384) (lf 11745239183) (lf 11745239183)) (node (lf 136352328261814) (lf 1004410478170505224) (lf 136352328261814) (lf 136352328261814)) (node (lf 942183) (lf 9002839851673342902292) (lf 942183) (lf 942183)) (lf 3162451)) (node (node (lf 48932092846101) (lf 1008892085954936860) (lf 48932092846101) (lf 48932092846101)) (node (lf 1035941177349128326) (lf 1004403883113906214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867093) (lf 7748515317645549535288) (lf 68727597867093) (lf 68727597867093)) (lf 963877532305375248)) (node (node (lf 4362346513) (lf 14630469684) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 945863680263340100) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025499227422780) (lf 12885450816))) (node (node (node (lf 13221568645) (lf 136349106503696) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322962) (lf 981897974504915022) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 7748515291257270468616) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 87970662170760) (lf 119852807913496) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064504349) (lf 6375686156) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 9002920916466635718676) (lf 16040927463) (lf 16040927463)) (lf 3244381)) (node (node (lf 14698111123) (lf 105564391079976) (lf 14698111123) (lf 14698111123)) (node (lf 14832771269) (lf 122609103093802) (lf 14832771269) (lf 14832771269)) (node (lf 16712130803) (lf 972888576092618812) (lf 16712130803) (lf 16712130803)) (lf 107212853116956)) (node (node (lf 88859811084653856798556166) (lf 113261912113206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 1044957722384859206) (lf 64327135158293) (lf 64327135158293)) (lf 2056431) (lf 113262784806990))) (node (node (node (lf 13356032135) (lf 10469212184) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 1117012562409111636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 828760191729549324) (lf 15101304989) (lf 15101304989)) (lf 3440955)) (node (node (lf 14161207443) (lf 837755296490618908) (lf 14161207443) (lf 14161207443)) (node (lf 4362575929) (lf 118753631862796) (lf 4362575929) (lf 4362575929)) (node (lf 16644907238) (lf 990883183661121574) (lf 16644907238) (lf 16644907238)) (lf 3211625)) (node (node (lf 990879889489084564) (lf 837765195719196718) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717255) (lf 1044957721042681906) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950812216) (lf 7969939303522319876164) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107214061666350)) (node (node (lf 57727112241161) (lf 136351925076026) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 945870277333106768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657969249) (lf 1117015865977405536))) (node (node (node (lf 2885804043) (lf 105557411659800) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136297) (lf 122605479125012) (lf 66524279136297) (lf 66524279136297)) (node (lf 106389051217826615441096736) (lf 9002758786880050085908) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162439)) (node (node (lf 10470203538) (lf 117658213859356) (lf 10470203538) (lf 10470203538)) (node (lf 1613893) (lf 1004411578487455764) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 7674674294856513683506) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 1826977) (lf 1008906378532012084) (lf 1826977) (lf 1826977)) (node (lf 1513271053890756624) (lf 122608834625596) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9445854497302006923448) (lf 9002983996548232970314) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 107214598209590)) (node (node (lf 10994736881380117200906) (lf 981890279399964736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882073) (lf 990910671653404760) (lf 66526426882073) (lf 66526426882073)) (lf 3260681) (lf 702640714223419408)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 6789149491433807593480) (lf 67626072694811) (lf 67626072694811)) (lf 3490077)) (node (node (lf 13892968591) (lf 688152) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 1004417075240370184) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 936830091722719252) (lf 1892547) (lf 1892547)) (lf 3408215)) (node (node (lf 84628054252196339615170568) (lf 7084333443002902364200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12175256455500754599946) (lf 1004411579695415334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 112434676557187077582389332) (lf 7969903268128231079992) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13086654488)) (node (node (lf 12953329821) (lf 1015860) (lf 12953329821) (lf 12953329821)) (node (lf 1089988771729391762) (lf 990899676537126980) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056863) (lf 1597524))) (node (node (node (lf 1105927) (lf 981863889644453904) (lf 1105927) (lf 1105927)) (node (lf 64325524299827) (lf 9150548944137946316878) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605909) (lf 7969903241739952013320) (lf 68725718605909) (lf 68725718605909)) (lf 3244337)) (node (node (lf 936836693155233928) (lf 1117010363385823256) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723839311925) (lf 6375833612) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 8117513229723985657876) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 1286173) (lf 11274977320) (lf 1286173) (lf 1286173)) (node (lf 120960239354052) (lf 127558314950698) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577880279) (lf 990910671452045372) (lf 16577880279) (lf 16577880279)) (lf 927848736091652124)) (node (node (lf 100616656707719) (lf 136351656640566) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327403610181) (lf 936859779543466058) (lf 64327403610181) (lf 64327403610181)) (lf 2023615) (lf 123158389325908))) (node (node (node (lf 9740061023700435124228) (lf 85770228695064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 123153624596564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 990893079265738764) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 1220629) (lf 85769423585308) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119008) (lf 127550328922124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960523) (lf 909824986230177834) (lf 7449960523) (lf 7449960523)) (lf 3457393)) (node (node (lf 270359) (lf 864786794288775214) (lf 270359) (lf 270359)) (node (lf 8191291231262545068174) (lf 1004410481391730744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956283625) (lf 8560262135479863541828) (lf 141303956283625) (lf 141303956283625)) (lf 1597492)) (node (node (lf 57728185999369) (lf 113262583201856) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211661586583) (lf 990906273606893648) (lf 118211661586583) (lf 118211661586583)) (lf 17249018049) (lf 136352529088632))) (node (node (node (lf 111061010333835) (lf 119852807651352) (lf 111061010333835) (lf 111061010333835)) (node (lf 31339638497305) (lf 122609640030271) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890961617) (lf 972858889278406676) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 1237015) (lf 10469998620) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 1004417076045676564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 9002893911361545863218) (lf 8255332403) (lf 8255332403)) (lf 3539325)) (node (node (lf 1237135) (lf 12482723892) (lf 1237135) (lf 1237135)) (node (lf 15101206673) (lf 122609505796156) (lf 15101206673) (lf 15101206673)) (node (lf 8255332443) (lf 9002983999846767853648) (lf 8255332443) (lf 8255332443)) (lf 107214598438966)) (node (node (lf 130854635823270) (lf 13825114190) (lf 130854635823270) (lf 130854635823270)) (node (lf 66526963769369) (lf 1099000919121363032) (lf 66526963769369) (lf 66526963769369)) (lf 3195149) (lf 7084306408210998558736))))) (node (node (node (node (node (lf 90119) (lf 95667175669776) (lf 90119) (lf 90119)) (node (lf 7583686697) (lf 136353267253326) (lf 7583686697) (lf 7583686697)) (node (lf 136354476007638) (lf 1099005860212703327) (lf 136354476007638) (lf 136354476007638)) (lf 3227925)) (node (node (lf 1171471) (lf 864791188308672536) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 1004384089891045384) (lf 66524816023577) (lf 66524816023577)) (node (lf 8302034753247350751392) (lf 7305739396888977145876) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293515)) (node (node (lf 12282159251) (lf 85769423847452) (lf 12282159251) (lf 12282159251)) (node (lf 12027664488512300269574) (lf 990873288258060308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443662515) (lf 882806686598266936) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 2214830105) (lf 105558753935412) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 134155384815676) (lf 50033618214931) (lf 50033618214931)) (lf 138004951417018) (lf 107214866645050))) (node (node (node (lf 1409359877) (lf 864770301614358544) (lf 1409359877) (lf 1409359877)) (node (lf 133603213631667) (lf 15033303136) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 9002812823478508863496) (lf 138003407855819) (lf 138003407855819)) (lf 3490079)) (node (node (lf 18143082815497) (lf 16643981336) (lf 18143082815497) (lf 18143082815497)) (node (lf 104466155454618) (lf 1004423672310235144) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549)) (lf 3277145)) (node (node (lf 6107389979) (lf 11274715176) (lf 6107389979) (lf 6107389979)) (node (lf 981897982089117834) (lf 1004423674323501094) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16645005554) (lf 8560262128882793775160) (lf 16645005554) (lf 16645005554)) (lf 113262784528408)) (node (node (lf 319523) (lf 7516880948) (lf 319523) (lf 319523)) (node (lf 64327403610195) (lf 1099000917779185732) (lf 64327403610195) (lf 64327403610195)) (lf 115457138689183988937637950) (lf 1597552))) (node (node (node (lf 4765048839) (lf 981863891120898064) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299797) (lf 113258020077646) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 828743699054886924) (lf 68725987057693) (lf 68725987057693)) (lf 3424565)) (node (node (lf 5570207763) (lf 123153624596504) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 122608834625548) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 9003056024455457079316) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 51131384569877) (lf 92366493614120) (lf 51131384569877) (lf 51131384569877)) (node (lf 61028197556295) (lf 882803389875388466) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 1099005860212703292) (lf 2039929) (lf 2039929)) (lf 107213658423336)) (node (node (lf 1035927981531652230) (lf 8265006138411358617658) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045589) (lf 990902975072010314) (lf 64327672045589) (lf 64327672045589)) (lf 8658067577) (lf 1008923977362178134))) (node (node (node (lf 92918464454789) (lf 11274616856) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339772813353) (lf 9150593984532266614870) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 972886377069330444) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 46732801187861) (lf 837755300919853084) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 122605478952980) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 120952453562410) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 188431) (lf 11677958190) (lf 188431) (lf 188431)) (node (lf 62128917192783) (lf 972882535221231672) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641107641) (lf 7969939304621831503942) (lf 136905641107641) (lf 136905641107641)) (lf 123158389325876)) (node (node (lf 128105521160359) (lf 12885819456) (lf 128105521160359) (lf 128105521160359)) (node (lf 9076798001593970114710) (lf 972892974609006674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907) (lf 9663873040)))) (node (node (node (node (lf 1106053) (lf 819734300642934800) (lf 1106053) (lf 1106053)) (node (lf 4362412049) (lf 15033172052) (lf 4362412049) (lf 4362412049)) (node (lf 136354476007638) (lf 6124985639985762959368) (lf 136354476007638) (lf 136354476007638)) (lf 3408153)) (node (node (lf 5301723143) (lf 12482723864) (lf 5301723143) (lf 5301723143)) (node (lf 136901614297257) (lf 1004403881100640264) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 7969822183543728963604) (lf 843877) (lf 843877)) (lf 3211601)) (node (node (lf 14429905047) (lf 8265123215508996046876) (lf 14429905047) (lf 14429905047)) (node (lf 118211393151111) (lf 1098959680724262932) (lf 118211393151111) (lf 118211393151111)) (node (lf 16309182643) (lf 990893079265771576) (lf 16309182643) (lf 16309182643)) (lf 878287698908119056)) (node (node (lf 2214797329) (lf 13825065012) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 1004413780731969604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 14020102025499227619420) (lf 1116999922454822970))) (node (node (node (lf 4630683653) (lf 119856431841296) (lf 4630683653) (lf 4630683653)) (node (lf 133053390700723) (lf 1015920) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956933029675162) (lf 936823494652952584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 5435957257) (lf 1117005965339246616) (lf 5435957257) (lf 5435957257)) (node (lf 35738222026805) (lf 81370235961356) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 12550643867) (lf 819747498674798632) (lf 12550643867) (lf 12550643867)) (node (lf 14832722117) (lf 122607492284458) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 1098986069003108412) (lf 8121147479) (lf 8121147479)) (lf 123158389325848)) (node (node (lf 1376388) (lf 102266795671606) (lf 1376388) (lf 1376388)) (node (lf 51132995624981) (lf 1004421477447696454) (lf 51132995624981) (lf 51132995624981)) (lf 2105567) (lf 963883583041880142))) (node (node (node (lf 13355786375) (lf 756690501989793816) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 117655261069396) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 972858889278226444) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 10403094675) (lf 95667980976156) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 122609505796108) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 7969822193439333613606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923)) (node (node (lf 121506572230805) (lf 100067235512366) (lf 121506572230805) (lf 121506572230805)) (node (lf 100949364644899552838074382) (lf 936846585403932722) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528306077753) (lf 9002920942854914785348) (lf 66528306077753) (lf 66528306077753)) (lf 107214061338670)) (node (node (lf 7046766631) (lf 119859250413626) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254343) (lf 1098989367538040895) (lf 65426915254343) (lf 65426915254343)) (lf 8658034801) (lf 119859854573658))) (node (node (node (lf 1138699) (lf 11677319192) (lf 1138699) (lf 1138699)) (node (lf 35737953558553) (lf 1008926171620704346) (lf 35737953558553) (lf 35737953558553)) (node (lf 70925010313305) (lf 6789149498030877360148) (lf 70925010313305) (lf 70925010313305)) (lf 3260741)) (node (node (lf 83418980840616371454885892) (lf 864776898684125212) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1630403) (lf 882786897200971796) (lf 1630403) (lf 1630403)) (node (lf 131407076245678) (lf 1044946171204288554) (lf 131407076245678) (lf 131407076245678)) (lf 3187075)) (node (node (lf 1319063) (lf 864791188308672564) (lf 1319063) (lf 1319063)) (node (lf 1513271053890756686) (lf 1099000916973879352) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9445854497302812360888) (lf 8117513259410799607882) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878307492667850806)) (node (node (lf 15637749897) (lf 1008911876090396736) (lf 15637749897) (lf 15637749897)) (node (lf 48934106603545) (lf 1044957723190165586) (lf 48934106603545) (lf 48934106603545)) (lf 3178761) (lf 702640710196887568)))) (node (node (node (node (lf 1138823) (lf 79172353818640) (lf 1138823) (lf 1138823)) (node (lf 1369129474180055056) (lf 119861129461846) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 67626206978123) (lf 7674512142180183867400) (lf 67626206978123) (lf 67626206978123)) (lf 3375389)) (node (node (lf 13892722831) (lf 1008911876090232856) (lf 13892722831) (lf 13892722831)) (node (lf 1116998273120780456) (lf 1004411577682149384) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942187) (lf 882786895388966932) (lf 942187) (lf 942187)) (lf 3195219)) (node (node (lf 48932092846089) (lf 1008892086760243228) (lf 48932092846089) (lf 48932092846089)) (node (lf 1035945575395639430) (lf 122606687060006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867061) (lf 7969876246530466807864) (lf 68727597867061) (lf 68727597867061)) (lf 981891930814890000)) (node (node (lf 6509830161) (lf 15033172020) (lf 6509830161) (lf 6509830161)) (node (lf 133605361344659) (lf 1004418178778546244) (lf 133605361344659) (lf 133605361344659)) (lf 14020102025498824769596) (lf 13087801408))) (node (node (node (lf 1220741) (lf 9664692240) (lf 1220741) (lf 1220741)) (node (lf 33538930286643) (lf 1117005965339295822) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332555817045) (lf 8560172030501967134728) (lf 53332555817045) (lf 53332555817045)) (lf 3326251)) (node (node (lf 936836693155233928) (lf 123151745450008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860085) (lf 14965620748) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 7969930269934786052116) (lf 15638257863) (lf 15638257863)) (lf 3277149)) (node (node (lf 12550627467) (lf 864783493069537320) (lf 12550627467) (lf 12550627467)) (node (lf 1712325) (lf 114355585286186) (lf 1712325) (lf 1712325)) (node (lf 16712130791) (lf 972891874627551292) (lf 16712130791) (lf 16712130791)) (lf 878301993364799516)) (node (node (lf 88859811120682653817520134) (lf 12214501430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076869) (lf 1098987168514752575) (lf 51133264076869) (lf 51133264076869)) (lf 2056415) (lf 113262784905294))) (node (node (node (lf 1122313) (lf 981870486713761816) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 119855089664084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 1098976173398310924) (lf 123160135155868) (lf 123160135155868)) (lf 3506491)) (node (node (lf 14161240211) (lf 864776894657495068) (lf 14161240211) (lf 14161240211)) (node (lf 96718788228421268288241696) (lf 122610042732556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355080093864) (lf 1098969576328626214) (lf 136355080093864) (lf 136355080093864)) (lf 3309929)) (node (node (lf 120957017759898) (lf 105564793733166) (lf 120957017759898) (lf 120957017759898)) (node (lf 113813078204559) (lf 1099000916571226162) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445145505848) (lf 8117513256112264724548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107214597963828)) (node (node (lf 3825541129) (lf 12483264570) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215052822) (lf 1004418179583852624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8657969217) (lf 123158389555296))) (node (node (node (lf 5033385995) (lf 426008) (lf 5033385995) (lf 5033385995)) (node (lf 66524279136281) (lf 122606687084582) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095537184) (lf 828743699055067156) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211591)) (node (node (lf 10000416900) (lf 119857237147676) (lf 10000416900) (lf 10000416900)) (node (lf 1459221260487139394) (lf 909808494965243924) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852679251) (lf 9002839868166017318962) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 1269911) (lf 100063074762804) (lf 1269911) (lf 1269911)) (node (lf 15101206735) (lf 111057050353724) (lf 15101206735) (lf 15101206735)) (node (lf 9445854496202495295672) (lf 9003002010946742485066) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 963877534855512118)) (node (node (lf 1433647) (lf 1008911877164236864) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1004423677678944344) (lf 66526963769429) (lf 66526963769429)) (lf 3293449) (lf 6420223621556246741008)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 14362312790) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 7231871349203642138632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522845)) (node (node (lf 1187857) (lf 14362001432) (lf 1187857) (lf 1187857)) (node (lf 67623924949019) (lf 1004418174752014344) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990851) (lf 972858889278554132) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 84628054252200188107210760) (lf 95668786282536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12175328513094792527882) (lf 1004413778718703654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 112434528969722038816768052) (lf 7969930289725995352120) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107214597963800)) (node (node (lf 15100813469) (lf 963883575726948404) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970752647314) (lf 1004423676336767044) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1007735) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 79172354080784) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 963883578277150798) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 7969930263337716285448) (lf 51133398294557) (lf 51133398294557)) (lf 3309873)) (node (node (lf 114359947894920) (lf 1008926169741606936) (lf 114359947894920) (lf 114359947894920)) (node (lf 68723839311901) (lf 14965768204) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 9002956945263654748180) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 51129237069845) (lf 123156577386536) (lf 51129237069845) (lf 51129237069845)) (node (lf 1695823) (lf 134148203995178) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 1044953867785797692) (lf 16577880247) (lf 16577880247)) (lf 107212853379100)) (node (node (lf 127005875314855) (lf 12214829110) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933972254741) (lf 945866978798223434) (lf 48933972254741) (lf 48933972254741)) (lf 1958111) (lf 13087146068))) (node (node (node (lf 9740061028098481635332) (lf 783718697226534936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361651826838) (lf 136347764326484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 114354578489356) (lf 778327) (lf 778327)) (lf 3375425)) (node (node (lf 29139004497941) (lf 85770228891676) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750441922720) (lf 127558314950668) (lf 140750441922720) (lf 140750441922720)) (node (lf 7181262891) (lf 1098976173398310954) (lf 7181262891) (lf 7181262891)) (lf 3482023)) (node (node (lf 778273) (lf 11677630510) (lf 778273) (lf 778273)) (node (lf 8781650092566125297806) (lf 1004411580903374904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956283609) (lf 9002983993249698086980) (lf 141303956283609) (lf 141303956283609)) (lf 113262784528436)) (node (node (lf 12416524455) (lf 12885590080) (lf 12416524455) (lf 12416524455)) (node (lf 9076798002144061571270) (lf 1004423677142073424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248821441) (lf 702640708586242064))) (node (node (node (lf 9887580933094851559428) (lf 123151745187864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279119913) (lf 127558314950719) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890961569) (lf 1098959680723828756) (lf 123709890961569) (lf 123709890961569)) (lf 3162443)) (node (node (lf 3691192343) (lf 7896134290838605381660) (lf 3691192343) (lf 3691192343)) (node (lf 11953940565910645915652) (lf 945837291984273428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7718199347) (lf 9002902918560800620594) (lf 7718199347) (lf 7718199347)) (lf 3359103)) (node (node (lf 1826967) (lf 102260219002932) (lf 1826967) (lf 1826967)) (node (lf 123159329751184) (lf 122609640030268) (lf 123159329751184) (lf 123159329751184)) (node (lf 8255135803) (lf 9002984000946279481426) (lf 8255135803) (lf 8255135803)) (lf 1116999922186387510)) (node (node (lf 130854635823246) (lf 117661569302606) (lf 130854635823246) (lf 130854635823246)) (node (lf 12691900407449987498068) (lf 1044956066809110620) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3244301) (lf 92368640737296))))))
set_option maxRecDepth 524288 in
private def p19366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191a34fc6eb0d3d1b8e37b86f48d571bdc35546538dee194a365c7010d9517b638085ec8ca31c0432846498e02192236dc6db0dc51ade36d86b68d4f1b6c35341298dca04a235ac6e50d691a4637286908d071b94341463d8dca18f22ffc6e50bfd1a8e37886a28d1f1bc4347463b8de218ea314c6ef0c51178637785e08d2b1bbc34a45a78e12169a368c7030b4d1b3e38385a68d9b1c142d346cb8dfe169a24cc6cd09311b2636584988c531b2424c46278da21262312c6cf093105ae313816a8c4318a40b546158c4a05aa2f6c62102d504a630a8128801b17b400645e98bd200322f3c5e7001917862f0800c8c33063422d84790d7e1bdc30c8123029a1bd42bd85930d7a1c04328823f05470b1c15142a5858e0a9220fc45d083d0f4e22f83d287ab117c1ea43d788be0f5a1a7c461069d0d36230834c863b0ba418e432185d20c821c7c2eb071d11de22d847688e7116c239447588b611d26c5c3bf1b15314e0cc8c5286030bb4180489983c22262701c2f31c05376e0cb8dda83eb137c0fa4dd38342377a6e3c50f1ba50bfe17282fe8be30b1c6e3442b85ce17c20fec2d103f90d8e234836286c31194215432785e20c9a1aec46906b90d6e234835a859f11a41b0425b859e096a12fc2cf04bd09861678260859b0b3415442a7859a0a9a1d0c2f307410e6e179839a862f0bbc18b43e788ce0f9a1f2c46707c90f8e23383e284b30b3c12c425d859e097218cc2ef06310c56177831486230bbc188431385de0c4a1cfc2f3073d0f7e23383de87c3119c1f042db85960b6a16cc2cb05b11226231848888671194219442f88ca10ba216c465085910c62328430890f118c243448588c61212245c463091536061778d8087330bcc1cc4db388ce36ca6dcc2cf1b71383e08d8e0d8d82184637586108c47188c0b54e0b805e0bf2704c49b0a49381e32686a18d8e1a82325c6eb0c95381609781529bfb003c0d74d8180aa130c18c4c738136026401042fd85ca0bf2629c45b0bb211da4fac9f5074e0f041de8ca893eb27d41da83b1195527d665d83c91aa90a0e4fa828310ce09bc4964283850637f24fac893136209cc49a439d85e60e724f9c123029926ce1da8d568d53174422f892b07061aa435587010dee1af434e8de302ba0f5230fc6670c3d24ae093857f0706107a23dc45b08f50c0601a8300910f31cc669814318a50fb61fd83f707da22ea431c6c10dd31bac3744285850a221c432827110c5221e143827712550a161448275050a221a49dc9f113e60e0c4fa4869998a35841d98d80873b143c1ce426d90d209b2498cb1117e60ecc5d3439d81b20e72155c2cd05552266019804d00d118de32e863690d321a4141826f126121a649d8273136509b6446886904da22626c6c8bd1b1a0e0c5334e0381a60e7a260c46708c6102a1ccc46508ce0e6225ec4c1097a170a111c1ab0445380617980d3073937fe179839c9bfb222413688929bf712bc02084cf00be37e636b85f78d7617da6fbc2ef096e0c526a4cd491a9e0d046a942ad859a0ab26fac12f02ad37ce2e385170b2537c60cd80ba84030b441004def8596067416c4ded894a133a6f5c1fd09d713ac2504403879a100a17cc2e505f137a61fa83f31451263625282fc92f318c42fd48839b2e220c4c6896f050e25e24c6c26f04ee2632441cd97110621cc13888748d0f0ba426f868703e9379e16685030a0e0aa20fac1a900f207d2338c6bb0ce1379601d81ae8c17197430541c5898607126f1c3f708ed0b7616585df034a0b726f0c5df034a0b7a6efc095017537762e682d69bb7116c2ea836d08f137660d082de9baf0bbc2348467063112362ef848c8c8301e40f940bf8dde190205cc0bf02e202e26eac037035d201610382111009123623181a50919374e06c83a084ab0b2412a4dd18aee19aa6e7c02905f5373637b861885c30b2c1704dcb834202fa1afc469013a0d7a6e4c6650d8b1b1c3624dc78afe049c1514dc58a1e0364118415b834202d20acc15902da056a6e1c23f0792031407745f18966011c18545778de217c22b9c5770b5615ca6e0c03701f136fe2f186689b7b027c0354dbb806601aa6dcc545021e09726dbc0a9010119fe33f86ef0cd1005e00b801100d50bfe253802f07920bfa6dac3b5018e03ba6d9c545021e0f8a6d8c18d02d611dc31087010d79182636d86089b5f19fc37785fa9b5b15642ae85c2810b05140424dab823e155c6d4c6130d8e1bb207dc17102de08042dc825e81eb03ec00980f49b4f118c2464da3819e03340c2400589620014267862b9b4618aa1afc4ed06bd07fe16881fe9b4b11a41af467b8d7619ea33ac6ef0cfd178e2f18674800b001400084b10369368e37786d28c631bbc31846d5895e0c222f2c5e50da919de2f286768d0f0c7c31ac5eb0c6907ee16881fa8bd717ac3434da18dde18aa6cfc2ed060118ce37286329b3b12c4267410d81a603e2085c109021a0082083c10b020e008216fc2cb05bd071602a81c49b3703441184d9980ca019c0104d979b2e3664140826b110d36666cb89b304d222626cbc27b04ca09e444648bd87f20fdc1f588bc9b2b034428382309b2705c40bc81569b230344010849f0465363e13c827b0e6136366c683f707da29826c6ca6d07d6298a6c5c3a5076e32f26c4c2e5077e0be26c3c19905ad) (ReplayFast.packedGroup 6 0xab227ec4fd0af60892747c45b088614543758e4990c6155242ece8f11e1215e42b885d10b1373e72484cc83a712942a981d3099d21162ed8dce908321044224f03808e06d2780c54d07fd36d612381431b693bfe09884329dfb104429c84089df712bc02083089df312c473b4e858a8a3a1277bc63d0c593bd615c85209de71414293c5630a4d3bc606584ff071d024604886ce9ddf044c02f4eed841a06d203ac5670a55010e36b867105ed00360d3807500860032775c1cb03f20b5410b4ee98a9e147a773c3b305f93b96039841506413b8e2578041099a01741b5830881db04540764ee180e6020241dc0bb09e202b441d4edf841a08544ab4edd8a0a37fa313c02905fa374402e41f589be189c0fa4edb83ba00a4339866b0bf2179402f82771bd93b666d4811a9d6f3adc4c24ed780e2020276ac6a10d9d3b4e26f831e9c63077c6ea464d9c621932768c3fd14c13b1e251823f1d8d212e1f98a6c90830fd41fe8840908b21143f583f310950246230809102d53b1e27c8ec69d9f130c02a81c69d9b12bc182431787b2013c18b4ecb80f2137c1904ec980e6020a763c54d0782147a762c5050a453b0e06c850f046921960888864807700ec6cf49838a0e08ba158c2b113053b06038808292f70b544bd4ebf8ce20bea46fc5050a51235646b88d50566237a75ec4af00820c2a75dc4af1bd93ae61ec8e009d6f252c10589989d6b25c443b826f13093ace05587e29d6300e46cf4e038a0a380a757c013035d3a561fa8e949d5b0af41624eab858e15ec3654ea982e205e40a94ea79d4e2614159897c9d4f0adc15e89c4940b28147538a0306d620c2753c36d06ce20a2502c833140a0da45134ea591b2267415c897c872b126c18a839507cd3a8e0bb84329d43066c0ab4e9f807e00a402f8dd105f139ae2e58e6a9d3b176c74c4e9b824615ec1514e61834a398274cc19f0911095e299810504ad3a5e0d085a38522168a74ac1010a5e0f52749c64b0ca93a4638485968b47177417045578d821b0c37486dd0aae168c2794e639cc628b2747c36711f53a3613b80ff0a62095a745c3f507f62932744c8a31d0f37a450c4e7f9cfe229a627c1470292313a742c10f07cd387e0c98e1e90bb10e442e4e8387e20fcc45340d78a5e155206ac0d701aa0612740c3f9142539fe1fb889c9cfb064415e85cd04f20b5a73dc451091539e609782ac9cc70d9c503465389da0274167461b820a398a0a5c6530cc1029628385268147048c1638189014a052c05180a90c2a184408c40a58c36185c30885ed014a046273bc03f036d39962768e649ceb037c0c3814c9cbb39740a645f1843e17c2739c21f05450936323824c9cdb110c0c98e6c8c9f04143274e7181a208b2737c10f07c939b61fc8e6b88ee39a638485928c9f117c1638533043e09542d3c64f0b4d399e17982f10859399604e82009cc714cc12a46f78dee01aa72fc3251cbd39862ef848a9cbf16a42d6843102f236924ecc57b0af2276272bc28b05c216ac2d68e569cbb187432b4e5b894a0bea72cc61f0b25186622386189cab06e40fe81fb0b72395272bc1b9040239560be825e9ca7130c02a83169b0f02746c34e51805a393e17d8e4d8102392e30186729c9317943354d419a82327c1e48d2a9c8f1c2423b4e45826211440ab4e4381a203da720c61d0cc9389e0f68dd49c4b389c16f816d02e23892096c5b503fd04ae095812d1b3138fe09881569c7b11ec70681209c77078c6ea4e398a7a170a71bc19d1be938d62d682009c671994718c6c508f538be0978e249c5b00b40414e2b809e01aa37ec2b90df938a622385cb08f1389e2d485ad055a05e40ff4e2583fe16d415642a5824615ec1524e238b2a388637186608d9b1b3434f83d69c2b04c470a4e1f88f6383408f48058b0a10ca37ec57b088e172c402422b8b0604cc11582aa8c473734311461f8c3e1bf270ec1a3012e02f270dc0951be1386625c81c29c2f040408f4705833e1c12210c5790841385619284309c2703840a64e11812a07fa6f5cdc908f1378e0238ddd8bc219a26e7c1a306fa122a6e1c033035d36c6131811e9b1b184c3324d89824a15e41c1841e9b0f13b40ff498d8af2107a495c6e30da120162ca87098dc61afa383c0131bfd1c1622a848a8c4f18dc31347038d961af2380c16b0d9d1bfe06c850f04651bde00c80f88deb116c6d846a98a5e1aa2378c3ed1b191bbe1688dea8dd717446f1408580560212372c45d12551a1e014898c855301e4343428585a20aa2136c28504d91b7e1098804858b0b146ee46d585ca373a320c4df0c8103ee0b980fa8d8f0b9c36a46bb805e370a0f9c1a903e50c8e174832288f3116c23c430585ce0c12185c2e70615095e1648256836f069c0db41b3834e06ca0dac1a703690c7e174831e84a70b2412942a1858e0a82112c1ab044908860d582208d5f0b146c342d7858a0b5a17dc2e505f5199e0178d8885ef0b9417b438d85d60e32183c2e7060d0c26173830887130bac1c4439185d60e421c5c2eb0715108622e8420869711841a546218cce188232cc6670cb1193e333864e82d71b1c0b5461d8d8e1872345c6c70d15197636386ae8c271b1c309400d8cba003232dc65d0cb5180e32e86028bf319742fc46438cba190a2f4c6bb0bd1180635d86008dbb1b7c36e46478dd6)) (q (ReplayFast.packedGroup 6 0x295a30ac46308ca1116222844914dd18361cc817502f611945848af902aa2c0420a86150c1a240a30acb0902922bb2306c3a30fda2c12119c50701a208ca303c6730c06020a302ca1906ce286a152c66f05f1010e021846308ce29441f98a5a811f0ff47454009811e2e8c52e808f17461bc40048bfb02260c045544009811e2e8c00486f108c6119c180840b1552159c0888b6a811f00241cc8bef011e0e945fd846308ce102c2b38b6b1e222c342db85af02ea05ec01b80f701a22d541558b8305c208dc59e829d12f503be02384b30611023e378846308ce10245058a0f07e62fea034c367145d0026604800917460a9456f808f0fda2fec2dd85af0ada212c0348331179901a65418bb500d23004378846708d20cd45f18341146e0fd4519406980e62a0c5da82e7006a0bb4378846708ca10545f78dc71e262d5458681ab047e03140158145022a03bc5b586050c0e17842ff803d008e01fc594809f03ca01a227ec41511ed107e232846906821054480408f8fda023c5e68009174616bc2dd8bfb0ada0ca45548adf0de2060c231846702ea2f8c05b80ab1081023e554841f011e30043f686f117f6212c08984151171023e004808e883f2aa456f800917460a940c1817517c602dc05584fd083e0cec600441f886a105420f8bee89fb1194417441f98022b7c0ba817b1e262c340aa81450fe50a96604846308ce0a9458683c11e390a96604846308ce3c4c5f783a71e3900266048e87001200b456f400d85be0a62004cc09094e0bf433786db001a13dc00482a50a3e091c5c142a598120034004846308ce1bc42a384f7094e0bf43348695018e0e341fa8f2480131bc423184670012151c15284c11d7e2fea152cb0d18122e0c11e8b55027f034401b80f68013302400684f70012129c17e866f0db619cc301851d027e2c3460082a5027a03d2152c33906662b7c5f18bcd00e602b403f413f88ca11a420a8441179a0c9c56f806f010500360048c09094e0bf433786db0cd202fc33986f114fe119c22c846517de0bcc6e38b55001a3c4c586400d89f2182c25382e5047e1aec06285210a3e061c09284fd044a088c220841f057203fc35686b10c9619643108e8d001a0a92004cc09094e0bf433786db0ce6182c33480bf05ca1bc453f846708ca00245f782f31b8e2d540d584f90c1a30047898b0d047e1aec062851f030e04fc1118615088e148230ac46308ce1164232846914c229040828e95011a1a7c30a484b8de216bc23184670b7611945fd856d118e212c53148c788c6119c23288c68c1b3024339860b0c19231e1fa8ed08c1b119c23282f31b8e2d542318f1308ae2c3409e86ba8013302425382fd0cde1b6c33486950de213dc1c4838f018e0024463860d0a3a151c1fa8f28918f1bc42d785bb04c615bc46383f31e5313045fd48c788c61194529460d8de2118c2328a53019304040c983f30b96383c23b40099812129c17e86690d2a13dc1c780c7019200243788389020219bc36d86730c0629fc2d7846308b216ec232846914a628d4463819307e613042a3856f0a3a098c223811b0c1a17b456f808b00fd375e0278dd69d0f0f241d888b991722c32731ca83016d36561cd80131b3d2aee2b384c09507119c2348f0894bb3ac458648c788c6119452985af0b762fec2b683f114a922fe23184651216295c21d8a5c9163141c11948579cc628a2378c6f117f61fb6231846708111bc64588e8708c6119442b845702ea05ec0a985bb07d216bc3788575157622d445887ed118e2e0a45ac46308ca22fc1f588b4918f098c28985b708c605ec1c188b710f22a0c15b889511220a346ca82aa91630fa42d785bb116215b458686f111733c4c5f746678cde199a456c46308d222b2047c33517450236046808f0bc122be36d851c8de32aec231846708ca102c5fd86f1115d22c66048abb0b5e118c2dd8bfb0ada0f04457c8b907e222da456c8ad07e222ba3f6c85706722f8c0c1846302ea11a445888c706d202ec3f648579802118c23288571e4f05d40bd81569187119c2328f0e90af215c79388bf088e230a793c43b0882231a792c40f17f53c8e1708d969e4315bc2074f1d88122fea78dc6a30cd53c461e483b318123a1e1cc8bee9577119c44f4a83833217642bc8439057a3ab471085928087151c231846707fa3a1a002cadf094a001456b8f111e2a3c6c021855315763c7417e86691b422a0a559c04d00d92a0e6ea8e3103d62acc5418ab7096200fc78fc1f903693c760148a831b3b07ac6ea4043800a2b5c7888f1b1e2a2b7c25280431b393c6e1d28f1315a53c6606983a09e2b07246ea4f11800a2b5c56f85af0b762ac47888ae30ada15344cd8247157d3c465588adf000a2b5c1df852b0a8e00bc25282fd0cd617947888d9c9d7f0ff41fa89aa800b2b7c2528f11000a2ac40178f1505fa19ac2f28f0d1b39001656f8f11094a118c2338ebf00522a0c6ea81e108162adc559854703f2001275fcf11094a118c233840b0a8e367475f86d69e27119c2328f129e2f03446e04f1587920ecc5718ad3073314141cc4f1381a60e6a788c1c903b6370c5414f0f85e6371a776c4cd1dda0172786c46308ce3c2e2a3840e958f2b1c6c08ab29e13013c1894d9d894a119c2348ebb158e36046ce8ab28b2f172c2cb4f078872240a782c5850276) (q (ReplayFast.packedGroup 6 0x240ba817b070e002c5848af902aa008c0218b1116122bc40ba817b02aa0fa40508b1116122bc41e184651419028605383c3094600b417e866f0db619cc30186690bc601cc1748a7508ce11642328415082e2c041798dc715d206ac27c80a10a92152c31484dd06361b3c350814107a60f5402283088283118c2338469147610ec47f40a788ce11a425884af15ca360457a40a189f21474220808280872c445848af1078600242d784630b761194582856d0a9a295452d843b1211008e0118b01082a0cdc0c1817508ca2bf40218af515060504543404388ca11a41a08a008047119c2328d9480170e1c01180a100161fb478985af0b7615b4021846517d21054511400b80460e1c00580a11e263c340534141816e02ac41740a788c6119c23280a717fa2fcc1d1884a814f00242a68be9075a0cdc31040a180122f4c05380a10a9a13045e240a78b5e118c23385bb081215b2050c0430fda2f12021c46308ce28a47418a1c8017008c1c3800900863c4c00582e5094a00b40a080a117822f4c1d584f705fa19a4053862903522cd2053c46708d212c42578b1f1b022eaa050c02d001212941728f1308ce1164234807307a229f45f9834907861a1c05086690ce619ac2f18da10cea17e430185e506420c7c053841703b60d1c5d68d81164612c401f8ef9036a3a7c26784cd0a62139407f854b079d0d1e2578041068e0e3c18543d1805a0eac772867f05f90d2600484a51e26118c2338bf3153e0f0c54182fd175a19ac2f2840f07a2151c59181cf1d75050601183870086002c0168009094a3c4c1a48bc117e601cc1e182fd0cd2050454f8a83175a106402383d1164510667898a83175a178c5e08bf308ca1b1c18d8b7f0b1a28920a0cf13015205021c7c4cf00be15242a58ed51d2905061e1802d094a0bf433986030d5a01fa050c02d094a0bf4339860301420202053c02d0282029c03f4349870e0d245e980230086002c0048497071d0f462d7846308ce16ec20788b50add0e3e01684a507560bf433786db08c6119c785851d0b1a2de21a4c38709be2d0424b83870046010c00583ab005a002425282fd0cd21a5420a838f018205d40bd83490062055c0784349870e008c021800b075600b400484a505fa105426f80730cd6179433786db0ce6180c231846708ca2a2c5108f0b092e124c28e84cf088e228402d807e8017118c2338b8f1e16002a081c46708d212c425780ef963636045c5400b974e3c4c5cb800907d2128c1d6841509ee0ba453c845901de0e241c7800b02060d2477286850bd61b6c312851d095612b425785890b161b321a4c4df166503be34a86e10a3a16345b9404380460e1c00485af0b7615b40778b8f174e2e6c2a6804306922c6c1e88b9b08c6119c2328a6314da0fcc46043d18962069c2a684a305d210545cb8659107a13d436485e5099e07246e14349974e2e6c2a68a7908ce11a46c0834917150f3e20c84170e010d26231846708b211942348348808700245d38b9b0a9a0ee453c85bb0b5e15b4231846708b211942348a95004a010c58d8d8117160d265038a29144628741a4834708e211bc20c841707a20f3c380404397362e9c2a684a30962075401f84cf0dae17dc021805e81df16ec1c385af0ada008c004846308d21294016884105fa19a42f180ef092a153c2a68b69115a22bc55181d5007e189c04f80ab06fe2f6a457c1eb1b8522b60048615164a2f1445a8aa31df60d045ed81db0c1b0104252846308d20dfc04f8626892b1254306461588ce11a45928d81175d03be00480ef096212bc35840ef80122ff401684a510820bf4334867517a618542f182e50b7616bc2b6846708ca18342a98b6f115a196424d88af05e6371c5ab81ab0c5203bc7188b2c916b00c40f28ab281df118c232842b01de0fc418d8a20915f119c2348311177522b65fe846308ce11945f9884b882a294c1f88a4a90830f0c1db8bfc892b00b4252846308ca125425884af0d620f0c17e8a5514b619bc21c88ae8d63119c2348b2d1b022eea306c02d094a0b9423384650c1a2f4c5fe83b705fa19a433a86150d620bcc6e38b57035618a4511883d88c6119c234831b148628f41f988ac8d6311945f9841514a9196623384651e3118562338465092e13d47728f1917e5183623184650786295452d843914bd008e1c3860d004600b46cf8b9e8c1b3014004860d1d622e7a306c6b11e262fb427b860d09462f2417483b105fa19a442086288c1b119c23484b1095e2c9c6c08bb2870f00241cc860d1d6218545f68b9f070e0e9441e43878012183475886590c2a2e7c01684a500e60bf43348675070e0c84420c4df16750e1e358839917da0ba41c3846714150e1e1c385e10de22ecc1e6883d8fda2fda378c03d08ce11a418946b183522cea30ac6150d620eac1d186bb8fda2e6a358c39908c6119c5cb83b708122fa230ac65900e60e6430a8415172e129401682fd0ce6180c04186ad82922dfa30ac46502ea05ec30a8157120519661cc8bc117922e3c252802d07560bf433486950cb23bc45a6869f8a0e14a232ccbc907322f041d5865908c6283a32ccbc902ea05ec21c843b02ae242a310c4150306118c0ba846508d228d4529862108da0d041b48baf1cc620f2310c46308ca294c2338a4b17b60fcc45a461588c6119430a8a53088e) (ReplayFast.packedGroup 6 0xf3e082853304ca087c1ea8e070c350f3639584a0871b151c744408d87e202321a4c349071a261c06f8894871b039c07088748693214c46b80e511d50ca61c1843f19790c8645e88c5117a0fbc533424b843e092a18dc44f064a0ba672f848b02da05c421882338b6a3692111c1a50bbe12220f2c379012e068405d41dd833a0b82075c18d029902362e880d6808b13e4111400b81de05d40bd84c70fda02341cc804515ae2fa400580dd06760554263800b17ee051423280eb065213f45e240eb97b6107c1988bc4808b02341cc804501d60cec5f640eb898e03bc1e68467000a0774505404581de0234263804507460f3421a846308ce05d40bd80eb11ea055406e800b03ca293420a846d15960ca456740eb879a118c2338465142e10ec50c4045886a02341cc804502ea05ec2638ad30016051406e81550466013401a82e9022a03ac5b242e982ea10d40bd84c707322b4c00580dd02aa051442a4233953e044c42a41e588ce11941e683a3149502362638005011a07940ee84a5005e0bf433585e50ce617e4334846308ce08cc174830b94160fcc50742e98bc600bc0ee84a50fda03bc55181db0c1a3b8c5ed423383ba22720f2c7ed17360c840ee808d06922a52075c1e500d902361108045808a1fb45924045898e011458d800503ba0c041a48a88808b131c00284c7063612940778a7705ce07d4231846708b211a40ee82fd0cd219cc33785e30d2a182c36d86a704660f441748b23079a0e341c5879f13fe286418584fb0afa023402283cf01d6100c2a88125031a05ac2f686cf0d7a0d1423c42e988ce11941798dc707320ba21e8c46708ca031c0628b231e1e2c4a1e7c0ef08ce131c50583e90b5e118c2dd83cd1bd22c8c1cc856c84670374231846702ea05ec23284350466285c50c843b02aa23d2119c4c7063603bc25281dd05fa19bc36d83cd04662c8a1c7c0df132d0d1e0f5806c863700bc002423388ce119426382f31b8e0e64589823300090ba658982339d8e2cb20eec03b098e08cc0ee80dd08ce11941748347079224c418d8b2c868f119c2328b1b172e0c6e0ef8eaf07350ba618d8ba707820ba45cd431b87920efc1748bfc83bb08cc01d80ef07322e5c59184a5005e0efc5f4831b04422d940ee8a9e86370e641df807517d108ce01d83b307521aea0eec4c103ba04442a38dfa81df131c002823300760d1c07742338076131c0028233063603bc1c782e504660c6c343866b0bca07d423184670816151c0ed8dec871f18541a4c113113903be233846901dd08ce541823281db031c1d480ec83eb12a425884af03ea0c6c6eb84b1095e07d418d8233963a08860f08dc283eb076c1e783e9095e12c42d785bb098e07d41108575022e0d220fac3cf064212c42578113095208cc06e817502f607d40a98143071e213a119c4af095208cc5ba43cf895e12c43f68614868f0f241d986b107320d1a1c7c1df04662c721c3c0dd00090d262a988a6868f119c2348b231b022eb2190c4c700090c6e2338469152e360454442e98b5e118c23385bb1e4108ce233846906210886233846916be360458a41f588ce11a456341039b4217ba034c1a903f21902002c0690016001419d8ac28143046c037cd8d05ad008e011891880d3002c034800515860cdc567406980162ac41b280090b7e16dc0c185af08ce05d40bd8465055a3c4c56d8ab7157e2b4c0ff80bb05be13c403482331572028449d829d04122552034cabf08c611a4571858d14e601a4523400b80121194234800b06660cb4198832700de08840818b3b1666396c0fa8b30844300240c1846302ea05ec232802d173e2e4c05d80ad09e2211c424815708761fd2081c46508d20c9c0378331065a0ccc004810317be2e4c72d8b7d03eb19cc30180c882070cc419683330012040c72d86730c0606f60568ed6820705d40bd8b9f16e6055c0a480ad0012060c0ba80bb09e21fd2064c1490105010e041813d1b81007600e80f8804729c421d8a728017002c0118043005a3c4c19d8b9700120ce40c18175172602ec27880ad0143119c23280a08087002c011833b0012010c2518f130b6e060c0bd80c9171e2e5c08182e909ee00dc5b9807d055a2ccc0d484df03ea126414e8633169219040688d91045a07e40d781bd1635032600484a30b7e16dc0c185af02ea05ec16f81ff055a088418d82fd019219cc3018339010202b45be431b9e260ec41de87ed17d1032600484a31e260bf4339866f0c061b6c04080c9015a13dc19c8bd6844301cc0388b348193020404180c904420afc4e4820d12a5088606485210576272a064c2b51de901fe30382fc8087002c0118009030605d411080b5063602a40ed833b086a119c03f83390bfa010c5c985e50aee18ec347810309e21344031821b06ea210c426828701910c6e19d80431529088618d833b174e375434f807f16e614a40f081eb16662d242fd84f516362d7411b829d04a202fc110431b8012010e252804300fd06ae0548e4e828304f422b40a7896200fc0ea81b4814320fc4238383108501fe231846508ae04f40418ec100e62cd2021ce4b05f5008e0058af900460ce457e834115fa00240c1817508d220ea011c00b0046002c57c8af500e6002401684a505f619cc301846308ca115c09e833900fe2bf40558a83150d008e19d8af08017)))) (q (q (ReplayFast.packedGroup 6 0x165630f85948c8f034c28843f187d225aa125c647049501de2e88076811b145c2e883f10d8e023223cc47902c20a8a4acc965042a25621fac51507ee110c735405985020fd4297810100b1290e37f8e84849b093433149fb8892384a4fbc28107fa286a4bbc20d12952586106896092db213441a48ef856a0adc47746d98c161b624b5c75b064125964ac820912d9209e06f8976901b2034413439f8dc6163a06cc0d9073d25764c28281112521264fb884892b327ec106895c909b28b41068964901b2034105884c9093207c5218832901320244b5821512b12026404884893ef3b7c54b496b93ee08244b54a438416201a4acc20d12b1208e3f388a5041a21ba404c8090416208a2a5c8471486152a472cc2b0152316a470c2b711c92256470889491cf30fc4738d1e952f258c10489e691bb16d42dc88dc947b1dbc138871e92ef087c4bb4613947a228a09bc1370c252a2e2eb82d6951307ac0f0825e823f064c08f45d38ba60b5a541c0ff04a529fe07a80da92d3082c4b44a7d89760c62480c09706b923b62e885d313ed214e0cc818d0326214a473c111196d125e24b83208f3f12ec188479982de1e7a3adc90912011c8e3918d8f13360a1c38e47238eb61e641408722912f0abc15d82bd11cd0e3644b818711d90c861908847071909ee143827b10ed29b64f28a6d144d29e6508820b12bd29de4b2820b145929d615d88fc8d630af43584a718c6201a2537c49d09dd29b6105896094cf014418a4a5f86fa02e252ec21f0c35296e1d984d091670fc4459454b8a9628a2520c27714811b4607084490b960fe436849cb82de272a528c28707f60b12523c4a50d91290e1fd8a0e929309dc4a4491987f60a0448c4a418b8e2902470c0df01ca2382520c18707f6038428a8a1c925715e44954a3d86ce226a420c0ff0a6221023b7c72304ee1dba51ac51b0c19231622188c48c5f126c27742c581c2064415f8449058a198c33286110c3a18ba50ec0ff0a62230250dc5cb01be111c36849cb82fa02ea4e4c2b50145270e7068476934f066c04b8379017512260c984888da3061c23b86c10d7e18446e6862f8c5e046a2a4c45f0a9215e435586d092f711244bbc51d0572048c72e4973896a1352274c4e909412556204857092a7171c28a8554814309e4050493b834a168a050c1910141246607285191181028606f82bb0141242617982ef07bd241e179850f094103ee1458e57037203ea481c44f0915240608583e491eb145c2e884730d821afc37486e30aaa167c6f948eb9462285428c899c91bb10cc0bb83e6919b039407088cc88eb064c07f847491a7145428b88788c3f187c0a6462b9a66351c6978cd70fca18ac75d48c98a36266a2c8c5170b21231e3258254918b0af439548c19db2155245ec2811086206223ace0f08e9043e08782608b2f391c2cb48b98ba2145c45a43d5820a0f5245ac44709ea0b0474848ad916a22b446e48b581be03844d348ad81ca241a44ac8d301c225ca2c8c5910b3e15522d3c04f06b914ce2ea884e84af0b2429985a704ad222e2e5844308ed218e227848489e70d9c0c984f286f7068c04b837b0175213e07f8e1e909703fc23c45d98bb237ac257464d8ba2064c74683fd0c9913ce2ea84f308f501be0c880df057601bc08e481b9b1a0472099c13b02660e7a08fc3fd0ba2047c6d48554901f043c12f47eb880a15d23f2c4b31e051bb60c582bf0589198635586608243068c1be80ba8233037c08c411d8242057408e462f82c205322c5c5cb0b1506d625980470c5e06d2309c1331b31179e2f386130fc609ac3f2461384ee0a0440745e79036266c13487ea87a70f4c4cd897704ee22021e9c3d3050209ac44543d3938609a4464434b869630b40e78c1c8697076c0e68cd084330f4c77b82188253012c1f340e380aa070a061c5d10a6201de28b8e4908f5016628b85c7011611840c785550dda1b9c309868b02d63aac365811b023e0d2c06180770af2037c07180590252179a423c54b1cfd210e0c983fd0a6203fc2e8847b0d822106308864b0dd211e408d823f0aa90e361c68a5a907b14c407f87008cf717440c983fd08f518be317867b08551bae0cc86ea9077383c23d47f581ca046a3cfc17d01691cae6298dc9095d1bae2ec8e33095d1b760d082e08d9b11f41bf46c9805201746e886d48d8f218c23d46c3833602d235dc09503f513ce36186dd09e51ac628b827b1a251abe0b681790169029e014803f014e040c02e46ad8336054a354c02d0d0f373c17d4659807e19a4339866b1b4217e42f28eec8c83064c71e463389463ba2310c071019118660178ee68c2b00b417d44898b8e1222306c5cb1cd917ae1f886a88b170adc30c4589896a1282190c3ed064115f62528e0a83a712c40e94553805636d22a8c02d05f9152e1fe8e808a9310fc6c4452188b61baa28ec2b91d3513f60cf8e7a89f7067c72244f5831a38a226ec4531c2913461728686899b06a432044af8bb21aba18dc377063512b60b68179017512ae25286d4893300c407b44978a8a39ba24ac19d05bd12261fb8e8e88f314c412a4471826210ba237c19f090d11b601a806a872b05dc0b78154821300640848394883f12ec18a441980a2061220bc7e707f220aa20aca2b142a0fe44544403815e02b460643d3896206d21e8c1ef1b85) (ReplayFast.packedGroup 6 0xc9450142f783ce0c9423089fd00c211840f4c5151411079e0f3806108ba02120f3ca1701ab117422d8405144103065ff83c3078e2e847588b0a817f117422d8a20812f16940af81690b3a36aa042ca0d144a14545114051812e37c200eca450a362682008c0110039011601a8e2a8007079c191806100a201140308003017e0182022cac1171a0e2434086770d1e0bfc5498305008a2e22028c1e706460184251846108b60144042834705ed0216030832303ce0144230845f158203045c4808515260bfc346869503d22e541ec8307064a28ca042c333173a29ec22e845b010a2e540f486990d6a11340a48b70810b013c22e845908be116c1ec83171e12126c192835714c20e8406a801301090146199831d173a0eb45ca83c715de034c560846108be116c1b280ad06e21a342f1830517120f6475c839b09360c9418b88391476068c05b805106310c76251846108b60f0c1e48ad9160e00b417d86690cd6178c347830508560dc45d88031009e36f20f3c32300c20c7419981e706de2e641e18bf486df128c2a683b917390c76251846108b60dbc2a68ac1171a0e2434286810d4e19dc3478acf060a0bfc1b883c117122a4c04f8aef006238aa0f3c32300c2128c18e8b9915aa02b40f3436f97322b541978bc286470c8c19d833106de2b545e183890d021a3c17f830115410dbe030836f06e61a3433a84cb07122b641e384a889972f1c1e38eb115ed0dce1b7830100c210ac1e384a905fe0dca254ceb1155d10ae56c82ff15490dbe030830106de07a434b86990d1e1a0c21582ff07122a62215c46108b610ac540436f8602118422f845b09962b44540836f158a12a418244cb8602117c2658389177e2a6417f868d0bc63af41b78ba889970c0434286810d6e1a3c17f8aa50602117422d844d028a0dce7588a8485ff118422d82fe86df0f64505432386760cc4030846108b60c741dc8ad9178e0e24340868f06e202ac1808aa4863b0184230845b159e1a94348836e85ff02ac1b8400389460cbc2a6846108ba0dcc17d86d505fe0bdc00183b1063a2b4434083230cee0c121b9c46108b60d1e335868f06dd0cbe01683890cfe0bea05fc4a3159200b405f866d05f50c8e1978ac51502126c57240c1860a19e434880bf88c2116c27880ad06e501b6230845d00f2137c1914045809e128c278834716b6153c0ec86e100da132c36980bf0d2a293c5ca831707b2126c261839d1c0237fc58c8b4715de030411f8044949f117422f84f7076a0e4457780c1093101b6019804f09622c640f0806c8dc3013c1a38b5b149e2e5427b81e90d2a1b84319824316e1293e22f83d9149d0d1e019834695cb0c5c56a4acf88be116c7804aab88ba116c22984551441285e22e845f142d1a4e230845f13fd153622f845b077a153417b8f1b07fd0e26230845d16110cbe5688aaf158a3ae456a430788ba2832022c251008907a622e845f09ee0e220f3c46108b60dc433682f6810b068c0354061959e2e94030830115550186230845b085602145b68af5161e044434985f9015e075c0304085959e2e9457a8b0f08c211741838aab03ce1a3434986750c062b84055808516122f42042c32f010a300a0f3c1e715ca301a0f3caf5161e0c1c555802708c2116c0f481c903ce2cac057803f06e201742fc869283d30c1c555846108b607a4254c6790d2210ae057837083d307a426c84b717710c1e567830117490c16230845f1d9907a6230845f060a0c1c21584a900822cac26c81e915552c26039831c960305142264afd88ba117c063838a8d6719d43594af5959e3ac45d24ae588c2116c1b7c4f106dd2b7e230845b14052b5e0208306959f2b84056802d08c2116c1b886930c063b5c59f4939804a0172475c4b1007e19a476d8da11ced17660cc85d880ab015447549218a7215ba475c4c306291f0e2a083e4872f0e5c06d47c191d623244c88517142514663e087c30fba14643b547c191921f0428b876091931454464466d8d2219b2401c5030a02170a150c579087a163a0a5c14b05411fde2e584430a3615ec73484728a6f2da45b381848a6b14dc29a84a08dbb177436e479f8baa065c1b6847a80c714e41f2406180c60004030406f84f201ba104c7f71242200c104893886230c443cf891d897e170a3fecea7159d1fde3fe821504161fda3fec91d041a1ff2567c9eb055e275a565ce0909a92b1e24d84d494cf126c5334ac39056284410a89de94e7002c0044a6b896e136248aca6b14e6110448a4ab79456279415f88f891db129430a45eb886e17aa425c5cf11d914f613b884a821314f4084480f8a8a203a071c4c301c504a6027812892af1f243e783830f7d24f649e895712c6080c4f34957840e08444ab4aa98d6a19b254bc3b518c528f604a80b48c27184c4524a1d80f23b4a053c1f903aa029a4dac9b5182a30641d88c1a936b26d41e483b3188526d661c83b5186925ae50889fd06ce283a4b2c4b509b124f648f893504162502363ca1907de228a287c943127a0fdc49f40d98a1e03621c6c6c70719214e13b8a1c871b214c1c64859997a0ec465640eb824a10ec075484793ca21644f3454b908e152c45148b787ca0c823b7ca3d050e1dba459c9bb06ce26d242cc36713b90fb6192835c811f023c1f688b3116d1b1e42981910316216230fc57b0246)) (q (ReplayFast.packedGroup 6 0xe9e66781f919c50e86016839b894a12c43434393815a00b403880810bf6180c318867303e6124417d438f812a0802087c545021d0dce15b821f0be23a4c30d436f9bf2133a1acca431b710a8e46a889711de238a064c0730191094e2338e3882c3087c36086bd0c961944151816104a606c40fe4357812a04821aacda301ed0d1e15585830a510c8e2cf82a2863b126c2944317856e05a2183c4d309410ba6193833c85cb12942538d848497345c69083b3191d031624e84d6817700ac0a18082808f011c1b2818308c605d423480bb1409011e5ef8adb00762e7c1748009094a001401782fb0cd20cb45e48073167600ec5cf82e9000a00bc062800903ea129417281a909be178431486f104962ecc602804714e50bfe0d480710bc10ba601d8b9f07a22a9c01482ff05f20ba433942ff80762e7c1968bc915b601cc17f84a7180a118c233839917da0e945fb8563080d0ba656d83d1154e180c05482e885ff2b6c1e88aa7005206aa174ced71675092672686d4818b031c0628248849713e427b824996a6230c5f642338b96165a0c6c4930c6207ca0b4c26b043e15ec28b81690c8a09220b4c6490ca211e209cc24b0ca90356223818d1cd5028621e86e4803b1aac34e400388c20284001845d0272007422f80d514710286050801d0272035620280d481430d9400e844f1cc204e41f4800308c205a42ce845f13da10342ed8705115623fc050899e8273000c230845d14020d9400e848d0006118409c8233090a176c4fe8a0913ba281c528889a8467113c00e413986ca000c230801d11e211442374021827200820b2caa90899018617b80610861007656f8003803a14a4001409783420b6200ec01d012e176c06a415f8b2638842e94097817e000c282801d0b5a16a41b28325012d04ee47c838f1145025e1ad82ff1b49007609d801d012d04ee00e845d0636283209ac26305b90216281850508e100e609d85850555007601c801d08be116c45d845f0072116c00e8003010a243422e8a610a52140c26e408588be116c4d5845f08b6144c2d0816502be167453482c1018100e618d8a17003b11741b2801d02e2021401c80bf1b4e10145114039810a117422d8a21003a05c41b28da707d2151c042803881ab14ac0014085810a0d94192835b061a0bbc00e818108b2000c40184a0810b00740be80030a2616840b2815f0b3a116c2dc85b506b20f9404284051146137447c8a2b01820b044cb40858b7200740be835907ca0c6c208401d810a0d9418380850b6a007409a823307b20d540d28eff0006144c2d0816502be167422d8a2b114623e406a89d084670d941f6413586360212060c4490181035622482b9018339644fd403988ba00e2042c01d07d2117406a8085144600e645080390502265201cc45d1446000c28985a502be05a42ce83650071021600e80d5082100e646080e10e0a23da00ec00308ba116c1b2801d010a16e401c850507c605bc6d38a20810b00741b28da506ca02fc199848480c30bc4250401d86ca0c1c0018365003a141401cc5b9121213a200ec5b905d20f8c1aa823280070d9400e80850182218c04280c1089e000c1b2801d010a030418e85a900c21184243816d08620c5c4fe400386ca007404280c1064616ac18e800300c211846cf844f001e00e4243816f07ca37dc09a89fc8647118422f89ff063b030418d8084826b2fe41e08b0a804304d40104317862e0ef41dc83a7173a108c5ca431797320ec41e18be708462fd2060c46108b6280c042801d06ca0304179831707260c7418684a0863b13a4167817d0f86128218bc45f08b62862060c45f08b60c5c03080c1149a146c4d5423382ee05f41198432862f021400e836505d20c5c2dc85b506aa3a8c1f1431786ca021418b817d060d0c5e1b2801d05d202141f185b305fe0c1e1928da485ff05e41ab843285d30f841ef817d0b720b3a0f4ce2305ad0216030845d141a1174512851b13290076042845d08b6007451041e786b60d742dc817d07cd0076042801d08b628aa060c45f08b629a200ec0c1010a018422f845b0a3626ac0f381e906ca007417f82ef060e0d940f3801d03d20bfc1ed82ef034a0304042815f08b616d477f88f913a213a428888a3043a03844bd41e986ca01840f380850182007428d82f303d20f641c984e906b507a622f845b13550076230845b010a018400e80c0834b04ec40240c1810a025e22d8a0e810b118422f808503d2030404b831b14650306230845f063628fa04bc0970bb60d940f484fd010a079c1f4800300c2118422f82e902da05bc0b8847f034a10c421680c10b6616d41ce856b1b4a097445588ff13da270413782c485d307a404b83650bb6240a0f4c085142d025e0428061012e113c22e845f14c6292c28a8a64812f021450b81e706ca0ba4349808580c2101404b83650006079c18b808501820c7423081e8863b0d6c18684d4810b0184202845d01090c5e0308003080a025c22e8973018202162278084860f0d6c6d283d9061a05e417b843283d307a450342ff91ba0d6a04bc097080a018422e844f14aa295c28b89a285ef1604250409780060fa420283651cc2284c230836513fa22744ef8287012e015c0578e1d1055079e22f846103ce0c944ff81e7064a018423082f705fe101451b88c914910bfe230845b03ce) (q (ReplayFast.packedGroup 6 0x69c2aa85310ee112760c9883a860701ac18140eb833628f206ac187031e1c3a041c1a705e20bcc131872301aa1cc416e8def0faa1d0c2e581930582111c06f84770d7e3734075851f0105035613181a70a2e0a0416e872f1bde1c6c16080d50af615e42a743cd893e127417782f30a5e14c41e68e850e3d17ce13e82891335178617782f30a5e14c432445a588be11743e245a386fa165a0b0c2ef05e205822cbc2ed05e20cf22a9c2870dd9153e17882f30ced147e15c89f283430bbc17987731d0a1eba0b3c167010e06840ad82d900ae36c2048c4e70121135e0d3804287df1f147428778873f0e7c35f43a3834e035473581930e350e16463865486d30ea46ab42e5874632a20d3c1a70e4a0fbc3ce41a78f42069c3ce42e381161c4a0d3c3e90b4a1c941fd87a8818b0afc73a8e411cf902ee27287b481071e3c0d287d080870c0c17680430c8a07bc0f58d5d1a2e020c6af85730a9e266c1218d2a81070bb402183030c8a07ac68b849f070a1492021c04305e234d40218303093e0bc40418d75115e165c68e40838086135c0168369094e0bf4253804306d20bcc1788d6d09ee135c18186730cde182c36d85531966367468e82430c66147c6b9854703de0312021c08305ca135c039802d003e185433986030085020e181822105ca135c01681a705f601cc33486730c62180c04180bb110e01a463e41a780e600b417182ef05e634ec6988c9f19a6186406381a71bc50b96181849f094a19140f781eb05ca349c69f85978b461492279c12f054d0e16176838489af00540d784f3060607ac3ae80970f2e135c62d44f38b2e0c0a158c5dd1bb10a8e15182b086071d7427987a90606127c17687ab0a4a145c6af44f38c8a0bcc17683031aaa127c00f85a50f421d742798d17051e08c43b88cfb043e19b41c1879c89e70bb41818263070b168c69543038be60c0c1c2875d0f2e0af43d5438585a602343a5820d0f4d0c0e00a81af0c2e0bbc17987110f320f843d080b90e160b8c17883790f360c0c2798c41181a0e140398c3c870b00b404085fb0c061784339838505f113ce38880b90f4e0de43cd84e306fa1e940e486c9094a13cc39245f3802a06bc0e4861705e230c469a80290082188c02e85f30bfe3b846304623986202a4630461785de30ec01482f31ace0bc46b18ceb18ce137c0548ed70e2217ec05c83390cea3b946b545a385aa15fe3cb851d8bba0b6a26bc2790e490da617682f105e6352c1d88d6c83130bb417989f51abe330c1d98d7e82c30de4480408d811a1e5c0d082df0b5a38420a6c7390e8a0c5c39b40c1830e1dac28c80c10ec104162048efd07cd02363cb84d70e220414046873b029a1da40b082130e8d0586388814d0ed2067421a85a30ed6266c29885c9013a1d7c27184611c4a37843ac87671d561af46ed414d849e1c4421a809d05e20bcc22a8e251bde125413185a90b5a177477f857f013a05343ec87d50f1e27646ed82b702c1053618b87210f1a1e143c5836b10850236082879709ae1c4421a814d0e3637bc0ce809d1c4a0b7c38e85dd1bc21cbc0cb8369031202343be4189832e0da46ed86bf0dc602343c0876d0efe15ec15b8df2811b098c24f849d05de0bcc74283cd0e6602343984169833a168a0a6ce25013a10d438881690e6e1e043ab876d033a378424a82b705b21dec2ee836904c61dfc1fe88f4820b1e5c26b8711086a027417782f303123894082851d0c4605a43b987570eda118404582b701be0b1c091857b029a185c30e85ed0df603f40808df30eee1dfc29c83e68c4700543c080fb035d14760828e250e22027409e851d0f6e18a43c8451d831210d428e87850eb2118404582c104d2188c0928789089e1e2c36887868c4703fc16486231ce9147607f82c9031210d409182b9104e1d7c230808b0bda185c4fd8760820b1c4404e810501161c9a082c711020a1c7c0b4c0fb0c89041604e81691c4a0414091872082d3118439341059c4a0b240c487330e420ae4082816b0cae147410f871c820b127c24e82ef05e603f408283cd07ce14e439881690e391a062dc81fc8cef1cb40d287208cdb0bc41798783034a1e8a324c77b1d0a1f1a26bc797013a378417682f109ad15fe3ed87910f6e1f4c3ee87330f02138c2e782c7024e1184045857f031e20f21b4c36906da1ed2322c015035d13d637e84f48c5311843b587450e6603fc06f82691391174e2e98449088e1ef22e9c73f08861d022d2c5391211168622885828b3b14e42028908813b13b417782f1013a0d8a2cbc01b002a01aa2c2c1ef1ba9160e0988e668b030bbc17980ff020215363ba8e850f71144614682da89fb071473242a3857e0a8a158c2a3112e0ac227cc2b307e9052e2bd814a89af0dfc19e44cf9cca107c1004207840e201a265c8cb0b1624ca254cd511afa0f2465b4491858227da243c85f041a1f82119c51b07f208ca216c487131610b440b4487890e20441098924890f084410a87f8890b115c174447f84222082119c443046511e6456885b01ce2202238c1710b5a07fa237c5b90b5a15d222cc26912a110b61078928884720fc2118946885735042158c97077a3292215c3bf078234ba211c20f13e10fb61098215126d0f7e2da81fc877332bc1dc8cac84071b7c1ef8205040620921efc80b041e256a1edc02f05f5) (ReplayFast.packedGroup 6 0x6e21183ed08fe200200ac75d034e010c04880a1002a113c20440158122069c021801d0036007c00a82f30f421e8c3ce80f70e4a03941c18c8d0ace32fc28d87aa8143024406080a0812302440d387a7003a006c17782f105e63a142ce81e70ee21e743cd87a50e4a03fc2ea83670175030604881a7003a0bc4179841306c2399c2c185a902da122c336873b0f561e9439282b5143502860d380c1008502460d380430142006c23e859d01221684060c015003e03dc00e801b05da0bcc3d087250f3a1e8c0728383191a32a465e8567078632fa048c47d06fa006c39d8015003e03dc2ce801d034e0bcc3d087250f3a040406a80df0652046c336860f01220ad46e689fb0f55028605087a48177039424e40a1817619141b2801b01821e5c14880a081831e9c00e81a70dd6085415e87188177006c05d87971d2e191205dc3650f4e00740d386eb04160af415d82af0eaa1d143c880951c5d028628e801a813b0d8c1bf401d803a1c92048c12702461e8c39d85a10811007600e82790eb9023629d825e8107172c23b401d84c615fc00dc7ab003a1e7421e801b0cd9007604187a50f3a1ea428a84d7093e148c00e879d003e0bb400a82f3011a11f46a98d79076603dc65c408d8f3a127c291801f05da005417980f710d1020e26b846b082100763ce8365093e148c00d87a9003a02340508091013a02ec1a0808281770ecc00f801505de03cc658409d8f521eac2e382ef0122127c29182f31ad200741a08bf101420d9400d82f1013a19b43cd873b0f420d6c29784e10a91024604887a88143028428c8455003a0d9424f85230f52069c17782f105e602ec6bf8d690682102c1e581e701f902ee2298455003a127c29187a9026a03041c180ba826b11541778341176e04d43e683670f9d04d61a1841b07061eac00182ef05e6171c15086f30d9614c42f083670f923a143be408d811a02842298519093e148c17682f31ab2023405082f106ca0bbc6a480c10706115405d40fd8f6e06843d980890e4d02ee3cd836505de0bc4179816103ce1c5405d87c681830d9417782f105e61ec422a816103ce1f3438b80bb86da255a050c3650b2d023624f85230f520bb4179808d01223562046c2ed093e148c04682f106ca0bbc6a4801b0f52020e041809d85de0bc417983cb03ce06843db873d14821c9a046c01d06ca127c291801b0f52007c00a82ef05e20bcc28a83b50f2206943e983830f96079c3db80f30bfd007624f852305da0bc400e85191a9d007624f852305e20bcc04685191ae20eac00e8453093e148c17982f10a3235c41d5801d011a115424f852305e214641798d7107560ecc1778d65179e069c6ba800306ca1ea417782f105e6102c74281e7013a171c05d85e10f9a02843d940bb8f52171c05d871f0ef2064c15087090a4102ee3d485c70006006c29880890e4e153c050c34512560a82044c531011102760d387d70e661e042e8819310a502363d4808d012314543d5408d893e148c00f801505e20bcc6b883b301e632d2041c7a1070619b200ec2ed05e20bcc6a68d6f076235da00dc79d003a020c22a85a305de0bcc00d8e85093e0a6c2d0858708c61ea43d585c70af60b1c28a8091011a1e5c16585df1cc20ddc0508a6f0b8614b409a851f0dce1b2c22e87a2812315ec16982b30ede02440ca81910e19024628a85c7034e0b5c0af8663087a1ba41f7895281071ea4041873f093e148c14d81a7003e005417782f301f21cd40c4814d1d0a103200ec7ab0af6020c3d4801d0e821cfc2e985150e6a0adc1d1401d812200743d587a9013a05ac3ba83170ec102763d487ab093e148c14d801f0a2a110c0b582351a0633cc14e8d44811309dc244401d8f3a10d4229801d02d61ea43d585c7058e069c17782f30122116c04e808d0f2e02ec296853107de0f9c3a4812701fa0f340c984770d821af430885ed0112059c38840bb886a02ec22d85150b8e15ec16386cb0de6163a05dc09d0f2e023421a85c7034e0bbc17882f309c202840f3836306ca05f423983e70d8216ac374895304c60772050c60b01761d3204ec57b033213e2048c7ab0f5205ac3bd83170ecd00760b587ab0f52069c048809d0f8e17843e6877b07aa0074050409d8f561ea40b5809101821ddc18b8762812316943d487ab0b8e15ec16381a70a9a1ef43dd87b90eea027409387ad02ba199436784e70e9e0234159809082bb1b14350865d08ee11cc210815d06820f5a04ec1a7013a05843a787130f7e1e7c272870282d70bbc1798e85034e101c02140c18b4a1eac3d485eb01820adc3b240c18bd614bc28a85c70af60fd42c9819703321bcc38b808d1d5605843a884e70f61006e22a85a30035024613884ae81071eac04184490f39020e04187290106153415c87a90b8e15ec09182c7030e1604060874f01221eb40b5816101121c4a0b5c1a705de0bc417986f50f7a0ddc18d81e706b6169427087008123118404840c18b02061c3d481a7013a02343d682870e56154c23087bd0cca05ac1ab82e281070ae43d485150b8e15ec2c986fb0c3a1be43748123034e030473a8083079a1552060c0c10e39006e0d3801b002a1034181454d8f520bbc179854c87ab0e0c1ea454d8a5e14c42a6460b89c6139c3a943ef85de0bcc297853107dd17fe1a082ed05de32c41d88ca68a3f))))) (q (q (q (ReplayFast.packedGroup 6 0x5d40bd800507ae14da002c00507ee0022005c00500120fdc005800500120e6400985bf030616bc0ba8be9001e103471d82e1040202d4424400f801a119c232887910fa0e0c43d400b8016045c006846308ce21e443f83eb10f5002e231818308d2002c07a80bd0d860dfa005c399153e0014004800d080e2a1c1d48878800b004c2638005001e010c023800b06762d72005c1750026131c002800f0056010c0238399001a060c088800b172e0cd456980b71d662f5a005c4c7000a031c088800b03aa03bc013800d0086011c231846500be17d4304814101d100ae00984c7000a003c01d8a94801f002c1cc846308ce003c204802a801f129401781f5098e118c23380ef03aa003c03c840b0a8e37b436b85f70ce2017c268811107662d9203cc18302fe05d40bd853717d2074452d402b805e00345478a9f1546074c36c80ec8027106c021804708c605d40bd846502a6115a007c00901de07d42318467000a0d5c047836e801b003403c800f0732230c5ab400f80f2070c0068043008e004c5ab8b51168a22bc546800f001229cc015833b169100ae0ea81f50386106c0068ae9004e08e2007c1c3083600345748027018e0bac0f68de5035e2d24007831915722d2c0a1804102be2cba009c0790386106c2db817b04620ab401583d103da37940d7843d001e004c18c88b117762c445f98ae316822ab45d382e70082031c0a1815f85fe17ec0af402b8b6e05ec15680790086011c11f833b000a00ac12280090386106c0d58bf316822ab45d3893105d6031c0d4807101de37742684245915e070a11fc5b702f60ab403c8ae30357070c28381aa847312941d9865909a108c603c8b870a0e070c2db817b055a06ae458822f002606bc14780a480f3070c20d846708ca06ac7878079000a091c55f846508ce070c20d81ab1e1e01e4002824716fe031c27b82eb0012128c0fa802b166206a403882310c4a17a407788af152108c6021804709be0ccc5bc41ab801a2d141238ae880f3070c0f681af001e0c641e8841b1bca10f403c824716fe2a445b98abf16ea0bac06383b5094e010417e866905fe2cc203cc1c303da0f4420d8de5087a010c0238a8715e22ac4253833315f22b9c03c81aa838700340e185b702fe05ec2dd8b4304622dbc5ac824715d6001471d825f055a39c2118c1c3001a2d0c28385bb02fe08e453981b104be08c400981af0b7e119c2dd846905f207c478484c48473070c2328467001a2d0c7878b6504722bac0bd818302fe05d41fb853707520f441fa889c8473070c006813f168500360e1818308c611a411c823d047608fc0068aeb000a0f4407a86c3084508fe5888245070d00360068004847308740e185b702f608e411f8b5905562e1c1cc88af16fe2a44013800d001229cc0fa81d5007e2aec5c084190752017c2f78da11cee087c448400d8aca07b42d78175001909167138b6e8473070c5ac8aed1c4e00120e1c245047217042df85b7030616bc21f83d503c606bc00781ff038510fe0ba823907a2060c05a82630b5e0b842df8201109109160ba817f04c616ec12281b104be16bc231846705c225546cb4245847210fc122824315da38ec58b443f84722cb471d8b1104822e1a11cc005048a090411c8a73170d08e611c85bb04c616bc2b7817f0362097c21f4239800a08e4120869f168910fe0ba8f22887b10f40178029150d10f6578802715290c662338469096e0c6221bc18302fe118c233817502f60c844418536885f0c8429b442386fe28145b1440d830605fc0ba817b0819108625c84d88837389c1c340bd8306118c0ba8469017a281454e44199522044c5c0440d8a6e2a8c0888b04880f118c23383210aca0fd45758117150d0fd60898115151d010e1fa8043080e22fa021c46308ca010c2068437087a245a206c46508c6010c4898443121d101e1fa846308ca101c7838904880f118c23284470882294a1fbc56309810fd621a8f2681df00fc02080ee87df115474e43ed9982362c65643cd88820f321ebc993132e0fac4c8405380a610621eac1b1097a12e45394139827217c21e6c125131a1984376435f81c60d7c02a43cb81fe12721d1c35900aa203a1b9c5b90b5a15ba1abc0271ddd0c1e25d891c802b00541834061802a018217bc01505ed008600a8020868b005429a4137802a04da095c01502550d0e00a84e8865300542c44323802a13aa181c0150ddd041e00a81068217005408542f9802a1282179c3f90fe903ce331865f0c96194407942e9885e0ba2151c2d305450bc601682f883a3074447542ef8bba1442001c00315f50bb60018b9085c7000c54d42b980062f82150c00317b90a6e0018b20850f000c5a7427180062d8212bc003166d09560018acc846b000c5de421980062f52104c00317c9080e0018bd883cf005463941dd8b8e16420d3c2b90c3d069613588408343073c10c41998582286a0cac5cb1169062622f825682d70a04421416780062dea0b0c13108a63a820afc02d1d81057612d82590b5605bc170414d8522147209ac19d1c7d049e2d6817105c1046e1fb888a81fb11546c940f38646095206ac55b0abe170a060ca2b11f2110451040bb878a0ecc69140a18b7216b42b64091941a273450a8a0b06e626da021c43f0889007e1018208803b007415e82bb121500764d482bf11b5) (ReplayFast.packedGroup 6 0x6b40ef81fb02f205f406d422f852636cc117401b85ee0cd420c80a103fa07fc0ef8179055a006a0a9c17102a50cd614c8295035a077c114c68104510bde6c380371c6207f418181fb01a216e40be88df1bce0f8c151822f80160dfc5028d36818b0e342ec8a2b079a23e451088a3045e1074062401b87ee10ac00d42eb99aa30cc6968ce7014e350a068c1fd060607ec2dc85b503ce03443234229860607ec0be822903cd0b0675282c111c223f2160c2c1056a275a166c813130a08544cc41d1945e28ac1b38a0882a31ffc4a0836d127d053e17281d0801f05440a7800e8217043c1708db280fb01f408542b39ce2366c2868e78826704cc21f82bd055e276a099c2b31311036678280d9059a0a9c2858132813b0cb404e42e789920ef2170c0d91e0a1bfa009c5b30b7216f400942bf85ee10ca147c2e705d62a5c632427f857e0cd20d4c1a9015a02bc605427b8a721faa02fc40900be0f9a0e9ceb5073a074a041c5cb073e020a0bac17504f60f5c4cd422786d2089a13ac2e1190a0a3c64a427382fa0e62130c27304fe09d2005c00b04c1044e6148113191509f63ff8935042a250211cc23904bd09ce433892d04ee250a133c27304ce219c134892c84cf09f4133888884e725c443b8273124d09fe2f9827f06b90ace4c082b313590da622489eb058223a2172cd8b06d20eec17243699b160da41f64453995632ec1d58cc083a307446954387870e0912224c2bd14e90f3647c8a21079a28aa222c8470576103221fc9c7056e27e2151cea70ffa267200ec01d13bd07a64c3897f1352269446d82a30af6111c0f4435589da29f213ac99b04ea266c491827710c1094e2d582da811f094c04783c706a910f62ed852a887718f410b42898b7a16c42b74275851209d20c4c4e303110d76133888c86b7113c422430b8c5e00ba130c30b113908a61148260824f0d74093835a886f066c702411d823a064c4e1442f8bba125213ac27510e5108e27e8652883731ac0a18cc0883316cc2d4856c823f14c407f811e881b217447c440b841a246a203c343059d0f0626686351d95008e235802285e7064c179426d878209b20fac28103e909260148248877b173c2ab4347825e0d1a1dcc2b70fed07066dc81c1120d0e1e1db8386848b0ef412283b8877b356c6af83c719550ea62038c85075234521c3c3bd070d101e1d283bf19190fee6fe8e1887ef0a8c1fb4107820e09721fbcea713d50fd644980df11d10d561d783551ab10fce61981db1a850fae6788c451b0a357c0538cda87af09e445343d587d222da1dac26f04f225d21ceceb504ca09e44444335873a24fc2ec8934857f232c4a282bf126908be4f28ab7045d035606a82cc83d3062c0f4422f945603040f44109845a042411742c59456228c50789e5058a23e20f4c5cd03d105ce0b98a2a84a721a419a89b3011d089e46c8985057e2672009c2530025035611382928183030406a88fd087628921cec945127e111c465439982ee01f4083436f9196219c4a28927033224fa015c19d124200aa0e3c7c3038d0c6611c825c860f0c1c418411982320c64140845886330c6443840e781ce0dbc44e40e7919a2144073886a870f091466240238046111c21c891087070d142b6431984d621b20b9c9d113720c644cb40b582e6060405a436f929a037c4684223891a0ce4111435787d2125a1aac3c5011d0cd604783c910d10c7e515831f1461094e129854105f10c7e4ce88a902d626fa183c3071025006600c8dba8467064c1194319862e28a2188c8a9111e0c5c44443078fe220dc3f3849110690bfe11582f885d70ecc1e48c6885cf312c62883b118990b8617083c5078e346a170cd19079234a2147c3c3192109b61e483c71ab509161df83c10776358202fc05f062908fe23a89b08473150c29f82f88463173c2e88a2683eb0fec072811c81b7036c0f341d5915a11e444e41d3936209a444941d19b1634f41e28c9e826f04dc15641c3868a15ba0d7c2d905b605c471a41ab8d5e1ab20d4c1a918bd05fe25884f102fd06a605680a9185d06762d985a90add06160278055099d060e01f805c82ff1294343417b894a1aa20bac95d13d1057e02485a6828305040af87e301ce1f7a0afc0e101ca1fba0a0c7e9102a037c3f9411993362524435404b8096272c03540ef8a0e005405240ed868220a2074c999131e0d9c4cb40d5888e10e447b40c7804a36da05ec28f1ca902de407839c811f023c05b8cbf078632a205bc3ab075a32ba047c859198901e60c582790231014e0ce8e04800b0014029405f800a0c1a023c00501a9010e0028354805f0014401402b800a0c42013c0051b59004e00285c2801f00140c2400d868a15c2004c493063d0016004800d0026118c233840f02ea05fc0bd81830a6e00142d785bb0066003c54482e1086d003e002817f0b5e05d42dd8ab304be0b84136400d800a22bc3f680050b5e16ec1e8857480171b1c1f583f9113d00260068877001a118c233899307e6265a002c5af02ea004c005838705c216ec0bf8e3b04be00142318467001e102c4418008801f16bc23184670b762552005c46308ce10240098005001a16bc23184670b7615c44cd832117fa1034469888480130014009818302fe16bc231846702ea05ec2dd8571085d00160058013001a060c0bf846308ce)) (q (ReplayFast.packedGroup 6 0xb54432421b83c6108210bc057021b0cdc05c4031806204320d9c0411271001e62b8007042e309c6e181e1199607240568d0107a234140d9833719f906ce25880c319ee00b425282fb073619a4335820d1b4217943f281b31bda33fc13580d11295001e10b8c2707a234140618cf703b2085c61383d11a0a33e40618cf7000e086c0f08ccb05aa12c41238cde8437085c6e18c26800f085c6138cf9000e000404085fd0c76370c0618cf703c2332c7758cde831b0b540eb803f1dd607e4123818d0c71085e0128cf919be02a476b85fd0c76085c67e8de50392030c67b82d51dd6086c66581e31a0a13c414a421799be00940548ed70c0619cc2fe863b19f2030c67b84ab1a0a075c16a8eeb042e332c0fb829783c60fea14ac3371a0109660f5825885271bfc7428108851f203c07183588513211c3098857081a03a4425806e84ff370c6e5425b84b6141c17c426f8c26211c13788b3076a184a13ec4511d3102de05b8dc484f70c341f2427391f61fc410a88e884b3079c05c424b8c0a27fa124c249189e106a124cc9f18c2051469e42479e3e07e421d862c845708ac52c423d8ac62b2a11dc3a9049508be2948572845725a44f742299a16344c1d88d06841f346405d8c908027004c1f3407b80f610a419341fd837239920f9c3af1a2907a622d845f08c228ea0f3c3370035070668884f11a1106fe6888d0718b20e8466641a59d8606fc48340eb81d61852046c273011906661f48386832f0fa417241958bb609ea015c289005505de0e0880e82b70b6c23882d880fb05dc0be807c828f04640a48147188d04d60388ec112f207ca08ccc831a1e051462c411782320f4c10685e68217045408b8c16802716ac00940eb805a181a062c27304b1030e01d801a814f204c4bb8998813720dc4f58215145d008601082be803722bc00d407781a23b3a02dc9591019014e181822b0135006e00d8a5f00363784053401b8036014c02d81ed0562136a02dc0530036098c0f684db14d613642b58569051a125416f810b02de1f0c005807700b5014e00d8053014e2594210838f1279029e050805383da006e00d8de100a502464a284cb127d014e00d805302b605e46e583391d4237642d4832d086203041b282b1014e02441f982ad0581029e6ec85a90862030404f81df055a0b0417540538036098c02982ef0bba0a4424a810b014e0d945028151084601dc20b836d040a258a03bc07706da28bc45288fb03322662053c10b00b60fa41c18513082a029c1fc8991032a23ca053c855032a21da02dc36f00b603ac418405b80ee020c02d80a70b96213c44a8640814f28bc29989be8107084c45240778fe220dc3f381991025014e00d80a70a96014c24a85a9140a137403b8083106101de03b80838822100a03bc8370fce20d44178813032615e421c85170105014e2a580530216098c02980c3032e12542e280771286084c516407788f61afc37186c10dd203140d2851700ee07742cf82b70b1e10d421c81351c6e273a0d2c99905ce249a062ca2f05ce2512061c8330fce20d43ff84c90cf60ff41de4053892a1714131828b063e152c0618831114628a40b989971372063c28b805301ba214a061c1e7032e12542e2847b0d82184406180c5133626f407f82f3142503160cb84950b8a11ec35f86e30d821ba42d680c5034a07744dd82b7041a26bc712894e818b26644b880c5041a193406e894b03623aa410040c39112229c061887683cf1f9c41a88bd1025042e0858830814f029c183410b927e03ae1098a26814f152c20880a6818b21dc1e58970814f1f042958c6d0152311204dc1e703f502464a28943124e24fc45c88ca811f102c497401f93d628bc10589668037006c52f80a10036023c00f81ad109207ec181817902fa079c07e85050a0e29fa047c01b14be028400d8a5f1092007c0d681c90036098c0fb82290d7607ec19a80c503fa05e404d80fd0a8e042c20285b506aa0ab41f48227059a18ac04781a90282029a047c339065a10c4048851b011e27ac4eb89bf143e0e041e7401f8036297c0ef80eb003d042e2ed838281d7077c00d80a1034628f2050c27d014220cc108881e81b713c441940d5800e092205ac215137502667298db31d9d006e04c80b906ca1abc00d83e904c603540d58227016a0b12053cc79192e328c60980a718e102d637580b513bd026604c8075003502d64f589850466224a050c213041e279a04cc01b07d2098c04c82e1027e2b0c14789b5015220c440f8813118a20da04cc8491b0e0dfc50280c5014206b40ef830303f605e40be80991d52079c1cb8484814310b405a80a081a3361c02a830314ce07ea062c0371c62034205ac0b51902091c68040b5847608f465c401d803a0fdc06c808e814330bc69c81db04f9006e05080b9016a006c06285290a560de42b0830a818b028435780b901aa06ac1b2826301b6106415683f7085607a419c832d0862031206dc09f052a0a640ef810b06421f041f540d581ea0ce475040c58182328406283f48143212400dc26300361abc35d80b901d638440ef83650b6a0c8c19c80d5065a0fdc13f843101820fca00dcd8705ee006c0ac83331d5207fc0fd8e2f0646077c19c835f01421414151822e81432814050829706ae12a4561401b85ee361c00d852911be141c6f383f7045e) (q (ReplayFast.packedGroup 6 0x7240758213040d00f60e48dc300b607641a5803f0079016e04d803d1842072c02d409b807a075c02dc34b007f0bd400d403d839200f40ed81cd1bca336201ec1c9007a073c6f28c1e807b07246f28c3680170f0c00040098012002c19c8c9c801700241b2800b192e0ccc00d8c491936320c01680ad00e602042fe86030aee19cc4768ca3007a016c60981d700ba1ffc01f81e318e1016e0048c490016325c01680ad0666326c03980810c0619cc47683d1194500f61e880b880170cec004c00b007a002c6248301182600241b280b9140a0cfc1988c9b00e6031c2fd8675143a31e201ec3371939008e1b280da8013002c6f083370012068c6ef80388013002c1988c9b18920cdc64e80ad0012304c236804f02be03b464c4009801631241988c9b00e60cdc64e80ad1bc211ac01280c70bf617f42bb868f06e20dd440f8009067e13c41088c991946017401e8df68017002c6f08ca102b2008c64e832d06fa326c01c809b04e607dc22083c118f1008e0058de1192e00e463c81f707263122005cca10016008c64e8a0500b60c940ac80c080b70cf4011c00b065a0dfc6248159193601cc64b802d067e328400d8c7900b6287416d82d90d1216a40b686370c0610c42668081041a008a02dc073067e31e46c38a1d1012016c34484470c0638b2005cc971942027c63c800b065a31240ac8c9b005a3b5c2fd86751d96104c060400b993a02e40058d870036025c01c408d854e05e404640cd85a20b2c01c40958152073404a81030365025602084b3039a3c7a049c24504da06641e28d8280f30d9c33d401f85a6007a031c54104f5017e77e805e80a3065c22940399092007c4f38893007201444f18985024227ac07e85c90af223a41fa8227030e0494220859480a300e4424801f13ce24f40b08a5f06fa0d6c11383d103d605d40e04039803e27ac4248a6d003e224c49e8051138a2614031819b018a10dc6fa81ad0072278c03c843501ba261444989df01ee390c1fc851b134e03341a382ab000e211c12c85b3046e097411f40798af228d44ef40399c8600e2031c01f130a224c536836900c50146424801f112629b40c989e70baa261403c8365108e014447483f5088e069a03cc01f130a224c4ef806f87f20ee2031c23313bd007e75b801f00de018c53b81911cfa1994362807914da046c53c4079909201bc00f8e7d0cc618440318a7714f207d402b8a5e80c7018c03c884914da007c03780931d6e09e404a844314f1031609586ae812b269c39585d907f225aa049c06300f229b400f806f0126082c46780950da2257a04ac09500dd024e031807914da007c03788fb0126025613c8eb681271b445084079803e0af475b40639092018c1e88a5e80c7212449e825900c501be437820b1149018e2ed81c310920dec2ed852906160604090405584ca2062015c147023231740a18c90801700ec6e181eb00160d944e58dc300ca018c03c802b0dba1042015cdc307a2018c00583651396015c03280791dfa0f9c02a80e9020e107c1c7831509360fa40e484ad0c2601bc6f885290822024c015819d05d2171421a81371d52037408e822b026608a2037c84701d20154309840d088a01bc2eb81be80f30f8c1f084bf0629018e06b8dc307a207ac03c8e9704de018c04a85730a0a08ba04ac84707d225ac07481d1118a29b2031c0d71b863a5c13783651396002c3098057012a386c0c2840d00c625ac1f4810d01c2206a03cc3651b8607ac06b80651396002c1e8805700f2025470d8dd3030a03141f287c30a120be2062c3e9051101e60e48365139610442a580c500f2316c68b8ccf1a4e00b40bf40d79b860d944e5800b0a8a2a22005c00b1b8601e608380e8801701e4206800b01d101e630980d7108e092c0808057021a198c308807901d1043642386ed03a1035e06b80e8820f184c13c8281108e3a5c42b400b86ca386c30980570496035c423800b0322385c30886631d5a007a06bcdc31d2e0c8442b861300ae092c118896b0f8207d46d480d681d720cc4b182051281000601d801b0002306c64a810d18a202a40838c7f194a01c40c680ea821b331c0008c1b192a075c01d8caf18a202a406ac4a501a903ae2108c7481b702e406d40d581aa1b22000c0eb195e0cdc65c8c7f194a31446e180ad07a2331c27881eb03c2325463a82d503f23bac0d0863f000218040de40eb822232e41e88cc7094a31fc6528c5100e203ac0a4810c82230f4466384a518fe314403880ad1ca1043619c8cc4820f078c6288c7f18ea329405480710319033e2028062801319d42f1804106820024184402380462452062cecf038d00461458def00223c5c1458253020d023e04787fa80ff00b403f40b7825e0acc153408d825a0a12014c029184602dc0f58ce103c200cc04b81d3011a05d205bc0291b86308a014c24700ae00a40868ce8805304440f68ce1018a33740d680970392033c664803f013e00a402e85ef1b4202dc313848f036e093c0e940b79c8602dc63d83b319d9044667780cf1992072401f809f042e0442062cce5046e033c6648251043a098c04b81ad05aa03144b74111948e33a2067c11118f600dc02b80f701ea033c0cd8157067202e2088c24703be33840888ce5012e0b541208874848f33941358dd5048d09ae10b801a848f31ec670809703ae) (ReplayFast.packedGroup 6 0x1746438c77072607dc0fc8c6f03c6038a02ecc77005630440248c93072602540fb829718dd01260158c110156010e0ed80d480570f446498dc3039200ec642802b0962010a015c2f50056322c278817b188d011e483831880573214023802b07a2324a015cc47065a32240398339094a00ac03f40478672324464283ab04ea323464181591d8a036428e83f6808707846374041813630440e68c6e80630de425a84ef04361aea014c09f00520202013c04906c500863e089b71322273410f80068007000c0514013800617b2008c0030d95002e0cc82450126002c660400f854613cc1134005805e0be2001c01300060cac00280db00050016007802100220f141d98bf517d600145d8802700822ffa013c00f00220f140108bf507662fac779803080230084008800f160e2c0c1d58aff000a2bcc02080271615001600980050005010600784a501c200b407482fa804f00c4008800f160e0eac57f85050042149c58140218022010400740138022003c0108027002601061df83b7160d004e0708013071219d433482f1001d004e01383e90042004400780e108ba116c5e38af70026051422686b70ccd009e010801101c2003c018845d08b6009c5e38af7178605141e2844d0d6e19bc2be823d1795009e01080e100620e2434286b7004e010411e800f01c201c4252801117fe0324585404181c20e2433a86690022003c0208043161612941974043847a00c2020c021001e00c41e28041047a2ffa020c00f094a0f6a013c011001e03845fa8b03078a0322009c011001e2bdc1df8bc2802300c446f8011002600c401083610a0614a2010c3390005004e05f800306ee118422e8a0109f603d2008c00300f60ddc07a8031002201ec21e846108be3a64295840513fd00461958003806214ac22f80030432117402180310d3e0a1c065838b0d2e1a8c34d864309fe059c22d854700820ffc10140038026009c01880030a0a380c0108ec5084a004415c404382ce00c434f8287001e117422f80cb09fe0e941c882030d36190c29580418062159c1388237044a0a7412b402782ce009c150800f01c200b422e845b0292113435c86030c42095a013c2a1001e0eac10c88df0061004e01880130432141400780e108be116c01382b900820ccc29182350a8e158c2b28389040609c434283bf00d90106070800f005a117422d82a1078a051422686b70549009e00780e108ba116c252802105420f140a281650aa1008600784a501c20ccc19782348027038400783b315fa1a6434186b508ba116c1c4823506662c0415040118652009a007c0dd08c2117c22d800f14320ddc4ff400f801e00ec57780e1002600840088b9c80430374230845d00420ddc2278a008043004c22d803b001e04ec5774013955600c4230845d08b6004c0108a2114060214098830d00c1008606e800f0081004e06e800f08c21174009819f02aa04c40104013801e0e54018846108ba116c5108a03010a04c40aa817105f20d0c03183630026104421380468083067c0aa813108c21174010c377140100460a2846108ba116c47888f9063623da007c05d01c2010422e845f08b6004406b835106a600dc0218a2114320c3c186802101a60f7400780f8808700dc240804281af118422e845b1402113c501401181c201047588b9d08b600dc6ea80d116e200e40a4814d1bc2004447c80b702e501060208eb117110106020805d9d620bb2020c0eb1d6201042c28a928083009402080d70cfa17e40548f1500b903ae7588ba1060a19e43418389065a2e32070c0e1155e03ac7588ac081d703dc018825506722b641d588df15a1038601880fd01da038456c8103158a041c56083c501d5041e19b8254820703f40708ad9006203dc1d783c515a22b0428283d90e0e367a07ecad501c22b641dd80f781b60952076c23d15b903ae074857c81c30ce412a40dd80760bb206dc46108b6283c1bb89fc80f7117422d8adf064a2882002c3d906a20c4c0f4807b09060012064c45d08b62c02036c1150d4e1002018c031066e0954198823506020b8c03983891b5e031a018c06d0062095417680c9094e01c411a802d094e117422d82fd066619bc06e82a080e30e2433f855080db01b400d80c900e22d6c19c832d173a2e341c4868901b62dc2038c06d0062032422e845b00e1036e2c6814901b501c6253802d06720cb417e86690cde19d435b8389178e11340a48b7680db03240188ab5157a0ce41968ad91592163403686b301c100c6064803105da0ce4064803115822e741e383ad15de01c45ca40db8cb62dc416a8243058501c606982ed065a2e3403983890d12180c0638499152500c61e183b101d6036c1508ad917d600b41968bc7167211840388a1d0d12180c76480c7027a00c455240eb81d60ce412b40eb81d60ce40b340eb87620f24230845d0672000c10c80d9066608d415483c1053a07e4143829b034a3752074cdbf0609038622e845b0895037635b844b0b1a059a06dc3c307922c1a064c209066e2e941048339065a300c5708bd1005a0e24344860301922e1206bc46108be2b5a014c07100e600a2066c3770e09003e066800e80bf033402f4005819a0012023c0cd008d010e0668042805f03340174027819a009a005c3c5001502b608588e68137075c0e58c0e80b7077c0d68052807f)))) (q (q (ReplayFast.packedGroup 6 0x3fc54180f3036a058c007401d85a60644004401785a60b340088837043e0994157814b1d59005600a8011842a0b4c1668011057a28ba00ac01f002a0234169801f0142005402d82d300ae0b3441b80a50d61005600a82d30142007c0618e54802731540548c2480230b4c10a82cd145e00240558ac2801f0f041a7400d801a003c01280ff016a26c2007c9c5042a274a006c819103e003c40e400b801600740118011001a004a008c00d0022002c49d8169106226e400b88f901fe09a401289d080470034005801d002624ec4cb400d801603ec14582dd001900766f080179c4a0032009c00b004500460058823114603ec712893b003a21da005c14d0022002c07d8e25003a00440058e2501f6053400b846b140a004c01389bd137e00a633d86bf0dc61b04374828107fa0adc0ee4027802e11ac502814d0022002c07d8e25002605ac18f80a31425009606f82b50005004e4ea816b135d00460a68017014e21dc7128193004a0b2407f898f102626644be899b011601e427185d50a621b0435e864b0022004c14f853c804b03ec4b840239bc205ca00ec311114d005e6c3800b80fe002c6f0800c8017029c411800b05160a444b68517002e00744a7820d103100760b5808906da20aa00bc833137605ac05780848017208c23580a71bde002c248851d109a0c1a00ac819106a204c40e8317106d003651389611061002e3f888fb041a233a004c893114a08543f3400580e200141108080800b02e4006801706fa002c00286af0672102411e80311c22030c36e803b1d4203d414b801d101e00240e98014802f00140618023002e16a4017819c8047002c00280c306fa00341b9831d11be0de4277879901a2041200bc0171c220df400584090186001436e800d1baa1abc0d582ad07ee0a3c00482830029005e0058e1106fa1024061800d002e1abc156802306f20e8a011c0c3004a0012005c0c3000a1b7400580c3006211ba00bc339018600a407a802b002b030c00286dd002a005c021400586fa104400280c306fa10442a581750045009636e81d2801b009c1f4800d07a2370c12c85730049009e6e182591b860f44013800d1d2e02c41b981ff0071009e1be8027006605d40394033804e02cc16c402784b2370a006c52b065a370c032806706fa0de429488df0a0600342af840900fa017a006c52b1b860f440618e97001900961be854a80430174015401b93ce0dac40f40178416039a00ac0f503aa00aa007c12304f2062c15d80ff043e03cc16b85990b360e14036400d88de002e7088038800b030c00282d905b616b40b8816f001a002c0f284d9002a088c030800f007a080411c89411286143c047848704ee008a007c0e3038a394c0bb8db2801b1474002800b03ca126c11182d905b605bc0b885ab00c601ec00684c304be0982006c343013a101a005c223001601c41bf400b800a088c04b8a051b86005c6ea8068800b001416d85a90b560b640b680971bde0034111800b06620cdc19d8045006a10c40938a05018235ea005c097001a006416d85a90b560b640b7816d1bde003c00d833d035a2a2415686f70a5608b400580208037003416d85ad012e088c1968033004d0036111800505b616ac2d485ad1bde056c16c816d02de05c41568097001a07c400d809d098601dc023809880370c1c16081a8801b2b1c04d809d080e0f54502809e800b0054002800c802f1f9c0418866801f0ce40388dc3001e237c00280150a4a02942808017025236ea00bc48d00f608840ae8024802b177404a400f80660ce4038800d002e1234035804b009e013411c82db004a16ac3ad807a801b1774006400b86620ccc00d800b02b2237c295819700a208ec28e8249029e0b5412088d6800b2b2c2ae84d3000a003c1e880310171003e56584d30ab200542b18093029a03bc0f1825b1bce01241f780391cca0dfc50281d3001e3422024c14d01ea0fdc0248008815709e428d80e5049a39f2051c51b0af60adc306409f8f8214ac6be402780d6009c1bf409b896e135204ac3450ae9024e2b28aca80db0ad4036408584ee047a040c6bb007101564098055103d00be017852880ff28bc41b820d12cd01ee190840f004501ce208802280e3025c0f3827f03d602e2036c1231ce500d601a8045002e0fc2013c04f004d01a647380ad0225018604e82ce80af20d4516821513d1010e07a8349005500b629588c9000100a60628ea0804b025c28e81af022d008e0118c2b044200a40128d27199e12c401e8d1f09e2316c021817b1a2d00a60118c2b066e015c62d8ce31a2e370c196802d03c23474667806912f200a202bc33706720cb468b8c5b1a4a3474016805700c2338c1d384df0269015e01188991855010e01183011855009601183d11855008e62d80231a4e015c68f80251a2e338c10d83a70725009662d80571a3e02ac0118d27004a37940f18ccf18b6338c19880431dad015e0118d2718b6009402b88e519c6086c6678ed7065a010e2fd8a711a39008e62d80431a3e02ac02b80228087015c19b8d1718b6239402140618292343202ec20f017607ca024c141069208540ea4041880a0fba015c03b188e32140158c110152010c649821b188e00ac6088c850092322c1968c8900e6031c2fe8577015200b4637804103050126024803b1909012662380491926) (ReplayFast.packedGroup 4 0x744f5400180160b3400b809300120054005800f13d60b34000801d8a362b0a00bc00b059a000c00481d3005600560728ac28007002c0508039017a002c0078039014206e40018017138a0b1c00489eb00ae00440fe89dd09c6006c3ca8793103e0b3402c89e1021e2b0c09f80e50059000e0058039014206e40fe800f103e09cc00a89c500120fdc1a48175000604044f0810f01a20a4a00ac00b00720054050401787be39e200ac05b1ca9002e008800b002a1ffc106891f002e00744a18de102a224fc106891f1c4a24cc49389450052219a00ece25085e0a3449382dd02a2024200bc00b002a00443ff820d123e3894499892d002e10bc4658867124e099c07f8024802f002c00a8943125a219c6f0893f02a205ac493401581860044109803f1bde1fc441b82dd1062389440e8d87140a162c4094011801e279c0058941007e38944e98d87145e030c16e8def144e281427a88fa801f0b4c00482d3059a004400e80a1002a007c00780bd00aa20dc75686650d16198c32588191b0e072400b821d0119005e419882909c603440fb861b150620b40d881b503f6021c0be834d019e2812007c011003a20cc00a82d3059a02840e4801f03ee20741578d87017a20a440c805509c6087c54580170cc6199432f864b0d16194452e85f10012)) (q (ReplayFast.packedGroup 3 0x2dc0a940018016028401c800100b6000c00580391cca003c0008263138a004416689eb0b9226c44ee84e30af6193c4f0810900120034474821f0546006c561851b01ca01bc003813913ca01d42b0827d13c500060058003001e00e473289dd0036028400081f1035a014c16689b1138a087c009837f03a600641168cf48027002c0508001059a003c00189b1007206b402989c5043e0d140f88e6513ba006c2ed81950aea0c040e181d300323b7424c898319ea2b0c36680208003002c01c800f000626c41668001006e014c4e28e71043e00540e9800b001e028440f81ef00250056007800b000626c410f8093000e) (q (ReplayFast.packedGroup 2 0x26c440f800901fe000413982cd03a60092000c00b001e27ac00689e50022000c00081b1000e27142bd85db13d617244d88041019a27844ee81d303110036005800f000e27144f5881f001200441b682cd00de2b0a003c00b0072028400081bb0006003c06181d3000e0d24015803705fe03c2003c12f1c5e) (ReplayFast.packedGroup 1 0x2800f0016000c4d8800100ae14c400885cf103e00240c780ff059a246456140018016003c00389c50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19366 : (runProg 6 (evenMask 217) (s19366,get4 s19366 0) p19366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s19366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4777 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1180 u88 88),(R (R Z5763 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2265,Z6692,Z2265,Z2265⟩,Z3378⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4976 u76 76) u90 90) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1410,(R Z5955 u70 70),Z1410,Z1410⟩,⟨Z2495,Z7100,Z2495,Z2495⟩,Z3663⟩,⟨⟨(R u15 Z519 15),Z5167,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6148,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2940 113),Z7617,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨(R u79 Z754 79),(R Z5528 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2083,(R Z6516 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3162 127),Z7839,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4852 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1257,(R (R Z5779 u36 36) u100 100),Z1257,Z1257⟩,⟨Z2319,Z6776,Z2319,Z2319⟩,Z3460⟩,⟨⟨Z354,(R (R (R Z5016 u36 36) u76 76) u100 100),Z354,Z354⟩,⟨Z1469,Z6011,Z1469,Z1469⟩,⟨(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R Z7124 u94 94),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117)⟩,Z3722⟩,⟨⟨Z591,(R Z5219 u120 120),Z591,Z591⟩,⟨(R Z1896 u38 38),Z6267,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2990,Z7673,Z2990,Z2990⟩,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z5562 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2135,Z6559,Z2135,Z2135⟩,(R u63 Z3239 63),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4890,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1300,Z5828,Z1300,Z1300⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,Z3553⟩,⟨⟨Z406,(R Z5049 u76 76),Z406,Z406⟩,⟨Z1519,(R Z6063 u70 70),Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z7163,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩,⟨⟨Z686,(R (R (R Z5274 u36 36) u100 100) u120 120),Z686,Z686⟩,⟨Z1978,(R Z6348 u85 85),Z1978,Z1978⟩,⟨(R u127 Z3061 127),(R Z7726 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4176⟩,⟨⟨Z961,Z5626,Z961,Z961⟩,⟨Z2152,Z6608,Z2152,Z2152⟩,(R u127 Z3262 127),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4923 u76 76) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1393,Z5853,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6987 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3615⟩,⟨⟨Z472,(R Z5120 u106 106),Z472,Z472⟩,⟨(R Z1657 u88 88),(R Z6099 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,(R Z7426 u85 85),Z2806,Z2806⟩,Z3842⟩,⟨⟨(R u15 Z731 15),(R (R Z5469 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2028,Z6467,Z2028,Z2028⟩,⟨Z3110,Z7765,Z3110,Z3110⟩,(R (R Z4396 u90 90) u106 106)⟩,⟨⟨(R u82 Z999 82),(R (R Z5711 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2237,Z6643,Z2237,Z2237⟩,Z3317,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1190 24),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6708,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3417⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1414,Z5968,Z1414,Z1414⟩,⟨Z2503,Z7110,Z2503,Z2503⟩,Z3670⟩,⟨⟨(R u79 Z551 79),(R Z5176 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1788 u36 36),Z6156,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7636 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩,⟨⟨(R u15 Z760 15),(R Z5538 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,Z6535,Z2104,Z2104⟩,Z3183,Z4496⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4860 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1277,(R (R Z5784 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2339,Z6822,Z2339,Z2339⟩,Z3467⟩,⟨⟨(R u24 Z365 24),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6020,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2594,Z7131,Z2594,Z2594⟩,Z3733⟩,⟨⟨Z643,(R (R Z5232 u90 90) u120 120),Z643,Z643⟩,⟨(R u102 Z1951 102),Z6284,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),Z7684,(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2140,Z6571,Z2140,Z2140⟩,(R u127 Z3248 127),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4898 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1310 u18 18),(R Z5837 u126 126),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2367,(R (R Z6890 u70 70) u94 94),Z2367,Z2367⟩,Z3572⟩,⟨⟨(R u1 Z424 1),(R (R Z5054 u76 76) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z7299 u85 85),Z2665,Z2665⟩,Z3765⟩,⟨⟨Z691,(R Z5418 u90 90),Z691,Z691⟩,⟨Z1990,Z6412,Z1990,Z1990⟩,⟨Z3073,Z7740,Z3073,Z3073⟩,Z4320⟩,⟨⟨Z970,(R Z5660 u120 120),Z970,Z970⟩,⟨Z2156,Z6616,Z2156,Z2156⟩,(R u63 Z3266 63),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4935 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1397,(R Z5859 u126 126),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7026 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3632⟩,⟨⟨Z480,(R (R Z5138 u36 36) u100 100),Z480,Z480⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7445 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨(R u15 Z737 15),(R Z5490 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2039,Z6476,Z2039,Z2039⟩,⟨Z3115,Z7786,Z3115,Z3115⟩,(R (R Z4412 u90 90) u120 120)⟩,⟨⟨Z1006,(R (R Z5715 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,Z3325,(R (R Z4744 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4815 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1200 24),(R (R (R (R Z5771 u36 36) u100 100) u106 106) u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6736,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,Z3434⟩,⟨⟨(R u15 Z320 15),(R (R Z4995 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1438,(R Z5988 u94 94),Z1438,Z1438⟩,⟨(R u49 Z2510 49),Z7114,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3691⟩,⟨⟨Z579,(R Z5184 u120 120),Z579,Z579⟩,⟨(R Z1812 u100 100),Z6168,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2961,(R Z7640 u94 94),Z2961,Z2961⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u15 Z764 15),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,Z6543,Z2109,Z2109⟩,(R Z3199 u54 54),(R Z4512 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4864 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5788 u36 36) u100 100) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2345,(R Z6834 u94 94),Z2345,Z2345⟩,Z3517⟩,⟨⟨Z386,(R (R Z5035 u76 76) u126 126),Z386,Z386⟩,⟨Z1503,(R Z6032 u70 70),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z7144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3741⟩,⟨⟨(R u79 Z648 79),Z5245,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z6308 u85 85) u94 94),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u63 Z3025 63),(R Z7700 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4116 u76 76)⟩,⟨⟨Z917,(R (R Z5598 u36 36) u100 100),Z917,Z917⟩,⟨Z2144,Z6587,Z2144,Z2144⟩,(R u127 Z3252 127),Z4632⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4906 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R Z5841 u106 106),Z1343,Z1343⟩,⟨Z2378,(R Z6900 u70 70),Z2378,Z2378⟩,Z3589⟩,⟨⟨(R u65 Z440 65),(R Z5095 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),Z7340,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3774⟩,⟨⟨Z710,Z5441,Z710,Z710⟩,⟨Z2004,Z6428,Z2004,Z2004⟩,⟨Z3088,Z7749,Z3088,Z3088⟩,Z4352⟩,⟨⟨Z978,(R (R Z5668 u36 36) u100 100),Z978,Z978⟩,⟨Z2198,Z6627,Z2198,Z2198⟩,(R u63 Z3270 63),Z4704⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4964 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,(R (R Z5867 u120 120) u126 126),Z1401,Z1401⟩,⟨Z2467,(R Z7057 u94 94),Z2467,Z2467⟩,Z3639⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5149 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u24 Z2878 24),(R Z7482 u85 85),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3868⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6495 u94 94),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3120,Z7807,Z3120,Z3120⟩,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R Z1021 u88 88),(R (R Z5735 u106 106) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2248,Z6669,Z2248,Z2248⟩,Z3352,(R (R Z4758 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4828 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1207 24),(R (R Z5775 u36 36) u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2304,Z6742,Z2304,Z2304⟩,Z3452⟩,⟨⟨(R u79 Z340 79),(R Z5010 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5999,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),(R Z7119 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3701⟩,⟨⟨Z586,(R (R Z5191 u120 120) u126 126),Z586,Z586⟩,⟨Z1817,Z6255,Z1817,Z1817⟩,⟨Z2981,Z7648,Z2981,Z2981⟩,(R Z4048 u126 126)⟩,⟨⟨(R u15 Z768 15),(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),Z6551,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3232 63),Z4548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1291,Z5823,Z1291,Z1291⟩,⟨Z2351,Z6847,Z2351,Z2351⟩,Z3545⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5040 u76 76) u106 106),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1510,(R Z6052 u70 70),Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z7157,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3749⟩,⟨⟨(R u79 Z659 79),(R Z5265 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z6335 u85 85),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u127 Z3050 127),(R Z7715 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4144⟩,⟨⟨Z948,(R (R Z5613 u36 36) u100 100),Z948,Z948⟩,⟨Z2148,Z6599,Z2148,Z2148⟩,(R u127 Z3257 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z146,(R Z4917 u76 76),Z146,Z146⟩,⟨Z1388,(R (R Z5847 u106 106) u120 120),Z1388,Z1388⟩,⟨Z2401,(R (R Z6971 u70 70) u94 94),Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6087 u70 70),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),Z7359,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,Z3800⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5460,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2022,(R Z6452 u94 94),Z2022,Z2022⟩,⟨Z3099,Z7758,Z3099,Z3099⟩,(R Z4376 u90 90)⟩,⟨⟨(R u24 Z988 24),Z5700,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2217,Z6635,Z2217,Z2217⟩,(R u63 Z3274 63),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1406,Z5914,Z1406,Z1406⟩,⟨Z2478,(R (R Z7071 u85 85) u94 94),Z2478,Z2478⟩,Z3645⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5153 u36 36) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6140,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7587 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3876⟩,⟨⟨(R u79 Z748 79),(R Z5519 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z2060 102),(R Z6504 u94 94),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3127 63),Z7822,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4452⟩,⟨⟨(R u24 Z1130 24),(R Z5749 u126 126),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2255,Z6679,Z2255,Z2255⟩,Z3359,(R Z4770 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4781 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1187 24),(R (R Z5764 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2266 u36 36),Z6699,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3380⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4977 u76 76) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1411,(R Z5956 u70 70),Z1411,Z1411⟩,⟨Z2498,(R Z7107 u94 94),Z2498,Z2498⟩,Z3665⟩,⟨⟨(R u15 Z525 15),(R Z5173 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1783,Z6151,Z1783,Z1783⟩,⟨(R u113 Z2943 113),Z7629,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3882⟩,⟨⟨(R u79 Z755 79),(R (R Z5531 u90 90) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2084,(R Z6524 u94 94),Z2084,Z2084⟩,⟨(R u127 Z3163 127),Z7845,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,Z4855,Z35,Z35⟩,⟨Z1259,(R (R Z5781 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2326,(R Z6785 u85 85),Z2326,Z2326⟩,Z3462⟩,⟨⟨(R u24 Z356 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1470,Z6012,Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R Z7125 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3726⟩,⟨⟨(R u15 Z621 15),(R Z5222 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),Z7674,(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z793 79),(R (R Z5567 u90 90) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2137,Z6560,Z2137,Z2137⟩,(R u63 Z3241 63),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4891 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1301,Z5833,Z1301,Z1301⟩,⟨Z2360,Z6873,Z2360,Z2360⟩,Z3561⟩,⟨⟨(R u1 Z411 1),(R (R Z5050 u76 76) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1526 u22 22),(R Z6064 u70 70),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2636 113),Z7166,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨Z688,(R (R Z5275 u36 36) u100 100),Z688,Z688⟩,⟨Z1980,Z6404,Z1980,Z1980⟩,⟨(R u127 Z3062 127),(R Z7727 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4184⟩,⟨⟨(R Z966 u81 81),(R Z5650 u120 120),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2153,Z6611,Z2153,Z2153⟩,(R u127 Z3263 127),(R (R Z4672 u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4924 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6995 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3616⟩,⟨⟨Z473,Z5127,Z473,Z473⟩,⟨Z1659,(R Z6100 u70 70),Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R Z7429 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5470 u36 36) u100 100) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,Z6468,Z2029,Z2029⟩,⟨Z3111,Z7771,Z3111,Z3111⟩,(R Z4400 u90 90)⟩,⟨⟨(R u82 Z1000 82),(R (R Z5712 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2238,Z6644,Z2238,Z2238⟩,Z3318,(R (R Z4737 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4810 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1191 24),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6720 u70 70) u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3420⟩,⟨⟨(R u15 Z309 15),(R (R Z4988 u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1425,(R Z5972 u85 85),Z1425,Z1425⟩,⟨Z2504,Z7111,Z2504,Z2504⟩,Z3686⟩,⟨⟨(R u79 Z555 79),(R (R Z5177 u106 106) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1789 u36 36),Z6159,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),(R Z7637 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z3934 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R Z5539 u90 90) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2105,Z6536,Z2105,Z2105⟩,Z3189,Z4500⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,(R (R (R Z5785 u36 36) u100 100) u126 126),Z1280,Z1280⟩,⟨Z2342,Z6824,Z2342,Z2342⟩,Z3498⟩,⟨⟨Z366,(R Z5030 u76 76),Z366,Z366⟩,⟨(R Z1496 u94 94),Z6027,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2595 49),Z7132,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3735⟩,⟨⟨(R u79 Z645 79),Z5236,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1952 102),Z6291,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R Z7692 u94 94),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,Z6572,Z2141,Z2141⟩,(R u127 Z3249 127),(R (R (R Z4588 u36 36) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4899,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1311,(R Z5838 u106 106),Z1311,Z1311⟩,⟨(R Z2369 u38 38),(R Z6891 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3575⟩,⟨⟨(R u1 Z426 1),(R (R Z5063 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6072 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z7331,Z2669,Z2669⟩,Z3767⟩,⟨⟨Z692,(R (R (R Z5421 u36 36) u90 90) u100 100),Z692,Z692⟩,⟨Z2001,Z6416,Z2001,Z2001⟩,⟨Z3082,Z7743,Z3082,Z3082⟩,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u24 Z975 24),(R Z5662 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2189,Z6619,Z2189,Z2189⟩,(R u63 Z3267 63),(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4952 u76 76) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1398,(R Z5863 u120 120),Z1398,Z1398⟩,⟨Z2454,(R Z7027 u70 70),Z2454,Z2454⟩,Z3633⟩,⟨⟨Z481,(R Z5141 u106 106),Z481,Z481⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7456 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨(R u15 Z741 15),(R Z5503 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2040,Z6484,Z2040,Z2040⟩,⟨Z3117,Z7787,Z3117,Z3117⟩,(R (R Z4420 u90 90) u126 126)⟩,⟨⟨(R u82 Z1010 82),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2243,Z6659,Z2243,Z2243⟩,Z3326,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1201 24),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2295,(R Z6737 u94 94),Z2295,Z2295⟩,Z3437⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5991,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z7115,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3696⟩,⟨⟨Z580,(R Z5186 u126 126),Z580,Z580⟩,⟨(R Z1813 u100 100),Z6244,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,(R Z7642 u94 94),Z2965,Z2965⟩,(R Z4024 u106 106)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,Z6544,Z2121,Z2121⟩,Z3200,(R (R Z4513 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5817 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R Z6835 u94 94),Z2347,Z2347⟩,Z3521⟩,⟨⟨Z397,(R (R Z5036 u76 76) u106 106),Z397,Z397⟩,⟨Z1504,(R Z6040 u70 70),Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z7147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3742⟩,⟨⟨(R u79 Z656 79),(R (R Z5248 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6312 u85 85),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u63 Z3037 63),(R Z7704 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨Z939,Z5606,Z939,Z939⟩,⟨Z2145,Z6588,Z2145,Z2145⟩,(R u127 Z3253 127),Z4636⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4910 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,(R Z5843 u106 106),Z1362,Z1362⟩,⟨(R u102 Z2383 102),(R Z6927 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3591⟩,⟨⟨(R u65 Z441 65),(R Z5102 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R Z6080 u70 70),Z1606,Z1606⟩,⟨Z2682,(R Z7348 u94 94),Z2682,Z2682⟩,Z3793⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5443,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2010,Z6436,Z2010,Z2010⟩,⟨Z3091,Z7753,Z3091,Z3091⟩,(R Z4360 u120 120)⟩,⟨⟨Z979,(R (R (R Z5669 u36 36) u100 100) u120 120),Z979,Z979⟩,⟨Z2210,Z6628,Z2210,Z2210⟩,(R u63 Z3271 63),(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4966 u76 76) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1402,(R (R Z5870 u120 120) u126 126),Z1402,Z1402⟩,⟨Z2475,Z7063,Z2475,Z2475⟩,Z3641⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u54 54),(R Z7485 u85 85),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3873⟩,⟨⟨(R u79 Z745 79),(R (R Z5514 u90 90) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2055 u36 36),(R Z6496 u94 94),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3121,Z7809,Z3121,Z3121⟩,Z4440⟩,⟨⟨(R Z1046 u22 22),(R Z5740 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2249,Z6672,Z2249,Z2249⟩,Z3353,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4836,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R (R Z5776 u36 36) u100 100) u120 120),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2312,Z6747,Z2312,Z2312⟩,Z3454⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,Z6003,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z7120 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3706⟩,⟨⟨Z588,Z5209,Z588,Z588⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨Z2984,Z7651,Z2984,Z2984⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2131 u106 106),Z6552,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3233 63),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4880 u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1294,Z5824,Z1294,Z1294⟩,⟨Z2352,Z6851,Z2352,Z2352⟩,Z3546⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5043 u76 76),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1512,(R Z6056 u70 70),Z1512,Z1512⟩,⟨(R u113 Z2632 113),Z7158,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨(R u79 Z660 79),Z5266,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z6336 u85 85),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u127 Z3051 127),(R Z7718 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z950,(R (R (R Z5614 u36 36) u100 100) u120 120),Z950,Z950⟩,⟨Z2149,Z6600,Z2149,Z2149⟩,(R u127 Z3258 127),(R Z4656 u106 106)⟩⟩,⟨⟨⟨Z158,(R (R Z4918 u76 76) u120 120),Z158,Z158⟩,⟨Z1389,(R Z5848 u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6977 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3604⟩,⟨⟨Z455,(R (R Z5108 u90 90) u106 106),Z455,Z455⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6088 u70 70),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),Z7391,(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,Z3823⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5461 u120 120),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2024,Z6455,Z2024,Z2024⟩,⟨Z3100,Z7759,Z3100,Z3100⟩,(R Z4380 u90 90)⟩,⟨⟨(R u24 Z989 24),(R Z5704 u126 126),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,(R u127 Z3296 127),(R (R Z4728 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4973 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,Z5915,Z1407,Z1407⟩,⟨Z2479,(R Z7074 u85 85),Z2479,Z2479⟩,Z3649⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5154 u36 36) u100 100) u120 120),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6143,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),Z7592,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3878⟩,⟨⟨(R u79 Z750 79),(R Z5521 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2065,(R Z6507 u94 94),Z2065,Z2065⟩,⟨(R u63 Z3128 63),Z7823,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4456⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R (R Z5751 u120 120) u126 126),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2258,Z6680,Z2258,Z2258⟩,Z3372,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4802,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1188 24),(R (R (R Z5765 u36 36) u100 100) u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2274,Z6700,Z2274,Z2274⟩,Z3412⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4978 u76 76) u90 90) u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1412,Z5959,Z1412,Z1412⟩,⟨Z2501,Z7108,Z2501,Z2501⟩,Z3666⟩,⟨⟨(R u15 Z531 15),(R Z5174 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1786 u36 36),Z6152,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2946 113),Z7631,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3883⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2087,(R Z6531 u94 94),Z2087,Z2087⟩,⟨(R u127 Z3166 127),Z7847,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4856 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1260,(R (R (R Z5782 u36 36) u100 100) u126 126),Z1260,Z1260⟩,⟨Z2327,Z6806,Z2327,Z2327⟩,Z3463⟩,⟨⟨(R u24 Z359 24),(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1471,Z6015,Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z7127 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3727⟩,⟨⟨(R u15 Z622 15),(R Z5224 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1899 102),Z6276,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z7678,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R Z5568 u90 90) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2138,Z6567,Z2138,Z2138⟩,(R u63 Z3242 63),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4892,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z5834 u126 126),Z1304,Z1304⟩,⟨Z2361,Z6877,Z2361,Z2361⟩,Z3563⟩,⟨⟨(R u1 Z414 1),(R Z5052 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z7169,Z2645,Z2645⟩,Z3762⟩,⟨⟨Z689,(R (R (R Z5276 u36 36) u100 100) u126 126),Z689,Z689⟩,⟨Z1983,(R Z6408 u94 94),Z1983,Z1983⟩,⟨(R u127 Z3063 127),(R Z7729 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4188 u126 126)⟩,⟨⟨(R Z967 u81 81),(R (R Z5653 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2154,Z6612,Z2154,Z2154⟩,Z3264,Z4676⟩⟩,⟨⟨⟨Z173,(R Z4926 u76 76),Z173,Z173⟩,⟨Z1395,(R Z5856 u126 126),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7000 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3618⟩,⟨⟨Z475,(R (R Z5128 u36 36) u100 100),Z475,Z475⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7436 u85 85) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u15 Z734 15),(R (R Z5471 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2030,Z6472,Z2030,Z2030⟩,⟨Z3112,Z7775,Z3112,Z3112⟩,(R Z4404 u90 90)⟩,⟨⟨Z1004,(R (R Z5713 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2240,Z6651,Z2240,Z2240⟩,Z3320,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4812 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1192 24),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6726 u70 70),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3432⟩,⟨⟨(R u15 Z315 15),(R Z4989 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1427,Z5980,Z1427,Z1427⟩,⟨Z2505,Z7112,Z2505,Z2505⟩,Z3689⟩,⟨⟨(R u79 Z556 79),Z5179,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z6160,Z1808,Z1808⟩,⟨(R u113 Z2956 113),(R Z7638 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z5540 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,Z6539,Z2107,Z2107⟩,Z3196,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4862 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5786 u36 36) u100 100) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2343,Z6826,Z2343,Z2343⟩,Z3501⟩,⟨⟨(R u24 Z369 24),(R Z5032 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6028,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2596 49),Z7133,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3737⟩,⟨⟨(R u79 Z646 79),(R (R Z5237 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6292,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z3018,(R Z7693 u94 94),Z3018,Z3018⟩,(R Z4104 u76 76)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5583 u90 90) u126 126),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2142,Z6580,Z2142,Z2142⟩,(R u127 Z3250 127),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4902 u120 120) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1314 u18 18),(R Z5839 u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2370 u38 38),(R Z6895 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3578⟩,⟨⟨(R u65 Z434 65),(R Z5088 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6075 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7332 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3769⟩,⟨⟨Z694,(R (R Z5424 u90 90) u106 106),Z694,Z694⟩,⟨Z2002,Z6420,Z2002,Z2002⟩,⟨Z3085,Z7744,Z3085,Z3085⟩,Z4340⟩,⟨⟨(R u24 Z976 24),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2191,Z6620,Z2191,Z2191⟩,(R u63 Z3268 63),Z4696⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4953 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1399,Z5864,Z1399,Z1399⟩,⟨Z2465,(R Z7030 u70 70),Z2465,Z2465⟩,Z3635⟩,⟨⟨Z483,Z5144,Z483,Z483⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6128 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7462 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩,⟨⟨(R u79 Z742 79),(R (R Z5507 u120 120) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2050,Z6491,Z2050,Z2050⟩,⟨Z3118,Z7803,Z3118,Z3118⟩,Z4424⟩,⟨⟨(R u82 Z1011 82),Z5726,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2245,Z6660,Z2245,Z2245⟩,Z3327,(R (R Z4750 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4819 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1202 24),(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2300,Z6738,Z2300,Z2300⟩,Z3445⟩,⟨⟨(R u79 Z334 79),(R (R Z5005 u76 76) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5992,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),Z7117,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3697⟩,⟨⟨Z581,(R Z5187 u120 120),Z581,Z581⟩,⟨(R Z1814 u100 100),Z6248,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2977,Z7646,Z2977,Z2977⟩,Z4028⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,Z6547,Z2125,Z2125⟩,(R Z3201 u54 54),(R (R Z4515 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4866 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1287 u81 81),(R Z5818 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,Z6842,Z2348,Z2348⟩,Z3524⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5037 u76 76) u106 106),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1506,(R (R Z6043 u70 70) u85 85),Z1506,Z1506⟩,⟨(R u113 Z2621 113),Z7151,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3745⟩,⟨⟨(R u79 Z657 79),(R (R Z5258 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1961 102),(R Z6320 u85 85),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z3045 127),(R Z7707 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4136 u90 90)⟩,⟨⟨Z940,(R (R Z5609 u36 36) u100 100),Z940,Z940⟩,⟨Z2146,Z6592,Z2146,Z2146⟩,(R u127 Z3254 127),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R Z5845 u106 106),Z1364,Z1364⟩,⟨(R u102 Z2389 102),(R Z6959 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3593⟩,⟨⟨(R u65 Z447 65),(R Z5103 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1617 24),(R Z6083 u70 70),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),(R Z7349 u94 94),(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,Z3794⟩,⟨⟨(R Z719 u70 70),(R Z5451 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2015,Z6440,Z2015,Z2015⟩,⟨Z3094,Z7754,Z3094,Z3094⟩,(R Z4368 u126 126)⟩,⟨⟨Z980,(R (R Z5670 u36 36) u100 100),Z980,Z980⟩,⟨Z2212,Z6631,Z2212,Z2212⟩,(R u63 Z3272 63),Z4716⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4968 u76 76) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1403,Z5882,Z1403,Z1403⟩,⟨Z2476,Z7067,Z2476,Z2476⟩,Z3642⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5151 u36 36) u100 100),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨Z2912,Z7571,Z2912,Z2912⟩,Z3874⟩,⟨⟨(R u79 Z746 79),(R Z5517 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6500 u94 94),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3122,Z7811,Z3122,Z3122⟩,(R Z4444 u106 106)⟩,⟨⟨(R Z1048 u22 22),(R Z5744 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2252,Z6675,Z2252,Z2252⟩,Z3355,(R Z4765 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4839 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R (R Z5777 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2314,Z6767,Z2314,Z2314⟩,Z3456⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,Z6004,Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z7121 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3718⟩,⟨⟨Z589,Z5211,Z589,Z589⟩,⟨(R Z1893 u38 38),Z6260,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2986,Z7662,Z2986,Z2986⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2133 u106 106),Z6555,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3235 63),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4884 u106 106),Z88,Z88⟩,⟨Z1295,Z5826,Z1295,Z1295⟩,⟨Z2354,Z6858,Z2354,Z2354⟩,Z3547⟩,⟨⟨(R Z404 u88 88),(R Z5045 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1513,(R (R Z6059 u70 70) u94 94),Z1513,Z1513⟩,⟨(R u113 Z2633 113),Z7159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨Z671,(R (R (R Z5270 u36 36) u100 100) u106 106),Z671,Z671⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z6340 u85 85),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z3056 127),(R Z7723 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4160⟩,⟨⟨Z951,(R (R Z5615 u36 36) u100 100),Z951,Z951⟩,⟨Z2150,Z6603,Z2150,Z2150⟩,(R u127 Z3259 127),(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4920 u76 76) u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1390,(R (R Z5849 u106 106) u126 126),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6978 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3613⟩,⟨⟨Z459,(R (R Z5112 u90 90) u120 120),Z459,Z459⟩,⟨(R Z1655 u94 94),(R Z6091 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2712 49),(R Z7415 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3829⟩,⟨⟨(R u15 Z727 15),(R Z5463 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2025,Z6456,Z2025,Z2025⟩,⟨Z3108,Z7760,Z3108,Z3108⟩,(R (R (R Z4384 u36 36) u90 90) u100 100)⟩,⟨⟨Z990,(R (R Z5709 u36 36) u100 100),Z990,Z990⟩,⟨Z2230,Z6639,Z2230,Z2230⟩,(R u127 Z3297 127),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4974 u76 76) u90 90),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1408,Z5930,Z1408,Z1408⟩,⟨Z2491,(R Z7077 u85 85),Z2491,Z2491⟩,Z3651⟩,⟨⟨Z512,(R (R (R Z5156 u36 36) u100 100) u126 126),Z512,Z512⟩,⟨(R Z1736 u36 36),Z6144,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2930 49),Z7596,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3879⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z2071 102),(R Z6508 u94 94),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3136 63),Z7826,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4460 u120 120)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2261,Z6688,Z2261,Z2261⟩,Z3373,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4803 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1189 24),(R (R Z5766 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6707,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3415⟩,⟨⟨Z300,(R Z4980 u76 76),Z300,Z300⟩,⟨Z1413,Z5960,Z1413,Z1413⟩,⟨Z2502,Z7109,Z2502,Z2502⟩,Z3668⟩,⟨⟨(R u79 Z550 79),(R (R Z5175 u106 106) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1787 u36 36),Z6155,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7633 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨(R u15 Z759 15),(R (R Z5535 u90 90) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z6532 u94 94),Z2096,Z2096⟩,(R (R Z3175 u117 117) u126 126),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4858 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1274,(R (R (R Z5783 u36 36) u100 100) u120 120),Z1274,Z1274⟩,⟨Z2338,Z6817,Z2338,Z2338⟩,Z3465⟩,⟨⟨Z364,(R (R (R Z5019 u36 36) u76 76) u100 100),Z364,Z364⟩,⟨(R (R Z1494 u85 85) u94 94),Z6016,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2549 49),Z7128,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3729⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1923 u117 117),Z6280,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z7679,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2139,Z6568,Z2139,Z2139⟩,(R u63 Z3247 63),(R (R (R Z4580 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4895 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z5836 u120 120) u126 126),Z1307,Z1307⟩,⟨Z2364,(R Z6889 u70 70),Z2364,Z2364⟩,Z3566⟩,⟨⟨(R u1 Z415 1),(R (R Z5053 u76 76) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6068 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z7171,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z690,(R (R Z5295 u106 106) u120 120),Z690,Z690⟩,⟨Z1989,Z6411,Z1989,Z1989⟩,⟨Z3071,(R Z7731 u94 94),Z3071,Z3071⟩,(R Z4200 u90 90)⟩,⟨⟨(R Z969 u81 81),Z5659,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2155,Z6615,Z2155,Z2155⟩,(R u63 Z3265 63),Z4680⟩⟩,⟨⟨⟨Z179,(R (R (R Z4927 u36 36) u76 76) u100 100),Z179,Z179⟩,⟨Z1396,Z5858,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7004 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3620⟩,⟨⟨Z478,(R Z5137 u126 126),Z478,Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6112 u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7440 u85 85) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5472 u36 36) u100 100) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2038,Z6474,Z2038,Z2038⟩,⟨Z3113,Z7782,Z3113,Z3113⟩,(R Z4408 u90 90)⟩,⟨⟨Z1005,(R (R (R Z5714 u36 36) u100 100) u120 120),Z1005,Z1005⟩,⟨Z2241,Z6655,Z2241,Z2241⟩,Z3321,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4813 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1199 24),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6732,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3433⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1429,Z5984,Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z7113,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3690⟩,⟨⟨(R u79 Z557 79),Z5183,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1809,Z6167,Z1809,Z1809⟩,⟨(R u113 Z2958 113),(R Z7639 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3980⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,Z6540,Z2108,Z2108⟩,(R Z3198 u54 54),Z4508⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4863 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R (R Z5787 u36 36) u100 100) u120 120) u126 126),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2344,(R Z6832 u94 94),Z2344,Z2344⟩,Z3505⟩,⟨⟨(R u24 Z372 24),(R Z5034 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1501,(R Z6031 u70 70),Z1501,Z1501⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3739⟩,⟨⟨(R u79 Z647 79),(R Z5244 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1955 102),(R Z6300 u85 85),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3024 63),(R Z7696 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4108 u76 76)⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R Z5588 u36 36) u100 100),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2143,Z6584,Z2143,Z2143⟩,(R u127 Z3251 127),Z4628⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4904 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R (R Z5840 u106 106) u120 120),Z1341,Z1341⟩,⟨(R u102 Z2376 102),(R Z6896 u70 70),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3579⟩,⟨⟨(R u65 Z437 65),(R (R Z5092 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6076 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),Z7338,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3773⟩,⟨⟨Z704,(R (R Z5433 u36 36) u100 100),Z704,Z704⟩,⟨Z2003,Z6423,Z2003,Z2003⟩,⟨Z3086,Z7747,Z3086,Z3086⟩,(R Z4344 u106 106)⟩,⟨⟨(R u24 Z977 24),(R (R Z5667 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2197,Z6625,Z2197,Z2197⟩,(R u63 Z3269 63),(R Z4700 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4956 u36 36) u76 76) u100 100),Z194,Z194⟩,⟨Z1400,(R Z5865 u126 126),Z1400,Z1400⟩,⟨Z2466,Z7056,Z2466,Z2466⟩,Z3637⟩,⟨⟨Z484,(R Z5147 u126 126),Z484,Z484⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7465 u85 85),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,Z3866⟩,⟨⟨(R u79 Z743 79),(R Z5510 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6492,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3119,Z7804,Z3119,Z3119⟩,Z4428⟩,⟨⟨(R u82 Z1012 82),(R Z5734 u106 106),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2246,Z6664,Z2246,Z2246⟩,Z3351,(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4823 u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5774 u36 36) u100 100),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2303,Z6741,Z2303,Z2303⟩,Z3451⟩,⟨⟨(R u79 Z335 79),(R Z5008 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1445 u76 76),Z5996,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2518 49),(R Z7118 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3699⟩,⟨⟨Z585,(R Z5189 u126 126),Z585,Z585⟩,⟨(R Z1815 u100 100),(R Z6252 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2978,Z7647,Z2978,Z2978⟩,Z4032⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2128,Z6548,Z2128,Z2128⟩,(R Z3203 u54 54),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1289,(R Z5821 u106 106),Z1289,Z1289⟩,⟨Z2349,Z6845,Z2349,Z2349⟩,Z3525⟩,⟨⟨(R Z401 u70 70),(R (R Z5038 u76 76) u106 106),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1507,(R (R Z6044 u70 70) u85 85),Z1507,Z1507⟩,⟨(R u113 Z2623 113),Z7153,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3746⟩,⟨⟨(R u79 Z658 79),(R Z5261 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z6323 u85 85),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u127 Z3049 127),(R Z7713 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4140⟩,⟨⟨Z941,(R (R (R Z5610 u36 36) u100 100) u106 106),Z941,Z941⟩,⟨Z2147,Z6597,Z2147,Z2147⟩,(R u127 Z3255 127),(R Z4648 u126 126)⟩⟩,⟨⟨⟨Z141,(R Z4916 u76 76),Z141,Z141⟩,⟨Z1366,(R (R Z5846 u106 106) u126 126),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6970 u70 70),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3595⟩,⟨⟨(R u65 Z450 65),(R Z5104 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1629,(R Z6084 u70 70),Z1629,Z1629⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z7352 u94 94),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,Z3799⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5454 u36 36) u100 100),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2016,Z6448,Z2016,Z2016⟩,⟨Z3096,Z7755,Z3096,Z3096⟩,(R Z4372 u90 90)⟩,⟨⟨(R u24 Z987 24),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2214,Z6632,Z2214,Z2214⟩,(R u63 Z3273 63),(R Z4720 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1404,Z5890,Z1404,Z1404⟩,⟨Z2477,(R Z7070 u85 85),Z2477,Z2477⟩,Z3644⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5152 u36 36) u100 100),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6139,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z7577,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R u79 Z747 79),(R (R Z5518 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z2058 102),(R Z6503 u94 94),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3123,Z7814,Z3123,Z3123⟩,Z4448⟩,⟨⟨Z1129,(R Z5747 u120 120),Z1129,Z1129⟩,⟨Z2254,Z6676,Z2254,Z2254⟩,Z3357,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4849 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1236,Z1236⟩,⟨Z2318,Z6769,Z2318,Z2318⟩,Z3458⟩,⟨⟨Z353,(R (R (R Z5015 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨Z1466,Z6008,Z1466,Z1466⟩,⟨(R u113 Z2537 113),(R Z7123 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3719⟩,⟨⟨Z590,(R (R Z5212 u36 36) u100 100),Z590,Z590⟩,⟨(R Z1894 u38 38),Z6264,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2989,Z7668,Z2989,Z2989⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z5560 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u106 106),Z6556,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3237 63),(R (R Z4565 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4886 u106 106) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1298,(R Z5827 u126 126),Z1298,Z1298⟩,⟨Z2355,Z6864,Z2355,Z2355⟩,Z3550⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5047 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1516,(R (R Z6060 u70 70) u94 94),Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z7162,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩,⟨⟨Z678,(R (R Z5273 u36 36) u100 100),Z678,Z678⟩,⟨Z1977,(R Z6347 u85 85),Z1977,Z1977⟩,⟨(R u127 Z3057 127),(R Z7724 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4164 u106 106)⟩,⟨⟨Z952,(R (R (R Z5616 u36 36) u100 100) u126 126),Z952,Z952⟩,⟨Z2151,Z6607,Z2151,Z2151⟩,(R u127 Z3260 127),(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4922 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1392,(R (R Z5852 u106 106) u126 126),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6985 u70 70) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3614⟩,⟨⟨Z471,(R (R Z5114 u90 90) u126 126),Z471,Z471⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6092 u70 70),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),(R Z7422 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3830⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2027,Z6460,Z2027,Z2027⟩,⟨Z3109,Z7762,Z3109,Z3109⟩,(R Z4392 u90 90)⟩,⟨⟨(R u82 Z998 82),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2236,Z6640,Z2236,Z2236⟩,(R u127 Z3300 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4975 u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1409,Z5942,Z1409,Z1409⟩,⟨Z2493,(R Z7081 u85 85),Z2493,Z2493⟩,Z3661⟩,⟨⟨(R u15 Z518 15),Z5166,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1737 u38 38),Z6147,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2932 49),Z7604,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩,⟨⟨(R u79 Z753 79),(R (R Z5525 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6512 u94 94),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z3140 63),Z7836,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4464⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R (R Z5762 u36 36) u100 100),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R Z2263 u36 36),Z6691,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3375,(R (R Z4774 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19366 ok19366)
