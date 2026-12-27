import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848735823216664) (lf 57349) (lf 57349)) (node (lf 1319069) (lf 6715389554328785485864) (lf 1319069) (lf 1319069)) (node (lf 16174948559) (lf 1044956066809110620) (lf 16174948559) (lf 16174948559)) (lf 16846315731)) (node (node (lf 684626317392527492) (lf 1135014320964337722) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361715851) (lf 9298276000423524368428) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526426865689) (lf 7748515293456293724172) (lf 66526426865689) (lf 66526426865689)) (lf 14020102025499227422780)) (node (node (lf 936828446616682632) (lf 8855193839290336739344) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 990906273405468708) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522845)) (node (node (lf 3959660571) (lf 8043555118842196099096) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504854511682) (lf 107758515421220) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 9002983993249698086980) (lf 136905372803301) (lf 136905372803301)) (lf 3211609))) (node (node (node (lf 1597575) (lf 927848736091652124) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 8855274917277769089064) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1089988771729391762) (lf 6936723444023752441864) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986667575)) (node (node (lf 13624369291) (lf 1080977173353726030) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 9150512897748741242926) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 7305793440084505690132) (lf 1794139) (lf 1794139)) (lf 2105583)) (node (node (lf 14161436819) (lf 8264925050528321617936) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 9150566962934502342742) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 846770192461004842) (lf 1892581) (lf 1892581)) (lf 3326259)) (node (node (lf 51131384569869) (lf 117657945423896) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 882803389875388466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 9002983999846767853648) (lf 15772246187) (lf 15772246187)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 1080956280485314600) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 7896026213243641315372) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 747674506507878412) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445950812216)) (node (node (lf 11611021453) (lf 1080987068958376032) (lf 11611021453) (lf 11611021453)) (node (lf 7583686701) (lf 131953610063926) (lf 7583686701) (lf 7583686701)) (node (lf 53332555817045) (lf 9003001981259928535060) (lf 53332555817045) (lf 53332555817045)) (lf 17249050865)) (node (node (lf 5838675991) (lf 9664364560) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 936823495659749384) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 972891874627551288) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 6936696433977169445004) (lf 92369446043676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1810573) (lf 936856481008582724) (lf 1810573) (lf 1810573)) (lf 7449731119) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1080971124630487086) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 8043708252224643252268) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211661586583) (lf 7674611223571009454092) (lf 118211661586583) (lf 118211661586583)) (lf 8389615707)) (node (node (lf 1187857) (lf 9297843639466133225488) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 131955220676686) (lf 16308986035) (lf 16308986035)) (node (lf 15101304989) (lf 127550328602660) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 84628054144109948558278664) (lf 9298239956233342550032) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1597507) (lf 945832893937762316) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 9002956967253887303740) (lf 16577798375) (lf 16577798375)) (lf 3178833)) (node (node (lf 1319055) (lf 9150368772665060474908) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 1044946171204460618) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074449) (lf 837748699420712976)))) (node (node (node (node (lf 90119) (lf 981891931351760920) (lf 90119) (lf 90119)) (node (lf 15100813465) (lf 774711500521963560) (lf 15100813465) (lf 15100813465)) (node (lf 15101206673) (lf 6936606350433440595976) (lf 15101206673) (lf 15101206673)) (lf 2007157)) (node (node (lf 756688309946753156) (lf 14631067738) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8633913990596238000266) (lf 8855256906177794457646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103972048137830297584173080) (lf 7969939272735994298380) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 141304224719069)) (node (node (lf 1204243) (lf 6862963493724590800912) (lf 1204243) (lf 1204243)) (node (lf 135252212596902) (lf 963883575726997582) (lf 135252212596902) (lf 135252212596902)) (node (lf 141302345441489) (lf 990910671452045348) (lf 141302345441489) (lf 141302345441489)) (lf 3178789)) (node (node (lf 10537361547) (lf 9297933715856727310360) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 115455096930340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 7969939304621831503942) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359067))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 48933972369477) (lf 936823494652919816) (lf 48933972369477) (lf 48933972369477)) (lf 16712130743)) (node (node (lf 24740957921293) (lf 123158389325908) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1116988373153251374) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 9002893894868871446548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056415)) (node (node (lf 10182728842672787832836) (lf 6863008529720864587792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 9298167937122211463254) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 9002893906963499352106) (lf 1876131) (lf 1876131)) (lf 3522871)) (node (node (lf 85837127663780156267462668) (lf 136349643374616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1712331) (lf 108858027065400) (lf 1712331) (lf 1712331)) (node (lf 2072811) (lf 9003002018643323879512) (lf 2072811) (lf 2072811)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 11543273516) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 837764094328520748) (lf 2751782921) (lf 2751782921)) (node (lf 51132995510293) (lf 882782497342259212) (lf 51132995510293) (lf 51132995510293)) (lf 136905775456473)) (node (node (lf 3154255887) (lf 1117024662070427760) (lf 3154255887) (lf 3154255887)) (node (lf 3020234769) (lf 9298239977124063477814) (lf 3020234769) (lf 3020234769)) (node (lf 51133398294557) (lf 1044926379994693668) (lf 51133398294557) (lf 51133398294557)) (lf 17249018081)) (node (node (lf 12282175639) (lf 136349106503696) (lf 12282175639) (lf 12282175639)) (node (lf 12684992669) (lf 1044909887320743944) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1044953867785797688) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 61028331806795) (lf 1044942872669577284) (lf 61028331806795) (lf 61028331806795)) (lf 16175194287) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 107214598209590) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554691580040) (lf 981879282807242796) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571222) (lf 6936777489418304241676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980599019)) (node (node (lf 5435957261) (lf 6715317483540607893520) (lf 5435957261) (lf 5435957261)) (node (lf 8929061901273685835922) (lf 14630469716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 936852081955274788) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 1098955282677751820) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 9002902928456405270596) (lf 16040911015) (lf 16040911015)) (lf 3342673)) (node (node (lf 1826971) (lf 10469670940) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 972891875097378896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419314385) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 9297933724652820332584) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 747672307484622856) (lf 50033618231379) (lf 50033618231379)) (lf 16712114419)) (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (node (lf 4094009387) (lf 8264979110216524578862) (lf 4094009387) (lf 4094009387)) (node (lf 136903762043033) (lf 972858889278357524) (lf 136903762043033) (lf 136903762043033)) (lf 16980353213)) (node (node (lf 10134659219) (lf 7895981161854204739600) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 9298167932724164952142) (lf 66524279021593) (lf 66524279021593)) (node (lf 9445746397716005126304) (lf 1044926379994841126) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309861)) (node (node (lf 14698111123) (lf 8264925054926368129048) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 134148203995172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 9003002008747719229510) (lf 1925227) (lf 1925227)) (lf 3178845))) (node (node (node (lf 2483101701) (lf 774711505823563816) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 95669054717996) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045651) (lf 7305757404690416893960) (lf 64327672045651) (lf 64327672045651)) (lf 16577781943)) (node (node (lf 86321394720907) (lf 1008923975214694486) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 9298167915131978907694) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 9002920916466635718676) (lf 138003407855819) (lf 138003407855819)) (lf 2105473)) (node (node (lf 10537312403) (lf 8855256889685120040976) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 630578720997998600) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 9003001993354556440618) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 103914386186381) (lf 9150548914451132366872) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663117) (lf 122610042732600) (lf 1663117) (lf 1663117)) (lf 1974445) (lf 3457393))) (node (node (node (lf 4764803079) (lf 878301994572759086) (lf 4764803079) (lf 4764803079)) (node (lf 2751766537) (lf 11543412780) (lf 2751766537) (lf 2751766537)) (node (lf 102762974726248130400518164) (lf 990868890009763852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141303956185305)) (node (node (lf 9731956871) (lf 6198790635077291409424) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862459121680) (lf 8265069188806141919290) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 68725987057693) (lf 891806189405683748) (lf 68725987057693) (lf 68725987057693)) (lf 2105569)) (node (node (lf 12282159239) (lf 1008885487811330064) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 765688908842614796) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 7969876248729490063420) (lf 2007269) (lf 2007269)) (lf 3162443)) (node (node (lf 778273) (lf 9150359765465805717532) (lf 778273) (lf 778273)) (node (lf 100949364644900102929432590) (lf 945864779774967878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040911023) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 1080971125167358006) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 1135001672419541036) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287348821) (lf 7231970430594467725324) (lf 53332287348821) (lf 53332287348821)) (lf 16846250203)) (node (node (lf 114908697059469) (lf 8855139796094808195088) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220117) (lf 119861129461846) (lf 16443220117) (lf 16443220117)) (node (lf 778319) (lf 936856480001851428) (lf 778319) (lf 778319)) (lf 3457297)) (node (node (lf 119307817394313) (lf 92369177608216) (lf 119307817394313) (lf 119307817394313)) (node (lf 1728707) (lf 891794096455729172) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 7969930296323065118788) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 2214830105) (lf 136349911810076) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 1098992666073096272) (lf 62127843434513) (lf 62127843434513)) (lf 7852679219) (lf 981891930814890000)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 7600842277067709333544) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 972852292208590856) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1135043461982863588)) (node (node (lf 13624254603) (lf 113262784577614) (lf 13624254603) (lf 13624254603)) (node (lf 4094009381) (lf 131953073193006) (lf 4094009381) (lf 4094009381)) (node (lf 1117015867454570648) (lf 7748434233061047418900) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 974943)) (node (node (lf 12013723795) (lf 9297933711458680799248) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1080987063388209236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 7748479278952925855782) (lf 942181) (lf 942181)) (lf 3309867)) (node (node (lf 8043618171440365453450) (lf 102264782405656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 891806191083634730) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925323) (lf 9002983996548232970314) (lf 1925323) (lf 1925323)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 9297942734051098345516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158293) (lf 8117504215927661133832) (lf 64327135158293) (lf 64327135158293)) (lf 66528306077753)) (node (node (lf 86321394720901) (lf 1135024766928781398) (lf 86321394720901) (lf 86321394720901)) (node (lf 130853629149326) (lf 102266795671606) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675162) (lf 7969939277134040809492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801)) (node (node (lf 10537312389) (lf 8264979093723850162192) (lf 10537312389) (lf 10537312389)) (node (lf 16980091067) (lf 74773166489608) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 9003001997752602951730) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 103914386137229) (lf 9298239960631389061144) (lf 103914386137229) (lf 103914386137229)) (node (lf 14832771213) (lf 936852082962071612) (lf 14832771213) (lf 14832771213)) (lf 1135039063198040236) (lf 3424633))) (node (node (node (lf 11208302727) (lf 107214061338670) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 131952938975276) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311441748167) (lf 765688906225369100) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410315186392)) (node (node (lf 13892706443) (lf 83572547584016) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 13825114190) (lf 12550856883) (lf 12550856883)) (node (lf 15101305051) (lf 1098971775351734308) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 31337759285257) (lf 8855446040869469945872) (lf 31337759285257) (lf 31337759285257)) (node (lf 2097340) (lf 882782499154460684) (lf 2097340) (lf 2097340)) (node (lf 7047274567) (lf 8560181066288524214332) (lf 7047274567) (lf 7047274567)) (lf 3293515)) (node (node (lf 778263) (lf 7600842270470639566876) (lf 778263) (lf 778263)) (node (lf 131405532717255) (lf 936859779543466058) (lf 131405532717255) (lf 131405532717255)) (lf 7584161873) (lf 756694357259911184))) (node (node (node (lf 92918464454789) (lf 981891933633462330) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361732267) (lf 8855446056262632734764) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348761) (lf 7748479264659274694668) (lf 53332287348761) (lf 53332287348761)) (lf 2072701)) (node (node (lf 114909770817677) (lf 6862945479326081286160) (lf 114909770817677) (lf 114909770817677)) (node (lf 134153036513428) (lf 136354072559706) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827023) (lf 972886377069330468) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 972865490711134344) (lf 94568200896536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11953940565910645915652) (lf 972858889748545556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 8117513256112264724548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408215)) (node (node (lf 6509830169) (lf 8265105201110486532124) (lf 6509830169) (lf 6509830169)) (node (lf 1513271052884099088) (lf 1098993765584617535) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846332147) (lf 878287699444989976))))) (node (node (node (node (node (lf 90117) (lf 107212584943640) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 6862963506918730334248) (lf 15100813469) (lf 15100813469)) (node (lf 14027448465) (lf 1098999263142838335) (lf 14027448465) (lf 14027448465)) (lf 16846315699)) (node (node (lf 756683911430455428) (lf 13826023502) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 6863008546213539004462) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769369) (lf 7969876222341210996748) (lf 66526963769369) (lf 66526963769369)) (lf 16980599029)) (node (node (lf 936836693155233932) (lf 9297915697060171284496) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095471648) (lf 1044949469739221028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359007)) (node (node (lf 6107144219) (lf 8264916047727113371672) (lf 6107144219) (lf 6107144219)) (node (lf 12027664488512300269574) (lf 108858027065380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 9003002007648207601732) (lf 136905372803241) (lf 136905372803241)) (lf 3227993))) (node (node (node (lf 1204363) (lf 107212853379100) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1089990970752647314) (lf 8560036922513145774088) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16712130803)) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 13624500363) (lf 13624500363)) (node (lf 12684992683) (lf 9298086850338686091310) (lf 12684992683) (lf 12684992683)) (node (lf 51133398278219) (lf 7748515297854340235284) (lf 51133398278219) (lf 51133398278219)) (lf 2105567)) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 9298140915524447191126) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 972870983906426922) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 85837127537679366701088780) (lf 119856968712216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698537163) (lf 891810589130145842) (lf 14698537163) (lf 14698537163)) (node (lf 16980517099) (lf 8117540285406610391122) (lf 16980517099) (lf 16980517099)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1080971124227833896) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 8043600165833586163756) (lf 2751782949) (lf 2751782949)) (node (lf 48933972254741) (lf 765688905285795852) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445145505848)) (node (node (lf 10537246853) (lf 1117015865977405536) (lf 10537246853) (lf 10537246853)) (node (lf 3154452497) (lf 138550679928886) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057755) (lf 91263223513124) (lf 68725987057755) (lf 68725987057755)) (lf 17249050849)) (node (node (lf 5838921751) (lf 119856431841296) (lf 5838921751) (lf 5838921751)) (node (lf 1548461) (lf 945830694914506760) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 1044949469739221048) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 8117288054694580748428) (lf 8855193845887406506012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 990906280788394124) (lf 945863680263340100) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175194347) (lf 3375485))) (node (node (node (lf 13355901063) (lf 878304194132918326) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 8265069181109560524844) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804116164759) (lf 7969759128750899150860) (lf 135804116164759) (lf 135804116164759)) (lf 8389615675)) (node (node (lf 1140973581) (lf 6198808649475800924176) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 136353267253326) (lf 16308920467) (lf 16308920467)) (node (lf 139103322218653) (lf 882808885621522468) (lf 139103322218653) (lf 139103322218653)) (lf 3227913)) (node (node (lf 84628054252200188107210772) (lf 9298275985030361579536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 972854491702034444) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9003002003250161090620) (lf 15638257863) (lf 15638257863)) (lf 3211601)) (node (node (lf 1826977) (lf 100066027552796) (lf 1826977) (lf 1826977)) (node (lf 8191291231262545068174) (lf 1098989367538040895) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17248952553) (lf 837748700024881168)))) (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 1319057) (lf 8264916056523206393896) (lf 1319057) (lf 1319057)) (node (lf 16174948497) (lf 7969624018563054534664) (lf 16174948497) (lf 16174948497)) (lf 68727597867109)) (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 9297978763947629002798) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12691900407449987498008) (lf 9002956940865608237068) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17249050813)) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 135252212596886) (lf 1008919572671791182) (lf 135252212596886) (lf 135252212596886)) (node (lf 9445746397716005191888) (lf 1044953867785797668) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195173)) (node (node (lf 12550643867) (lf 6862972505321892069400) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 118753631862820) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 8117513257211776352326) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 1080971123422527516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8855446054063609479208) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327403610195) (lf 972852292208754696) (lf 64327403610195) (lf 64327403610195)) (lf 16577880279)) (node (node (lf 9887580933094851559428) (lf 131954482479188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 8265105211006091182126) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825608357357895706) (lf 7748524305053594992660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663)) (node (node (lf 10182981044251920580612) (lf 100065222246416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 9150666047623862812768) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 7969930282029413957674) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 85837127663781805736230924) (lf 138548666662936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027415693) (lf 111057050353720) (lf 14027415693) (lf 14027415693)) (lf 16980517093) (lf 3211625))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 8264979109117012951084) (lf 7046766631) (lf 7046766631)) (node (lf 64327672045589) (lf 891789696731217932) (lf 64327672045589) (lf 64327672045589)) (lf 141303956283625)) (node (node (lf 5301739535) (lf 1135039060579942512) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 123157785346106) (lf 7583670313) (lf 7583670313)) (node (lf 68725718605853) (lf 93462246801444) (lf 68725718605853) (lf 68725718605853)) (lf 2105593)) (node (node (lf 14429659287) (lf 138548129792016) (lf 14429659287) (lf 14429659287)) (node (lf 16980091053) (lf 666609717040283660) (lf 16980091053) (lf 16980091053)) (node (lf 1908965) (lf 1098997064119550008) (lf 1908965) (lf 1908965)) (lf 3227975)) (node (node (lf 8117414157133615890572) (lf 774704903452196892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 61028331806791) (lf 1098986069003329604) (lf 61028331806791) (lf 61028331806791)) (lf 16040943823) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 963877534855512118) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691580040) (lf 1008900880974118956) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061472918) (lf 846753699786588172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980599003)) (node (node (lf 5435957257) (lf 85771570872336) (lf 5435957257) (lf 5435957257)) (node (lf 12685041813) (lf 15033172052) (lf 12685041813) (lf 12685041813)) (node (lf 794719) (lf 972880879511109668) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 119307280507017) (lf 8855139800492854706200) (lf 119307280507017) (lf 119307280507017)) (node (lf 1614019) (lf 81370236092436) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 7969903274725300846660) (lf 16577781959) (lf 16577781959)) (lf 3162451)) (node (node (lf 1237135) (lf 119857237147676) (lf 1237135) (lf 1237135)) (node (lf 1712209) (lf 990906273606893648) (lf 1712209) (lf 1712209)) (lf 1153054011731804368) (lf 927848735286345744)))) (node (node (node (node (lf 1138821) (lf 878294296783290396) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 6715398561528040243240) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 74770549080072) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104933028069)) (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 8855274920576303972398) (lf 3020251149) (lf 3020251149)) (node (lf 136904298930329) (lf 765693304271880212) (lf 136904298930329) (lf 136904298930329)) (lf 9445872513900345000124)) (node (node (lf 10403094675) (lf 8264916043329066860560) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262908968) (lf 981902372551442516) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9445746397715736690848) (lf 7231970444888118886438) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3326245)) (node (node (lf 12550627467) (lf 8855220865286147522584) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 882796792805621798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 9002947967751213940810) (lf 7181262891) (lf 7181262891)) (lf 3244381))) (node (node (node (lf 4630585349) (lf 878296496611885096) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 8264925065921484406828) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995624981) (lf 8560136001704948105224) (lf 51132995624981) (lf 51132995624981)) (lf 16577650871)) (node (node (lf 95117487743115) (lf 1008923977362178134) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 9150666020136072118318) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855771) (lf 7748569341049868779540) (lf 138003407855771) (lf 138003407855771)) (lf 8658067577)) (node (node (lf 86321931657349) (lf 9297978747454954586128) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570745373) (lf 666607518017028104) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 7748515314347014651954) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 88521223348365) (lf 8855446045267516456984) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712325) (lf 127550328922168) (lf 1712325) (lf 1712325)) (lf 2072805) (lf 3482023))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 1044912086343516172) (lf 1761367) (lf 1761367)) (lf 1153058410315284712)) (node (node (lf 11745239183) (lf 6346364587667236257808) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 8265105217603160948794) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 936842186350477348) (lf 68725718556701) (lf 68725718556701)) (lf 3187075)) (node (node (lf 14429642887) (lf 1116971880478834704) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 801717705861644300) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 8560172059089269456956) (lf 1876165) (lf 1876165)) (lf 3195211)) (node (node (lf 221207) (lf 9297933718055750565916) (lf 221207) (lf 221207)) (node (lf 114912858300615) (lf 990900776048754758) (lf 114912858300615) (lf 114912858300615)) (lf 16040714415) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 1135014320695902262) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 8265105209906579554348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882133) (lf 7305757406889440149516) (lf 66526426882133) (lf 66526426882133)) (lf 16846250171)) (node (node (lf 114908697059465) (lf 9150287701274697891856) (lf 114908697059465) (lf 114908697059465)) (node (lf 12617924756) (lf 123159664394326) (lf 12617924756) (lf 12617924756)) (node (lf 1843423) (lf 945863679390810148) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 720660063086346376) (lf 8855193843688383250456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1459221260487139394) (lf 909808494965243924) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642341) (lf 8117504248913009967172) (lf 66528037642341) (lf 66528037642341)) (lf 3342675)) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 972892974609006674) (lf 62128917192721) (lf 62128917192721)) (lf 8255332403) (lf 1008895936393117712)))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 8855220874082240544808) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 1044909887320260616) (lf 133605361377491) (lf 133605361377491)) (lf 2023543)) (node (node (lf 11476787339) (lf 963883583041880142) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 136351119769646) (lf 3020201997) (lf 3020201997)) (node (lf 136354006220952) (lf 9002812830075578630164) (lf 136354006220952) (lf 136354006220952)) (lf 115457138689183988937637950)) (node (node (lf 14161207443) (lf 6715398548333900709904) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1117015860944044116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 8117414160427787976742) (lf 876647) (lf 876647)) (lf 3326257)) (node (node (lf 1286173) (lf 8855274908481676066840) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 909820589593149482) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925291) (lf 9003002010946742485066) (lf 1925291) (lf 1925291)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 927848736896958504) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 6863008545114027376684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51133264076869) (lf 8560226073697495678984) (lf 51133264076869) (lf 51133264076869)) (lf 66528305946681)) (node (node (lf 95117487743109) (lf 1008926176385433690) (lf 95117487743109) (lf 95117487743109)) (node (lf 130853629116558) (lf 8855274924974350483510) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029609626) (lf 8117513229723985657876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785)) (node (node (lf 702645114753925252) (lf 8855274904083629555728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107373) (lf 882780300131205128) (lf 12685107373) (lf 12685107373)) (node (lf 8929278100447367282850) (lf 936852081955274808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 121506572181645) (lf 9298275989428408090648) (lf 121506572181645) (lf 121506572181645)) (node (lf 1712269) (lf 990895278490615868) (lf 1712269) (lf 1712269)) (lf 1957999) (lf 3449251))) (node (node (node (lf 13355786375) (lf 963877534318641198) (lf 13355786375) (lf 13355786375)) (node (lf 3825541129) (lf 136350985551916) (lf 3825541129) (lf 3825541129)) (node (lf 135804250415315) (lf 6936741460621285212172) (lf 135804250415315) (lf 135804250415315)) (lf 1153058410180968664)) (node (node (lf 11745222791) (lf 8264825971336519286800) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 117661569302606) (lf 12282388627) (lf 12282388627)) (node (lf 16980353243) (lf 103358120001572) (lf 16980353243) (lf 16980353243)) (lf 3318163)) (node (node (lf 48929945329673) (lf 9150593946049359642640) (lf 48929945329673) (lf 48929945329673)) (node (lf 17181409440) (lf 891789698409218060) (lf 17181409440) (lf 17181409440)) (node (lf 7047274535) (lf 8560199080687033729084) (lf 7047274535) (lf 7047274535)) (lf 3342667)) (node (node (lf 86441664369572614215221262) (lf 783712102706954268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 945866978798223434) (lf 113813078204559) (lf 113813078204559)) (lf 13577380161132323209296) (lf 774708755769425936))) (node (node (node (lf 92919001325701) (lf 1008913531397734458) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167038635) (lf 9150593961442522431532) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882073) (lf 8117414146134136815628) (lf 66526426882073) (lf 66526426882073)) (lf 68727329235005)) (node (node (lf 114909770817673) (lf 92368640737296) (lf 114909770817673) (lf 114909770817673)) (node (lf 16376103060) (lf 138553095848026) (lf 16376103060) (lf 16376103060)) (node (lf 1843297) (lf 1098987168514752548) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 972865490711117960) (lf 7600833261072361553944) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11953940565910645915652) (lf 990873288258060308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 9002956971651933814852) (lf 136905372803303) (lf 136905372803303)) (lf 3424599)) (node (node (lf 6509830161) (lf 8855446047466539712540) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 990910671653404760) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16443662547) (lf 878301993096364056))))) (node (node (node (node (node (lf 155653) (lf 963859940656201752) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 94569274638376) (lf 10805780625) (lf 10805780625)) (node (lf 132506252353743) (lf 630578717038575624) (lf 132506252353743) (lf 132506252353743)) (lf 16309182643)) (node (node (lf 756688309476966532) (lf 1597524) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8633913991695816810658) (lf 100067235512366) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12691900407449987498068) (lf 9002893890470824935436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16980598973)) (node (node (lf 936836693155233928) (lf 6420241635954756255760) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 138554572243056) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471083827036192) (lf 972892974139195428) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3490079)) (node (node (lf 6107389979) (lf 8855211858086892765208) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 111057050353700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 9002920943954426413126) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145))) (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 10773348921001831055364) (lf 131952670539816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056095482002) (lf 765686707202113544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130791)) (node (node (lf 7453250302387237781643) (lf 117660831105108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 981880382318870574) (lf 11611234445) (lf 11611234445)) (node (lf 67626072694859) (lf 7969876226739257507860) (lf 67626072694859) (lf 67626072694859)) (lf 2056439)) (node (node (lf 1220629) (lf 9150368766067990708240) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450858) (lf 8855446079352376918102) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 7674692304856976687146) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 85837127663781805736280084) (lf 123155503644696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 936846585403932722) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974507) (lf 9002984000946279481426) (lf 1974507) (lf 1974507)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 1135014319756378152) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 9150404810258172526636) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327403610133) (lf 76969572335628) (lf 64327403610133) (lf 64327403610133)) (lf 136905775554793)) (node (node (lf 11611119757) (lf 1135030262339436640) (lf 11611119757) (lf 11611119757)) (node (lf 7583686697) (lf 8855364996966898057270) (lf 7583686697) (lf 7583686697)) (node (lf 53332555816989) (lf 846767993437601828) (lf 53332555816989) (lf 53332555816989)) (lf 2105597)) (node (node (lf 10268893331) (lf 123154966773776) (lf 10268893331) (lf 10268893331)) (node (lf 1548445) (lf 972852292678778888) (lf 1548445) (lf 1548445)) (node (lf 7852564549) (lf 972892974139195448) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 8117414157133615939732) (lf 6420241642551826022428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1695823) (lf 972885278027612228) (lf 1695823) (lf 1695823)) (lf 16175194343) (lf 3391869))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 11342758024) (lf 8855364991469339918380) (lf 11342758024) (lf 11342758024)) (node (lf 9076798002144061571270) (lf 8560054939110678544396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8255135803)) (node (node (lf 1140957193) (lf 6346382602065745772560) (lf 1140957193) (lf 1140957193)) (node (lf 133603213631667) (lf 138552290541646) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 891816085010481188) (lf 16980353181) (lf 16980353181)) (lf 3293449)) (node (node (lf 84628054252200188107210760) (lf 6346382606463792283672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 990868890211549196) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 7969885260326791331908) (lf 15638257831) (lf 15638257831)) (lf 3244369)) (node (node (lf 1269911) (lf 8855256896282189807644) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125297806) (lf 1098989367538212938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175145169) (lf 878304191582781456)))) (node (node (node (node (lf 155659) (lf 1080971123154092056) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 8855211866882985787432) (lf 15100813457) (lf 15100813457)) (node (lf 1080987069898670224) (lf 666607514057605128) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 68727597867093)) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 102266258800686) (lf 1417261) (lf 1417261)) (node (lf 136904298930391) (lf 9002983962463372509196) (lf 136904298930391) (lf 136904298930391)) (lf 16980549853)) (node (node (lf 5570207763) (lf 7600833256674315042832) (lf 5570207763) (lf 5570207763)) (node (lf 135252212498582) (lf 8265105228598277226574) (lf 135252212498582) (lf 135252212498582)) (node (lf 8302034753247350751392) (lf 1098997064119549988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941)) (node (node (lf 14698127515) (lf 95667712540696) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 120952655151140) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 9002956972751445442630) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490139))) (node (node (node (lf 1089541) (lf 1116999920441557020) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9298239969427482083368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972369429) (lf 1044909887320424456) (lf 48933972369429) (lf 48933972369429)) (lf 16577880247)) (node (node (lf 9887652990688889487364) (lf 136352529055828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468879) (lf 8855446057362144362542) (lf 3154468879) (lf 3154468879)) (node (lf 121510733439179) (lf 9002902902068126203924) (lf 121510733439179) (lf 121510733439179)) (lf 1958111)) (node (node (lf 86321931657363) (lf 7600878292670588829712) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064438813) (lf 9298240000213807661152) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 8117504234619358806058) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 86322065875085) (lf 1080947480969510936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663173) (lf 114355585286200) (lf 1663173) (lf 1663173)) (lf 1974501) (lf 3309929))) (node (node (node (lf 1105927) (lf 981891932693938220) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 9150422824656682041388) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135043605) (lf 936825693676011532) (lf 64327135043605) (lf 64327135043605)) (lf 141303956283609)) (node (node (lf 5301985295) (lf 1135043458626453624) (lf 5301985295) (lf 5301985295)) (node (lf 7583670289) (lf 131953878499386) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057749) (lf 846770192460890148) (lf 68725987057749) (lf 68725987057749)) (lf 17248952545)) (node (node (lf 12282159251) (lf 7896134284241535614992) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 76972189581324) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 7305793462074738245692) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 270363) (lf 8264916049926136627228) (lf 270363) (lf 270363)) (node (lf 61028197556295) (lf 909835982755938374) (lf 61028197556295) (lf 61028197556295)) (lf 16040943791) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 981891933365026870) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15570641032) (lf 1080958476085788716) (lf 15570641032) (lf 15570641032)) (node (lf 9076798001593970114710) (lf 936825693676175372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315739)) (node (node (lf 82209907356971112272592904) (lf 702640712344371216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220147) (lf 16643981396) (lf 16443220147) (lf 16443220147)) (node (lf 778331) (lf 1044938474622779428) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 88520954912905) (lf 9150287705672744402968) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 81370236256276) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8117477227315245695044) (lf 16577781927) (lf 16577781927)) (lf 3195219)) (node (node (lf 999887088542466190) (lf 123155772080156) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 62128917192783) (lf 1044949469739343952) (lf 62128917192783) (lf 62128917192783)) (lf 1990771) (lf 107212048072720)))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 6862972514117985091624) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 846751500763168776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645)) (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 9150422825756193669166) (lf 33538124898341) (lf 33538124898341)) (node (lf 136354476007638) (lf 9002776801278559600660) (lf 136354476007638) (lf 136354476007638)) (lf 1056863)) (node (node (lf 12013707411) (lf 8855211853688846254096) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1008923970718318676) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 7453331373773036159014) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 14698111115) (lf 9297942723055982067736) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 936839988334166054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 8117513259410799607882) (lf 1958123) (lf 1958123)) (lf 3277149))) (node (node (node (lf 1409392645) (lf 878304193193394216) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8855220876281263800364) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 7969876220142187741192) (lf 64327135158341) (lf 64327135158341)) (lf 2039929)) (node (node (lf 9731940491) (lf 1080981571400237142) (lf 9731940491) (lf 9731940491)) (node (lf 96218677297294) (lf 9298239972726016966702) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956933029675210) (lf 7969930269934786052116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569)) (node (node (lf 10537345173) (lf 102264245534736) (lf 10537345173) (lf 10537345173)) (node (lf 1548475) (lf 74773166325768) (lf 1548475) (lf 1548475)) (node (lf 1925315) (lf 9002893911361545863218) (lf 1925315) (lf 1925315)) (lf 3522875)) (node (node (lf 121506840682645) (lf 9150593950447406153752) (lf 121506840682645) (lf 121506840682645)) (node (lf 14027366541) (lf 882808887433527356) (lf 14027366541) (lf 14027366541)) (lf 1876141) (lf 3252619))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 119858310889516) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215151126) (lf 1098955282677268492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284696)) (node (node (lf 13892722831) (lf 6420151563962208682000) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 8855446063959214129210) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12839492374438441861204) (lf 972870983906312228) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3195139)) (node (node (lf 14429905047) (lf 1134986279256752144) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 76972189745164) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 9002893916859104002108) (lf 16443547845) (lf 16443547845)) (lf 3244363)) (node (node (lf 778267) (lf 6715398554930970476572) (lf 778267) (lf 778267)) (node (lf 131405666967751) (lf 1044943972181205062) (lf 131405666967751) (lf 131405666967751)) (lf 8855513644349823500462) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 13087752250) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 9150548925446248644652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106603545) (lf 7453331359479384997900) (lf 48934106603545) (lf 48934106603545)) (lf 16846119099)) (node (node (lf 88520417976457) (lf 6346436645261274316816) (lf 88520417976457) (lf 88520417976457)) (node (lf 16376103090) (lf 136353804124246) (lf 16376103090) (lf 16376103090)) (node (lf 1827035) (lf 972885277557686308) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 972865490711134356) (lf 6715389545532692463640) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1459212463387459588) (lf 936830092729516052) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 9002947964452679057476) (lf 66528037642281) (lf 66528037642281)) (lf 3424597)) (node (node (lf 6509830173) (lf 8265069172313467502620) (lf 6509830173) (lf 6509830173)) (node (lf 1513271053890756686) (lf 990907373118521426) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7718199347) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 878304192388087836) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 9297942731852075089960) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 1098953083654012936) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8121147479)) (node (node (lf 13624270987) (lf 981897981551394894) (lf 13624270987) (lf 13624270987)) (node (lf 4094009357) (lf 138550143057966) (lf 4094009357) (lf 4094009357)) (node (lf 1117015867454570648) (lf 972858889278521364) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2105595)) (node (node (lf 12013756563) (lf 6862972500923845558288) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1117024657037197396) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 8560136018197622521894) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 51129237020685) (lf 9150422813661565763608) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328513094792527882) (lf 936842187357421610) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 7969939310119389642832) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 981891932425502760) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672078421) (lf 9002956938666584981512) (lf 64327672078421) (lf 64327672078421)) (lf 66527500640313)) (node (node (lf 9731940485) (lf 1080983770423492698) (lf 9731940485) (lf 9731940485)) (node (lf 3154485289) (lf 119858981978166) (lf 3154485289) (lf 3154485289)) (node (lf 9224371956382669815962) (lf 9002956945263654748180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969249)) (node (node (lf 1237015) (lf 9150422809263519252496) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 891787499385962504) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 972885277557686328) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 121508719730837) (lf 6346436651858344083484) (lf 121508719730837) (lf 121508719730837)) (node (lf 1810629) (lf 891820484734795844) (lf 1810629) (lf 1810629)) (lf 7584211023) (lf 3506553))) (node (node (node (lf 11208351879) (lf 981891932828155950) (lf 11208351879) (lf 11208351879)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 135804250415303) (lf 7231889365801174908940) (lf 135804250415303) (lf 135804250415303)) (lf 2056315)) (node (node (lf 13892706439) (lf 8855121781696298680336) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 119860592590926) (lf 16308953267) (lf 16308953267)) (node (lf 14832853149) (lf 114354578456612) (lf 14832853149) (lf 14832853149)) (lf 3326211)) (node (node (lf 48932092846101) (lf 9298167898639304491024) (lf 48932092846101) (lf 48932092846101)) (node (lf 17181409440) (lf 909804096918732812) (lf 17181409440) (lf 17181409440)) (node (lf 6912794663) (lf 9002920938456868274236) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 1319067) (lf 8264925057125391384604) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 972888576562495562) (lf 131405532717199) (lf 131405532717199)) (lf 16175194345) (lf 878297594512916496))) (node (node (node (lf 92919001391241) (lf 1080971125435793466) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082649227) (lf 9298167914032467279916) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526963769429) (lf 8560136003903971360780) (lf 66526963769429) (lf 66526963769429)) (lf 14020102025499227619420)) (node (node (lf 720655664502898824) (lf 8043537100045640073232) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537232) (lf 972888576092618788) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391773)) (node (node (lf 1269787) (lf 774702704428941336) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 1044916484390510612) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404841) (lf 8117540277710028996676) (lf 132506789404841) (lf 132506789404841)) (lf 3490135)) (node (node (lf 10805813401) (lf 9150593952646429409308) (lf 10805813401) (lf 10805813401)) (node (lf 12396716473473078771728) (lf 1044953867785855064) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16577880275) (lf 878304192119652376))))) (node (node (node (node (node (lf 286725) (lf 963877532842246168) (lf 286725) (lf 286725)) (node (lf 1319065) (lf 7600833269868454576168) (lf 1319065) (lf 1319065)) (node (lf 16175079633) (lf 630578718380752904) (lf 16175079633) (lf 16175079633)) (lf 9224480056519836713138)) (node (node (lf 756688309946753158) (lf 14362894422) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8633859947400709554314) (lf 8264961095818015064110) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12691792317210438565912) (lf 7969930265536739541004) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17249050869)) (node (node (lf 936836693155217544) (lf 6715389541134645952528) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617260679318) (lf 138555109113976) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709890961617) (lf 1098993765584617508) (lf 123709890961617) (lf 123709890961617)) (lf 3522847)) (node (node (lf 10537361555) (lf 9150359763266782461976) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 114355585286180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 9002947965552190685254) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293529))) (node (node (node (lf 1335443) (lf 981891931620196380) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 136350717116456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076883) (lf 882780298319167496) (lf 51133264076883) (lf 51133264076883)) (lf 16712130775)) (node (node (lf 1155085) (lf 119859854393428) (lf 1155085) (lf 1155085)) (node (lf 103365704237196) (lf 1008901980485746734) (lf 103365704237196) (lf 103365704237196)) (node (lf 67626072629275) (lf 8117450179329202356244) (lf 67626072629275) (lf 67626072629275)) (lf 2056431)) (node (node (lf 46731190542357) (lf 9297942718657935556624) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 9150593984532266614870) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 7969876238833885413418) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 85837127663781805736280076) (lf 131951596797976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 107758515421240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175161517) (lf 9003002015344788996178) (lf 16175161517) (lf 16175161517)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 64327672045637) (lf 846753699786424332) (lf 64327672045637) (lf 64327672045637)) (lf 136905775554777)) (node (node (lf 6346382602072256233604) (lf 1135030264486920288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583686673) (lf 8855446061760190873654) (lf 7583686673) (lf 7583686673)) (node (lf 68725718605909) (lf 972868784883023908) (lf 68725718605909) (lf 68725718605909)) (lf 17249018097)) (node (node (lf 10268893319) (lf 131951059927056) (lf 10268893319) (lf 10268893319)) (node (lf 2072765) (lf 990866691188293640) (lf 2072765) (lf 2072765)) (node (lf 7852564517) (lf 990910671452045368) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 8117414157133615939724) (lf 6862963500321660567580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535523139655) (lf 990899676537126980) (lf 44535523139655) (lf 44535523139655)) (lf 16175194319) (lf 3416479))) (node (node (node (lf 1122313) (lf 927848737836482614) (lf 1122313) (lf 1122313)) (node (lf 15570641062) (lf 9150512896649229615148) (lf 15570641062) (lf 15570641062)) (node (lf 8191327264458147414166) (lf 9002776796880513089548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980599027)) (node (node (lf 44531361882121) (lf 6420169578360718196752) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 14362001492) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520860) (lf 909830483788398628) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 6420169582758764707864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 1044912086343999500) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 8117459212916736180292) (lf 16040911047) (lf 16040911047)) (lf 3293521)) (node (node (lf 1269903) (lf 113260167282716) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125265038) (lf 945870277333106768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248952529) (lf 10939924496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920173121560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 9150359772062875484200) (lf 1843361) (lf 1843361)) (node (lf 1728595) (lf 6272559592575707807752) (lf 1728595) (lf 1728595)) (lf 139104933028083)) (node (node (lf 5033271307) (lf 15033983072) (lf 5033271307) (lf 5033271307)) (node (lf 3020251173) (lf 7600896323561772761134) (lf 3020251173) (lf 3020251173)) (node (lf 123709622509721) (lf 81367618846740) (lf 123709622509721) (lf 123709622509721)) (lf 16980549821)) (node (node (lf 5570453523) (lf 774698306382430224) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 8855446074954330406990) (lf 66524279136281) (lf 66524279136281)) (node (lf 9445746397716005191840) (lf 972868784883171366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260709)) (node (node (lf 12550627475) (lf 7600842268271616311320) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 127550328922148) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 9002983994349209714758) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539291))) (node (node (node (lf 872488965) (lf 1135014318951071772) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 6862972516317008347180) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995625029) (lf 7231970428395444469768) (lf 51132995625029) (lf 51132995625029)) (lf 16577781975)) (node (node (lf 9887652997285959254020) (lf 981902379597906006) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 9150593962542034059310) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439131) (lf 7748542319452104507412) (lf 121510733439131) (lf 121510733439131)) (lf 1153058960071049438)) (node (node (lf 10268876947) (lf 8264961079325340647440) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 9298276029010826690656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 9002956957358282653738) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 121506572230805) (lf 8265105198911463276568) (lf 121506572230805) (lf 121506572230805)) (node (lf 1810635) (lf 115455096930360) (lf 1810635) (lf 1810635)) (lf 2072817) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 2617319431) (lf 2617319431)) (node (lf 3825541157) (lf 113261241024556) (lf 3825541157) (lf 3825541157)) (node (lf 102762974726248130400632852) (lf 972854491231846412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641238745)) (node (node (lf 9731956875) (lf 5756068777307456864272) (lf 9731956875) (lf 9731956875)) (node (lf 7583637521) (lf 136351925076026) (lf 7583637521) (lf 7583637521)) (node (lf 53332555767837) (lf 882798990016725028) (lf 53332555767837) (lf 53332555767837)) (lf 2105585)) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 747674510333100044) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 7674728343549600366652) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 270359) (lf 8855211860285916020764) (lf 270359) (lf 270359)) (node (lf 100949364644900102929465358) (lf 936857580520210502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911055) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 1008913531129298998) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1116987273641623596) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 972854491232010252) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 79724190736521) (lf 8264843985735028801552) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138197) (lf 16912449620) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 1098981670956531748) (lf 778327) (lf 778327)) (lf 3326221)) (node (node (lf 119307280490633) (lf 6346436649659320827928) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 882786897200971796) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 9002920942854914785348) (lf 15503777959) (lf 15503777959)) (lf 3227987)) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 53331750412305) (lf 1098992666072973375) (lf 53331750412305) (lf 53331750412305)) (lf 7852679251) (lf 963877532305375248)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 936823494652755976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114405)) (node (node (lf 11476770955) (lf 16913031292) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 123156980039726) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159866687640) (lf 7231925398996240449556) (lf 123159866687640) (lf 123159866687640)) (lf 1007711)) (node (node (lf 14161191059) (lf 9150359758868735950864) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 1080983764853276756) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 7674692302657953431590) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 14698373275) (lf 8855256894083166552088) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 882798991828877354) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 9002956974950468698186) (lf 2056427) (lf 2056427)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 11275624488) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9150368781461153497132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734814781461) (lf 7969930263337716285448) (lf 46734814781461) (lf 46734814781461)) (lf 66528306077785)) (node (node (lf 95118293049483) (lf 1117010368419266646) (lf 95118293049483) (lf 95118293049483)) (node (lf 130853629149350) (lf 9298276001523035996206) (lf 130853629149350) (lf 130853629149350)) (node (lf 8191345281055680184474) (lf 9002947938064399990804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067553)) (node (node (lf 10268876933) (lf 7600896307069098344464) (lf 10268876933) (lf 10268876933)) (node (lf 12685107373) (lf 801715506838388744) (lf 12685107373) (lf 12685107373)) (node (lf 1990851) (lf 9002956961756329164850) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 103914654638221) (lf 9150666008041444212760) (lf 103914654638221) (lf 103914654638221)) (node (lf 1810641) (lf 891816086688284732) (lf 1810641) (lf 1810641)) (lf 2072749) (lf 3375481))) (node (node (node (lf 10134560903) (lf 927848737299611694) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 123156845821996) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215052822) (lf 8560036924712169029644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121531563521933528)) (node (node (lf 11745222795) (lf 6862873421732043227152) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 9150593969139103825978) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12839366271999406669852) (lf 1044928579017981988) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3219847)) (node (node (lf 1253401) (lf 8265105194513416765456) (lf 1253401) (lf 1253401)) (node (lf 1540256) (lf 846753702135431180) (lf 1540256) (lf 1540256)) (node (lf 1892455) (lf 7674737350748855124028) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 188431) (lf 95667980976156) (lf 188431) (lf 188431)) (node (lf 114912858267791) (lf 1098987168514752575) (lf 114912858267791) (lf 114912858267791)) (lf 1974385) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 927848738104918074) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082665643) (lf 9150566939844758159404) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526963769431) (lf 7674692288364302270476) (lf 66526963769431) (lf 66526963769431)) (lf 9298289549712696230074)) (node (node (lf 114908697043081) (lf 6420223621556246741008) (lf 114908697043081) (lf 114908697043081)) (node (lf 16376021140) (lf 123159932829786) (lf 16376021140) (lf 16376021140)) (node (lf 1827031) (lf 936857579513495588) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 972861642219094152) (lf 6862963498122637312024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1459221259480481796) (lf 945837291984273428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 7969939303522319876164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359063)) (node (node (lf 2214797329) (lf 1080949679992766492) (lf 2214797329) (lf 2214797329)) (node (lf 1513262256791076880) (lf 1044950569250971730) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577896691) (lf 1135014318145765392)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 102265856147496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981902380672499858) (lf 747672308692598792) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147447)) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 8265069182209072152622) (lf 33538124849165) (lf 33538124849165)) (node (lf 136354476007576) (lf 9002857866071852417044) (lf 136354476007576) (lf 136354476007576)) (lf 2105591)) (node (node (lf 14161240211) (lf 95667175669776) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 8265123247394833252438) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 8117504232420335550502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 51131384569877) (lf 10201235480) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519691862294538) (lf 990885382885965866) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 9002956978249003581520) (lf 16846250155) (lf 16846250155)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 1008913530189774888) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7600878308063751618604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076821) (lf 666609713080860684) (lf 51133264076821) (lf 51133264076821)) (lf 113643749955258445950943320)) (node (node (lf 10537279629) (lf 1135026965952036954) (lf 10537279629) (lf 10537279629)) (node (lf 3154485265) (lf 123157516910646) (lf 3154485265) (lf 3154485265)) (node (lf 1810525) (lf 9002983966861419020308) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 3691192343) (lf 113259361976336) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 909801897895477256) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 972886377069330488) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 121508719730829) (lf 6420223628153316507676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613965) (lf 909834883244310596) (lf 1613965) (lf 1613965)) (lf 7584210991) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1008913530592428078) (lf 13355835527) (lf 13355835527)) (node (lf 7046766601) (lf 927836086876094508) (lf 7046766601) (lf 7046766601)) (node (lf 135804116164807) (lf 7305676342096147333132) (lf 135804116164807) (lf 135804116164807)) (lf 8389615723)) (node (node (lf 13892968591) (lf 9150269686876188377104) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 123159127523406) (lf 12550824083) (lf 12550824083)) (node (lf 16980386013) (lf 118753161838628) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 48932092846089) (lf 9150666003643397701648) (lf 48932092846089) (lf 48932092846089)) (node (lf 2097312) (lf 936825694683004940) (lf 2097312) (lf 2097312)) (node (lf 16040927463) (lf 8560226102284798001212) (lf 16040927463) (lf 16040927463)) (lf 3457359)) (node (node (lf 1319063) (lf 8855220867485170778140) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 990902975072010314) (lf 131405532684431) (lf 131405532684431)) (lf 16175194321) (lf 878301992559493136))) (node (node (node (lf 6198790635083801870468) (lf 1116999922454822970) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 9150666019036560490540) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287332377) (lf 9002857861673805905932) (lf 53332287332377) (lf 53332287332377)) (lf 114852675792889672658288700)) (node (node (lf 7674566190327676371080) (lf 8264898028930557345808) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 136354475212896) (lf 31339772796967) (lf 31339772796967)) (node (lf 106389051217826615441096736) (lf 972891874627551268) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3490077)) (node (node (lf 1946378259) (lf 7895981166252251250712) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 6375800868) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8560262135479863541828) (lf 136904835915945) (lf 136904835915945)) (lf 3178841)) (node (node (lf 10805813393) (lf 6420241649148895789096) (lf 10805813393) (lf 10805813393)) (node (lf 15101206735) (lf 1098997064119550015) (lf 15101206735) (lf 15101206735)) (lf 16577880243) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p21964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86470e475989ee1d62710c3711c4137d60fd8df49bbb082c6fc4c9d86c63772370c05b1939143e1b286e087d313e41f4428784360a1a142c21b050912d627a84b4874f0dbc1d343e389f20f8a1f0c4f907c10f9e27c83e6883b0dc420e423d843208f211cc219047108fe10c823e8513086c144428381360a0a212c3710849107e1b8841e846f086411b439386da0e4a236c4f708d911ae27b846a88d313dc23442e9843a0ba2145c21b05150e561b6839487230db41c8438d86da0e321c7c36d071d108e1b8842288cb13dc232446789ee119a279c4f30a1d36e62e38db8897b13d425e44b989ea12e225bc4f5096d12ee27a84ba8a1b13cc286450b89e6142a288c4f30a21168610d85a0869b08041a64dd789ee375a728c10500ba08ea727c1631c9b1e7437bc7bb0ded392e11b823d0ad20ae2724c03d06f11df63d1877c8e4b1eec3924e47840a0412722c20106b9390e103835c9c8315b42b286528b57168c2d5853a9c7f036c06b802a86f30d8c1bc4e3d8a5e008411d4e3b8c5232e60a4830a994b329421584450882328a652ccb9087210d46524cb9997211346bb442186e2108271cc0d31b9d38de0ca80cf03d91e2635d84ef1c5a10443c4878b0fa21f1c3cc87791bfa073c22a4e358a96162a719c6bb08fa133c6aa8e3183ea38be3d281a50e031ce43804e2d830a199420884a88a0b13ac282437d808a0df2715c5650b1538a6240847d08e626ba713c5c50b8614ea712c4eb0d7637f431f8e238f3a1ee63dd87b89aab13ac0fa84cf0a0132a66548d81085a35ea660ccc11b0610dc6d344218c0a108264fcc9f1ac210dc6aa442182421082710c117084533ce679842f084e33d2679cd05087633ca70fc2e9005609f40c983289c3b016411e4e1b8ada15a435742d5842e0b5270cc371022e10826a5c6c11a95385e1b884208dcb1eb43cb86e49c2b08140bc4e1386da158c1c84d699ad235bc1e38d7486b7081c1a3835a9c23062c0e345a18b42028c1444e0f84020d5a706c5410af1382e15b8e098ba2173429d437586c60dd2691c47b08f22bfa649c6d106bd301e07480eb180d30966128c9302b6348a703c6a50d3a1962702c6b50cfd1d660a5846884eb0d9c2c98759042a024413a47438f2e1d0a701c6f302551bd639b86f49c0314ac29686769b7715bc6dd4dff8a9615943334dfd88fa14026fdc6d1041e0d726fcc0d302050d361a68df78d8a0d726fac4eb0d7a0fcc281471d84160d72289c6670d7e1aba0bdc6d102f509ce0488272820f1efc38e4101820e0784080417b89e6083c289417782ee077c0bd430186a60c026f9c03306ed37c62758503034637be3cd86fd8f8e1bf26f6c14b02f11ede24187b68ccf19a4333853a9bd7082c06981048477086411d4dbb843236ea6f3c6cb06bd0f9627c80df07c91e863d187a09bcb011c088802a9a97170c3574d4989ea19d43574d45841e0d7a0e5c0d3041603f20e4c1c903ba072a69fc54304491b862ae8053070d1b6e037870b0cb71f04370437b86f6152c6a4437b86f630ac69f86da8caf196c34f86569a7f00c466f46db8db60d8c69f46db9a7e35143a186db0e220dec615853d19be084412c82249a8b14f41bb4c6f84b236c25d8c7470e750dee29e85511a960dec2a98d3d17621d0c36d871119be08446f38de497630d8c1bb803918de02545d84c9d8a4e14841c8437b86f634fa2dac0e101010dee66f803f06c608442a88d4b0a7a0dec0218c9d1a8a37721bdccdf007e08442da85511a9614f4294852700560dec6a2c7430db61c446f2437b86c637741bd8c9d086a045c6a24de9840e05d22dac5b51bcf337c01f8d3f8aa634f2369c0c7035a06cc0f645b58b6a1b4c66f4715836e03d406346d380b2343c109853d048a08922daccdf009a016c69f87090da61c5402c8d0f04261564122822d0b6a0aac69145b580b634fc2ac80591a1e1c243698715009a084c122822d055214a429185b5050d379612982249bc7094c6d84de18c66055418547518ea21efc39d42238072085414b85490445351e00d8013012603dc6ef808097630d8c6ee8c9d0046004c5d8837306ee111c01c80331a8e31bc61581bb012604ec6efc16d02d207b26eec545007a11341bd4ddb8bc617743574dd98a8e089a6ebc63302aa11a26eac1f503b6140438187d10f311bce38787af0de5374e3a887bf0dd11916322864b0d5d1ef60a0861d02ca190c37cc6f90f461ef26e8c1e103be0aec355830c9b9f172415d47b786a604fc30f83030c861c8c3e887b68113025c063408781120044043465189e6144a089c6490ca21aba088c113022207b26e2cdc50e290f962e983e49b9b13e42e983e89b9713e41f2474f8f2e1d3a6e4c7bf0ea11d1e3698746800f001c000855b0459371e3a38dc58f7e1ea23d5c7490ea51dc60a581ec8db31b643b846d78dae1eaa3a4c6d70e91370e3aa87b50edd1d661ce87198e321b6c3ac4dc18d7219026dfc7bf0e291bc61b5837c829f1ecc378414d829e054c015414782a205340154145828e05140154dbd8a9617aa6ddc065047936e627a840107460f926dbc72d0fa21f0a6dac07300f200aa141c219055e0a0a4d8c47f08fa11c44d84db384320084297823e9b63084411142e5843214b4172823e9b5f1a8c02e806103d936b6214843b197536ae1b1844306e9) (ReplayFast.packedGroup 6 0xc3c09f861f0459348e4d28d2315e506660e58f0501a61a8415d820b1dfe3c6c0cc83569e1307d426787c18c1a1f02212cf091351066610586a31e1a0dc402c869f04360d1419a83430332109403b802b0f46052c0a48f231c2d109602c808500263c5a0cccf0d00b23c7c042801305120664295853303da08f40aa84249e3f3c3402c8f1f03da052c0a484251e4714b470e4f1b83963c1436780d30d420aec02c86a30d3a1a7c1058eff1df23c6c03b8357068a0cd41a18f1d00b23c7c0f681491c3a3c8629585210b713c7e04f8289033214ac08e8cb904793c762d0821b097a027c0c882890a6a00aa78dc6a10576016477f808500263c661ab833506863c5e2cd82889e2b05542364e8583f23a12789c6611ccd3c4609f8f009e1f0d147074f0d823e046c0f64f0b88fe2bb2784c47d133d3c1e65c814905d605d2782c20b06bd3c0e009801b01093c0635d81f909063a1277fc2b90d420d7a77ec20b1df71b3c1af4ef9868e37da77bc18b03d93bd634e866f0ce636f429d4ef38ba6037c1f34ef192922c0c1f98afe9ddf025c776c59b050d163e4a483ef15c516362c685210b1d3bae02080c69a8f13ac23c81411a8e141276ec5d31db93b3e2cf82889c233b3c0d2475f808602021e7c3cf0ebe1e7a1a0c0c506823842772c4cd03f23b92774c15508d53b9e0a5846a9dcb11fc771c5011bb219fa733c6b71ccd3b8671f82ba9dbf0dc41b784b69dbb037c15d4edb87ca168470f4ed587463b5276cc19103d93b5e36885109dab1a7435084bb1da7079c6e54ec586be1a7c3508ec49da31f340d34ecf8dfe1cca736c1810cc639b40d34ecd8f9a19fa765c047018d3b261a8872d0dba0c6409e82d306153b1e0f384ba9d8b08bc15d81eb06193b0e2b78065072539be19b8e6e84ef09dc70fc0df1c3d3b0636b873c9d7f019c114857104d53af61018e949d77010c02a802a9d73079c0824e638cd6398a0b3c1f508fe049c0b38d549d6f05240ba4eb58f161e6a74dce7d06f1138e36184e29cdf39bc13b835d03ba078474d47778eee1e64282471d8d9e1c7274bc1811d2d3ace0c3818900553ac60c781ec9d2f0cc474b4df7841637da757c18d038d059e72681669d5b18ac3574eab8cde0c9c2ffc5ff0d5d3aa61008ea78d9e0d72385c6d70e153a963d085049d47016c0404ea183e63a7474fc3311ce93a7626886b7070139be13b869d0d420ca40f38e6e9d3739bc35383289d33060474bc66306353a5636685109d27166c1424e918aaa1bc2630c29b18c11dc627b87709d1f1b346d54e8d8d9e17aa099c133025a00aa745c27106353a263688ca89d0f06347314e858a0a39340b24df18d7a37c46fa4e2d8d86137c7164e83856a0aec2e682889d03152401f83731cff089473ec7130e8939ee03e82051ce639e60f581729cef082427940bb8cea12f2059c0bb016600aa73ac66309a21adc6f84e7380fa39c610280fc9cdf09dc15c4e6d8d021f3638087cc9cd705241864e6980b208ea733cdf10701138e10184e30a21399626f85109b57080c6d544ab8cc212aa731c3a3097539861d183e49cbf0e8c72ec1970cea12ea72dc1270349396606081029caf034c15c4e559bde069a729c0d31c49392e2a6858a9c6f06040d34e2d841a102428844a98306198420884a89c4b172415c4e1f8ba60ae26ffc6d90e8137f63d787a69be714046f8c6811bb31ebc3cd4dd5802a385a6d5c4e10a21352e38287989a8f1b743cc4d4584020d7a02ac05500ae07b269fc54b0b0d32a6103835e8faf076c38347d58d6e1f4e26885008fa3172415b47358e6a1e923e7c21d1c3d1b4e02386d28f8f13ac6ea47c58432392a3c4c61d0f111f0623e8e248f7f07d46f847bd812a351a3ddc47b0f791ede6528ca88f6b1aec6fe47b3861e1eda3d1c4f51c6d1e5e2768e2c8cd319a46a54275812209d23c6c2191bfd0d8e1b18df284e7164c13947398d9a351238ac03b1bb1140e1088d3e8743010438a421f8422087a1c3c36707410e06275850286cb0d941c0430386ca0e1a116c3530605084e109822c873b0d9c1ce422584220892110c2110441089e108822685af085c16b437786c60dda209c03d1b550dce1b1837287070d941c1438586ca0e121c4c36507110da61b4841288330da420c441586d21052255c4ed09550f3e27883ce8e071ce438147358e721cd2394c7390e51076e3d181da8dff1e8c37f47378f461e32007c737001d1c6e39b871a8e271cdc38946ef8e6e1bba373c7370dcd1c8639b87208f0f1e5c3c347678f2e1d9a376c7970dd91ec63d987b08ebf1ecc3af47758f761dd23bdc7bb0ef51ebe3e387c48f171f1c3c5472f8f8e1cba382c7d10e091b763e886dc8eef1f443bb475d8fa21d72396c7d10e591c8e3e887228f2b1ebc3ca47858f5e1e12395c7af0e551e4e3da87928ecb1ed43b247558f6a1d52375c7b50dd51e063e087808ec71f043b1476b8f7e1daa34dc7d70d351e9e3e9869a8e0f1f5434d47058f9e1a6a28fc7a70a3d076e38281da8e071c1c0ed46dd8e06076a007c6dd001d1b5636a800e86330d4418c431b86a20c6a254c4ed09511156277845488af13bc22b43d189e20f421cdc36707350e7e1b3839e87330d9c1cc441786d2105a280c4eb0a0113f627584fc89ff13ac27f4dad888636b21bec36b06f9324e1078c929c3b)) (q (ReplayFast.packedGroup 6 0x3f8e241847b14e527fe4c38a7b08f229d2482c1b1018d23d647a82c5059e2412082c5230a42041247ac8f5058e27fa7f0c3d500ca0e427e4c0131f911d3e4698977131225943a789829fbf2814167890a8e9f198c6f847178e2e1d3c2874fdd863e027c7414fdb91a60b3c4b74fd39fa6242a7ecc1eb01f904166f581051faf03542ea46e58dca01ba7eac6651a953f4e1638a309fa3100c0824fcf82aa08bc18648e5859e23927e6c61f0c853f2e02d8e1294cb0fbc53247b181a60ad22edc79f0f62176a7e4c01b01013f1e0ee81e701f939fe019804f1f4639fc0374dbf80b60e42003c5770f521eb46df8743000e0dda16bc5f102160b5a760cec106ed3f061628a589deb1a9c77a4d4783f2351a75ac4c11d693e3601c83769e331acc7c64f1389863c4a0ffc3ef03fd3b960fa8f189c531adc772478988ee1e223edcfc10fb5201e0fa8806936338a44d84f11898a3c423bbc4770eed3f1601d82249c9315047244fc380720de2785c4831e1512a626484a88f6b13ac3da47b38d761eca7dbc2631f6d31be0188c6e9e5b123c796431986620c6274ec1f51d39398e26d8e629d0f13747434273842a09ca38ac2110e293eae1ff8faa9ddf0a94777435b8d8a0d6a692c299051e34927e0c2c3057e20c23edc7d9057a1f6a7dfc0170032389a7dec54106c53eee597824f04ba306a7dcc54506f13ba63198ee89f6f15343278e2a9f6b157c2b086ae9be313446f84f8d88fa3e32180c61f06013ece04b80930571250e57b894307de2b7225cc18d09713ec60f281df03853ebe2b383909a47017c0f64c0b9a4603ac0748c0a9a4730dc0728c8689f313e406a81ec8ccf08641b6856f0ccd201e2628500900b2014403853a964f18d469149b589d613bc59349b1936226d44d88475164d3eb62e5853a9f5713641d18fa99daa14440ee81e109763b663538dca87a3032c1f885bd07a11e8e04b828889eb08143d18f1d09ea3b627d3c6cb1951396620180d5041639627d2ca6b0c1a29ea788c18313393ad623887971d6a13fa4cec1f5034d0b562f882d48eef1aec0fc87771e211bce35d899c800300041bc412b8de604aa7bcc1b91d9504ae01d812a8a0709642814e7f9b7e1b7a380c03f1cfd06862a182531ef102be0d080ae8d371c0434d4de3806e150c14d8de29f47156c027824d042531be2a18c6e9f43154c3784f9f8b3616e27cec4a3082d3e6e27b84f9071d3e662a98f3c9f2f1d041ba4f95890e1e063c0873c8dd7102c2f546e380da02ac37586e29f271cf436b87450dce15640288577059a01ba1c7c05b071d3e4633a819706513a3e2038e8e9f1f08641334f8d89d6133430687b51c4619027c5c6c70cb13b0676085768e17094c3854227853e089a7c4c63709093e1e0c684bc9e2b18cc78a4e55807e39527c2c5470be2089416a81070e111c862a4803f0e41105e08784169f07152401f82269d37152401f8e9a882f17d420b4f5d9eba1c1a7c0c549007e0dda390c28d1d35146628c83788a3f0b5c390851e9eff14cc30c4f7d810209927b4c54b1ed13dee2ac8f798bb215da7bbc08f07393dd607280ac9ee715642bb4f7180b23d8a7b7c5fb1c2d39fe73f83769edb1c4c1124f6b854e166c1454f4d9e9a36c27b4c5e50b093d9e08a82e89ecb03dc7b1c04302de020237cc6f902c53d862a8868d0c313d7e2fd8e188a0700c4281470b8e1615da752c59307391c9e75287269ebb13c406681da9eb715bc032823e9e9f152401f8f4e9d373a6c1134f598ab20d927abc4591eab016c1c9439f8122164c1cf4f53811e02ba7a8c0f701013d3e1138f4d8e221d0c1bb4f4b8e221bb40574f498bf618627a3c21f015a1bac3864f4580963a427a1c55900a20c0a7a0c03b02561bcc1124e0d8ab2383279fc4591c313cf602586f09e7715541be4f398a9e0df279bc5fb1c4108de02c82369e2311ec7884f3586a2198c3824f339e663cd456f83f112893cd61f983ed127d3cce4a38ae107de2bf2798c21b04320ada301c6cf195117fe30185fe85c7198c340412385c6048c2fd82f69e5f00ec10f4f2d8412052c279869f08d50f3e0f284bc83ff07ec06583cf0a09071e05f81ff038d3cae10383569e53065c33a84b89dc71adc7714f278d921952792c0cf01a200aa78dc6c91e3506260c481871e3b01dc038802a9ccb1b0c73243198302198c18c4ed7841e3b5a78dc20309e53bfe1058de69d330ccc1388e988333082c06981991dfd3c6626881a69e23050430e84548e630cc474c822d0e4a1cc2739c20b06ad39b6169860905f106660cc809704163c6272ac54906f137961988e6c965f2cbc12f825119c12cbe616825318252b5e39a85008e531ca43d242db828e00ac16d830a93fb025c10d8de4933b07d40c184c512db395428041999df2034c1058ddd03960fac0338eff03323b14739835f19260d5c358869d0d461b2c1958345066a0d0c4b6899d160226ac4dd8ac2933b0fac4ce89ed1ce6019c4b483eb1376278a4cece7300ce26745658ab9133226ee1878f10933b09bc3318e990e5a1f0c34084d1097e132c57b85a100f201cc10d8f1d09760dc4786809f1b6925b6137896d15ae2cbc4fe86631d321cb43e1868109a62c6a4b6cf1b133a25b44dd8f238cc63c7e0fa8e6789a2399a78dc26f160e27c40fc8e9d0f321cb474c8ace845b) (q (ReplayFast.packedGroup 6 0x297c5248a7114ef0fbc7914a7594ea261c8028a7a94eb3f6c8158a6a94ab100c0814a5383f23c624bfc6a11e0a25fa522c5950b71290e3318e289483086410e8308947f07c4280879d0f361bdc37e8fa302c528ee27784a90cc21e2c3d349ff89a60c6419881811c2126062af858492ff07fc7e9497b8b9e3eb20ffc1ff0b9229624bac20f1bcd07fe64981fe8eef011c09d46218d421aac81244a788d211940a98390881f0dc41b6846487a308741b886050a75084e654835906be077c0f08a55093e11aa0ffc5d307a2084c0ff8a570d4232a435e8979081e11e4529440f9f761d742758de703de14143cc8a3d0d420d642dd8347066a294c52e8a470c423cd20ffc1ff14ad0e5e33181810fad07fe10985d31f760f443ae86a1195216ec27586bd0eee29d44c38a6713fe29140a081f906a61884282879d0f321dec3828455081e07fc782891683ff13ac35385bb019607fc36e8397094e05f425e8a768eef066435e82130ba63eec1e8875d0d4232a43bb84eb0d4e16ec4bd897511a625fc1a981430c3e07ec06584770a0a07fc3ce8799072e1dec38286dd08aa129c0be840f097a26023bbc6bd0426174c7dd83d10eba1a846548fe303f214143ce87b906b20d7c0ee8fcd03f214143d084eb0d4e16ec51f8a41120e1ddc30e81ff081e0e5c25e8a43094a1c1c1a8833514751d76762822f1ba1084e2e98fbb07a21a8465485cd0ba204143558fcf04263bfc6f381ef03be0784100835914aa295c35e875c94ab0e4400d82311d051d76275846b08da11bc1b88505108e293c4bc8a3d121627243cc853b06a604fc065841b0dba060c52a421394b6174c10983d194ae0fb4527421394ae084c3558fbb1f9e1a8465485d312f23c1424186b903f214143ce87990f721d741e88fcd861e3afe80389bb1d7e3f321e8c90707a228fa109c21314ad40b61a383588427114c1548fbb0482084c35c86ab1f9e1a846548979200e28f2815cfdb200a25f216ec2dd061540a626c8510a04f010404250258c22194a727c47f03f2049c7278d549f7706647dd4fdf829a11aa7edc48108fa260a7ddc5c911ca2962597cfbb04b62cba754c18d0385399e1f584fc9ca3026c1434e2f897a07942364ac98dfa0cb2562c66103061f3633f81a58f9a069207ec287013603f255dc2530486308a115c65f0456147a516ce691ca126e60c08fe6936f060409f87c69337097c124825119911be637c8640820b16b4082499789061aec28244ff94de293426781811c5e13fa4c2c2d91bc125ce48f82bd11f525ae1648a1691a30d147544105820a1d3e3508ca88d373f7c51541058e9e04142a585510d42261480889b71e0a1a842dd88dd1fde0b244b98e3706b2324c4cb832b066a0d1c1a289b306a6187c4cd89b912d61aec0c0866301521a6a3a7c6a1195204142a585510a4a1a8478288d104da099c1ac8c9300b202041958335068e0d1400a80430e9e0bdc16082cd05d238dc46a48d19fb60b2c16688d0939f050c22a49c3939e270a4f2ca2d05922582498c931158a2b2455d8e6713c9059609f86f70f72059412f8fcc9c6338c41c0490d87e62432811c95f14fd407e80f8a7899b333641498c54939f273c16488f09fbf25641648a78921b0fb44864def9bde1402082cc932032055c2a585510a4a1a847ef810506b209b41338059010200540219021866a0ba417b41058a96041480c8fdf14b2099c1178fec98b34084622828f18b1408614d82931995407e4ac82bf1559402647882bf13bd3f7e80c810502ae152c47a80870ba610347998c3b144937761498c48820b402408288e59fbe175616588e4820b055c804820b0a4614840cc85d5080603540828ddd00820ec4042805b07c540262a58551203240248089014a03b0b041668924a0134064804854b1926019c80e8fd30ba63ccc80f82cd14ae26ec51e501f925626ec4a2501d84ce08bc7e9cfd320370b04166891ea0331a847825017859a251280ac949059a296a809c4d90a15404635586a10ca5403e14c829d189d38de1178266987730ec12f8253182d1b5609f83008cb7196c36a432d83ea0cb471b500d897612d40c88e169877340c1288c3aa0171aec80350098a9609b2803c1f90e4f08b424187268c87187c1878642a00b11fc2418a6e8abb15741c4500381d60592800c1550619196624686589d070cd47414fff807e08927fec01d01013fee6498f329ff3324c2064f4d807e3d327f1cfe313fd3fde1068409020506ae1f68a0a835306a40e681aa8d3713ac34d8ee49f47074c0d24e6787de28d63318e6691cb3e8c50248e391c60b2c47248e391c60b344de48f5920223d45068915058628d238bc3350511084e2ae80530e2e084a559c18f1b69257e55982bf12bd30b67fb8c2d0496307a7fbc25f049234427ebc13b05ed304612d82471821377629185211bba3f5c0814905812a24127fac0450101015e02b846c9203240416682c1059623da7f9cff3144a0af454c4ff385820b2c50b4ff180ca08ea60dcc110496306a7eecb0309062bf27d1c2cd11f537162ad8fa31b8a15da50dc1e71fba0ad2480ca1b12020af44914a1b857e0b2450d4fef91ba0afc4c94fed928e0afc54c4b27944a0b244a344259e16109258dcb2716353fae24186f29fd3134473a85009fcf187c09f87d69fcb1aec0fc84830a09) (ReplayFast.packedGroup 6 0x77c7ec47e3881e3f7a3f0c9b1084a2c6a356c54b13011a6e35386ad0d421a6a3eec095012607b23a7c8e5164d1cbe02f8390872f0e5c15f89728d37386c11f4173828a05cc01541658e9e1a8478281648be7077475c459d83ca0c2a2c7cf0b15fd0cb6011813a85c33494674829119a5084e187869a82ff198c1978e2882cb1a84816817f02ca058415f82c111ba238446888cf0426324c46d421382ca05840bf82bf11be1acc16088dd020a084c0e982e111ad074e268872e82ff084c0b2817f192626420bfc10502c2235416689930d4240b44ca817f11a2259a0bfc5c7131e0fbc05484d11d3a1e6c37e832d05c2262a0b2cc93042605940b0859d057e074c811817f11a223ca0bfc17f042605940b0859d057e258c0e9902302c20afc4ad85c70b1e17ca397c3331d32182e6db82e28be7058408282bf12b63a743cc872d1d320b8449e459d8426074c0bf8165204624946498213020a2adc0b08aaf0b3a23444f0459d8b8e2a841f780a909a23a743cd82e10dfa0cb454a4165992605921cbc96b123d05960bf8164834713ac7ea880682ff1a84816416582ca084c350817f03463c142e38161057e0d5408286a10b761aac4ae87f50fe6253c3598e2709e2351417088ef06be24e40ef8e990cc60b74397892f0c3e1e9a0d1c17f03a6084c3508f05203d05fe0b08165057e1a840bf8f050d423514475417f82ca074c10986a11e0a120c35d81f902c20afc08286a10b3a0b840bf830f06be077c0d189331252134456b8e9883471aac16e830b1482389c16987f70fca0c642688ad682ff041417085c702c20afc2dd81a3072e255424186bb03f213ac1aa84d10a021e743cc87250f721cb474c87e10fc624a449b861f0daa033438286410be6182c0bf459d82c20afc350896109a214041ac8799066a1cb474c893a861b0dc479488be82cb1a8481686a11e0a074c1098161020a1a843558165061e0d7c0ef8201061a27548048819102e2592186c6a106b20cac1af81df03ba07bc0b081050b3a0c34543891b15161aec24180a905c226240c08a82861b170c19586a70d5a1a843558a4106160c3470d83d105ba389c1b787dd097a02a442e8feb10bd16761958aad156a248c35d848301520cd44c48181152505960e9821302c21a8449681650b3a23a446889dc91d3171c46888e713aa23a447b89d882cb24b40b081050d4216ec0f889310b8e0b840b2892115622a7c5438a910d66198c27880cb06a626e20b2c1f109d61aec241816506b20cac4bb892712362474268866306a6187c6a5850092ef120c35d81f1015225dc0c08989151623dc551498989a237bc772497795062a3c47bc3ef12ed059624186bb03e2262447b892702ca246a4c4c2c9143a28645098a1509a2032c1a989b6926307c45568ab511ea248c54486bb0906134409f85010f3a25dc37b9002925b1a84496859d072f23441cb492d833624b41cbc161020a1a8435582e1072e0d7c52081df05ba3efc7138025018e3162496c1f102c21a845568ab512461aec24184d1015214041ac83350f362b2454948e991ce0b244df459d9a8a277a0d1c6bb03450e5e2ce828483a7084c3508f05203605820d1c48303f2133c49681271aaa393c14e879b03a61bf40d1421383320e5c10985c911d2324c4d943978b92084c1cb893119262caa498c19902c20b341cb82131926256a1cbc6a11a8a324c4c482130d42066481683968d371acc49843978b92174c35085bb0d3627ec5878b2d12b21d740f884f10d66032c563835906a6187c09f8335072e2b524c4c19911d124c60f88481024e18344c148e98426324c80b81608bab19846fe42138332172410989a70426058416688d8842717241098b0303324054109c1990ba6172427d840d1e66120c0fc85d10d421aac2ea88e90eba084c1af8359093a08041958335068e3504187893091d317242ea8b2702c117562e985c909f61034799848303f217440b086a10d560b342ea875d04260d7c1ac849d04020cac19a83471a820c3c47445d58baa05824bfc6a70d420f04349492d9c9e074c0938e3292070c3c4bb48e9925a23a4494893307da28d2471c8e313850c064f282cb059a240a0ffc47f12f105860828161060207fc2c185c50b86188442588470a7507fe80c81ff12fe28c24c3c5671fc125fe48582c314091c8e2038650860325fc52c4173825e05ca116c21904c908ae20d860682c31d3c0b0417f8c3e04fc1aa86b303e21c8c36e8705045a0c040bf822a930704fc30f86f882c3324c0b0415186160c240a8823a92fb1e6c3d7867c82cb13440b2879d0a0105863508f0502c125de0fc89971c46120c35d8ebe92cb0b7471342e18d420cd417084ff83ba0d72170c5c30d4e0c9c194821d05c20a1c0128e2682c31a846a28a7512fe1a841af835903de0cac0b08a7f122e261c5378a7b13a2171c0938a6707de0cd427f41618d420d64195835f03de05844c18a6b139a049c19a8347149629f40c086630d663e943e6c4d30f9905863508359065629d435d816112fa25946aa8335068e25dc73a898882c31a841ac832b02c2272c1a3833513a6271c3068a4282c31aec350835906560d7c0ef81ef12fe1aac52484cf024e35547198a3f0f3a1e6c0e98181061e1bdc37e816103520394483890905b20c2a524c32b14da243c2e38335068e)))) (q (q (ReplayFast.packedGroup 6 0x2cc429685ee8ecb2d745ef8bdb167e2f745638b728e9b14cc2cc8bdb179a2f7479f8b728b272acc3a583fb8eca0bfe27884eb0bb20fea048c4f109da02442c98386848b3d5c22c852d0ade108470c8e1717262e845b78109048a00ec7c282ff174d17be7ab8b6287fb13c427580eb07fa31ba20ec4ef09d63e220d0c4ed09d613742708af6813b154c20e809d03420ebc5df41a19702152c0d08bc8883b027420e854b1791107604e870d178e13c427784eb083a2f1431b843d090a14f63c18765153d10765e384f109da13bc275841d178617bc218836915461db220ecbc7083a2cac29e8ab3164e2ef229ec3b116b213b4275874d0f2a135c0ce853d16dd2cae5c081a1177d1ea65598bbc834313c427684eb0bb20fd43b087671b921eb41cc851b034110762928bc71702112c5b78f3f177a156420e453d8a4a3cfc5de85591702107655987470f52068204ec70d013a107429e4a9589de13ac2208637152a0de229ec53d09e213ac5578b2a965b13b42778af096573e041b9844717192c9e27684ef08b229041d18af0948313c42778ada883b027438685250a7a29045938039161e2b5c1bb873b0e8e37245598a8717122e0c5c28b8b095a116420e4b2794820f045a64b1b8e961d1c3aa873b0736000c1bb4b0f89de13ac220863706e62a563c08484948302742ec8a40950f13c42768a94813b1c3404e854b150d2bd65b08b4b16b63cfc5b14a878a7a2d245438c01088e03ac5644a878a7a00cc56b8bf70a4a2a1c7108b7d089a1c52543c4f109da12b45f083630e7637241cd808f07822d9a04ec09d0e191c562768ae8813b2bd45438a410a962bd47c0873b0e8e1d1438984f109de1c545be809d009a016c1c18bd4813b14f401f8ad717ee045c0218f810e821e5439d8dc90a52149c27884ed09d213ac587802b1802022c1cd8be10142027422384d71bbe066c46f4715859a1c52587c5290a4e149427884ed0086045c710802b095a022c1cd8be095af10d456b4af58a962e3a56bc3791bfe2b5627684ef0bde0da2564c4f109d60fdc39f837289f303d427c4ac782de258a3b4c06f0dce1da255dc74b0eca2ade07583f6956713c42778f5895630ddc557c73d15471d8c54f4aa184ae3f1254ac08f07352a260ce84d6821b13b4277810d08291c363868bcb15122f9454a876109e213ac1fb83bf01d22da254fc5d907e92a5627884ed1b920e6c04783bf16d12a4627584f115bd2a3e366850a87f703a41fd4a8b80a20e0a544c70d075a2f2a543c4f109d63e0439f83f68e1b2e442a484f109d63e04520873d0ec60fdc16682cf1e990ff61fe87650e19290627884eb14812a0e362835894ff12bc211841f0c563b9a538c6290d5d29560328a5494df16042bd853a94db04146de4a5f99b20a6c1478c6694ab15bc1c84a4b8c5e11aa190c3211d9d2926203817a8c03006c06b823d1b9d17f630085fd0d5d290e31586af0c0211b2520cf810e7e0fd2397ce130ac61cbc0328dce947f159411e431b9b6e0c6a51ac6b30cc63a5c6db867e8e7f1d9439f4a27880e17aa50ec5f90bee1aba50cc1f3066602a40d34a158cc2131c33e4a138a9616124fdc6250c4614ea4f2c6cb1a8916ae36385ab0c46183c32949e18d7a07ec1f98504874f16641d349dd9f6a16124eccfa107851fd676182bb0ba61fd24eacf31005638fc02c82ba93a3090c1278d109397131c2088da6824714dc29c81230055271e2a88f7f0b71270e29a85270b7126fe29685849377158c2c24847908e212c01549b9898e183466049b78726017c6e549b380b6020a4d8c5970b71124e10484930d9219424d4c58313431b1c2f5499b8a9210dc0868f40932f0d0c6fd478989821e224b1c1bb12c52656362902c85bb18b416e46d5861e1b524aac6332001147e2b78ff0842f085c28f405780b6015a23bc47712aa2bfc2388af48abf17742af49938d7614024aac47708fa255223bcaeb15da11dc5734991916a22f420888aa931f016c7d7498b8f6e329422184291979260e26a89778f261cfa380c5490e0106ae0d58a0c92e715a411c45db8d7a176c1c049719402282c4b789bb141d06ae0d58a068fe71fcc70a496b81223a924b3ce7d1f050aae2238e9a849b0aac126493d85f624f417a496593362aec60d424d849a39fa4b1c04711bd25763a8839c8abf157c4adc54b0b1125562398af2929f127c24a814b08d91b6e5138a23090625c20accc9102b2337a112c0310db60892302c14502f10486302812091af023414b8f46919f0c3c4c1458f919e235c576847515e91096212858f134924f608a813a92731854329468187460f8a0d2c6630302069434047359d3a1cd474b492d88de24b249bc60d08fa1334771493398da039461449319d921e62497c4d31cb51f4e35984830fa5182e3058e96925b1f8c3f0433b8d4224940b2432986760ca2494c26d04ce01d411f41218242108a492c34306b10d3e1a7813505f5167616c859d064d15762a48f4c80a7014c2ae491b80820202356c5dd0d5923de46c89a7058e26322c7c157084a163c2408aea900f30dc4038d4091e717643d948ef8d4e1aac71748e982423c52472c0d514a923860c98ab291bf045c09d48dd81aa0f8a13ac31704e9235e240847b15cd233e4cf89a108e626a240bc4c5099e2ba2403c15919691fd62b3838c8fe7) (q (ReplayFast.packedGroup 6 0xe8c27784eb079e0d8c196870d07d611741fa84bd03ce372c35586a1162a183432a89b487eb0fac1b184ef09d60f3c45888b30006027438686a70a7a0f842b183f51629164e0f281eb1db212f21e7c363065a0fac1fb85930d561a9c1ec83cf08d1164e1f583630b2607ac248459387d60cb41fb836308d21a9420e84918746372a20ec1e707b612f21fbc46708ca07ac35583e686c70dfc196870d09da0fac1b1850b0d920fda1b1c36306fe0cb427684ef15e2189c793436386fe137c38684ed06c50fde3618362865b0cb427684eb07ee2bda1facbf7086a10e41fa43fd87c20f8c35581eb08d90fde336832d07fa027427784eb083a12441b885930b6a2ca446283f68b6b19b41fe83eb0b6a136c39f45b5865a124427784eb08b22bca2c9c4ef09d60fac6e583e103ce11647318b28892319b41fe832d083a0fac38a84eb09b62c0222ec3eb0e2a13bc27584db1651107619684ef09d62bcc1fe876107d60274196866d09d6164c1b6841d111a16d220ec3eb07fa19b43b0859308ba0db405d870d083a1834196809d03a213ac3538f87111a2bfc4f68acb12f6124430389a505a6049c4ff476187d602741fe832d0cda13ac1b8874d08b2106c1f0888d12f51d3627784eb15e51cfe1f083e30d4e3b1a38ac4b5096e1a9c769466d89e213ac1968ade8177065c05d450389b612d220ec32d07f713ac57543f7883625ea196c20f065a0fdc1f586c920510cb61968b2c87ef0cb438683f709b213b42778b2109be2c4c3068b2287ef0cb459683fd07d63ea4520832d8e1a12341fd83eb013a000c1fe832d0cda10741fb871509e2140a38acdcb07c207841c585110d9a161220ec3eb0e1a027400183fd091a0fec19684ed083919b6246833a883b13641b1432d89d2137c73283f703c21074336832d1b9519b627885ef89da2b722dac3e11b9611641c581e70a7a12f2281c50315c5164e47783e087f713b41fd84d915d114f633686710a750ff627784f107fa0e8c56d83fd074613c429e8593091a2b8a2c9c4f109d60ff41d18ade8a7b0ff41d183af0006027438684f10a7a0fdc56c453d87fa0e8c54883fd074613c456c84e9013a18d420e870d09e2140e3068ae4883b1b0c33585af13b90ff61d7837f07f70fac76b43f79802111c22583f597923cf45be437f89da13ac57b436395d22bec3068af8865b171c4c04027802e009c09d42ab80260cb2122c5610c5614ea106c1091e81000e3b6800307f608341d88b2a841b0ec41e0870d0a7e13c427684eb041a0dcc39d87450e821cf43a3876b0e261e543b18ab315aa0fd42eb824517be0aac5e68bdb09aa19e47908f57167e140c5c242458e7e1c32106c4470e7e2f7a07fc4f109da2c6a001c3fb0eda1c3429f84f109da0fac07f83c3048a0fdc1b1820d15661d2c3a387550e760ddc001803907362d721b1c70d0a7e10d41fe844d08de13c4275837f08b210742eb83f50ec61cf41bb8363007217ba20ec70d0a7e10d41fe873f0e1a113404e874d05562dcc2dc811709b6107a1fecb6105fe2f6a1fbcb59177e2a1c1fb875a848b1db407f83fb0e1a0ff45ac8bbf150e1d5c3a986d90e921d8c56a876517862cec3d4824517010ff6386853f07fa0dca106cb5b05fe2f3207fc3fb0eda1c3429f84f109d603fc1068aaf06e50836386876d07f603fc27884ef16b2164c5de820d16761d943b0876b15aa2f0c22c871507462c22106c20d17862b543b983f78e260e566f18b80841b13b42778459071e0e8c58940ff875e10745e384311786112c5b7811716b213c427784eb07d603a41fb87610e8e2acc5de84591e7e107c29683a31eae2534586820d01fe017c1ca441d8a7e13c42758447089a2d945bd803906ee1cec39e87470ec62acc55183f717a605bc021805b0b690fee3b6870d0a7a10741d783fb153e2f1455bc44717f52a7e29f8b0f087a2f1a20ec53f09e213bc2758a9f0c6e2c3c5ac8bbf150e1d5c3a987850e921d8c20e848b15661d941fb844502ae2ef459d80e116de1e0e0218ea28a7b14fc1e083b10f062c3c5e3843d0a791e0e5e2873f17b90fee3b6870d0a7e0fec5e28b6301d22b221fdc76d0e1a14fc587841d16b20fec3c14a9f978a2d8c17f8bdc8edb027454f83bf077a0eb43b68b6317ba2a1c3a987630eca0df45a2476d813a1c343b68abb0ec2372456b8a8716ca112c55b4ad797be112c79e8b72957702743b6837d0e1a2a8c2258ab70eca2b5a55bcf3d16952a8e5b28765168d1db604e870d06fa2a8c56a876d0ede1d8c3aa8ab70eca2a1c59f4ab789e213ac55b8b3095470df427884ef09d62b9c5b08b3115462d6c55d8ab295cf0df42778ae7150e2f6c59f87650ec21d1c7a18aa317992b9e1be87570ea61e543b18765168e0df427684eb09ae067456bcf3d16651d9627884eb0ec92b1e0ce875715631e5426b4aa388b22b9a024c0490de12a7e1df83bd075a027438684f109d62a7c21e8b6517be2a1c3a9876307ee039c1be8b46953f1c3429ec4f109d614f420e4a958b3214ea3b2c0e707ed1cfe29f84f109d62ac427884ed09d6000c1cd8aa30ea50ff627884eb155d0bfe01c8a870ea20dda155c53f05562d7401c82ff0e7e0dda155c28d07fa0aac5c243fd851a14fc0538b85007e17641fe8ad7152a3a6c22687648e9b110422684350e9917be5b08af516b6) (ReplayFast.packedGroup 6 0x1dc40be89a30296040c053875908de32a473986b1065606c441b8a23138213d440b804a935f263c02d839119521b143b28f209347123c0bd498f8816259c74689819dfe25de2b18e3492db15ac3138f548ef325b4121877892db315c1298c4092cf171c4c7495d8b2a165c3574957823a00aa3b6c76d06b925361578eb11e2d1a6634c8207125f1a7c1af49159c1214ec2cd82b891df16542cd8e568c171adc268860a8b9b24545328a7885030a042e68e56918b078435082b88c27183c309853a86930d2470748b19a1618e468648899f663baa3a6c4db191210d464647158e2a09743a6471591121c546644889848e1d323d4c2bb1b9e1e5e0828a448137166c04d478b85463bb23bcc24b18a51db60f082ba8ecb0d0c7954651841219423b0c03d06ed1be61b682190ade1be46dd474d8e2a330c1258ce08e2b094c4e840b7816e0aaa04dcf17050a026c15d470d8782071237cc2dd0a751bc63808f810596259a368c59b054a16e2361c24f0e011ab628b83768d33081c7838f2a8d2f034c15d46898b360a943d14681940a242c035897887a70f4c52a46718b0227ea336c3d3072119a63148e6a834f060419881a68c7f1b2c72140af811e02ba30ac4471f8513de27b8eac8c0f14b4292858a8bdf0cd41ac42278a8e089a2f6c2630d5a0aea2e8c353027e1c0a2dac6cb06b1164e36783588b0f0fbc74e434b86962a0a298c34306ad14367908d3e8a171a14357412182423c52274c3a707850fde1fb82f489b710a42208c8a897335c46d084351b39106e20d8d64895b14c42948586892314ac2918584891b160c7c5445f9d66070222ec3b1020511163278e4a883b25747c0441b9b1e10d46c443f587ea326c21a8c9887eb113421b8d3687bf147c06f8a5487b313440fa8ee2874b131c3cb43a38f161de2196c5d10d5d09ee71385ea809707d44b6400389e2012c00185ee80970fac02584d91dad06562b1838c832306540c841d592ee135a04ec53d013a12ea025ca910007000c2a883eb009609ec0ea80031daa1a24365861884f713b42758af70006154402586c304f618d40ea8619000509ee1bf804b0d9213b457c41d583aa1b4402541d586fe000c2fd804b0d421a741f583a307c210746e5404b83aa012c1fd41d98a7a14ec1d284ba80773cbc01d810b1c05075602584ed1f562ba2025c1d904f618d4025800309da13bc27583eb163e0f6419681d513f20f741e7c5f90bf612e20eac4ef09d62ca427484d303aa171c50e83dc83ab13bc27584ed163e1a5c0ea81d1164a2ca430483a31cbe1c5456985fb066218641ef8555014e0f0a196c04b09de13ac1ec8b2909da2c7c13d86350006182434c869703a21a5425f8f610cfa17b42fc85fb0f921f0c3dc872d079e27e41d183bd078212f405d81e715a636e41988de5034a0c64592832d088610dc31f8bdb0ae60bfa1e7c5f909da13ac27783ce87bf3b4470243d989da13ac277804b163e000c1f584db09da13ac2778b1f0cd60e8c80685fb0e2909ee0ec84ef009613ac1ec89f904f626bc4da80030c2a2ca42698e4309de13ac00186151652182434b81d50d2a0cac33f87cb0f861bfc3968343066a29cc5698a191d32255c0cc8aaa87b3076402589e513690f3e7438b1e84f7012c0ec89b5000613bc275827b13ca27e213dc4ef09d622c445984ed163e182434b81d503a21a5430b86150c222ca44bd83cf06560cc41998ad314e63e4413d89fb1a9107667d581d886c7158c7aa41d9965a012e27683eb009607841b181d906fe19442468af883b30d8c27684eb15ee012c0f083eb0ca211bc247863503b20d8e1b1804b03ce398c2748003143a0f641eec5510c310f661b183eb07460f841c5836d1f5613a40018a1d09d6189c35786710aa2223429d4363809607ac00184eb0d56173c2e583df08d611b41b885fb06c6123444683f486c71aac02581eb07be11b400185fb07d60f747b0873e80970d8c1f5849100960d8c20d84590d4e0f6425e81dd06bd106e1f5868087ef14a429c8618879f134c766892e86c7012c276837f091a2be4246848f08de076600184ed134607641b1820f05da0d720ecc4ed15f2000c304869903a2076434a83eb079d0fd630b853a879f1be40938dab13d50d8e1878de115790cb627684ef177e2f0c5ac810f0832370c543404b800613b427583eb00960cb435583630bf611a40ef865115ed0d8e355840f00060d8c2a8897a865b012c1f5832d1b950d8e2768888865b0fac1bf83af0a1502761b785511529012e1f58491065a000c1f5809d0bf61aac20785cb0b9e012c29d432d8aa2000a04ec6ab07ee11a41ec8592809713ac7d5888c80070fac1968363079e404c1b183cf09b2000c1f5832d06c60f3c222869d0e1a13c428681dd09760fd456c400387d60cb41b183cf08ba1a7c2228003013a1c3427886f109b20044025850d03be11ac709841b15b1117627884ef15b611161e78fab06c5106e5fe844516f906460c8802a87eb0fd4220843d08562f1c2568bc287eb2f1421a844717e612b45fd43e78d7e19521e7c4f109d62b7c1b1832d013a1c3427484eb07d60f3c1b8874d08362234575897b07ce117c1c5853d0a760e941f28dcb152e0354357894507ea0b1c57e43f589d213ac33486c71602183457f43e792f60f841f383a503d6292c29d43cf86c6))) (q (ReplayFast.packedGroup 6 0x1fe440982071df60b3c41540e387021fa44ca86fd0b0e038c73785d306da0dc44cb81a71146220443988c701960d440c08f150c660fbc45c88cb0d7a351a0d3c5d3034e219c3ae863310760b3c45041a7834e265c0ed886f0eba18cc35a41db866229da0d3ce6f10c61d74319883481c7161c37e8e6f0fd207cc25f85d306de0dc41a9813f0686265c3fe80e310ee21ec27880cb07de3a743cc86dd02fa060c43c84bd0d3a2492071c13f06a607cc25f85d303020cc40d3889f0d6e076c3e380e31311076e23f8898834f060409f835303e613c406586dd03b61bec39981a71d2e029c13782a68ffb0d0c0f988a31102231c27880cb030217443d28df50b26232a2c3c6fd0fd2174c2c380cb0eca20022c3c5d313f21bf473787e903e612fc2c3876510221fec3fe8663066206041a189970c660d64405880d0d3e24c46fa492f840e0524497830a8b0f174c4fc8e6f0b0e06043b287fc93f30db41b884eb09de13c444f88011136123c4d145878ba627e43d28765100220444cb8587101527e61a981f30e0604f40a189f893ff0db41b8848f08cd27e629b85270a6a14bc1b683710eca2014236869f12491bf637e884a93a300a401080250032211a37ecc930fd2174c447888303e6225c19980a9097e0fbc74e879b0dfa069c7888874933b202405d87fc90eb0dbc1b888750176222a41fc3351bf51f7e4378f1511651efe3ef8f150fdd0e063f48f0f07011bc637888c30d7a2322378c6b90d762302304c1f71fcd0e0630480250032031c41f8c93103e0e0405387bf0de216dc422c9ff118d1bc630480a7004a0064063881f0702324c41f87bf0ba621142d8840d06d635cc2db8d010de2232a3dfc5d3108a39bc4da85b10f7d20fe50c82a114c91efe0f987bf034e20d641a82cf10f91efe37e879b1d3a1ad641f82cf11810e064cb875d03e639bc05385d3108a27441c0887710c6032c35a899511011ad62758e9d0f361e9437e86b506563cac50c87fd10f2060c2e846b59dca3c4435a43818ba621143938381098a26541a18a19117d0e060c08e6f005214dc3ae82e907020cac4fc87bf024a0bca1c0c18103e6267437e879b070227e6358892493a31d740f98e6f014e174c44f887b10de13c406583510302265446389d1034e1bec36e813f0eca202a422c5b1107a23041f8889e907b0fbc1f988a090671b2c4924609903e27e41b7836b07860fac30481f3148221144198e6f0b6220d442183310cc637c44cb883e906721141b783711066324c199883f1e263c7c41e865d0969290652085b10592212a520c9f906de0dac1e183eb0a4e14d42dc8e6f06862902532c36f06e23b7c25a81e70d4e0ae2520cdfb059e232c43e8ea1118128661b783711dbe12d40ee869d06b9182e198860a93ff131445f49f9868e16bc1b7836b0786174c466cdfb081921fe14482b88d6b21e40be8ede8c13182401285350d6a1b3c2f78289103b3bec0f08e248c1318242db83431bf639bc1b5836f078616c41f588c1105621f446587279d3e3a72304c75d0ba618243938e6f0e4e16dc451882f110221cc27880cb07e207cc0c0835106863cac6fd8811118e174435e8d470f4a22e44f08fe508de263c46647278bae1ad62938535132a16e2304c5d70a4e14d433c85b906d60dbc1b883c307d6265c4e886091dbe12d40ee81e70d3a1a9c1ae82a3057118263ae80290a6e39bc17486b50ba624943b283430d421b2c15382f305ea0d5c13781250c1207bc0f082bb04521c9c4148821103a206c3fc882d104e13ac06585bd06a219940c28fe68e4f27e439a887f0ffa1c9c43149f9917621ec1988ac493a30dbc1b889250d3a12d44dac9b50996134445d49b59052130c41349af935e134c26888a8935f208c26688289347052c233498f8c4e103a4c2c26f0e690b8e19882e28a070dbc1b8866b0a05174e2e9836d06de037c1f4498186d60dc44bbcda31afa10d46d445c78b8e0f824abc18d1dbd247e74788e5818a270a40bc48308f2205c4568627114921a61b68371027e0504394481788de11e420788a48eb3037c6e6472990d23c5445247178c520c2c0ef8de6830f061c09881c48df307e43e987290da918ce1a185928a17403c67543919b763b7213cc1fd1ded05560fe8ea8810b3b0c76e838e8097012c1c8808701a61fd402d86331b76055452a8e1f010a010c4c2827908063b6a13cc2790df20a8c2a882fa8723016c1b6804b07223b7410c80df1d8636ec2858e1f0eb2020c00989850eca3c5a1c8c04b00b60e4452a8faf0a5618cc15b80d70eca1c5c7954759840a01dc3b8809f12ae32e2319cedd1f5e0aea2b5c5511229159e77f8086849733b41258cc488bb0b1448f43378c06021a025c04b010e0cdc30188f4872725dc2f5433780961d94043404b8726016c0258f03204e0cdc1a18f6a866f082c19b835687273bfc0b2805b0096409c4c0820b072615ac22e450b8ad618cc7aa439384163e6c28583930a421172285c20b0a5611764728dbe87270e4c15e85b887271b142858df6857b102c746404b857a012c1c9845d059628c222ec98f15320af602582bd058a263c52c83939cb226ba025c9af080626bc06a805b00960e4c2b38dcb040a035422e404b809606c634f8f048097052c10289af01aa040c03b8f9b00b60db43ee804b1e1a20dc015404b840a) (q (ReplayFast.packedGroup 6 0x16f4065860889bf0ffc44144c19106068c1ff80cc8347068c06643d9912a0db41b884c083470dac1b784df09c60f0a066c5af11261bc40d188a71176033444e85d303b6217416387f0819b13ac1a8812706da0dc41f6834d104e07d40c08d550f4a01ac42e835b019a20246a385d107b1068e0d1888e89cb10444e741a38de21c0c3f481db034616f42df806b10ad068e0d188848983187430f872883471bc438187e903460fb433284ed06a22254093836d06e21e2426084fd0f321c1430f88651e2a221a0d1c1db0cca13b41a88895024e22643c484c108f2187c38281a30f32208427e83eb09c91c0e0c2866509da0d4444a812703f60fcc4f087990e06187475a88028e071c0c44a48038e0a16f42df884711311c0e276883d024e27843d2879903f60db41b88803101e1c1430d846d027a1c0c06480cb1015203e2de85bf101711e42e9840e9007049c4f087990c3e1c142df881a8ffb16f42e088608ff30db41b8861d0c3e0f623efc3c706d60db4656843519411efe1b6836f06e232bc65983c7195516de1c0813a89c7009400c84e31c5a16dc063478f9c9a264a189c081062510b61b683710c3a10b21a9c36f06e21c1479a866106a5136629b85270a6a14bc1b683710c3a187c4028f150ff512a6293852f0c061612249c36d06e2187430f87de890313bc27688ae83b70db41b781da88ff0dbc1b8899c88f30db41b888671e2a226a23ac36d06e21efa239ce730fd1119e05d888082830db41b88141027e1af2216c61f0d79103e1b6837110a23c5442d44098b823d721ecc8af1e2a21b20a1c12707b23b8c0fc87f8824f11bc0938835028610b40a1846f024e20d44c78472828711bc1b68371024e119c0ef8143081e1a7c2798835131e202c461848110c5049e204846f0286049c23a87fd111d11d623f8886881310244434127828611bc29b85270a6a14bc23c8475100a22cc0938f1b116e1204452412788ea209429a852f0a4e14dc402814300520dac00c8371114a04ec0938dad194e109c651447988f2221a23fc855112911e623c87fe88e711fc407442d902e200a0a1c143085a223a238c35500d6217a216c845081311c44424353917602ec43d41838b7a16fc44f85d310bd050e4228475085a0b4c27784df09c2136444b8885103e222c254847303061e3c44a8e3b0926219420483ff06a6050c3f4888303e6032c38144758ffe11d44424845908a221a2edc3ed0b7a176a422c8451109218e40b88a8901f11f4407484588de263c42284811129211623788350ffd20f61638844885b10b441e885588e6221241ec83d110d2116035885a885b21142168dfa908f174c42c4845907a10b44438845115a22a440b863f100521162388475118618fc4054843916a1c743f7483d885a11bc1b68371081e119c34f883b83be0d7241cc5bf114120d61b68371134510b64428371085a10a4221883505e20bb464c4835885a1104214836b06e21ad41758d36885b0dac1b8842d0d6a0bac1b583711a6610ac69a442d86d60dc417882ed192e10b46994813851e0a6c63141e983d21aba406c74d19051cae1298e808e1f093c1238cc68ddb15247ff46e980d6216220cc4ef09da1062356c32b1e550886442822106e21ab41b58cf3076e3422110cf4f04411ab61108f4f06da33e41b78cfd19fe0f1c11089d10dda03840608c4f0072023c05686e90dde37243a286ad07391bb61b68cf906de33f467f83c713a21bb43f585b106da33e41b78cfd19fe0f1c41e817b113d1bb61b6836f07c20f8c35081e106860d72110c0290042009400c884706d633d411086ed049e20e2376c36b1a7908861b58cf504820dc41b58d7706de35ac2d888930e1e35fc2a185d9044235c4384871107760edc6e486ed190635f401b80af094635441cf82a31a4d1c3e1b585270a5e161440983431aa10c4e293852f106a0c4c387884b04da16c42c2470f901a009429a836b051a33d41478d2700d60a1a189c31304da20d2189c635106a2034293836b0b0633d469e826510263544189828f0536349c6418689067e1b42189c36b101a30d401888350482087c387872b00d60c4c17e8db2906b0dac4068c351072094467a480d80d621540148021004a00644068847057e0b043f48efd112520361a1828d00d6215401288350fd2030438e8f6b11260c5416288750aba203241ac06b10aa0b1c41a480d983220ec4068d0890770dbc1b88cfd0946341241ac5b1112520b601985411f263ef2415c2bf103701ac42a4813865616d2406c36d19f20dbc67e83b7078233fc62783c701ce220c46e87e8891b18a424647fd8d9239da37ec6a50d3a195237dccbf086e369235ec8731e2a22e2274c3eb07de11ec44144e58a0600941b584e5017e13a235ac46f1315161e200847b86da0dbc2e34381829627fa0edc40311b9069e497831d06ad038e4da8845105d01ae0cc80e300d6069c468881e834f1fa40ed8f0f1056069c1678812834f174c41083f1192620a4481882d0d9624940d341db8fd23c3c3fc882b0eca069e166881480d7038c3f481a70ba60db41b881db1e2a1d741c085871056210c45a89e5068a35140358141119237ec358847b0622230441e8e848b0f0b3c78788128703009429a85c90b2618cc77d833503c221fa0d3c0e3034e076e787881a834f1d7407187e91e1e) (ReplayFast.packedGroup 6 0x1294208889700060db41b886b3142a1f0c382861f09260fbc1f684750e3a210c78a8870839b073410a84dd112a061413842e38b0e1fdc1f988ca84e314dc293861906d60dc46bd81cd042a0dbc1f5836d1ad20a2c20884e103b7076c2c3888283b7220c1f5836d06de0dc40ed83fd0fde09c4459428b87d60db41b78371113a13840ed858707fa22ec3f8827187e6264210ac1cd02860fac29b85270c320dac1b6836f06e2255c13881c71b0635a46bd84a3113a0f0c2c388e4838f062c1f5889506d60dbc306833d0786071c062c0c5123e1fdc4e184e9118d07360a183eb0a6e149c30c889506d60db41b78371039a0854138828b0c1a20bc18684c91af2359c20883c711720ff4451428b86d60dc46c18d7b0946209c269830c84e314dc2938619004222541b5888110f218342638d82842b14dc2938619004222541b5836d06de0dc405d873f110221dc3068d68839b14dc2938619112a0dac1b881cd030a35ea0e6c3eb0a6e149c30c802106d60db41b78371039a35a410a84e7017621dc43d81db0b0e08863f283f310f908561b585370a4e18640e6836f07d60db46b48021112a084e0bf81cf86da0dbc1b8845307fa0e0423c88a31042084c40041cd82860fac29b85270c32008444a802900320db41b783710c1a10e444080bb117e139c20888b907fa0e04451813b0fbd050e29b85270c3222541b5836f028606146b741438a6e149c30c836f06e2050c0d18d97085e032426e85370a4e18641b8836f0346365c21780c90286138429b85270c320dbc0d1814306e2365c21780c9086e32c40de8d5d06da36145f181271b321ab40d4c00307d622541b6836f06e2126478a83fd03521acc0e784931176073444f41cf912a1acc0e787fb10da07e450a8dd90f69073e44a86b30006008430f813d100211fc0e6c3cb0baa285209ec61f027906a609388c7102221cc35d81f9119d068e0c28894828722540a181858c1a225a0a1c1430a6e149c30c8021005200641b783711b2e10bc21b80c91962139c0c1c13b070205fe443841110e9050e01080cd894221d2064c36b06de0dc46b68d95086a366a036c6bb09f901ae093836f1b26366c2838d988043324c064806d112a0334414882300d6009418a8535051618344d786b30cc614dc29380210c3200a41b5801906e2050c6978d29086e325409d8765102a0cbc49b867f039a0c6a0a1c06d112a0334414882300d6206430689af0cc614dc29380210c320c54093802906d600641b6837104e2088440a8765027612640a18f15062e0ba41fa8d348193223c064888512ae225406686b30cc614dc29380210c320c540938029004a14d41b5836f06e218342668cc1030601ac174828b1a7234c418b8d630cfe06e43e583c30f42399a09ec30f14a5032644284bf09ba05fc0c18895019a1acc3318351024e0db41b8860d111e13ac03581a30c36187c3fc846d10a2061409e814b09b207e4714850106561e6436e80c908e5068e03584dd097e06a40d1885d0b8216fc44e8587117906a6275860d0d66198c1a887050f8619f20d1c06b0c1a12fc3598663024e0db41b783710b76068c0d483fd07d20fac0f584fd08da1e6c34f87af0cfe0cac72241a98ffa20e442b41a3830a080425f86630b0e068c1958ea683471b3c30686b3024e24dc33f81fb0f961e8439b84fd09560f2478287ea82ff060c0668895024e073c0bf88b3092622ec43784e507460e920bfc0cd112a073c30685370a4e008430c853506d614bc1b881a303520cbc0bf8805026a0d1464f41cf8902225406686b30cc60d4409381ce8307225406686b30cc60d44093836d06e23c542408183039f0f6445488a7114a061410a8899039e1c1c2e086e8839f1e843be87370a0213f425581cf078e115a10ac1270ba6076c2c388590fda22ac4f085bf1a95060e1b683711e2a120444a80cd0d66198c29b8527004218641a8836f0c1a0854459849311760e9420887371b2e363438383cd0306227c2c388c0842b033444a860d06da0dc478a82fd0d66198c0d188af030a06a4197867f0f8601ac3968e8b081d06a609384950441068e24080cd0a6e149c0108619112a1e240d181a9065e0d3c42641a98f12187430686b30cc624dc33f81fb0f861fc40358f3503b621742e0889c8347033444a860d024e1264404817f04410336010889680db008444b806d09a62212036c0cd034627e4036889907b2225435986e90cc60d442e087a70f5e0b8a0d1c06d0ba6076c2c388590fda0b1c45540cd80da0f6444a86b30cc606041a881f110d201ac42c80cd1132068c0ed80c90fd9068e093836d06de0dc43e388a907fe3eac1fe83e1090216ec3eb40cd89e21022036c331112a1acc33185370a4e008430c860d0cfe1f0c396831905a601b4014819b00323f5a036c5370a4e008430c889500da0cc430686b30cc619fc3e1872d06320b4c17b406d8a6e149c01086190302198c44a86b30662183451a867f0f861cb418c87cb0dfe1f243ba8127024a1f34228844f035207cc087806b024e01b40b78221052e3432036c039011a055c10a836106da033446b8c1d19f6014432d806c819b090471e84a912c9008628180cd1c5a03340d18e89024e008400c849b0625068e0d180cd06a2222c33284c1080e0614276889506da0dc478a83810ffe224c3f488650d72))))) (q (q (q (ReplayFast.packedGroup 6 0x644fd4455803229ba228c0190c09113e00c88e082e700640b94439803225ea216c01909e9109e00c8f1c831300640c4441d80323c9216dc01905b504ce00c8132883700644fe441180323822207c0191de9102600c8eba8167006405943fd8032389a1fbc0190f9d0fd600c8e0a87db00643c643e38032144a0a3c019028d051600c8144829b00640a643d9803236d2015c01900550f3600c853a879740744af43c987920a3c63043c999a60a4c62643a58686071a1d1c71f0ece0fe210bc10b0be2085a1c0c76307f109d60fa8274819b10f406641a7840e069a1bac03906e9089e01b822686e3151430a436f8a862a82062c09701890db60018b7486d7000c5e0436180062d021adc00317d90d4e0018bea869f000c5ca434180062e9219ec00317590cbe0018b9c8653000c5c3431b80062d7a18cc00317b10c5e0018be68627000c5f8430d80062f3a171c00317d1069619881a4851707d471842758d6e3fa2138c03711ad0886146874e83a71adc0e9421b83e21f4a10ac0d51b95084e10c8714839f0c3c0c1879c839b000c5dc41c79ce6071c0e681cf003e086400b8f7c839f076c0e782130b6208640e384ad12c908061008eae8427076c2d881c10fb20b1c42041cf803e005c0e7807e83b71f6c0e041cf8c7e07320e3c9e5038d073610e835b07ed071e10e863f004e0bca0e0c853037f086410d8f31056a1a840f0835e8377311c1498ccc83530a3c14d8c5a8347025408141858d4a1a7c19a84ff064d060e30f813f0dee1c943dc81630daa19040928e6c82ff15941318e1c8287191c32686ae8283177c2f38a1c827b2c044f684cb15ed049e65287b70d6a1bea022c0450105039e14a827481c70064337867314dd0336220842b1af1008621e843b084e35ea00cc021109620cc00c402180323bfc01040c98b06099a062c2a1064102ee131858880db04d405f8e7a80d73c5424b40298d8e160c32940258d7e24e200cc9950031008641587e88033225c0718895019a13c43598661024e14dc2938619004a22143068021098e050450a87c3027a01ac1e687050c3e00646d480c510c9006644a80cd09e21acc33081270a6e149c30c8025110a183401084c7028228543e1813d00d60f34382861f0c3a00a41b5801906e20edc2708d751b3e368421b80c5196e16dc4354021910a225430686b300da033427880250a6e149c30c802106da0dbc1b8887b08e2124c05d88bb098e285407387c306a60f3406483b71b2505065ff8c030a0e2fba09ec12706d60db41b8841b1b22141c6c340c5910a2254306836d06e23c5409e81410a0e03120a0c8850a6e149c30c802106e205fc6d3413d86da0dc478a849481cf36441db8d8680db225c036866101c7008443a406d912a049c44b8025110a133403686bb12fa22540c28884819b221444a8185019a223c44280250042225409386bb112e1334036879b0f5e285443a40cd89be221444a836d06de0dc406283fd039e3a3c10184e10281031644280250a6e149c30c8021112a0dc444b817f0c1a367a012c88507d614dc2938619004222540a181cd018a068c0718025019a0f1c10940cd886e0084014801906da060c6564025804a031401080cd09cd038e0d18025018a050c1f585370a4e1864010836d06de0dc46c683c701c6139c05d887b10ee11ec46e822081c7225444b86b306da068c29b85270c320dc46c68143078e2fe406283eb00420dbc0e788751106207c44383e10c3a16ec51d4025818a07340a183eb0a6e149c30c8021112a00941b5836d06de0dc407383c7027a038c0d4860d086a113444088a319760f0c23d88dd07c60f843688ecb03ce1a9c19441a9818a0fac0e681430a6e149c30c80e7078e04f407183710352369a071c02106de0dc407189af08cd06a61f581cd018a050c29b85270c32039c1e3813d024e10bc4c0836d06de0dc40dd8494827b14dc2938619004222541b881cf0346225c43a89cb110d039e1b6837101ce111c21a8d8a81cf0db41b881a8818b07340a183eb0a6e149c30c836d06de0dc4073813d018a080c75e85110d420f840a083c7035336342178d90828300840a08876818b039c062813d12ae050c1f585370a4e186444a836b06da0dbc1b881a908e222ec1e184c71372272c0dc8da7116608540ddc3fd110506a607380c5027a255c0a183eb0a6e149c30c802106da0dbc1b884cd1b22369c1e3888308f623741f183fd132207841f987e502830d044e140c587d60dac1b783c3017e031209ec0e70042225430681c71101039e0e683eb0042225425f84e101ce183421a844d1102231c0c5833d027a20440fe81350f7e070445180bf05c504f6216812706da0dc40fc81410f6a1e7437b877b02c6115418786bc81cf13840e6814307d614dc2938619112a049c1b6836f06e2076c6d28d8d078e039c0d4849908a60ff423c88a3113e04f440041a986da0dc46c6819b02ae06a4645808f1a0e00f41e38f81083a1cec3a2851b0e8e1bd41c2800b025106a61b881bf0d5a3582073c1cd06da14dc293861906e2076c6c68bf9024e36940cd84dd09c212fc0a18cbd0376322c04780390352055c0b78c3d01ce014437141db89ba13840e681430a6e149c30c8895086e09c4145841103b509c6270836d078e2f5c65681bd042a22ec1f783ed0fe21c7445e42158792) (q (ReplayFast.packedGroup 6 0xfc1488f810ab21d1438d8a551aae30c407582d080ff0abc04b86890b36071c02080590056063c19382e702320f34293823301ea031c13c807e85ab0a6412082c904a6183c6a98d5f1ab6012c7c08d590e7a0f1c1c04045850a0f9c02286111b9d011614283e703520b5402242fd8bc6152c2cd8565079a13942f2817f04c6103c2c582891c763c0a16ac2990536178c2e4854b0b36071c2b283cd09fe31fc2a3850118f2139463482d50e0231c41de83ad18f631d42188f391f3a30243b980311ed90b5614d82990bc6152c2cd81c70aca0f342808c7909ca31a408784ff18fe179463b85d7051a09041648251181205fc207804b05fa16842ef83a305a901161f3871d05320a6c63e82530c3a0a6414d8c7d04a60f9c2eb804504da0a6414d83e718d616b41be86c318e1011663b85e100b2012c041804518e600b42b48c7087cf06a42cd8285038e0a341f380d30c42104424d854b0c7f18542dc4411838e104224dc62107760a1414c81a907ce188431f8241077e0ec41f28a550c821c046a78d53185e126c6a646418d12025c179463f8562025c0e3828d1bd6010407a8059204e11cc0a285268c430f9c0d4859b051a1884311c54b1df216e230ac2b10aca1852310c299053631f4129828507ce034c2ea861d87661c04638460f84a6094461944118f520aec2d981650822183c4bf46158b0a125e22b83e287cf0f9c14283bf053237ec1dd822104821c041d88d4f07ca3cca1f3c29905360a141f38edd0c1a233463b43e78352166c14d8299050a071c14682b10c2a31f42a583ed0aca16e42c2811308ae125c1f3461585360a64142861518e20ecc1d68c7707ca176452a85df15c1186e2dc8667079a1b1427b461584a61c02309c68709fd07161ab8a8303c21ea208ac115038906a614281a91c4a18460f08ea68ad3156414841a9853206a414281c7051a15a414c81a9050a387c1dd82e10c1b37ec799456991de395c3d8810502ca11fe522856908fe25fa304cce7078e3392148c5411d8106ee0dd8291053a310a2ffc3b3189115de027855b04be00cc2a085768bd310041c645e1981203ac47d45779b8a15dc15f86e48bab082c08142e58766338a142ce730baa0a342f085e904da09942b281c71dda166c2a5801b013e0a141e682e50cde0c9a2f4c28d0bd217520b8c16b02e207b22f4cf2b1f923bb22efcc7518e60f1c63b45d59ce617a42ea860904d917562ff85df199a0a4c2ea8c468c0b3f2477545ff9ce617fc2f486050c1309942b2859306b21b2c50946058bbe06a42eac28d00823cac70785d48bff177c2f4826d04ce016473981a91e56246a2efce730bbd17f627284ff05e917e61509010891b160c3638e07091a137411f45df8b26177a238c4710e19177e14e82910532177c6218c9306ae0d640f086a107760ec46698dcb1e65177e73985de8bef3e2c32b855108ad177e2c9859b1dde0a7414c85df051a0d6454186cb0b720f2c2f8c54b0aa2314c31c8c548bd339cc2f0c5931201177e2ef829905220a746658eef1889177e66d828f053634847778c6a8bab3f24063412b82563cba2e9c68509d117462be83a48b973bfc77e858c8b6f16dc48545c188ea12d210fcf4b043d16ee1a18e728b6f293c1f78a568b571e14242459f8e1e337c1218d0e896712cc0f4458788ea12ea071c0e3099115ae36784e88987134426189ea8a7b063c015453b805e3dd20c4c1fd00e206240f680cf01de04cc0e1453783c239e20a4c14903d914d610280d303d90b662008e8c805300a431286230749061616c8335030914be030805d03d9096612c8e8089fb2afc18789a4881f15940bf85e3081e0f3431684c887db152c1f689b089271c5c27e84e5092505660ac852f02be056c647452f98260574606415982b230620f1c61903c617dc2fc85e10bd213220f1c9bf0c3106de0f181b6894b078c252449783c6125a0a0c1e30281050e0f181428a4f078c4a6451f83c6257213cc1e304f1044e0f18112865b078c196451383c6290a288c1e313b9140e0f187dc8a03078c2fe44ff83c6287227ec1e314e113d60f18dde89d3078c7da44e583c617fa20dc1e30835138e0f18f0c8813078c20444e183c63aaa02ac1e300a9137e0f186d289bb078c70d43e383c60f8a26cc1e31bb5132e0f187bc8223078c08844c983c61aba0f6c1e303d9131e1e380510ed20fe2112c251044913062a884bf8b361a3c15185b883c71a8c0f1835e895b006c04144ab8d561a842e785cb07fb0a8432a4185830a1674185869d10750e962d285ad07990a8630b86110799076e4d485830c420ff20dbc6cf0bf9022615081b70111005e00b824103b5005e41b81c10fce0b1c15f83a5002e213a00fc6ff1dc9005e00f8219002e180c7be41db874a076a254c54b0b7112960318d22832f065c33a8f2908420c9a06ec0dd0055128628f83e514a9126e12985430062126602880eb0dca3dea227c6a30d4207b46d78149028a3ecc11f42f3838e113c1ec80f501de0b7c17983270d52044224bc565043215343258645143a124e2cf83cc8177159405d401980322452240c0190ad511fe00c861288f700647704479803219c204ec0190139076600c81d888eb006429e4245803209120c8c0190321117e00c845e84f7006413d447380322752238c0191d65119e00c85aa88af) (ReplayFast.packedGroup 6 0x1c0278199066a3c5c009801b010608cc1f58007068e0a3419a8f1701ae1ea4158801b068a0664137804f05520704195824b03761b3c77d8b2f03be097c26e865d138228a478f8a2284bf0e9416e823c8497001c1a28335068e0a34471830119262cbc125873511f20b34510424b91fe0b345154233800e0d1c14683351e2e035c3d482b103323a3402782208463377466741e798960a4c668404f809e079c40e422b8b2e19bc1e641e784da013c146860303ce3c5c77e8fc883cf0cd40034031802200c20e9c4f70c5e0f320e2c9e908ee2bb457586f315d106ee3668a26835311d4115419789c6385a0c3c6310c5a0f320bfc041123624146548207089d04ce1d080551235045658e89f7135a2c647f58b168137026c15b404f809e09b4003828d04ce08c40cc8fa712ea0cd47e4891b1e2e0412027c28d02ca09b415481c1000e38dc13382330332324c7878347066a2224082859b055e02ec7cf8f17009e14940118fc905d213d417b41059c3e03ae799840d0791031e66b829318a5030e4098c4f0526335205dc31f013e3c5a051c8f3201502161ec841d014901fe478893b12b225840e9892280df125c2dc406189ca0c1402ec51f079900c600e8472800f0a3414281c5000e0eec0038285051a00c402e80590b923ecc0308e5301ea01ba02ec03100b2001c142828d010a3ecc02e80618082071c04080c703fa04cc238405d9f6601042398059038e0a3407a8e570d12149c0a282f3204d00c600382850062152c2b280610bc6028c2f182850b9215940e383a509fe139400383c11f66152c03f80bb0186078402e8187005501fe00382850b923ecc1468ecb05f101860188007050a071c1468061010a387c1708e570c1900c6142807f000e0efc018828507620f9452a8deb0c1a33c461d8c171a0620b467b40bb8b92071c71280190d12062c27040a3838e034c00c85c91ca617cc2708688808b025c0228eca810b071c08281650b2a11fa037c5c91f66010423981c70d12149c0c78147023205fc193869d0bd5001e1428199000d00be2a9837c800f00c4003854b0376166c142802f0b92178c3b681c70aca17f41e6402f851a00c4003854b0376166c54185b8800f00c4017829d00de17fc1428031005e0a74629806f000e30140428edd188223342eb8576810b00c40dd828505620abc017829d18a615040e3806f000e301412f859b1f7a1cf436b8085189602ec2eb8f72810b0a741db8c51051a3b0c2b78a550802013c30d8c550b6619ec4a582cd1609001e0378031005e0a74629828505520ecc6248541010a3b746208779119a156c2eb8006810b00c403781bb050a0abc15880850176175c017829d18a60ecc62485411896179c0758f730f5a1d0c2ac80a30522142c01e8f71187d03ae1208e43010d02ee0d488cc810b01bc52a840100620a142b7808500b206ec158859b038e0a34795861b0102154402182fa81470edc1b9843b18a101be018802f053a314c62685d9050a01bc60280eb00fe251a037c031005e0a74626828500de3bcc306807f8b923a32037c04b04ce0a1401881bb005e0a740428c53189a17641588e8d005e0a740188c450ade06ec14282b10b36071c1468a8306b2186c7078b050d9617c419989f0809f154424086130b7100be027802f050a3b7403785e5119901be0278285005e3b740188ce90c1a17242f1876c809f00c40178cc519da156c12582851dba311c037804f05c901be623824b19d203a413388fa80c3152c2cd863e805f00c40dd82850562166c0e3828d00c2152c2b283cd005e17941f685b9076e184c3628692805f00c40518c150376166c030854b038e15941e6828505620a340178a551d863b6c122866f09b2186a017c03119d2311c01780e503760a141468ce51de6014405d806f0dbe1b9c3a38dc90e8a01fc28d85151f1a338c1d68ce70c123dda03fcce506060e14229807f0c1102ee018825b19b5028e030854b0146179405d40a380c2098c02580310376071c14282b1051a33a477982fd0c1901fe05183a70b420ebc0cb40618062311c0308c1501ca33b412f826d11f501860188c47050a018467183b319d203a41d683e5127e29543044061806233b40dd828505620abc623828d00c233a403f811519ca156402781a987520fa2027c039009d045601c85410b36071c1d4856f14aa3b0c67383c5011e0ddc66d873b0e7a372436b839d0a360a442bc85d70c7233bc2a8861a80ff090416482cb128e021c3678e4280c315042ec80e91f1a1cf436b876307f20f140308f7314aa3392030c25d19b5013e14885d71199011604b84df0366018420d4031850a0a340d483e70b92011401885e30eda17942f1854b012e1a242e4859b038e0abc2b2840f079a13fc27284e103ca17cc26f82f8806301141dd828507ce17242f5869d0352011434480311b9e079c19383b103c20a3404b8e39077e175c2cd8299055216b41e082d51cba01fc134804f1a26354c61785431b89013e01f8f810e8a1b9c08a8c331a3a357c075804f00dd045614885570ab60f446108d171a36345468c80eb094623f203fc1c700823bac08a847a80630f9c14285c90bd61a740d480450bae0a64154828d0b5a0ec41df83e505aa01fc13c8c331abe356c01880eb098e29546ac42798a8609e46a78c2f0062126452a8d4c84f3))) (q (ReplayFast.packedGroup 6 0x166c7cf845703cd00b600880290a96059400b8007051a013c13180571436031c2bf802d00ea01ec03582b7056a0fd435586a10f2e07ac06b868f0caa05bc091406b8b36032413d806e805b00a4146800702ca00440278057018e00b40358975020901ae146800702ca013c01480111f92152c7cf833f1e2d015e0088029000e0a340358029009e0a340b280111926001c2a5805700fe1b2c6f3802d03c203ac1a387970b7226c4264859912da0fa203fc0110265013e02780110052001c146806b9f4e031a02bc0571f3d013e0088029000e0a3403580c71bce078402782b9068e1e5a027c28d0052004400380c704ca379c0f089750afe01ac06280eb009e0a3401480110a96059400b800700fe0d1c17584ab0b721c5c2cc8f5b07d103ae008816501d503160088165051a00a400380c704f201fc027c46f009d01fe008816504d205641478c25009e05740af8c0e80d70044014854b02ca005c003828d0b363e7c02b861504c9015e19c8e92809f004403f80068023180c0278165010e00a402785dd0bc605942c18c93002212740e284e5036e13fc31580570ebe0bda027c60300d6013c01485e306be078471282908187129c0f58dca80d700a42be8583009e17742f1854b02ca005c649835f03be07847128011093a09942d283cd048a1394289830b1eb5004602780290bc60d7c0f08e251926160c008806b0185013e0898efb040e00a4146800702ca005c0f08dcf0aca077c2a5859b079a013c2cd85dd0bc6152c0628e350642124c300404f8052373c2b28229192600442ee85e30bca059400b8571051a160c3ae85ed009e144c24e87e1181623644a4892b0f662512089c28d000e0cd474940c58bc6152c11984e91c69013e2ee85e30bca152c39780df1db6013c3fa4011805217742f18165002e001c146801103763ecc7bc80c502e6044a062c5610aca0314196408989ca02220e2c0170ba106ee0148165002205cc1cb41138bba178c2a58e35088a1924089851f07c6038c23a81bb0ced05ce2f283c11dae160c301849e802300a40b2800702e60714008854b1c6a38ac2b580c5818a1f42008c0111df507161488173851a001c0b280290a960ec42f283c1151e17742f180170b0615f4301822102e60f9439783bf014e0cac77d88d103be07847128019018a06dc27f8513038908867bc81b9055505ce1468007005205942ee8603005a0efc2be85830bca0f0454780a70bc6152c00b832b06be23440ee81e107620e942c38dcb036e13fc0b98127084a088440382bf128625444a986f311d9022627f82f68023078436580170b0215ec2e48e251b9e124c0448011147d0a460b2839684f70acc0b842799ef20bac00d8717047d01fe1a28165000e0cd41a3807e80d7059413d8279090601aa13cc16504f10a1636682090e4509ee0b288d9057e263213cc945057e2a5a0edc50d0d16076a04fc09f051108c629b8e7083b7076c28641e78d0a157c26441db8ba634fa0ddc4e505ed05fe077811107b105ce093899e82cb082c77d8eff026700a4003828d018d045609b81728193166c7cf84bf08ae1a2c32a40c78a96284c790868b0d0a1442042c5631495013e11584f6805306ec014804f051a021419b88f4810b00a40278efd1fe500a61468115037600a400380850c0600b602089051f9204ca014c02908de045404281bb009e001c01686031f921e2c149804f00d72a6c15f8948805b00a423780850376013c133805902fd00a60148115010a06ec027828d01863bb43018fc88053045400b80850376013c14686cf0c0600b47468a6d04f605944b38029019225d42fd805900d61a6a016c28d000e013c0dd811504f2021401686030e72127a016c1bb076608c404280c7022a180c2eb82410192076c02c81e701021564016829084f33bb405d859b1ca2097e0b88fc883b7179c00b80c912da194c2b7851f0541045604286cf010a0a3408a81650dd505fe2468266822b02147c7804f037601cc363826702fe185c20581da810b045477f808482ff39043298629047d0456027901b009e3fb2042c007068e0a34027808502fe3c8408a83cb125224bc0278007051a0cd4176828482ff013c042800704d2324c1a2833500fe406c7ee4115851a02140dd8007022a1a2c1a68ca90c0904561468f21009e021400381bb0082005c1338059047e246c0bf8ca901261a7c16d4085800e02143458f04810b013c1468f21037601cc133823f1f1e045403c80071e0a0cd434f8e9305b6008c06785d5075202140f2830b05da09e412f42998a3e19da0f3c1e7051e0a6c62f4115837601e4039807d051a059405380f501ee03bc1df8f8f1e0a324c34f869d0d8a3c841e083b1017e02d410a802b1b7e0444271892d096a271c02780070656253c08a4293818e316431e80c28377013c0dd826d072d0a16749827994be031c31c8c58846308c4147829b18b9031e063828f053631920ddc1bb051a082c6f38165057909a67f782cd0582235203fc007065609a403f82bf155a2ad44ef8275152509a6003832b059a0b044738927123a09d4490425f95360b045814115824e04520e2c4b5024e071208ac1150582088655389db15521bcc55241bb84da3fcc027c04f03762072027c04f03320882125c187099100c600d80308467172415481c10d8e115c26441bb851a) (q (ReplayFast.packedGroup 6 0x6f40b280cc814302fc03fc20500fe02d403880c701a601dc05082a9038200b407980c7040a01fc05a807101a601dc05082a9038200b401180b300fa3adc069829102060a0413e87a281670aa40e080b31bf103ce0d184f4818f02d403e85bb047501fe05a807d0b9602d403e804b014201fc0d88ee680ff0ecc0508699016a03cc07d84f502fa05a409285bb00fa0fac77e811d018e064c38a8c931df201fa07dc2051bce02842dd80fb1dfa3be44e340fb85ee01d4067c00714a103063a6829a816b0284060812f040a05e4067822d0169030606080cf81421fca064cf2d0376268a050c5bb1f4e324c77e80cf00fa163407d816b092a02840a2800705263be4528871504fe283c4de8a0b140228440fa861f0f81028603e8077040a086405080d3083a0f7c11b88e904e9028603e821900e210b4050823d1b7614b42b680c908d9028603e8219040a3784090811901421282064c205085a032207dc0cf00fa172c7d380cf01e603dc7fb8403019e3bf403e8007052612540b580fb0e2a05145078a09137a282c5008ef90c3e3c2450840fb81f603cc10c8a55018e10b40c9812182423782067cfa7019e3bf42c6828f965e0a82067c205045a033c13682650aca3da213fc27f099e13344e9428ba0420bea032c21900ca00aa13fca7d09a6273203fca051452288c4e0807f0d6e0ccc145414592aa19a424a40bd848a11b205ac0b5017a051213ac307061615b4516423b9dfa09420c9c07d046e387411d85350a56027a063c193018d09c650884d11415048e0f8812284d708bc76e425d8a820dca06dc2bb01b60a7404d4239947227145178139146501be199806e83ef1544035418b8592062a0bfc28f02fd03b60fb80ec838b08e44b98e010389013e2c0804e82eb1b240ba421d802e3bf44484183861e060a027c6c7009d028610280a080c3087403041e38a9a078a04ec5510139096e1ac88c506ad094e2e6890d12260fc4531424b94f604e4526421f806e087a00ccf2104e6006208ac52d0229039607282708427084c41b4249802a3ff20c3c191030d034615588df01a1091e686855d1b0107ce34186870a2106d67618dd71eb506be47d8a2507e6288a06ec5bf0e0d036606c80dc819b06d40d781ec804303340108247088e07ca123c02104ea3602122c69f048903364bb80cd1b0610a46d342458d4a1aac09e41f3886235da062cefd002e03144d041eb9446287c51487351381061e23a84bc815302a450241138c06044a0bac6270cb1044e6498112826f3a6c60941138b6204dc089826b000e05d4124825b048e0974611417584d6001c6168248826f04dc4198593066a26544f281370b06044c0998252826f18cc1328137000e0b0209bc13704d630b400385b1140904de2d885e5026e0afc77e8173800e242a09bc5b1000e178c2ee8efd121604dc3e88a310586099450241378a96005c77786891dba05cc2db8265026e1a044b8407b83d601ea0b9c27f0496061c1918308824707cc46d41139dfa005c237812302ea11bc77e80170226169c0b941758226169c2fb41238b62048a042c085079a09140ba42cd8a9e38aa165c2f51ece0bea164c24f04b6305a0cac9b7032904be649812e85830b0450240a991f602a44e0419788c6065a097c12f0543001c502412f85423e9c097800702090b064bc831114b509267878593132a0cd412442a18226001c502812f825e0a8412d812e826704dc0998c10857f301c49942bd89d20f3215bc3350b250ad63a086370b550ace0888776856318e46bf42a1849e306214ec325064e09f429e42738a6609ca14dc42b19010a660e381b9004d047600381c110620b14427411982320472149ca0514b615d452c429184761ec2147c25d049e340a0bfc17f19b909ee1c88ef284f314ac291858884eb10bc6d242218ace0882139c5250b7109a66e38e0c8443088404381991df239cc6498343066a0d142868f211cd21c5436d8253800e0922128c00714623f045024249937a282c50882438272280a0d2c4d3034908ee02c823701a61f12119cd2b04e2321a110cefd010d07fe1398719073d06fe0b08e8c803306fc00c41e9838e117a0e9c1d30ba1079e0fa87d483b7074c1d240bb854602ea0e9cefd002d07162b684c88377047c53f4161800e05820dbc6cd0ca1063e00984ac831730a41288cdc82ff094c6a141758a0211a208ec11d03d905ce2bd86c708f20ff20b2c1c70839015e0a58056822b14042e040d1829a11a2067ce47019e034408a8536804b160c7c7802482a3240c51e4147800e25e207dc0fb01e607b209ec1d3099104e61988274826f04cc6098249198504ce1218251049e307a098c52f047502e605880b90055038e0c680e2825f30ac1288cde8247001c53a4113800e29440ff8a56820b294452b847d14b503ae09881390055038e0f4818b0531035e09b812f005503262718422818f063c21340a182920284213402588ce189401240c58b8617142fc40a5827a130c4f984c515f501fe5148a2309a2270203dc1e5014a051a03ac421024d01be35b8df280d713fc30c40578a26292c1e6404f88ae038a016c145005604440ba4029879a061c2728150802303d40bf4007809e00b40b28011051a001c01481db12021b2c1af81e10abe0ae2027c02d02ca004414680070052076c365854b002e) (ReplayFast.packedGroup 6 0x23464983fa819309a4559408d817e02ec046836b076e02fc05d808d16b22f1c21e844b08622f145b78bc306d60a341d48bbf011e2a1c3ad86ef0a762cec021816f0442066c120821f170102361468441088e10d406b80c917f60d4c5b28bf500720ea45ef808d150e2e7c3ad82a30e262e341138bba811b13c4046896b0eb61bbc7a9853b0336010c5a340d781ae036e1db831a81af035c06e80db076e0ca411387091b922a1c1d7831881bb0a8c1db832e81af10d422684410006035c06d83b706520db41718317037a010c0c580e506c1036e1db81cc81af09bc19582a681a72ec455940d1856a3ee2066c0cd166a09845c740cd84ae09545a440bf817602fc06640cf89da13ac26a40cd87760ec41e083bf065e0c641b583530122111c6e4873b1caa0ca2064c447089a2dea061c3b1063102fe00383bb1dde0a9427884ed07620f9453086890782397205dcb9106260ecc5e583bb07522da45f2854905fd02ce27884ef151501de19d8076808b1a3c0e38044815306b407581b30949027e0038a3112160b1c52c40898906079c3ce87b90b7e1e843cc84d109d61ae418786f90c3e04fc05186431e6a370404480f30ab615cc32f821680af090402b82cf08b9026e2148e8081130d5406e408788b23dba034c6f50dde04a400780690155020e24780c880fb18bc03e407b83ea048a03acefd00e9009e01380d080ef004c2f540758332166c03d82871df23a4c00d8f21095201dc0368075030a08fa03dc2a31ce501ce120822080df269446c83f3134d01ae6f4891a80b3035c3af40558b9e0f842b1856f042a0f9402c826700a901662e78dcb03c214c202bc94715320b0c5124055837e23d2009c5dd0bc601540e980130bba178c2c1805702060bd2009cefd002e004c2f185dd0afa160c02b80590206152c0de86910e721254273862b035101662f185dd0112074a02bc5e300ae160c0098ca9093d015e2f28ed680ab13940e9404b808e04ec0698248808b154407d81f2804301b400b840908a1005614f8f4e802716c42f2817b009600542f285e30bba152c77e801703a616942808013048a01ec23240138bba178c00a81d309fe1404025857d0bca06542e38013077a3bf405980070b6e12e452840138096179400a857d0bba06542e385e303a613fc280858304823bf4009809b00420efc79c8007181616dc0664013802a012c2a58efd002e15f42f285a5008a08ac14487a300262762022c04b0bca0114009809713b1011602580150bba178c0e984ff09ca3bf400b8eed00aa0bdc0228f79008e036a02ac5e5002a17742f181d309fe13941e18f9905ed012e2a580150bba178c77e80170afa16641e6850109fe0eb402540158b623bf42d280850bc6177400b801508aa13fc37e40158bca3bf40978087036e00542d280850b5e01cc2f185dd0a96005c7158607072601ac02b8e1701361a9402a818f010e005432e8017010601bc02c859f015101be528894115de2bac4f481fb09a201ba041c6a501c607f42048127019d01560c7808700823bac04180e303fa015204dc477036e163a042c5e30a963bf400b84d909d211e42c540739e7201ca03dc563032a030c04240738b6204ba025c3af0043008406740498aaa0122021c04302de237a018c041010500660b0804b11ea00c415c81e11bce143470f8019000e324c129817f140900c602588f51e4205842cd84a900e60884018820700f60a840d3823d0e2901ee110859b02c2026c141809f02923872039c59b09520a3a025c01900da0884080804b1bd63bba025c01900da088408085f31e4201cc099807a80333c8400c83bb01de3f1c0258073039601de105807680e7058472b820b0261012e0b0869704a100661d488f50542324c00c850d009500667d38de703c200642a5807280972cbc025840c80f7001c036896f0442058472b820b01c23c8450680bf07760ec41df83c1139228b410a8ed704e207c45038a0b0356176c68f8d731a5a093461c40778b363bbc07e407584ce0882039c24104422cba02cc0771019008e649807b1e1e01cc2d685510a961494290840d0b660464133805900ea08fc06f8e1f01760a2c01182f680eb09042a585510cae154c34c8185084a0dec00389c900ea047205dc0430102048405d84f482430b2c17a82df06460fda03dc0730b5a324c03d840c809723d4025875880f704bc0438f2b031e0cd478b8e1f11e901e60cb81ec80eb22c4123855d056101ce2a58119024203bc039807901ee154c2a8854b0a52148413383a908061b840968e371dd206147498f0500f6001c34f830b05d601d4528412d833208fa090c0ef00f201b47878551127904761258a80823309b409741038d1a07da07dc6c10a9a1a0c2d185dd0c260af207ac6bb0d6e2a02079c48303f21e3c0b140ef80da0882069c0ef01ea0aca063ceff018d03361198cfe818f3bf424885bb0c45020e110806d010503062b1866c816b10bc72a40b38b0611dc2c7846f0509028601b8db0808b0abc022407f8c9e078a00eca5912160fcc52b4015802a0074041407d871611aa03bc4db01823212038c76b0829008e01182df1e2d01b677e806d00e23e9c2c6406d80da01fa038c07f017e028403e807700fe01c40b4812d0166084c0c44071814201dc038807f040a0d140f440a1814201fc09a82308167)))) (q (q (ReplayFast.packedGroup 6 0x2c2c58880391cba2b44178807d040227d203ec1d10d2a0692034c023009a17ec70c8037006a13c4275866b0aa20bc434385a9038e04f421c8ade809b00bc01b8023007212d425b869d03ba0bc41ae4039876e005201bc37f006b008c1788dfa805f0ea400ac043004600bc1b682f1039a003c00a8328805f008c01783170bf6003c02184ef09d600d41ad8037075e3d8418c86350c9e2a1c171833d0eae110c08140378086003c01c84ed09d60d4c224819d09ae1e547cb4035801e010c27684eb0a8200d41a98449033a07547e14035801e150402183af05fe0c62017c043001e10dc086876f0eaa1e4c27684eb150e0c641d78a8906a5003e00784f109de13ac0178af307fe2b6a017c037006a2dbc021804d00d200bc5e34069876e003a026c1a1004613c427684eb009a01a457b8adf111a0f3c0c6838b013901a6007803700d10136007803709e213b403e820303860634026407d806e3ec401184f109da13ac57b8adf111a0f3c0c68155038607842a881d9087214ac03e83e9017a127c258814280d3080c0e1818d09e213b4026c3ff15b900d61d9800f806e010c1b5836d001e0ef41a9802f833a13c427684eb13ce27b47d589ea801f06840cd804306da00d401181c905da0ca41a08211021600bc1d6875b06321bd43778367011e04a400780ab00d2055c02680e11fea0d8201bc023006e3d141b54037876e010c0118f451702023401185511e8a00dc03f85d70bca05042d3821d17920f342a185570e16378a03fc08d00463d145e3807f051a008c27684eb011e2a1c3ad86ef015e02b45da84c1172e07fc1638c9315f9023627884eb000e295c1ff8a4e80ff0ea45df4043804602845a580431e8a2d62021c0bb008610ec06d8b6480bb17d4087841880872d8c0508b4b0636008c2a8804300fe1a34341868f0d0e2d940e3842f16c23d7c2fd8f3f08b62d6c02e84e909ba2d9c5a7854100a203fc1d48b5c80ff010c011855101422d2c18d807f16ce0edc5b2842f16c217ec7a48f3f0c6a2d6c5a68b5504ae0322021c0230aa2033c02180a11696008c7af831b09d601fc7a4817515d5010e06780a11696008c7af845916b613b427586790d1a0d345b2804309aa2cc40468790819f008c0508b4b09da2d84077873b0ed6105c1778b52817f15041bc40a18636008c05f80a116ce011603f864f0089028606d8b65019e2d6c0688b5908920282068c3b30635033e05f80db16ca008c05d843308922d845ac85fb08b2375474840bf96c6036c5b2843f0177021418d40a181a63922046c7470165022e019803d1665021627884eb15d60ffc56c405389e213ac585405189e213bc029402f875a2a1c18c402381be02841b580bb005e02140468023017e2d640458b6f076e2f1c543875b0eae1d4c38986d90e9201445e1843115a90146068836b019e2ef427884ef15660e0c1b2850f179201442ab8b930bca16241318b3a81a3152c1ca8bc8819f045c79f845901c614b429985250a720e3420f83d5022a125c28484948143023405d854505fe008c046808b005e02fc05d831b1696028422383b716c9028618d84eb01422d94283800714d5028618d84f109da13bc27580ef0e761d043a38dc90ed61e541cd839915aa1354004851b16c219e41c480e316b5008e04680df005e02fc05d80d10046035c050854501ca03745b18b6501d62d9c2f280cf01df39545a640eb89de13ac31b84850f020972072c441156d0286068802309da13ac5ac8bc5178e10f4543875b0eae1c4c3ca84d50cf22e042a380a11bc62f22050c5e51f3e16e45cb8279052e090405040d7817602fc06f808d076e0342000c4f109de1d4c6e487490e7600041c140d186360dac171854508820372046c08b01be021401780bf01762d7418c8bbf16e602341db8bde811b13b42758371088e1cec3a087470ed61e5456a84d717b6066c0468bcd01662cfc02180d6811b02345c2844706e21cec3b58ad517b61d14389867900720c64071802317ba03445f085e50ac616247cf824104462e6a071cf3f08b214b42f482728117037c042802f017e02ec27684eb01ca022c0718bbf089a03aa068c4ef09d60342071c0bb017e00bc04280df011603cc29f80e501c603ec079853f0116038c07780e4812313b42758a888117039427884ed09d62d645ae844d076e32745b2873b0e82041c6e4879501220e6c1cc84d716a2022c2c8819f05122d5c18a831d05ae2d4a079c0e501fa03cc5ac8b5d16ce152c2f28100820705743c2848882030edc64e8b65019f1cec3a08dc90f2a02440678b510cf23e7a079c0fd09da13ac0798bbf01d70edc64e8bdf01d61d0207ec44d01f7112c1db8bc681e703bc2a280dc81df13b427583b7150e2b1c5e340eb833a2ac2072c31b06320dac2a280e3889a037206fc085017e02ec1d9855306360c6406f83bd06a5037e27684eb150e1d5c3ca8f3d06da112c5444085805e02fc05d83a9063602141d6836a810b02141ad80df06e21d143898de3065102162cc84ed01c612a41d7801306a602140038371088e1cec3b58ad5062e12c453440e38cf2023406fc3af06a5023627684eb06e2111c4c1402f817e02341d9828d06360eb418c802f06c2023c5438dd30a75037654387511f85035e27784eb0a8a00e41bc873b0e8237243c28a8717562f7431d8484811b) (q (ReplayFast.packedGroup 6 0x2c002800d801e0eec171400b801e010400580090002008c00a830d0652016c006836d06de1c243b5804d062e3d5c22c8087071e046c08f805507b613e40b88080801b003c018816f1ec60a6402580b10021002e00480050002003c5fe8bd506b62d245c7803900b603dc0208549136630047b28081002e01141208b7d02ae00ac224820c8013008c0048f3b00850026007802300922cea002c00b004200140048443024a11bc0bb8159133d002e002802d00422ce40ae801b004e2d242b180230a9a0d84004844309e213b427784eb000e093c01d8f2f133604ac59b87090e222d0c00683d11b921e1c2c88489070e18d459f800b07a6044a016c0050012110c0ad805c804f008400280090886009c0ad872b1669008601080150651009e0028009088600f427784eb1f2a02fa010c021000a002422180270e560d6a013c00f00360014004844301ee00b40ab805c8043003c02080c70036016c0408005024a11bc1b1814b00d5006e00080050012110c5c1805d02ba2ea2004c037008500160078005006a00140118f45008500162378001001e008c00285fb0012011c70c8027005e006c2818033029611845db81b911bd006e0078047004600bc2fd8e190036005c08b802b007e37b4010805b010500fe00d8017008e00bc4b188df09e602a434f87e28067003c01185fb1c3200042788099012e0bbc281846117062e8c5cc80e7179900be104820311bd009e0078047005e009c0d9820711bd00be00780230bf6386400d8017022e011c000809301b200ac029805f08760c341dc8bd2804f003c01185fb1c32006c00b8f37008e11bc000802703ca02540d68191095e137c46f828d1bda016c5c18bd308763a6a013c00f004617ec70c801b002e011c237800109d607b403c877102a611840a6802712c6106c5c18bd3016e06e45cc843b176e0a54535401b822e011c03688df053206b40d980b9083a054c0f64009802a0db2002c001001e13b427784eb00122ddc5b88429003600bc01681570066121c00280710efd00be0048b3301162ddc019815f16d900b602d891a803700245bb842900022dc41b6800f004613bc2758efd01ee022c02884850c6a002c5be872b16d5002e2a689ba8013000401184ef09d600b42a4803f005e153402c8e550e761d043b58785090a002431a80e11dfa002c4dd8bd0801713b4277841500160892004c03f00b200240af801b06790166004803f02be10a45d7401b802e008c017854d001200fc0af802d001e011c00084ed09de13ac72a873b0e8237243b58785090a18d402c8bd10ac6006c2c280c11c26061c2028af680b3000400784f109da13bc20a8369001a14741c38ba91756006c060402f801200fc0af802f176500fe237802f005a018c0048157007e019418b403f88de00bc01680630012055c02c8429007d0196214805880c7018c00780c701ee0d6a031cefd001e011c000802316920d8459e854d01f203c42b181110b1209944c381b51f66019202cc00f00b20eec1b0401b8036018a02cc0010ebe016c186805917a1018e031805f0e42137a02cc017001e011c2658001001e13c427684ef0756395439d8dc90ed610540068109073600ac02d8bcc807f003c0008bd116862fdc063805b0996005c02c4009805a00fc0078033062e017421d800880bb13bc2758f951ca900ce27784eb08520144243402d865200bc23784ef09d62e3c5c48429005a2cd40198051090e057c5bf405189da13bc3bf87850ed61d0428c8368805b00045c1800f008e031c028805b1f96132c00b816d07ae00b2017c02f06522e24214808480a3000400780f70f062e0a017c02f001e011c01f805d00a201cc04d405180022f4418b805b00a101762a084ef09d6055c1bb87410f0a121c24584290c7a2eba028cf51001d00be011802f168610a459a8e550e761dac02e82ef166d00be2a084ef09d600cc01783790e821e14243815f04b22dfa017c00f085210ec18b800987722fd2000c02f006e003c27884ed09de0eec1e083b106d60b8c1a983190876000428b851507321eac1b2400189e213b427780ff00020e0c004839a808b024c04a825e805f005401b836b005e0d840198044805f00bc3a3873b00d100be0118051156600ba034c03706d63e04194404581661d2c3a387550e76003c27884ed06ee145c1cc80c2808700541b540398772003a01bc3bf001d00d65b783b506d900be1a78fb706b500561dd800f805e00d40078039002a00dc221843b16f500de0218037150e372439d8375001d00de00a846f007200d4007804309da13ac5ef8b73006e067426b87950e82104a00ac039006a0054021800f004613b4275806917be2dcc5ee819d0892135c3ca87411c9201145f04069807200540218023150e1d5c3ca806900fa0114007804301ba150401a8c0101222df203ec043150e372439d8035001e01f403f8b7d0a820bfa03fc015008a008a03ec039002a003c011844900fa0114600407d801e15043b04069806a003c0218bfb16f21124048404d886e043201bc035001e2dcc2218bdc806b008c01b804d0bf6386401a80150806005c034855107ba10e4313807d0d9612ca03ec023009a00dc0178015076e00d420180170bf6154421c82f11c32027425d838b0d3a0fa40f0835c806b01a40118037006a00bc09284f109d6) (ReplayFast.packedGroup 5 0x29744e48edd1c3e003413785b50e6a0cd45234005800e3cac6548e890d8a00147878765066a272404f801d14ae297452389851c3d00ae57e8945058e2a5a014c8eb13de0b1c4eb4027959a24d41638a8c800b32a436286b11d123cac7d380070eca0cd4082809f14b2293c52b890b14ba296c523875d0b7a27841a88663000a28f2011ca5d0e6a291a006c2290006001c04f822f0019001630f800480431acc0f8821b0906073a00dcdfb0686000a00cc26f03d5005e582894b058e2a72002c0050f31003e0b0800e802b16c4001c007140a000c00a8c93000601b4105822106ae04bc77c846f0332005c1628007068a0cd411c401780da0884097846f04160d5c77c8c93000e282c5088345066a090c4e44015859e05ca001c2a1000e000c15b8a588007001c00180119e1e2722001c0150006005c008820f080e0f0474a40118032180c00386811216001c301801114ea066c05382c3004216dc52b8011000e006c0eb80cb14ce0c44780401b83e2004400380ed029e1e7c282899501e9006630181468007001c00b860312f2005400b8c930036058416c80190336000c1618021800e100476d85af0471000e0088571000e180c340807b0442245c489800306221aec48381670f76244401089548037001c00a80171926006400d89091226265409c89188037324c00d831100320b0c30182210d9e066c0088161000e301c099835f025e08a40ef8a55093a144c4ca81db047208d40064021859a04dc613401b8d9e00440038917149a29ec53382c307de28dc1af81e11c4a09bc39a8995150100662378a49000e180c0088a74802f001c52c40159dfa01b400882210b1a2cba008c2411f4e0884597801504823e9c11086cb0032005c00d835f03c2004401085810af616bc2d28db90052013c0e281328043090400c8011106623d2008c01b002a090400884010041004676e86cb04f6004438b4021802a3b742b2824112b5006e4198160803300541208fa7044203541058fd0802b00544198241132a006200ac5b11dfa00541208fa70442001c64985b7031500561208fa704421b2c00a85e5165d00567828ff8802315942a58060801f01d472b400d92f2296c51e900b14ad002e52b89c90013291c7508a5c80030004764400580021c12001c6bb11a607e409f830f000624641a689c91c9e243a001c61f1e32243a000c005001a000c00080230a9a158c327858500261112000c001002a0c32001c015001200dc1b5832900ce000c61d87008013003c00483bb0679002600480050002008c0058b45167a0d8459a80cd00722d1c37687110e86395405a844916862ccc2fd8f3e8017))) (q (ReplayFast.packedGroup 4 0x1b3c03b83eb000e18cc4ca890b0012295a002c00d1ff6008400b8007003a00144ba86cb124a295a010c0170eba324c015401d907e001c0158e6f14ad001600b800d000a001c6498a57081a2b2c57f8f0f132a0d0c27e89ed16020cc469d4017805e008c00684fb1e66001400e88f71e1e265449283430052005c34f869d06ae1c9c0ee80270b3a0c9c01082d300620b1c56089031605007627d8f331cde00744cc8f0f132a00b44b4401d89f63ccc0198e6f0eba3c3c4ca83431206007412d89f1130a2c1a019ce6f0eba2ae4787899513c61c9c561402f8046003427d8f33000a001c04f897914b61d740a84023801a13ec79980071bce279436581e11066058404f89c9057226542f7826f004500b639389aa801b00147878995192600344198343124a0d5c358869f0d3a07bc0ee802d11ee005c014802b005e009c2ce832705a600c401082c716061be45604021925600844a4403195361be4542402f8e4e04e42418ef0805b3b741358277045200b44d58b05160e2c040518ac2805b387c1378edd045209ac0168aff159627b44d28731157d00b670f826f04d600b41f5806f1de2398424180a513261e743cc81830e5a2ae474b89e2805b007439a89f113c6240c4b4401d93322b3c4818ab8801b324c4ca8f0f000a001c04f801d14ae) (q (ReplayFast.packedGroup 3 0x3be452e8a751dfa29644248f050d3e0cac0f380890f3228f419a8a470cc6182c0c082ad0001000e00180050029000e00480050006002c47d82c7142e39bc00d81af132a0d0c707801904b5002e00482cf000a000c02b8e6f126a324c1a58349128a252c475800b04de182a005c34304b500260038a59000a289402b8e6f159a002470f834b160a324c1a48afd1e661c9c4f74009800e29640028a2500ae39bc566894704de001c52c8c9306960d2457e8b0513de0cc40c08e970e4e1ccc074801e800b001c0028013001200944ba89e5056e03141f586330016242a004c00511a2001c15b80090c662722004c0051926) (ReplayFast.packedGroup 1 0x639cc00180070b760044001806d000e25e46498a5703f2003c5188eff14b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21964 : (runProg 6 (evenMask 217) (s21964,get4 s21964 0) p21964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h96 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5195,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z2059 102),Z6691,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u113 Z2955 113)⟩,⟨⟨(R Z189 u100 100),Z4512,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1065,Z5417,Z1065,Z1065⟩,⟨Z2258,Z6995,Z2258,Z2258⟩,(R Z3201 u54 54)⟩,⟨⟨(R Z402 u88 88),Z4781,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,(R (R Z5785 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2477,(R Z7274 u82 82),Z2477,Z2477⟩,Z3458⟩,⟨⟨(R u15 Z621 15),Z4947,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u36 36),(R Z6195 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,Z7762,Z2684,Z2684⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),Z5255,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2133 u106 106),Z6768,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z238 65),Z4640,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1110,Z5486,Z1110,Z1110⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z452 65),Z4809,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z5855,Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z7423 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3561⟩,⟨⟨Z691,(R (R Z5015 u36 36) u100 100),Z691,Z691⟩,⟨Z1897,Z6411,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z7826,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4242,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5346,Z970,Z970⟩,⟨Z2150,(R Z6901 u82 82),Z2150,Z2150⟩,Z3094⟩,⟨⟨(R u102 Z289 102),Z4712,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1186 24),(R (R Z5614 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2349,Z7169,Z2349,Z2349⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1534,Z6003,Z1534,Z1534⟩,⟨(R u49 Z2544 49),(R Z7668 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3637⟩,⟨⟨Z718,(R (R Z5063 u36 36) u100 100),Z718,Z718⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6543,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u63 Z2826 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4360,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5392,Z990,Z990⟩,⟨Z2230,Z6939,Z2230,Z2230⟩,(R u63 Z3127 63)⟩,⟨⟨Z353,Z4750,Z353,Z353⟩,⟨(R u90 Z1268 90),(R (R Z5765 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2389 102),(R (R Z7235 u82 82) u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3352⟩,⟨⟨Z587,Z4902,Z587,Z587⟩,⟨Z1659,Z6079,Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z7722,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3689⟩,⟨⟨(R u79 Z744 79),Z5100,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z6619,Z2024,Z2024⟩,Z2891,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4104,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R Z5201 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z2071 102),Z6720,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2965⟩,⟨⟨(R Z193 u100 100),(R (R Z4570 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1074,Z5440,Z1074,Z1074⟩,⟨Z2265,Z7022,Z2265,Z2265⟩,Z3215⟩,⟨⟨Z406,Z4787,Z406,Z406⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5817 u106 106),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2497,(R Z7283 u82 82),Z2497,Z2497⟩,Z3488⟩,⟨⟨(R u79 Z646 79),Z4951,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z6211 u82 82),Z1791,Z1791⟩,⟨(R Z2696 u100 100),Z7782,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4176,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5276 u36 36) u100 100),Z917,Z917⟩,⟨Z2138,(R Z6822 u92 92),Z2138,Z2138⟩,(R u127 Z3051 127)⟩,⟨⟨Z261,(R Z4660 u106 106),Z261,Z261⟩,⟨Z1129,(R Z5492 u106 106),Z1129,Z1129⟩,⟨Z2318,Z7136,Z2318,Z2318⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z480 u26 26),Z4826,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1497 u95 95),Z5859,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),Z7452,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3579⟩,⟨⟨Z696,(R (R Z5019 u36 36) u100 100),Z696,Z696⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z6459 u92 92),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z7845,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4275 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z976 24),(R Z5356 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2154,(R Z6907 u82 82),Z2154,Z2154⟩,Z3105⟩,⟨⟨(R u15 Z308 15),Z4724,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1194 24),Z5651,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2355,(R Z7185 u82 82),Z2355,Z2355⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z4866 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1540 96),Z6019,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2551 49),(R Z7679 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3644⟩,⟨⟨Z722,(R (R Z5078 u36 36) u100 100),Z722,Z722⟩,⟨Z1980,Z6559,Z1980,Z1980⟩,(R u127 Z2841 127),Z3876⟩⟩,⟨⟨⟨Z146,(R Z4444 u106 106),Z146,Z146⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5398 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2238,Z6960,Z2238,Z2238⟩,(R u127 Z3152 127)⟩,⟨⟨(R u24 Z369 24),Z4755,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1287,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1287,Z1287⟩,⟨Z2401,(R Z7241 u82 82),Z2401,Z2401⟩,Z3372⟩,⟨⟨Z593,(R (R Z4911 u36 36) u100 100),Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6099,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3696⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,Z6635,Z2029,Z2029⟩,Z2902,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4120,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5207,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,(R Z6748 u82 82),Z2084,Z2084⟩,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z213 1),(R (R Z4578 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),Z5450,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2278,(R Z7048 u82 82),Z2278,Z2278⟩,(R u118 Z3223 118)⟩,⟨⟨(R u65 Z434 65),Z4793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5834,Z1414,Z1414⟩,⟨Z2504,(R Z7340 u92 92),Z2504,Z2504⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z4962,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z6231 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z7793,Z2700,Z2700⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4190,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,(R (R Z5317 u36 36) u100 100),Z949,Z949⟩,⟨Z2142,Z6830,Z2142,Z2142⟩,(R u127 Z3062 127)⟩,⟨⟨Z275,Z4678,Z275,Z275⟩,⟨Z1168,Z5505,Z1168,Z1168⟩,⟨Z2338,Z7151,Z2338,Z2338⟩,Z3264⟩,⟨⟨(R u90 Z491 90),Z4835,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1510,Z5955,Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z7485,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3593⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6476 u92 92),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u118 (R u102 Z2795 102) 118),Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4320,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z982 24),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2162,(R Z6913 u82 82),Z2162,Z2162⟩,Z3114⟩,⟨⟨(R u79 Z331 79),Z4734,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u24 Z1207 24) u32 32),Z5683,(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2364,(R Z7193 u82 82),Z2364,Z2364⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z555 79),(R Z4885 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6043,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7692,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3661⟩,⟨⟨(R u15 Z730 15),Z5086,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2002,Z6579,Z2002,Z2002⟩,(R u127 Z2850 127),Z3881⟩⟩,⟨⟨⟨Z172,Z4460,Z172,Z172⟩,⟨Z1025,(R Z5402 u106 106),Z1025,Z1025⟩,⟨Z2243,Z6982,Z2243,Z2243⟩,(R u127 Z3164 127)⟩,⟨⟨Z383,Z4765,Z383,Z383⟩,⟨(R u90 Z1333 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7250 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3395⟩,⟨⟨Z609,(R (R Z4927 u36 36) u100 100),Z609,Z609⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z7749,Z2647,Z2647⟩,Z3703⟩,⟨⟨(R u15 Z759 15),(R (R Z5155 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,Z6651,Z2040,Z2040⟩,(R u49 Z2921 49),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5214,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,(R Z6759 u82 82),Z2109,Z2109⟩,(R Z3012 u106 106)⟩,⟨⟨(R u65 Z227 65),(R Z4624 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2291 u106 106),Z7101,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z446 65),Z4798,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5847 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z7347,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524⟩,⟨⟨Z669,(R (R Z4992 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1892 u38 38),Z6315,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7811,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4216 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z965,Z5326,Z965,Z965⟩,⟨Z2146,Z6865,Z2146,Z2146⟩,Z3086⟩,⟨⟨Z284,Z4692,Z284,Z284⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5588 u36 36) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2344,Z7158,Z2344,Z2344⟩,(R u63 Z3269 63)⟩,⟨⟨(R u90 Z502 90),Z4845,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u96 Z1530 96),(R Z5983 u92 92),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2538 113),Z7629,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620⟩,⟨⟨Z714,Z5055,Z714,Z714⟩,⟨(R u102 Z1965 102),Z6507,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u118 Z2801 118),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4344 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R (R Z5379 u36 36) u100 100),Z986,Z986⟩,⟨Z2217,(R Z6934 u92 92),Z2217,Z2217⟩,(R Z3122 u92 92)⟩,⟨⟨(R u79 Z341 79),(R (R Z4741 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2376 102),(R Z7201 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3324⟩,⟨⟨Z579,Z4898,Z579,Z579⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),Z6063,(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,⟨(R u49 Z2597 49),Z7702,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3668⟩,⟨⟨(R u15 Z737 15),Z5094,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2015,Z6603,Z2015,Z2015⟩,(R u24 Z2878 24),Z3982⟩⟩,⟨⟨⟨Z179,Z4496,Z179,Z179⟩,⟨Z1053,Z5412,Z1053,Z1053⟩,⟨Z2249,Z6986,Z2249,Z2249⟩,Z3177⟩,⟨⟨Z394,Z4772,Z394,Z394⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5781 u36 36) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7260 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨(R Z616 u92 92),(R (R Z4942 u36 36) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1736 u36 36),Z6151,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),Z7755,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3718⟩,⟨⟨(R u15 Z765 15),Z5179,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6669,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u113 Z2943 113),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4096 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z5196,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z2060 102),Z6697,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u113 Z2956 113)⟩,⟨⟨(R Z190 u100 100),(R (R Z4560 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z5431,Z1070,Z1070⟩,⟨Z2261,Z6996,Z2261,Z2261⟩,(R u118 Z3208 118)⟩,⟨⟨(R Z403 u88 88),Z4783,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1366,(R (R Z5786 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2478,(R Z7275 u82 82),Z2478,Z2478⟩,Z3460⟩,⟨⟨(R u15 Z622 15),Z4948,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1787 u36 36),(R Z6199 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,Z7765,Z2691,Z2691⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4164 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5273 u36 36) u100 100),Z887,Z887⟩,⟨(R Z2134 u106 106),Z6776,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1111 118),Z5487,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2300,Z7131,Z2300,Z2300⟩,(R u127 Z3251 127)⟩,⟨⟨Z455,Z4810,Z455,Z455⟩,⟨Z1491,Z5856,Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z7429 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572⟩,⟨⟨Z693,(R (R Z5016 u36 36) u100 100),Z693,Z693⟩,⟨(R u102 Z1899 102),Z6415,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 Z2781 118),Z7833,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z971 24),Z5347,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2151,(R Z6902 u82 82),Z2151,Z2151⟩,Z3096⟩,⟨⟨(R u102 Z291 102),Z4716,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1188 24),(R (R Z5616 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2351,(R (R Z7176 u82 82) u92 92),Z2351,Z2351⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z4863 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z6007,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R u49 Z2545 49),(R Z7670 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3639⟩,⟨⟨Z719,Z5070,Z719,Z719⟩,⟨(R u102 Z1972 102),Z6547,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u127 Z2834 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z5393,Z1006,Z1006⟩,⟨Z2231,Z6941,Z2231,Z2231⟩,(R u63 Z3128 63)⟩,⟨⟨(R u24 Z356 24),Z4751,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1271 90),(R (R Z5766 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2390,(R Z7238 u82 82),Z2390,Z2390⟩,Z3353⟩,⟨⟨Z588,Z4903,Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6083,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z7729,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3690⟩,⟨⟨(R u79 Z746 79),(R (R Z5117 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2025,Z6625,Z2025,Z2025⟩,(R u118 Z2896 118),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4108,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5204,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z2072 102),Z6726,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2976⟩,⟨⟨Z194,(R (R Z4572 u36 36) u100 100),Z194,Z194⟩,⟨Z1075,Z5442,Z1075,Z1075⟩,⟨(R Z2267 u36 36),Z7026,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u118 Z3218 118)⟩,⟨⟨(R u1 Z414 1),(R (R Z4789 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5819 u106 106),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2501,(R Z7284 u82 82),Z2501,Z2501⟩,Z3489⟩,⟨⟨(R u79 Z647 79),Z4954,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z6215 u82 82),Z1808,Z1808⟩,⟨(R Z2697 u100 100),Z7783,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4180,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5307,Z935,Z935⟩,⟨Z2139,(R Z6824 u92 92),Z2139,Z2139⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z269 u38 38),(R Z4664 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1130 24),Z5495,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2319,Z7139,Z2319,Z2319⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z4828 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,Z5869,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z7469,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3585⟩,⟨⟨Z697,(R (R Z5020 u36 36) u100 100),Z697,Z697⟩,⟨(R u102 Z1954 102),(R Z6463 u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u118 Z2790 118),Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z977 24),Z5359,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2155,(R Z6908 u82 82),Z2155,Z2155⟩,Z3108⟩,⟨⟨(R u15 Z309 15),Z4728,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R (R Z5668 u36 36) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2358,(R (R Z7190 u82 82) u92 92),Z2358,Z2358⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4867 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1541 96),Z6031,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7681 u92 92),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3645⟩,⟨⟨Z723,(R Z5081 u106 106),Z723,Z723⟩,⟨Z1983,Z6567,Z1983,Z1983⟩,(R u127 Z2846 127),Z3878⟩⟩,⟨⟨⟨Z158,Z4448,Z158,Z158⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5399 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2240,(R Z6971 u92 92),Z2240,Z2240⟩,(R u127 Z3153 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z4758 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1320 90),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7243 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨Z600,Z4918,Z600,Z600⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6103 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z7743,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),(R (R Z5152 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2030,Z6639,Z2030,Z2030⟩,(R Z2910 u88 88),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5209,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,(R (R Z6752 u82 82) u92 92),Z2104,Z2104⟩,Z3002⟩,⟨⟨(R u65 Z221 65),(R (R Z4580 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1079 24),Z5451,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2287,(R Z7070 u92 92),Z2287,Z2287⟩,Z3226⟩,⟨⟨(R u65 Z437 65),Z4795,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5838 u106 106),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2505,Z7343,Z2505,Z2505⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z4963,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z6255,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z7802,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,Z5323,Z950,Z950⟩,⟨Z2143,Z6836,Z2143,Z2143⟩,(R u127 Z3063 127)⟩,⟨⟨Z276,Z4680,Z276,Z276⟩,⟨Z1171,Z5506,Z1171,Z1171⟩,⟨Z2340,Z7152,Z2340,Z2340⟩,(R u63 Z3265 63)⟩,⟨⟨Z496,Z4837,Z496,Z496⟩,⟨Z1520,Z5959,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z7591,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3595⟩,⟨⟨Z708,Z5051,Z708,Z708⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z6483 u92 92),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,(R u118 (R u102 Z2796 102) 118),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4330 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z983 24),(R (R Z5376 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2189,(R Z6914 u82 82),Z2189,Z2189⟩,(R Z3119 u92 92)⟩,⟨⟨(R u79 Z334 79),Z4735,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z5694,Z1235,Z1235⟩,⟨Z2367,(R Z7195 u82 82),Z2367,Z2367⟩,Z3318⟩,⟨⟨(R u79 Z556 79),(R Z4887 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6051,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7694,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3663⟩,⟨⟨(R u15 Z731 15),Z5087,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2004,Z6587,Z2004,Z2004⟩,(R u127 Z2852 127),Z3882⟩⟩,⟨⟨⟨Z173,Z4468,Z173,Z173⟩,⟨Z1046,Z5404,Z1046,Z1046⟩,⟨Z2245,Z6983,Z2245,Z2245⟩,(R u127 Z3165 127)⟩,⟨⟨Z386,Z4766,Z386,Z386⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5775 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7251 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨(R Z612 u92 92),Z4934,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6139,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2658,Z7750,Z2658,Z2658⟩,Z3706⟩,⟨⟨(R u15 Z760 15),(R (R Z5156 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,Z6655,Z2050,Z2050⟩,(R u49 Z2930 49),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5219,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,(R Z6761 u82 82),Z2121,Z2121⟩,Z3018⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),(R (R Z5471 u36 36) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2292 u100 100) u106 106),Z7106,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z447 65),Z4800,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z5848 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z7349,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3551⟩,⟨⟨Z671,Z4999,Z671,Z671⟩,⟨(R Z1893 u38 38),Z6319,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7814,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,Z5340,Z966,Z966⟩,⟨Z2147,Z6866,Z2147,Z2147⟩,Z3087⟩,⟨⟨Z285,Z4696,Z285,Z285⟩,⟨(R (R Z1180 u88 88) u95 95),Z5595,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2345,Z7159,Z2345,Z2345⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z507 u106 106),Z4846,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1531 90),Z5991,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2540 113),(R Z7636 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨Z715,Z5056,Z715,Z715⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6519,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,Z2806,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4348,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z987 24),(R (R Z5380 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2218,Z6935,Z2218,Z2218⟩,(R Z3123 u92 92)⟩,⟨⟨(R u79 Z343 79),Z4747,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),(R (R Z5762 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2382 102),(R (R Z7227 u82 82) u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3326⟩,⟨⟨Z580,Z4899,Z580,Z580⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z6067,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u49 Z2598 49),Z7709,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3670⟩,⟨⟨(R u15 Z741 15),(R Z5095 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,Z6607,Z2016,Z2016⟩,(R Z2880 u54 54),Z3986⟩⟩,⟨⟨⟨Z181,Z4500,Z181,Z181⟩,⟨Z1058,Z5413,Z1058,Z1058⟩,⟨Z2252,Z6988,Z2252,Z2252⟩,Z3196⟩,⟨⟨Z397,(R (R Z4774 u36 36) u100 100),Z397,Z397⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z5782 u36 36) u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2454,(R Z7264 u82 82),Z2454,Z2454⟩,Z3451⟩,⟨⟨(R Z617 u92 92),Z4944,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1737 u38 38),Z6155,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,Z7758,Z2678,Z2678⟩,Z3719⟩,⟨⟨(R u15 Z767 15),Z5187,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),Z6675,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u113 Z2946 113),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R (R Z5198 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2064,(R Z6714 u82 82),Z2064,Z2064⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z191 u100 100),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1071,(R (R Z5433 u36 36) u100 100),Z1071,Z1071⟩,⟨(R Z2263 u36 36),Z7000,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u118 Z3212 118)⟩,⟨⟨(R Z404 u88 88),Z4784,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1382,(R (R Z5787 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2479,(R Z7278 u82 82),Z2479,Z2479⟩,Z3465⟩,⟨⟨(R u15 Z634 15),Z4949,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),(R Z6203 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u100 100),Z7775,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R (R Z5274 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2135,(R Z6781 u92 92),Z2135,Z2135⟩,(R u127 Z3049 127)⟩,⟨⟨Z244,(R Z4652 u106 106),Z244,Z244⟩,⟨(R u118 Z1112 118),(R Z5489 u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2312,Z7132,Z2312,Z2312⟩,(R u127 Z3253 127)⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨(R Z1495 u95 95),Z5857,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),Z7437,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨Z694,(R (R Z5017 u36 36) u100 100),Z694,Z694⟩,⟨Z1911,Z6423,Z1911,Z1911⟩,⟨(R u118 (R u102 Z2782 102) 118),Z7836,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,Z5350,Z974,Z974⟩,⟨Z2152,(R (R Z6905 u82 82) u92 92),Z2152,Z2152⟩,Z3099⟩,⟨⟨(R u102 Z293 102),Z4718,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1189 24),Z5629,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2352,(R Z7177 u82 82),Z2352,Z2352⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z4864 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z6011,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u49 Z2549 49),(R Z7673 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3641⟩,⟨⟨Z720,Z5073,Z720,Z720⟩,⟨Z1977,Z6551,Z1977,Z1977⟩,(R u127 Z2837 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4432 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5394,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2236,Z6943,Z2236,Z2236⟩,(R u63 Z3140 63)⟩,⟨⟨(R u24 Z365 24),Z4752,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1274,(R (R Z5767 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u102 Z2394 102),(R Z7239 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3357⟩,⟨⟨Z590,Z4905,Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6087,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z7736,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3691⟩,⟨⟨(R u79 Z747 79),Z5124,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2027,Z6627,Z2027,Z2027⟩,(R u118 Z2897 118),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4112,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z5205,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2081 u100 100),(R Z6731 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2977⟩,⟨⟨(R u1 Z200 1),(R (R Z4574 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,(R (R Z5444 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2274,Z7030,Z2274,Z2274⟩,(R u118 Z3220 118)⟩,⟨⟨(R u1 Z415 1),Z4791,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5824,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2502,(R Z7286 u82 82),Z2502,Z2502⟩,Z3491⟩,⟨⟨(R u79 Z648 79),(R (R Z4956 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R Z6219 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),Z7786,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4184,Z35,Z35⟩,⟨Z940,Z5311,Z940,Z940⟩,⟨Z2140,(R Z6826 u92 92),Z2140,Z2140⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z270 u38 38),(R Z4668 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1132 24),Z5503,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2326,Z7144,Z2326,Z2326⟩,(R u127 Z3260 127)⟩,⟨⟨Z486,Z4830,Z486,Z486⟩,⟨Z1508,Z5870,Z1508,Z1508⟩,⟨(R u113 Z2531 113),Z7470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3589⟩,⟨⟨Z702,(R Z5039 u106 106),Z702,Z702⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z6467 u92 92),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R u118 (R u102 Z2791 102) 118),Z3799⟩⟩,⟨⟨⟨Z88,Z4296,Z88,Z88⟩,⟨Z980,Z5361,Z980,Z980⟩,⟨Z2156,(R Z6910 u82 82),Z2156,Z2156⟩,Z3109⟩,⟨⟨(R u15 Z320 15),Z4732,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1198 24),(R (R Z5669 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2360,(R Z7191 u82 82),Z2360,Z2360⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z550 79),Z4877,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1542 96),(R Z6035 u82 82),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2569 113),Z7688,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3647⟩,⟨⟨(R u15 Z726 15),Z5084,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1989,Z6571,Z1989,Z1989⟩,(R u127 Z2847 127),Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4452,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5400 u106 106),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2241,(R Z6975 u92 92),Z2241,Z2241⟩,(R u127 Z3162 127)⟩,⟨⟨Z375,(R Z4761 u106 106),Z375,Z375⟩,⟨(R u90 Z1321 90),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7245 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨Z602,Z4919,Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6123 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3699⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5153 u36 36) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2038,Z6643,Z2038,Z2038⟩,Z2912,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5210,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,(R Z6753 u82 82),Z2105,Z2105⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z225 65),(R (R Z4584 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1081,Z5452,Z1081,Z1081⟩,⟨(R (R Z2289 u100 100) u106 106),Z7081,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z440 65),Z4796,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R Z5839 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z7345,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),Z4965,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z6267,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7804,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4208,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5324,Z961,Z961⟩,⟨Z2144,Z6843,Z2144,Z2144⟩,Z3071⟩,⟨⟨(R u102 Z277 102),Z4684,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5507,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2342,Z7153,Z2342,Z2342⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z497 90),(R (R Z4839 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5963 u82 82),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u113 Z2535 113),Z7596,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3596⟩,⟨⟨Z710,Z5052,Z710,Z710⟩,⟨(R u102 Z1963 102),Z6495,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u118 (R u102 Z2798 102) 118),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4332 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,(R (R Z5377 u36 36) u100 100),Z984,Z984⟩,⟨Z2212,(R Z6916 u82 82),Z2212,Z2212⟩,(R Z3120 u92 92)⟩,⟨⟨(R u79 Z335 79),Z4736,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z5702,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2369 u38 38),(R Z7197 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3319⟩,⟨⟨(R u79 Z557 79),(R Z4888 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6055 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z7696,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3665⟩,⟨⟨(R u15 Z734 15),Z5089,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2009,Z6591,Z2009,Z2009⟩,Z2855,Z3885⟩⟩,⟨⟨⟨Z175,(R (R Z4476 u36 36) u100 100),Z175,Z175⟩,⟨Z1048,Z5406,Z1048,Z1048⟩,⟨Z2246,Z6984,Z2246,Z2246⟩,(R u127 Z3166 127)⟩,⟨⟨Z390,Z4768,Z390,Z390⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z5777 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7252 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3420⟩,⟨⟨(R Z614 u92 92),Z4939,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6143,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2665,Z7753,Z2665,Z2665⟩,Z3710⟩,⟨⟨(R u15 Z762 15),Z5168,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6659,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u49 Z2932 49),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5221,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),(R Z6763 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z233 65),Z4632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1090 24),(R (R Z5472 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2293 u100 100),(R Z7113 u92 92),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z449 65),Z4801,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5850 u106 106),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z7350,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨(R Z1894 u38 38),Z6323,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z7818,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R (R Z5342 u36 36) u100 100),Z967,Z967⟩,⟨Z2148,Z6873,Z2148,Z2148⟩,Z3091⟩,⟨⟨(R u102 Z286 102),Z4700,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1183 24),(R (R Z5612 u36 36) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2347,Z7162,Z2347,Z2347⟩,(R u63 Z3272 63)⟩,⟨⟨Z512,Z4847,Z512,Z512⟩,⟨(R u90 Z1532 90),Z5995,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2541,(R Z7647 u92 92),Z2541,Z2541⟩,Z3633⟩,⟨⟨Z716,Z5057,Z716,Z716⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6535,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u63 Z2814 63),Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z988 24),(R (R Z5381 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2223,Z6936,Z2223,Z2223⟩,Z3124⟩,⟨⟨(R u79 Z344 79),Z4748,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R (R Z5763 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2383 102),(R (R Z7231 u82 82) u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3327⟩,⟨⟨Z581,Z4900,Z581,Z581⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6071,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2610 49),Z7711,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),Z5098,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,Z6611,Z2019,Z2019⟩,(R u118 Z2886 118),Z3992⟩⟩,⟨⟨⟨Z184,Z4504,Z184,Z184⟩,⟨Z1063,Z5414,Z1063,Z1063⟩,⟨Z2254,Z6989,Z2254,Z2254⟩,(R Z3198 u54 54)⟩,⟨⟨(R Z400 u88 88),Z4779,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,(R (R Z5783 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2475,(R Z7267 u82 82),Z2475,Z2475⟩,Z3452⟩,⟨⟨Z618,(R Z4945 u106 106),Z618,Z618⟩,⟨(R (R Z1762 u100 100) u106 106),Z6159,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2680,Z7759,Z2680,Z2680⟩,Z3722⟩,⟨⟨(R u79 Z785 79),Z5188,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2055 u36 36),Z6679,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u113 Z2952 113),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5200,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u102 Z2070 102),(R Z6719 u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2961⟩,⟨⟨(R Z192 u100 100),(R (R Z4568 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1072,Z5439,Z1072,Z1072⟩,⟨(R Z2264 u36 36),Z7017,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u118 Z3214 118)⟩,⟨⟨(R Z405 u88 88),Z4786,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5788 u36 36) u100 100),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2491,(R Z7282 u82 82),Z2491,Z2491⟩,Z3467⟩,⟨⟨(R u79 Z645 79),Z4950,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R Z6207 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2695,Z7781,Z2695,Z2695⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u26 26),(R (R Z5275 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2137,(R Z6819 u92 92),Z2137,Z2137⟩,(R u127 Z3050 127)⟩,⟨⟨Z247,(R Z4656 u106 106),Z247,Z247⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5490 u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2315,Z7133,Z2315,Z2315⟩,(R u127 Z3254 127)⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨(R Z1496 u95 95),Z5858,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),Z7448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578⟩,⟨⟨Z695,(R (R Z5018 u36 36) u100 100),Z695,Z695⟩,⟨Z1923,(R Z6455 u92 92),Z1923,Z1923⟩,⟨(R u118 Z2783 118),Z7839,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z975 24),(R (R Z5353 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2153,(R Z6906 u82 82),Z2153,Z2153⟩,Z3100⟩,⟨⟨Z294,Z4720,Z294,Z294⟩,⟨(R u24 Z1192 24),Z5647,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2354,(R Z7183 u82 82),Z2354,Z2354⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z4865 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z6015,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u49 Z2550 49),(R Z7678 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3642⟩,⟨⟨Z721,Z5076,Z721,Z721⟩,⟨Z1978,Z6555,Z1978,Z1978⟩,(R u127 Z2840 127),Z3875⟩⟩,⟨⟨⟨Z141,Z4440,Z141,Z141⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5395,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2237,Z6945,Z2237,Z2237⟩,(R u127 Z3151 127)⟩,⟨⟨Z366,Z4753,Z366,Z366⟩,⟨Z1280,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1280,Z1280⟩,⟨(R Z2397 u106 106),(R Z7240 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3359⟩,⟨⟨Z591,Z4906,Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6091,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z7737,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3694⟩,⟨⟨(R u79 Z748 79),(R (R Z5149 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2028,Z6631,Z2028,Z2028⟩,(R u118 Z2899 118),(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5206,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,Z2992⟩,⟨⟨(R u1 Z201 1),(R (R Z4576 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),Z5446,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2275,(R (R Z7041 u82 82) u92 92),Z2275,Z2275⟩,(R u118 Z3221 118)⟩,⟨⟨(R u1 Z426 1),(R Z4792 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5832,Z1404,Z1404⟩,⟨Z2503,(R Z7338 u92 92),Z2503,Z2503⟩,Z3493⟩,⟨⟨(R u79 Z656 79),Z4958,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z6223 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),Z7790,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,Z5315,Z948,Z948⟩,⟨Z2141,Z6829,Z2141,Z2141⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z272 u38 38),Z4676,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z5504,Z1167,Z1167⟩,⟨Z2328,Z7146,Z2328,Z2328⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u90 Z488 90),Z4834,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1509,Z5871,Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z7478,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3591⟩,⟨⟨Z704,Z5043,Z704,Z704⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6471 u92 92),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R u118 (R u102 Z2793 102) 118),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4302,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z981 24),(R (R Z5374 u36 36) u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2159,(R Z6912 u82 82),Z2159,Z2159⟩,Z3111⟩,⟨⟨(R u79 Z328 79),Z4733,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1201 24),(R (R Z5670 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2361,(R Z7192 u82 82),Z2361,Z2361⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z551 79),Z4879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1543 90),Z6039,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2570 113),Z7690,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3649⟩,⟨⟨(R u15 Z727 15),Z5085,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2001,Z6575,Z2001,Z2001⟩,(R u127 Z2849 127),Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4456,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R Z5401 u106 106),Z1023,Z1023⟩,⟨Z2242,(R Z6977 u92 92),Z2242,Z2242⟩,(R u127 Z3163 127)⟩,⟨⟨Z380,Z4764,Z380,Z380⟩,⟨(R u90 Z1324 90),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7247 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3380⟩,⟨⟨Z606,Z4921,Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7747,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3701⟩,⟨⟨Z758,(R (R Z5154 u36 36) u100 100),Z758,Z758⟩,⟨Z2039,Z6649,Z2039,Z2039⟩,(R u49 Z2920 49),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5212 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R Z6757 u82 82),Z2108,Z2108⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z226 65),(R (R Z4588 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R (R Z5469 u36 36) u100 100),Z1082,Z1082⟩,⟨(R (R Z2290 u100 100) u106 106),Z7097,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z441 65),Z4797,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R Z5844 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z7346,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3505⟩,⟨⟨(R u79 Z660 79),Z4988,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6311,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7807,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4214 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z5325,Z964,Z964⟩,⟨Z2145,Z6864,Z2145,Z2145⟩,Z3085⟩,⟨⟨Z281,Z4688,Z281,Z281⟩,⟨(R (R Z1177 u88 88) u95 95),Z5508,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2343,Z7157,Z2343,Z2343⟩,(R u63 Z3267 63)⟩,⟨⟨(R u90 Z499 90),Z4841,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u96 Z1528 96),Z5979,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2537 113),Z7622,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨Z711,Z5054,Z711,Z711⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6499,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,(R u118 (R u102 Z2799 102) 118),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4340,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R (R Z5378 u36 36) u100 100),Z985,Z985⟩,⟨Z2214,Z6929,Z2214,Z2214⟩,(R Z3121 u92 92)⟩,⟨⟨(R u79 Z340 79),Z4739,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z5703,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2370 u38 38),(R Z7199 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3320⟩,⟨⟨Z565,Z4890,Z565,Z565⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),Z6059,(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,⟨Z2594,Z7698,Z2594,Z2594⟩,Z3666⟩,⟨⟨(R u15 Z735 15),(R (R Z5092 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2010,Z6597,Z2010,Z2010⟩,Z2859,Z3886⟩⟩,⟨⟨⟨Z178,Z4484,Z178,Z178⟩,⟨Z1051,Z5410,Z1051,Z1051⟩,⟨Z2248,Z6985,Z2248,Z2248⟩,Z3175⟩,⟨⟨Z392,Z4769,Z392,Z392⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5779 u36 36) u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7258 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨(R Z615 u92 92),Z4940,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6147,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),Z7754,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3716⟩,⟨⟨(R u15 Z763 15),(R Z5175 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6663,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u113 Z2940 113),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4152 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),(R (R Z5248 u36 36) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2131 u106 106),(R Z6767 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1093,Z5484,Z1093,Z1093⟩,⟨(R (R Z2294 u100 100) u106 106),Z7127,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4803 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,Z5853,Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z7379,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560⟩,⟨⟨Z690,(R (R (R Z5014 u36 36) u100 100) u106 106),Z690,Z690⟩,⟨(R Z1896 u38 38),Z6335,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z7822,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5344,Z969,Z969⟩,⟨Z2149,(R Z6884 u82 82),Z2149,Z2149⟩,Z3092⟩,⟨⟨(R u102 Z288 102),Z4708,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1185 24),(R (R Z5613 u36 36) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2348,Z7166,Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z4860 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),Z5999,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),(R Z7655 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3635⟩,⟨⟨Z717,Z5058,Z717,Z717⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6539,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,(R u63 Z2815 63),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4356,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z989 24),(R Z5390 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2229,Z6937,Z2229,Z2229⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z346 79),Z4749,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),(R (R Z5764 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2388 102),(R (R Z7233 u82 82) u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3351⟩,⟨⟨Z585,Z4901,Z585,Z585⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z6075,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2621 113),Z7715,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3684⟩,⟨⟨(R u79 Z743 79),Z5099,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,Z6615,Z2022,Z2022⟩,(R u118 Z2888 118),Z4000⟩⟩,⟨⟨⟨Z188,Z4508,Z188,Z188⟩,⟨Z1064,Z5415,Z1064,Z1064⟩,⟨Z2255,Z6991,Z2255,Z2255⟩,Z3200⟩,⟨⟨Z401,Z4780,Z401,Z401⟩,⟨Z1343,(R (R Z5784 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2476,(R Z7273 u82 82),Z2476,Z2476⟩,Z3456⟩,⟨⟨(R u15 Z619 15),Z4946,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,(R (R Z6187 u82 82) u92 92),Z1765,Z1765⟩,⟨Z2682,Z7760,Z2682,Z2682⟩,Z3725⟩,⟨⟨(R u79 Z786 79),Z5193,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2058 102),Z6685,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u113 Z2953 113),(R (R Z4084 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21964 ok21964)
