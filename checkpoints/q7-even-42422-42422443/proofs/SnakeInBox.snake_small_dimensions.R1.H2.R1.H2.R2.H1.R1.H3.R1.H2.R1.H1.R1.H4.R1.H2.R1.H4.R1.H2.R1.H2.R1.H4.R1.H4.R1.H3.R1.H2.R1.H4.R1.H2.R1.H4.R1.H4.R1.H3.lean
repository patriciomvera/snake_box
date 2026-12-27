import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s29461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878285499884830736) (lf 1098976173398458418) (lf 57349)) (node (lf 12282290311) (lf 9150368770466037219352) (lf 12282290311) (lf 12282290311)) (node (lf 1728707) (lf 131949717749856) (lf 1728707) (lf 1728707)) (node (lf 13724936103172250566708) (lf 828737103193374728) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268778629) (lf 131952334995484) (lf 10268778629) (lf 10268778629)) (node (lf 16174817455) (lf 95665833492508) (lf 16174817455) (lf 16174817455)) (node (lf 50033618214931) (lf 134153237331980) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105591) (lf 97863783038988) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 107215269625920) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 963865984212058158) (lf 134702322458773) (lf 134702322458773)) (node (lf 876579) (lf 1099000915765919782) (lf 876579) (lf 876579)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 79171279880208) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 9150449853951027707962) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150666052579048063176) (lf 134155384815690) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162451) (lf 891802893421166628) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 89619862126608) (lf 101162318069816) (lf 1335443)) (node (lf 12416491657) (lf 8855256894083166552088) (lf 12416491657) (lf 12416491657)) (node (lf 118210990497927) (lf 1004393985495842824) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712130743) (lf 1098953083654602760) (lf 16712130743) (lf 16712130743))) (node (node (lf 93468824289419) (lf 95668451098670) (lf 93468824289419) (lf 93468824289419)) (node (lf 133602945179827) (lf 1116994970222805020) (lf 133602945179827) (lf 133602945179827)) (node (lf 7986667603) (lf 1004418175557320724) (lf 7986667603) (lf 7986667603)) (node (lf 8658067553) (lf 115454224400396) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876947) (lf 113262784675918) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 837768495059386420) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 1044957721042681906) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 9003056024455457079316) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 7379517363785671557136) (lf 1319067) (lf 1319067)) (node (lf 33539064504349) (lf 7896134310629814681664) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429788193594314408036) (lf 765686706262343688) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473761) (lf 828753598149492774) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 9002902924058358759484) (lf 11074183301)) (node (lf 129205167022219) (lf 7600959361861928157208) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 105012488142856) (lf 57729259970569) (lf 57729259970569)) (node (lf 113643749955258445950943288) (lf 828752495148040204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 1080971125033140276) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 113258019799068) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272537) (lf 122606552907812) (lf 6510272537) (lf 6510272537)) (node (lf 3285391) (lf 6272631656766815633428) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 136352529055834) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 963869282344288308) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 105015977476156) (lf 7047274567) (lf 7047274567)) (node (lf 3309881) (lf 7748398213060121411620) (lf 3309881) (lf 3309881))) (node (node (lf 4362346525) (lf 9150485859658302554128) (lf 4362346525) (lf 4362346525)) (node (lf 105565801365684) (lf 963880277863219272) (lf 105565801365684) (lf 105565801365684)) (node (lf 1657395039200723052) (lf 666607518889443336) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457393) (lf 7305739408983605051434) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208417415) (lf 95668450738204) (lf 11208417415) (lf 11208417415)) (node (lf 1351112876378849292) (lf 83569326899224) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 61028197556239) (lf 122608163454988) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250171) (lf 91266713174028) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319057) (lf 963877535123947578) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 810743598760230958) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844702937114) (lf 860288695038050342) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391763) (lf 6936741465019331723284) (lf 3391763) (lf 3391763))) (node (node (lf 101715631349909) (lf 136350381604984) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184565) (lf 9150449851752004452406) (lf 136902151184565) (lf 136902151184565)) (node (lf 1908841) (lf 127556167467076) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 8560118002699601379364) (lf 3227973) (lf 3227973))) (node (node (lf 1351843) (lf 837753097467166744) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 1117005965339394126) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443662515) (lf 747672309497905160) (lf 16443662515) (lf 16443662515)) (node (lf 3219847) (lf 1098971775352274986) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737552788455440) (lf 9002902918560800620594) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 7084360455804573614104) (lf 12416508069) (lf 12416508069)) (node (lf 11953940559313576148996) (lf 122605479125012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712114357) (lf 846751501300236296) (lf 16712114357) (lf 16712114357))) (node (node (lf 13490069641) (lf 10939760668) (lf 13490069641) (lf 13490069641)) (node (lf 16174817425) (lf 963869282075574300) (lf 16174817425) (lf 16174817425)) (node (lf 12470512453668770955282) (lf 1004392886789505044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056439) (lf 891813885987192844) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 95663954804782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 7305757411287486660628) (lf 3260709) (lf 3260709))) (node (node (lf 85835946946058649289785356) (lf 7379481334988652527632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 900822188377571386) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449960523) (lf 1098993765584617535) (lf 7449960523) (lf 7449960523)) (node (lf 3211609) (lf 9002956954059747770404) (lf 3211609) (lf 3211609)))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 945857084065988664) (lf 872488965)) (node (lf 1908921) (lf 7379535382582227583000) (lf 1908921) (lf 1908921)) (node (lf 8486430125394151096454) (lf 828737102455177224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781943) (lf 801722100888010764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946296333) (lf 1116988376039227438) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273753084066) (lf 963875879145439260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7986667543) (lf 1098983322371915796) (lf 7986667543) (lf 7986667543)) (node (lf 8658034753) (lf 945864778902454284) (lf 8658034753) (lf 8658034753))) (node (node (lf 12147957909) (lf 113262784905294) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 8855301945472603127860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1004406083345154104) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 6789149506826970382372) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 7379535378184181071888) (lf 1826977) (lf 1826977)) (node (lf 68723570860061) (lf 9150548936441364922432) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449731119) (lf 74771354189832) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 846767996659007526) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 963859940656201752) (lf 9002956967253887303740) (lf 2617319431)) (node (lf 1053944578863022218) (lf 8855337958876459368472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 1099000913752653832) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153058410315284712) (lf 945846087204503564) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187857) (lf 878307492667850806) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 117656066375708) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967241) (lf 945860936114782244) (lf 8120967241) (lf 8120967241)) (node (lf 3490055) (lf 738671707312914452) (lf 3490055) (lf 3490055))) (node (node (lf 1253401) (lf 131952334995552) (lf 1253401) (lf 1253401)) (node (lf 11511308769138242387992) (lf 98962489688116) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 7986798663) (lf 1004418178241675324) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 6789203550022498926628) (lf 3506491) (lf 3506491))) (node (node (lf 6509830169) (lf 963849491537641488) (lf 6509830169) (lf 6509830169)) (node (lf 12886450356) (lf 109957605965896) (lf 12886450356) (lf 12886450356)) (node (lf 1974505) (lf 6567779555349635563528) (lf 1974505) (lf 1974505)) (node (lf 3178869) (lf 9002839863767970807850) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1122313) (lf 107214597963804) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1116976278525444120) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 122608834625548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 14020102025499227619388) (lf 93463052107788) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3422724115) (lf 102265521143866) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 7084387489496965791790) (lf 134702859460787) (lf 134702859460787)) (node (lf 778327) (lf 105014501081126) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 765693307761541140) (lf 3293461) (lf 3293461))) (node (node (lf 828750302635278484) (lf 6641512492847125954576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 9150485880549023481910) (lf 12953526425) (lf 12953526425)) (node (lf 13282196226605860044900) (lf 14966161476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162439) (lf 7305757420083579682852) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 83569326391320) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 117654187360342) (lf 12953559225) (lf 12953559225)) (node (lf 16846315699) (lf 8560054936911655288840) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 7748461271151486107698) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 864780748316999696) (lf 9003056040948131495986) (lf 1335429)) (node (lf 1368201) (lf 8855247886883911794712) (lf 1368201) (lf 1368201)) (node (lf 56630687948871) (lf 127558314950719) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147507) (lf 9002857859474782650376) (lf 8121147507) (lf 8121147507))) (node (node (lf 2885787659) (lf 819750800632234030) (lf 2885787659) (lf 2885787659)) (node (lf 63225610018867) (lf 98964368424988) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089988771729391762) (lf 1004400583371014164) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023647) (lf 1098979471933243404) (lf 2023647) (lf 2023647))) (node (node (lf 29139004465157) (lf 1080973874818842696) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796951) (lf 1116988373421981742) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990887) (lf 1099000916034355242) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 9002857866071852417044) (lf 3260711) (lf 3260711))) (node (node (lf 10478020865789331144716) (lf 6715425569931664982032) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150619963546) (lf 1080966172667232314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846250155) (lf 127558314983528) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 6567806593440074252326) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 107212584484888) (lf 945859281344299068) (lf 1409392645)) (node (lf 1400875) (lf 837753101896597528) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1004406080123928584) (lf 4899528773) (lf 4899528773)) (node (lf 8121147509) (lf 891794094777597964) (lf 8121147509) (lf 8121147509))) (node (node (lf 3154255887) (lf 900827139937992756) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 105561438289948) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1004396186398179364) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018097) (lf 127550328750092) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838675991) (lf 1117010366271782998) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 7896107282434980642868) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564549) (lf 122607895134264) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 7748380198661611896868) (lf 3408183) (lf 3408183))) (node (node (lf 1826971) (lf 864770299735310352) (lf 1826971) (lf 1826971)) (node (lf 4362575901) (lf 1116998268757999680) (lf 4362575901) (lf 4362575901)) (node (lf 16040911023) (lf 1098953083653816328) (lf 16040911023) (lf 16040911023)) (node (lf 3260777) (lf 1098969576328691750) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764917767) (lf 1080953530968047640) (lf 1044943972181000260) (lf 4764917767)) (node (lf 7315218469) (lf 927825092565123096) (lf 7315218469) (lf 7315218469)) (node (lf 50033081278475) (lf 105014366601228) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153058410315186360) (lf 765703198936973324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10035172900632860393480) (lf 107214598258742) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 8322285596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956272712) (lf 105014367191076) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3293449) (lf 738671709997269012) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 136350381572192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 98964368785460) (lf 12953526455) (lf 12953526455)) (node (lf 15638257863) (lf 122608163848252) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 7748434241857140441124) (lf 3408193) (lf 3408193))) (node (node (lf 10805780625) (lf 79171280388112) (lf 10805780625) (lf 10805780625)) (node (lf 516143) (lf 109959485063240) (lf 516143) (lf 516143)) (node (lf 7852679219) (lf 7305649318299359805448) (lf 7852679219) (lf 7852679219)) (node (lf 3342709) (lf 1044928579018194986) (lf 3342709) (lf 3342709)))) (node (node (node (lf 79791760533807327459983364) (lf 109962102112284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 1116976278794076184) (lf 11745452199) (lf 11745452199)) (node (lf 16174932169) (lf 115455096930316) (lf 16174932169) (lf 16174932169)) (node (lf 1056891) (lf 93465736462348) (lf 1056891) (lf 1056891))) (node (node (lf 5570256915) (lf 963877535526600768) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447589) (lf 864786794288775214) (lf 103916265447589) (lf 103916265447589)) (node (lf 1585337444088922144) (lf 122606687174694) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3440925) (lf 7305712375291212873748) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433594008) (lf 9150548930943806783542) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13282196226605860028488) (lf 1004418178912763974) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3342663) (lf 891802890871013412) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682161262724) (lf 6715398552731947221016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17248559265) (lf 117656066457686) (lf 17248559265) (lf 17248559265)) (node (lf 68727329415221) (lf 7305712368694143107080) (lf 68727329415221) (lf 68727329415221)) (node (lf 3383707) (lf 846774591044419634) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 927848735286345744) (lf 846777892263657528) (lf 1597575)) (node (lf 15637733513) (lf 7379517368183718068248) (lf 15637733513) (lf 15637733513)) (node (lf 98531217785703672605851654) (lf 1004384089891045384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 113038991888536552793096246) (lf 1098953083654275080) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5033385995) (lf 900827139535339566) (lf 5033385995) (lf 5033385995)) (node (lf 92487031301390908245950482) (lf 1116992771199516700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007189) (lf 105013293121556) (lf 2007189) (lf 2007189)) (node (lf 9445859000902036996286) (lf 1044938474622779404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182836929063844724740) (lf 109964250021960) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 819754094670823476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 122607492431922) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1098959680724041748) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 8855247882485865283600) (lf 221207) (lf 221207)) (node (lf 4362575931) (lf 900825485033406528) (lf 4362575931) (lf 4362575931)) (node (lf 68727060930661) (lf 134148204101727) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539291) (lf 801732000385220646) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 878300893584719896) (lf 891816085278998588) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 864774697781821464) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528713) (lf 1004411577682149384) (lf 4899528713) (lf 4899528713)) (node (lf 66528306077753) (lf 1098959680723648524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723143) (lf 107214464041012) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 109957605818396) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 1004403882979688484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 127550597431308) (lf 3162371) (lf 3162371))) (node (node (lf 12282175639) (lf 10939531354) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 900818889842688052) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 105015709368376) (lf 15638241445) (lf 15638241445)) (node (lf 3522871) (lf 6789167521225479897124) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627507527822) (lf 7896107262643771342864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389107765) (lf 1116998269026631744) (lf 8389107765) (lf 8389107765)) (node (lf 62129856946281) (lf 6936642379230459625480) (lf 62129856946281) (lf 62129856946281)) (node (lf 3285391) (lf 6789203553321033809962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 83571205496856) (lf 134148204101700) (lf 10134560903)) (node (lf 4093943821) (lf 963853889584152600) (lf 4093943821) (lf 4093943821)) (node (lf 12175328519691862294538) (lf 122607492284428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389615675) (lf 91264028819468) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971768328) (lf 100066497888310) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 6715425586424339398702) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 1099000915631702052) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408145) (lf 747678906567671828) (lf 3408145) (lf 3408145))) (node (node (lf 3825410057) (lf 1117024659922944112) (lf 3825410057) (lf 3825410057)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 16577781959) (lf 12818399300) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 6936804524210208047140) (lf 3522881) (lf 3522881))) (node (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 963883576398102606) (lf 1564847) (lf 1564847)) (node (lf 7718199347) (lf 738665112927502344) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 9002902914162754109482) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143287027277828) (lf 117660831105052) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8781505959233624260750) (lf 963865983540641820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974417) (lf 127558314950668) (lf 1974417) (lf 1974417)) (node (lf 974959) (lf 97861098684428) (lf 974959) (lf 974959))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 8855337970971087274030) (lf 134702591025301) (lf 134702591025301)) (node (lf 942183) (lf 1044957720237375526) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 684626316519211024) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 100063880413238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241481) (lf 1099000917913403462) (lf 15638241481) (lf 15638241481)) (node (lf 3342667) (lf 1098968476817063972) (lf 3342667) (lf 3342667))) (node (node (lf 10847144907794593103878) (lf 7600842268271616311320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 131948912312410) (lf 581699) (lf 581699)) (node (lf 112434676557187077582389300) (lf 9002812823478508863496) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539327) (lf 891810587452407858) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 89619861569552) (lf 7748524321546269409330) (lf 155653)) (node (lf 127005875364007) (lf 783709906368053272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221259681833026) (lf 136347764326496) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16712114419) (lf 8560117987306438590472) (lf 16712114419) (lf 16712114419))) (node (node (lf 13490004101) (lf 131954482479132) (lf 13490004101) (lf 13490004101)) (node (lf 1581201) (lf 837768490630152220) (lf 1581201) (lf 1581201)) (node (lf 12470512453668972421186) (lf 134148203995148) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105583) (lf 1098976173398310924) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 927851487487967304) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 106994141370981130044981282) (lf 1004403883382341674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 828743702544842772) (lf 3522847) (lf 3522847))) (node (node (lf 33537051025421) (lf 1116971880478375952) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 864793391358541882) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 1044950575089516626) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 9002902910864219226148) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597587) (lf 107212048171024) (lf 1098979471933341752) (lf 1597587)) (node (lf 15637880997) (lf 9150404799263056248856) (lf 15637880997) (lf 15637880997)) (node (lf 127008023109831) (lf 860280996443275272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880279) (lf 738671705165299724) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957195) (lf 95668451147822) (lf 1140957195) (lf 1140957195)) (node (lf 133603213615283) (lf 102262903357468) (lf 133603213615283) (lf 133603213615283)) (node (lf 5839151127) (lf 1044940126843371540) (lf 5839151127) (lf 5839151127)) (node (lf 8658067521) (lf 127550328700940) (lf 8658067521) (lf 8658067521))) (node (node (lf 12147925139) (lf 1080977171206242382) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 7379562419573154644020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 105015306715186) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1098959680724369428) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 7896026197850478526480) (lf 1319063) (lf 1319063)) (node (lf 68723570860085) (lf 927847082797678656) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 801715503818178568) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 846767993974652966) (lf 3490145) (lf 3490145)))) (node (node (node (lf 90169886703749) (lf 900803493189935128) (lf 945859281344348220) (lf 90169886703749)) (node (lf 837765199679471754) (lf 7896107267041817853976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7047028745) (lf 122604674187272) (lf 7047028745) (lf 7047028745)) (node (lf 136905775554793) (lf 846766893925957644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 98966986260532) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 117654187327516) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885321) (lf 891817740586237988) (lf 8120885321) (lf 8120885321)) (node (lf 3293443) (lf 6567779561946705330196) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 10939760730) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 963869282746941492) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 7047274535) (lf 122608163520572) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 8560054952304818077732) (lf 3326265) (lf 3326265))) (node (node (lf 6509830173) (lf 900799098633388048) (lf 6509830173) (lf 6509830173)) (node (lf 105565801365684) (lf 8855401035659521736776) (lf 105565801365684) (lf 105565801365684)) (node (lf 1657395039200723048) (lf 9002677715489687502856) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3482023) (lf 7748461266753439596586) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 98966985670684) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865924644) (lf 1116976278525394968) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12322920488879339945998) (lf 12818350092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138004951548090) (lf 1098969576328445964) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1204243) (lf 102265520914490) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 6863008546213539004462) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826911) (lf 1004403883113906214) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 765693305077186580) (lf 3178773) (lf 3178773))) (node (node (lf 101715094446217) (lf 136352529088632) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 864791192335286326) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642341) (lf 127558314950724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 828752498637864996) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 864774695634042904) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 113258019946574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577880275) (lf 6789167505832317108232) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 6936804531906789441586) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 878300893047848976) (lf 8560235103986494619698) (lf 1106053)) (node (lf 11208532105) (lf 7379508360984463310872) (lf 11208532105) (lf 11208532105)) (node (lf 1459221259480481796) (lf 122606552866852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547829) (lf 7305757404690416893960) (lf 16443547829) (lf 16443547829))) (node (node (lf 13490135177) (lf 13087244316) (lf 13490135177) (lf 13490135177)) (node (lf 131954281660560) (lf 98962489376796) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309215443) (lf 860278798225293332) (lf 16309215443) (lf 16309215443)) (node (lf 2056431) (lf 945857082320945164) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 109964249743432) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1080959575597514798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1876163) (lf 1004418177033715754) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7748479269057321205780) (lf 3309861) (lf 3309861))) (node (node (lf 10477894764999764770828) (lf 7895990169053459496976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7010609527555859234970) (lf 963872581281824826) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255266891) (lf 1098993770618060882) (lf 8255266891) (lf 8255266891)) (node (lf 3277145) (lf 1044925280752042020) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 89619862355984) (lf 1044936275868319800) (lf 1409359877)) (node (lf 1908873) (lf 7896044216647034552344) (lf 1908873) (lf 1908873)) (node (lf 8486466154191170060422) (lf 860288693024784392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577650871) (lf 828743699054886924) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 1116999921649516590) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 105559559241756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 1099000914557960212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8657969249) (lf 1044943972181000204) (lf 8657969249) (lf 8657969249))) (node (node (lf 810731505810817156) (lf 117660831137878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 9150449850652492824628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 105015709040696) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 6936723459416915230756) (lf 3391797) (lf 3391797))) (node (node (lf 1269911) (lf 7379562399781945344016) (lf 1269911) (lf 1269911)) (node (lf 4362575925) (lf 1080969471202115648) (lf 4362575925) (lf 4362575925)) (node (lf 16040943823) (lf 891787497707765768) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 9002857875967457067046) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 963877532842246168) (lf 1044938474891575356) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9150485864056349065240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15638012041) (lf 105013292728332) (lf 15638012041) (lf 15638012041)) (node (lf 9445854497302812360888) (lf 1044925280483049484) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524332597) (lf 6443188252) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510157849) (lf 1004418176631062564) (lf 6510157849) (lf 6510157849)) (node (lf 3178761) (lf 7305649324896429572116) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 131948912312387) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 98964368736308) (lf 106115288719541) (lf 106115288719541)) (node (lf 6912794663) (lf 1044940129527726140) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 6936777502612443775012) (lf 3522875) (lf 3522875))) (node (node (lf 4362346513) (lf 8855401004873196158992) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 1080973869248626760) (lf 532543) (lf 532543)) (node (lf 2105585) (lf 6789140484234552836104) (lf 2105585) (lf 2105585)) (node (lf 3195253) (lf 846770195682263082) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13745036271621) (lf 102265520603164) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841409253391) (lf 83571205996568) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695945) (lf 6375948300) (lf 1695945) (lf 1695945)) (node (lf 14020102025499227553852) (lf 891806189405683724) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570207763) (lf 900827140743299136) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 7379562416274619760686) (lf 99517816152213) (lf 99517816152213)) (node (lf 778319) (lf 122606687125542) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 6789203541226405904404) (lf 3326229) (lf 3326229))) (node (node (lf 828746454143238280) (lf 6715299469142098378768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 900819989354315830) (lf 16711688377) (lf 16711688377)) (node (lf 13282160193960349040712) (lf 134153237332036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211591) (lf 8560136017098110894116) (lf 3211591) (lf 3211591))) (node (node (lf 10773348927598900822020) (lf 1080947480969052184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559201) (lf 1117010363385856086) (lf 12953559201) (lf 12953559201)) (node (lf 16309182643) (lf 765686710691774472) (lf 16309182643) (lf 16309182643)) (node (lf 3506557) (lf 8560118010396182773810) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1098976173398786098) (lf 1597573)) (node (lf 1908903) (lf 9150395792063801491480) (lf 1908903) (lf 1908903)) (node (lf 47834057990151) (lf 105012487356424) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121147479) (lf 891787497708224520) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 837765199141748782) (lf 5033271307) (lf 5033271307)) (node (lf 32439150206995) (lf 864791188308672540) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007251) (lf 828743699524943892) (lf 2007251) (lf 2007251)) (node (lf 2023615) (lf 103358656905228) (lf 2023615) (lf 2023615))) (node (node (lf 83417800140907063963435012) (lf 1117002669690388552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892547) (lf 1004403883919212594) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 891794094777991188) (lf 3309863) (lf 3309863))) (node (node (lf 10478020867438799912972) (lf 7084360451406527102992) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227823600260169882) (lf 1116994970223116346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137454927306922) (lf 1099005865245966440) (lf 137454927306922) (lf 137454927306922)) (node (lf 3391835) (lf 6789167522324991524902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 783715955561054232) (lf 1044938474622844988) (lf 2483134469)) (node (lf 3959808043) (lf 7379562404179991855128) (lf 3959808043) (lf 3959808043)) (node (lf 57729259987013) (lf 105012487815176) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147497) (lf 945837291111350284) (lf 8121147497) (lf 8121147497))) (node (node (lf 5301739535) (lf 927848737702264884) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286643) (lf 927851479636181020) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 860285396368900132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018049) (lf 1044950569250865164) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838921751) (lf 1117010368419266646) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 900818887963639860) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 1004418177973239864) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 8855301925681393827856) (lf 1237135) (lf 1237135)) (node (lf 8389140541) (lf 105561438552128) (lf 8389140541) (lf 8389140541)) (node (lf 16040714415) (lf 6051198663690790535176) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 945847188461338662) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 1080971123154092056) (lf 108858899480644) (lf 4765048839)) (node (lf 4093992973) (lf 9150512885654113337368) (lf 4093992973) (lf 4093992973)) (node (lf 12175328519692063694914) (lf 122606552645644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153058410180968632) (lf 801731996492808204) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1224988445433233416) (lf 107214598307894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661720085) (lf 1117024657037197340) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549291054145536024) (lf 122606553235492) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3326217) (lf 9002749779680795328532) (lf 3326217) (lf 3326217))) (node (node (lf 1677893641) (lf 136352529055840) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 9150666023434607001652) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638257831) (lf 1098983325056270396) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 8560090981101837107236) (lf 3440961) (lf 3440961))) (node (node (lf 12953329817) (lf 1080943082923098128) (lf 12953329817) (lf 12953329817)) (node (lf 1581247) (lf 9150666034429723279432) (lf 1581247) (lf 1581247)) (node (lf 7986896979) (lf 738665110645800968) (lf 7986896979) (lf 7986896979)) (node (lf 3252619) (lf 93465736675370) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 109964249595932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 810743593928343580) (lf 11745452175) (lf 11745452175)) (node (lf 13893181585) (lf 122609640030220) (lf 13893181585) (lf 13893181585)) (node (lf 1056879) (lf 1098971775351734284) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 107215269347392) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 7896107279136445759534) (lf 103916265447573) (lf 103916265447573)) (node (lf 843877) (lf 945860936248999974) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 7748434233061047418900) (lf 3473693) (lf 3473693))) (node (node (lf 1946378259) (lf 684626314640162832) (lf 1946378259) (lf 1946378259)) (node (lf 1531963) (lf 963870384137617462) (lf 1531963) (lf 1531963)) (node (lf 16712016103) (lf 1044943978019749958) (lf 16712016103) (lf 16712016103)) (node (lf 3162443) (lf 945846087204765732) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 6862972505321892069400) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 9150666042126304673878) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727597867061) (lf 7748434226463977652232) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408255) (lf 8560136024794692288562) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 963877532305375248) (lf 9002857885863061717048) (lf 1204363)) (node (lf 1515685) (lf 7600878297068635340824) (lf 1515685) (lf 1515685)) (node (lf 98531217821732469624815622) (lf 860277697908342792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712130803) (lf 8560181037701221892104) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033517067) (lf 927848737299611694) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 864793387331960860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16376283284) (lf 122605479165972) (lf 16376283284) (lf 16376283284)) (node (lf 2105473) (lf 103361341259788) (lf 2105473) (lf 2105473))) (node (node (lf 10182836931262867980292) (lf 963883583041880142) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 8855256909476329340980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 1004411580500721714) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 8560181044298291658772) (lf 3457325) (lf 3457325))) (node (node (lf 221199) (lf 9150395787665754980368) (lf 221199) (lf 221199)) (node (lf 35738222026781) (lf 8855337980866691924032) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584194661) (lf 134155384815724) (lf 7584194661) (lf 7584194661)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 819744752580083736) (lf 7748524327043827548220) (lf 4630814725)) (node (lf 102816082649227) (lf 8855301930079440338968) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259986953) (lf 1004418174752014344) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121131065) (lf 747687700647411724) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301985295) (lf 98966986031156) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834789) (lf 1080973869248479260) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 860290893927120932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1099005860212703244) (lf 3187075) (lf 3187075))) (node (node (lf 14429659287) (lf 13087015002) (lf 14429659287) (lf 14429659287)) (node (lf 35737953542169) (lf 7896134304032744914996) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443547813) (lf 122607895412792) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 6936741473815424745508) (lf 3178809) (lf 3178809))) (node (node (lf 1318945) (lf 900799096351686672) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 7896134315027861192776) (lf 68723570810909) (lf 68723570810909)) (node (lf 70926084186217) (lf 666607516205088776) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375473) (lf 9002812842170206535722) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355786375) (lf 89620399226904) (lf 1044943972449714246) (lf 13355786375)) (node (lf 7315365925) (lf 8855401009271242670104) (lf 7315365925) (lf 7315365925)) (node (lf 1695823) (lf 105015708942348) (lf 1695823) (lf 1695823)) (node (lf 8255332443) (lf 891803990382395404) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956873) (lf 107214598537270) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 7084360467899201519662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072629275) (lf 1004396186532397094) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 747678909252026388) (lf 3457297) (lf 3457297))) (node (node (lf 84122774184073) (lf 1117024662070427760) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 7600923349557583544374) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577781927) (lf 14965882948) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 828752495953510436) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1116971880747565072) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9150548944137946316878) (lf 1581121) (lf 1581121)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 945849387484594218) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432583) (lf 13086965788) (lf 84122371432583) (lf 84122371432583)) (node (lf 1581231) (lf 95663954444316) (lf 1581231) (lf 1581231)) (node (lf 131955221397648) (lf 12818677772) (lf 131955221397648) (lf 131955221397648)) (node (lf 909375) (lf 891810587452260364) (lf 909375) (lf 909375))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9150485876150976970798) (lf 103915996881045) (lf 103915996881045)) (node (lf 843843) (lf 105014501408806) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 6936804515414115024916) (lf 3408159) (lf 3408159))) (node (node (lf 6107127827) (lf 810727101253779472) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 9150666024534118629430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803273) (lf 127558314950730) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 891802891139465252) (lf 3359055) (lf 3359055))) (node (node (lf 10847144912192639614982) (lf 7895990173451506008088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 136347495694426) (lf 614467) (lf 614467)) (node (lf 13724936103172250681396) (lf 6936804508817045258248) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 89619861889040) (lf 945853783786160178) (lf 89619861889040) (lf 89619861889040)))))) (node (node (node (node (node (lf 286725) (lf 107212047613968) (lf 8560181060790966075442) (lf 286725)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459205866317692932) (lf 1117024657305698416) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16443662517) (lf 828737105475076104) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268844169) (lf 136350381572124) (lf 10268844169) (lf 10268844169)) (node (lf 1974465) (lf 864790088797028380) (lf 1974465) (lf 1974465)) (node (lf 12470404365078690807826) (lf 134155384815628) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105567) (lf 846777889042399244) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 963880277192015907) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9150548926545760272430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1892581) (lf 105014769516586) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9002839851673342902292) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 79173158928400) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393259) (lf 900822186498523194) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315742795) (lf 1044957723190165586) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 945846087204814884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 8560181064089500958776) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 819738703387082776) (lf 15637717129) (lf 15637717129)) (node (lf 8486466157489772093634) (lf 860285394489851912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577880247) (lf 747678904554258444) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559941) (lf 107214061436974) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 900825483422728220) (lf 133603213631667) (lf 133603213631667)) (node (lf 7986667591) (lf 1044957719029415956) (lf 7986667591) (lf 7986667591)) (node (lf 8658034801) (lf 7248314380) (lf 8658034801) (lf 8658034801))) (node (node (lf 99516071190661) (lf 1080977173353726030) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 122607492759602) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 6272640672762163413028) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 819734303461523472) (lf 1319055) (lf 1319055)) (node (lf 4094124061) (lf 9150512907644345892928) (lf 4094124061) (lf 4094124061)) (node (lf 7584211023) (lf 828737101985054728) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 7305757421183091310630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 8560235109484052758588) (lf 1105927)) (node (lf 1053944579064422562) (lf 900803494398197784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15638012103) (lf 1098983321566609416) (lf 15638012103) (lf 15638012103)) (node (lf 141303956283625) (lf 90164517175308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892968591) (lf 107214464319540) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 1080981565829988380) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839069209) (lf 1004411579561197604) (lf 5839069209) (lf 5839069209)) (node (lf 3326211) (lf 6789140490831622602772) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 13087244378) (lf 14429905047) (lf 14429905047)) (node (lf 11511308765289750364184) (lf 8855401024664405458996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7449927751) (lf 891816085010505788) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 765702103854563364) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 927820694518611984) (lf 2214797329) (lf 2214797329)) (node (lf 12886450362) (lf 9150548940839411433544) (lf 12886450362) (lf 12886450362)) (node (lf 1657395039200706664) (lf 6125057697579801018376) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3506545) (lf 8560118005998136262698) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13356032135) (lf 107214463729692) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265865924620) (lf 83571205947416) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12322920488879339913230) (lf 6375899148) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329366077) (lf 828755793682972684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1543675923) (lf 1080966176089964602) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 7084369475098456277038) (lf 103915996995749) (lf 103915996995749)) (node (lf 794719) (lf 860290894061338662) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 7305676346494193844244) (lf 3195157) (lf 3195157))) (node (node (lf 6789122479188201341064) (lf 684626310076760080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 7896107283534492270646) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642313) (lf 12818677828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 9002839860469435924516) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 900803493189877784) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601568) (lf 9150666037728258162766) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880243) (lf 765686708007419912) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 828760192534904882) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 9002956961756329164850) (lf 1138821)) (node (lf 15637733541) (lf 7896017195049270280216) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 122606687084582) (lf 1630279) (lf 1630279)) (node (lf 1117027414004498612) (lf 8560136001704948105224) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7379382255801213173892) (lf 810743601377476654) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 1080962874132037660) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1004393986301149204) (lf 14430134419) (lf 14430134419)) (node (lf 2056415) (lf 1044936275599491084) (lf 2056415) (lf 2056415))) (node (node (lf 29139004465171) (lf 109962102308936) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1116988373153349678) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 1044940128319766570) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 8560136008302017871892) (lf 3326245) (lf 3326245))) (node (node (lf 10478020867438799962132) (lf 783705506442493968) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227824150620029098) (lf 9150548933142830039098) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 1099000918718709842) (lf 7181262891) (lf 7181262891)) (node (lf 3293529) (lf 9003056033251550101540) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2483101701) (lf 107212048400400) (lf 1098979471933669432) (lf 2483101701)) (node (lf 15637880969) (lf 837753100017549336) (lf 15637880969) (lf 15637880969)) (node (lf 8486466157489704943750) (lf 1004403881100640264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150697582724241866934) (lf 846758097832804364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 95668451377198) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1080969471201902620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164807) (lf 860278799299035172) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657969217) (lf 108858899480588) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 117658683703382) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 864790092823658548) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 122607895085112) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 747687702660694052) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 7600923328666862616592) (lf 1269903) (lf 1269903)) (node (lf 35738221977629) (lf 1116998268757950528) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943791) (lf 1044909887320064008) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 891803990382641190) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 107212584992792) (lf 9003056046445689634876) (lf 2617368583)) (node (lf 4093992997) (lf 900803496679899160) (lf 4093992997) (lf 4093992997)) (node (lf 127556839325832) (lf 81370235961356) (lf 127556839325832) (lf 127556839325832)) (node (lf 1153058410315284664) (lf 90167201529868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143082815497) (lf 963870386754863158) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 131948912312348) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967193) (lf 1044940127917113380) (lf 8120967193) (lf 8120967193)) (node (lf 3211529) (lf 7748371182666264117268) (lf 3211529) (lf 3211529))) (node (node (lf 1677910025) (lf 131954482479200) (lf 1677910025) (lf 1677910025)) (node (lf 12416639157) (lf 1080962874132398132) (lf 12416639157) (lf 12416639157)) (node (lf 16040927463) (lf 1044957721713770556) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 801730898189238308) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 9150548910053085855760) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 1080973869248675912) (lf 516155) (lf 516155)) (node (lf 1990771) (lf 6936714436824497684488) (lf 1990771) (lf 1990771)) (node (lf 3277173) (lf 891806189405896746) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40133852274697) (lf 105564055535644) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 9150666008041444212760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974479) (lf 14965882892) (lf 1974479) (lf 1974479)) (node (lf 14020088513050675347516) (lf 945849385739436044) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5570224147) (lf 927847087293972544) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573477) (lf 864786792409727022) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 6936777493816350752788) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635278472) (lf 6862873421732043227152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184537) (lf 9150512902146787754038) (lf 136902151184537) (lf 136902151184537)) (node (lf 13282196222757368004680) (lf 134148203995204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260743) (lf 846766897147379748) (lf 3260743) (lf 3260743))) (node (node (lf 12148056197) (lf 1116976278524887064) (lf 12148056197) (lf 12148056197)) (node (lf 17248559293) (lf 1080981565830070358) (lf 17248559293) (lf 17248559293)) (node (lf 9224480056519836713138) (lf 6789203534629336137736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539325) (lf 828760195219259442) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 846777889579302968) (lf 1138823)) (node (lf 12416508041) (lf 810731504132325400) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768226848834) (lf 122604673400840) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121147447) (lf 1044909887320522760) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885804043) (lf 864786796906020910) (lf 2885804043) (lf 2885804043)) (node (lf 63225878437907) (lf 900819985864507420) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728661) (lf 1004403881905946644) (lf 1728661) (lf 1728661)) (node (lf 1958111) (lf 891816085010481164) (lf 1958111) (lf 1958111))) (node (node (lf 10182728842672787832836) (lf 1117002671837872200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 7379517383576880857140) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 1004406082942500914) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1044916484390289428) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 7896017190651223769104) (lf 270363) (lf 270363)) (node (lf 1548349) (lf 1116994970491748410) (lf 1548349) (lf 1548349)) (node (lf 7584194667) (lf 1099005860212703327) (lf 7584194667) (lf 7584194667)) (node (lf 3440987) (lf 765703203366191142) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 878297595049787416) (lf 103361341325372) (lf 4630618117)) (node (lf 3154468875) (lf 7600923333064909127704) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 122604673859592) (lf 40136939708425) (lf 40136939708425)) (node (lf 8658034805) (lf 1044916484389896204) (lf 8658034805) (lf 8658034805))) (node (node (lf 5301723147) (lf 963877534721294388) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579237) (lf 963880277192015900) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 1004400584444756004) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248952513) (lf 115455969345548) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893331) (lf 117658683932758) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 8855337974269622157364) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 1044940129259290680) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 747687705345048612) (lf 3473719) (lf 3473719))) (node (node (lf 1564823) (lf 9150449830861283524624) (lf 1564823) (lf 1564823)) (node (lf 68723839311901) (lf 9150666030031676768320) (lf 68723839311901) (lf 68723839311901)) (node (lf 8855513644349823500462) (lf 6567707497755597504520) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 1044926380263669798) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79187223900077411688054791) (lf 1116982327987077144) (lf 127550597431364) (lf 79187223900077411688054791)) (node (lf 7315365931) (lf 927825094444171288) (lf 7315365931) (lf 7315365931)) (node (lf 12175256455500754599946) (lf 105014500835340) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056315) (lf 828753594659684364) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784716) (lf 1080971125167358006) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 131949717749788) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248285069336) (lf 1098983323445657636) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221))) (node (node (lf 3825410069) (lf 10939760736) (lf 3825410069) (lf 3825410069)) (node (lf 136902151184567) (lf 1080962874937835572) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 1099000917242314812) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 801730900873592868) (lf 3473729) (lf 3473729))) (node (node (lf 12953329809) (lf 1116971880478933008) (lf 12953329809) (lf 12953329809)) (node (lf 1564859) (lf 1080973870054113352) (lf 1564859) (lf 1564859)) (node (lf 8255332435) (lf 7748371176069194350600) (lf 8255332435) (lf 8255332435)) (node (lf 3277175) (lf 8560181056392919564330) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9740205143286557491204) (lf 113260637044764) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 864786790262095900) (lf 16040452267) (lf 16040452267)) (node (lf 1974473) (lf 127550328659980) (lf 1974473) (lf 1974473)) (node (lf 1007727) (lf 828760191729549324) (lf 1007727) (lf 1007727))) (node (node (lf 82814444134824463330082835) (lf 105564055797824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 900815589026103342) (lf 134702859493557) (lf 134702859493557)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 8560090972305744085012) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 8855121781696298680336) (lf 1946378251) (lf 1946378251)) (node (lf 32439015923739) (lf 1080963973644025910) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257865) (lf 1044957722384859206) (lf 15638257865) (lf 15638257865)) (node (lf 3195211) (lf 1044925280483311652) (lf 3195211) (lf 3195211))) (node (node (lf 56628540203047) (lf 7084333434206809341976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 1080981566635507798) (lf 1597507) (lf 1597507)) (node (lf 68727329300533) (lf 8560090965708674318344) (lf 68727329300533) (lf 68727329300533)) (node (lf 3473791) (lf 846774593728774194) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335435) (lf 89619862077456) (lf 891813885987291192) (lf 1335435)) (node (lf 1351817) (lf 7896026202248525037592) (lf 1351817) (lf 1351817)) (node (lf 118211393167559) (lf 1004392885984198664) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712130791) (lf 891787500258377736) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 963865988708352046) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 900822184887795740) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 1098981670956531724) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931263069331460) (lf 113262784626766) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990819) (lf 1004418177570586674) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 9002902902068126203924) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 810727106085814288) (lf 778267) (lf 778267)) (node (lf 68723839311931) (lf 9150485886046581620800) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389533805) (lf 666607512983797768) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 6936804525309719674918) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 878301993096364056) (lf 8560181066288524214332) (lf 10000343173)) (node (lf 129205167055019) (lf 9150449835259330035736) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047028805) (lf 1044940126038065160) (lf 7047028805) (lf 7047028805)) (node (lf 8658034793) (lf 765702099425329164) (lf 8658034793) (lf 8658034793))) (node (node (lf 9731956875) (lf 107214464090164) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 1117002666804314140) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272585) (lf 1004406082002976804) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 134148204101644) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 131952334995546) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 927840485727911988) (lf 66524816023605) (lf 66524816023605)) (node (lf 134155989721252) (lf 1098983324787834936) (lf 134155989721252) (lf 134155989721252)) (node (lf 3211577) (lf 765702101170208804) (lf 3211577) (lf 3211577))) (node (node (lf 2214830105) (lf 900799096754339856) (lf 2214830105) (lf 2214830105)) (node (lf 8389107741) (lf 927851480844189768) (lf 8389107741) (lf 8389107741)) (node (lf 13577380161132323242088) (lf 7305577260705321746440) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408241) (lf 6936804527508742930474) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208351879) (lf 83571205759000) (lf 127550597431370) (lf 11208351879)) (node (lf 7315169293) (lf 9150548914451132366872) (lf 7315169293) (lf 7315169293)) (node (lf 61028197556295) (lf 122607894986764) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255135803) (lf 945847186716147724) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 864793393975787578) (lf 1187983) (lf 1187983)) (node (lf 103916265447603) (lf 810743596881182766) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765570287405265141786) (lf 860285396503117862) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462613) (lf 131952335093872) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 864791190456238134) (lf 12953526453) (lf 12953526453)) (node (lf 15503777959) (lf 115461539381316) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 7305739405685070168100) (lf 3178821) (lf 3178821))) (node (node (lf 352291) (lf 783709901133414424) (lf 352291) (lf 352291)) (node (lf 70922862567481) (lf 113256140849230) (lf 70922862567481) (lf 70922862567481)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147)) (node (lf 3539321) (lf 9002956957358282653738) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10268778631) (lf 10939531292) (lf 10268778631) (lf 10268778631)) (node (lf 1433745) (lf 1080959575597105180) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 7248535564) (lf 1728595) (lf 1728595)) (node (lf 115457138689183988937637950) (lf 945853783786012684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 1116999922857476160) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 900815591307804718) (lf 134702859460773) (lf 134702859460773)) (node (lf 843811) (lf 122606687453222) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 828743699860488212) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 864770297587531792) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 1116992771468492854) (lf 103916399648939) (lf 103916399648939)) (node (lf 16712081641) (lf 7248535626) (lf 16712081641) (lf 16712081641)) (node (lf 3457359) (lf 7748524313849688014884) (lf 3457359) (lf 3457359))) (node (node (lf 12282355879) (lf 783709904489005080) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 8322285658) (lf 680003) (lf 680003)) (node (lf 13724918087124272316468) (lf 828737102790721544) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 107214463729699) (lf 1044932977064706098) (lf 107214463729699) (lf 107214463729699)))))) (node (node (node (node (node (lf 155655) (lf 783715955024183312) (lf 891810590002561074) (lf 155655)) (node (lf 1368229) (lf 6862999526919656341528) (lf 1368229) (lf 1368229)) (node (lf 11953940559313576148996) (lf 122604673818632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712114405) (lf 9002839845076273135624) (lf 16712114405) (lf 16712114405))) (node (node (lf 110511187435657) (lf 136352529055772) (lf 110511187435657) (lf 110511187435657)) (node (lf 1974417) (lf 900818886352863260) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 860277698713649172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105535) (lf 101159633616908) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 963880282359513160) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 963865986091106350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925349) (lf 122606955561002) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 846758098370002964) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 7084333429808762830864) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 9150485882748046737466) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742763) (lf 122609640243282) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 945846088949710884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 1080971122617221136) (lf 891813888537444408) (lf 1089541)) (node (lf 1515657) (lf 7084387477402337886232) (lf 1515657) (lf 1515657)) (node (lf 7896134315035445444742) (lf 1004400582565707784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781975) (lf 765693303332175884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957189) (lf 1080959579020197934) (lf 1140957189) (lf 1140957189)) (node (lf 6863008549520194945170) (lf 927847081589604380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839052823) (lf 122605479493652) (lf 5839052823) (lf 5839052823)) (node (lf 8658034785) (lf 134148203773964) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268876933) (lf 1117005970372755534) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 864790090944610356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 1099000916571226162) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 6567788577942053109796) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 8389107771) (lf 963875879816708160) (lf 8389107771) (lf 8389107771)) (node (lf 7584210991) (lf 846751500762972168) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 8560136018197622521894) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 927848735823216664) (lf 945859283089244220) (lf 1006706695)) (node (lf 1053937981793255562) (lf 900803494800850968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490512009) (lf 1098953083654496264) (lf 13490512009) (lf 13490512009)) (node (lf 136905641238713) (lf 891802890870751244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 837769590745808950) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 1117010363385823260) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120885273) (lf 122606552956964) (lf 8120885273) (lf 8120885273)) (node (lf 3350935) (lf 6936714443421567451156) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 131948912312355) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511308769138242404376) (lf 963869284625989684) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 7449927719) (lf 1004411581171810364) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 9002776810074652622884) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 9150512881256066826256) (lf 4362346521) (lf 4362346521)) (node (lf 12685099188) (lf 963880279742267464) (lf 12685099188) (lf 12685099188)) (node (lf 1974511) (lf 6272631650169745866760) (lf 1974511) (lf 1974511)) (node (lf 3539313) (lf 828755797172748330) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7305658333200028598407) (lf 100066497314844) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351139265865875468) (lf 1080947480969609240) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 16040714439) (lf 14965833740) (lf 16040714439) (lf 16040714439)) (node (lf 114852675792889672658419772) (lf 846770192460890124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1812111379) (lf 1116999922454822970) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 9150404811357684154414) (lf 103915996995733) (lf 103915996995733)) (node (lf 778331) (lf 1004406082137194534) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 7748398204264028389396) (lf 3277077) (lf 3277077))) (node (node (lf 720660063086346376) (lf 6420151563962208682000) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614280857) (lf 900819987475267638) (lf 136901614280857) (lf 136901614280857)) (node (lf 108807751488355205487820872) (lf 7248535620) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342661) (lf 846766894463025188) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 963853888912588824) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568800) (lf 1117005965608026190) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846315731) (lf 7305676339897124077576) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 7305739413381651562546) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1044932977333436466) (lf 1204357)) (node (lf 1515687) (lf 810731502253277208) (lf 1515687) (lf 1515687)) (node (lf 47834058006599) (lf 122609640030271) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023543) (lf 846751503984590856) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 878300895061114926) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 1116991671687872540) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1004396185324437524) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023663) (lf 101162317971468) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 109964249792584) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 95665833902126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 105014769844266) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 846758101054357524) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962124) (lf 9150368766067990708240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150620029082) (lf 102261024571450) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943787) (lf 127556167499880) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 1098968476817391652) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 89620398440472) (lf 891816085010546748) (lf 4630585349)) (node (lf 1044936279761125512) (lf 9150422813661565763608) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 860290892048072712) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 81368424022028) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 837768497676632116) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 1116998268757737500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 1004393987374891044) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 1098987168514752524) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691192343) (lf 117660831187030) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 7600959377255090946100) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 1004411580903374904) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 7896071233846752313360) (lf 1564827) (lf 1564827)) (node (lf 68723839311925) (lf 1080969471202164800) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911055) (lf 74774038544392) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 91266713419814) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764852231) (lf 107212585041944) (lf 1098981670956924988) (lf 4764852231)) (node (lf 2885984269) (lf 7896134288639582126104) (lf 2885984269) (lf 2885984269)) (node (lf 58829979639883) (lf 122605478772748) (lf 58829979639883) (lf 58829979639883)) (node (lf 1121531563521933496) (lf 1098968476816801804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10035172900632860393480) (lf 963877534855512118) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 136347495694364) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120770585) (lf 1044957720103157796) (lf 8120770585) (lf 8120770585)) (node (lf 3260681) (lf 8560027921910960783380) (lf 3260681) (lf 3260681))) (node (node (lf 2214797333) (lf 136347495694371) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 1116991671688233012) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577798375) (lf 105015977803836) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 7305712384087305895972) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 963849493416689680) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 1117002666804510792) (lf 516151) (lf 516151)) (node (lf 7852679251) (lf 738665110243147784) (lf 7852679251) (lf 7852679251)) (node (lf 3309941) (lf 945849385739649066) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9739988966106397196292) (lf 107215269134364) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 1080947481775046680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695889) (lf 115461539381260) (lf 1695889) (lf 1695889)) (node (lf 14020102025498824900668) (lf 1044928579017981964) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3422773267) (lf 927848738507571264) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573461) (lf 9150449847353957941294) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 801722102096216084) (lf 3391773) (lf 3391773))) (node (node (lf 828750302635262088) (lf 7084234350616960499728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 963870382258569270) (lf 16711622809) (lf 16711622809)) (node (lf 13282196226605860044872) (lf 134155384815684) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293511) (lf 9002857874867945439268) (lf 3293511) (lf 3293511))) (node (node (lf 15369412773) (lf 83571205439512) (lf 15369412773) (lf 15369412773)) (node (lf 17248559289) (lf 1117010363385905238) (lf 17248559289) (lf 17248559289)) (node (lf 2007157) (lf 801715505026449416) (lf 2007157) (lf 2007157)) (node (lf 3359103) (lf 9002839868166017318962) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 8560136028093227171896) (lf 1204359)) (node (lf 15637880999) (lf 7084369463003828371480) (lf 15637880999) (lf 15637880999)) (node (lf 98530627489893313900199942) (lf 860268901815189512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986667575) (lf 74774039003144) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033287691) (lf 878307492130979886) (lf 5033287691) (lf 5033287691)) (node (lf 92484965266054652776169490) (lf 100062001020956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443400341) (lf 1004406080929234964) (lf 16443400341) (lf 16443400341)) (node (lf 1958079) (lf 945859281344233484) (lf 1958079) (lf 1958079))) (node (node (lf 10182836931263069331474) (lf 109962102538312) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 7896026217641687826484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 105015306387506) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 81371108769812) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 810727104206766096) (lf 270351) (lf 270351)) (node (lf 35738222026805) (lf 7896107289032050409536) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389501035) (lf 1099005867393450088) (lf 8389501035) (lf 8389501035)) (node (lf 3490139) (lf 6789203551122010554406) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 810737553325326360) (lf 1098981670956597308) (lf 2483200005)) (node (lf 7181033515) (lf 7896071238244798824472) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 891817738707189768) (lf 7047028807) (lf 7047028807)) (node (lf 8121131113) (lf 81371108376588) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154239495) (lf 98966985982004) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579221) (lf 109957203165212) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 860288694903832612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303889133760) (lf 1098993765584617484) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10268893319) (lf 117660831416406) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 9150485879449511854132) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 1044957721445335096) (lf 16443580645) (lf 16443580645)) (node (lf 3506487) (lf 6567806592340562624548) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 864770301614358544) (lf 1826967) (lf 1826967)) (node (lf 4094074909) (lf 1080969472007602240) (lf 4094074909) (lf 4094074909)) (node (lf 1974385) (lf 6789068426640514777096) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 1098969576329019430) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597689991) (lf 1116999920173121560) (lf 1099005860212703300) (lf 9597689991)) (node (lf 7315218445) (lf 963853889181499416) (lf 7315218445) (lf 7315218445)) (node (lf 12175328513094792527882) (lf 122606686879756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389615707) (lf 846767993437601804) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784712) (lf 1116999922186387510) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 136347764326428) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248956157976) (lf 1098968476817285156) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3375377) (lf 6936723450620822208532) (lf 3375377) (lf 3375377))) (node (node (lf 2214797321) (lf 13087244384) (lf 2214797321) (lf 2214797321)) (node (lf 12416639129) (lf 9150422830154240180278) (lf 12416639129) (lf 12416639129)) (node (lf 16040911015) (lf 122608834625604) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 9002812838871671652388) (lf 3506497) (lf 3506497))) (node (node (lf 105563922038928) (lf 79173159485456) (lf 105563922038928) (lf 105563922038928)) (node (lf 1564855) (lf 1117002667073142856) (lf 1564855) (lf 1564855)) (node (lf 8255332403) (lf 8560027915313891016712) (lf 8255332403) (lf 8255332403)) (node (lf 3408249) (lf 891806191956049962) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205143287027277830) (lf 113262784528412) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96218744414351) (lf 900815587817930780) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646737) (lf 127556167467020) (lf 1646737) (lf 1646737)) (node (lf 1007679) (lf 846774590507466764) (lf 1007679) (lf 1007679))) (node (node (lf 10134659219) (lf 107215269396544) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 900815589428756526) (lf 101716973625493) (lf 101716973625493)) (node (lf 942181) (lf 1044940128051331110) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 801722104780570644) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 1116992771199860790) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16712016101) (lf 122608834936902) (lf 16712016101) (lf 16712016101)) (node (lf 3260747) (lf 90167201792036) (lf 3260747) (lf 3260747))) (node (node (lf 10846928735012479320070) (lf 7379481339386699038744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 1117010363654537302) (lf 565315) (lf 565315)) (node (lf 13724936103172250681444) (lf 801715507710803976) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506559) (lf 9002857882564526833714) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 107212048121872) (lf 1044936275599589432) (lf 1597579)) (node (lf 1908901) (lf 819738701508034584) (lf 1908901) (lf 1908901)) (node (lf 127008023060679) (lf 860278797419986952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130775) (lf 1044909887589253128) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 963877534318641198) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 102261024309276) (lf 100617462112403) (lf 100617462112403)) (node (lf 5839151175) (lf 122605479215124) (lf 5839151175) (lf 5839151175)) (node (lf 8658067569) (lf 108856349327372) (lf 8658067569) (lf 8658067569))) (node (node (lf 99516071190675) (lf 113260637192270) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 7379535397975390371892) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 1044940128856637490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 1044916484659019796) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094124085) (lf 900825486912454720) (lf 4094124085) (lf 4094124085)) (node (lf 8389501029) (lf 738665108095467528) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 828753595465138214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 864780748853870616) (lf 891816087560699964) (lf 11074084997)) (node (lf 129204361715851) (lf 864774699660869656) (lf 129204361715851) (lf 129204361715851)) (node (lf 4899512329) (lf 1044957718224109576) (lf 4899512329) (lf 4899512329)) (node (lf 8121032761) (lf 801730896981164044) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731956871) (lf 1080962877555081268) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 109959484866588) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967255) (lf 105014366863396) (lf 8120967255) (lf 8120967255)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 131954482479194) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 9150512901047276126260) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892455) (lf 1099000916973879352) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 7305676355290286866468) (lf 3277113) (lf 3277113))) (node (node (lf 2214830097) (lf 8855337954478412857360) (lf 2214830097) (lf 2214830097)) (node (lf 106115557187765) (lf 963880277460566088) (lf 106115557187765) (lf 106115557187765)) (node (lf 1657386792662171752) (lf 8559955857719852957704) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3441009) (lf 828755794488393770) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13355835527) (lf 107212585271320) (lf 1099005860212736104) (lf 13355835527)) (node (lf 7315365901) (lf 963853891463200792) (lf 7315365901) (lf 7315365901)) (node (lf 43435743043599) (lf 105015977410572) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315707) (lf 1044926379994693644) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187977) (lf 927843788759089210) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 9150395804158429397038) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844703002650) (lf 1004400584578973734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522833) (lf 6789167512429386874900) (lf 3522833) (lf 3522833))) (node (node (lf 88520954912905) (lf 131954482577520) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 8855301946572114755638) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076870068535266164902) (lf 122609640030276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 7748461263454904713252) (lf 3195205) (lf 3195205))) (node (node (lf 417827) (lf 819738698689249304) (lf 417827) (lf 417827)) (node (lf 11806208975238779568160) (lf 1080977167783559246) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443662547) (lf 6936723444023752441864) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 1044928579286925354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490004103) (lf 13087014940) (lf 13490004103) (lf 13490004103)) (node (lf 1974447) (lf 1116988373152940060) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 14966161420) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105595) (lf 1044932977064558604) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 105564056027200) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 927837187193028654) (lf 134702859460757) (lf 134702859460757)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 828743700263141396) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 900799095143366672) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 7379562422871689527354) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712016073) (lf 134148203995210) (lf 16712016073) (lf 16712016073)) (node (lf 3490127) (lf 8560181053094384680996) (lf 3490127) (lf 3490127))) (node (node (lf 11745419399) (lf 8855220865286147522584) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 1117024657037197408) (lf 1630403) (lf 1630403)) (node (lf 13724936101522781798452) (lf 7305739390291907379208) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 13087014947) (lf 97863783186482) (lf 13087014947) (lf 13087014947)))))))
set_option maxRecDepth 524288 in
private def p29461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e940cf40558f4a015237ac7a50de91dfe3d2877e8e9b1e943cb46dd8f4a1b72004c74d00111c363a6870c8dab1d3436a46d38e9a1b4a361c79b0d851e363cd878c8f831f0c3e0477d8f861df2391c7c30e451c6e3e1871a8e5b1f6c39640f58fce03d23dcc7e70fc91e4e3f387928e8f1f9c3a3472b8fce1caa38cc7e70e311bfe3f886fe8d8b1fc436247918fe21e423c3c7f10f0d1dee3f8877a8e8b1fc43a2472f8fe21cba30cc7b90c311eae3dc87cc8f171ee43c5473f8f721cfa3c4c7e10f111cf63f0873c8a071f7c28146b98fbe1ae23c0c7df0f0119f63fa867c8f531fe433e47038fe619f2380c7f70cf91bfe3f7867c8c331f5430c45038f52140a37ec7ab0a05067e380819e8df31bfc0cf46e18e06067a364c6fd033d1b1637c819e81eb1b8407a40558d920152004c6c500111b0e36180088d7b1af400446b98d7200221bbc3cd06ed0de61e6837886f70f341bd44df89ce137a255c4e909551196275846488ab0fec22a445987f61162229c3fb08a512261fe8488a243079489050f189da43c289bc1cd21bd43562f590d4a15f0fdc85750bb87f242ea13cc3d904f111a6277846884870794121424783ca091a122c1e5048941c60f39070864b0f5c192432987ae0ca2195c3d706550e4e1ea8392871b0f541c6438b87aa0e2a102c1e3040909260f28248a0df027483742a783ce0a9a155c1e705551246200849088570ffc21544bb89da12ea25cc4ed097112de27684b686470f5c191432787ae0c9a157c1e7055d0aa60f382a8855b079c156424b83ca092a216c3ff085910a61ff8428884b0ffc212442787fe109a259c4ed096512d627684b487e70f4c1f9511d87fe447288dc35b223542b627690aca183079c86050b387ae42ca89ac5370c1944ce0cd8188a26339547d082571f251bee37d819ea25f00e4204512d81d6443a895c5110c191cce3ed8732a24b44942fe51298072449e2fe8409224b1d943e7512381d2443a890c273013a091a88fc6e90f9d4476032855d0859030e06180c1004910261fb8408a2370f5c3108139064d44660bb818ca22f070c3d3818d0def1d6c37b418b831a097c0c5511583a20592863c0a9218e062a889c3d702720c8a3ecc7db0fb144461388244a21f0fdc01c811921d21022886c40109352e065c08aaf07322a821c7c3d5071d156e0d481b702c9155e2ad85570d310a660ef829897030e941d88b80a2171504025856d00ea1ece3d986d18f361b42884c1d102d942762e1871da13a1c72883c0b104dd0e461ea8390a20b1a742f9866883e3078429d82ed03e1440e293856c8b6316c42d6851ea203127c26a50ffa0d6113287ec9d501522b3a87dc4cf178143e626384c1098a2f3a58ec9ed015225da589c15902a638aa50bc4410a4e1022509ca17142643e45898341163943e619a83391655284e50b8a13140a0cdc50450f7808204aa87ac6890cfe1942879c69f0cd143c609d84b6a1df00d4205c52d08151d963cd8764a1db06840d5816ca1d714ec30646e98f361ba2874c7670dd71d3437546638a1e144433150e78b4e0f44058826ca1cb1f943f387bc87cb1a841e581cf07660f92871c5a70b3a1702870c6a307c5437e27286ab09e1437639386e2a1b70ffc27784ed085943660ac81531df9435e0a981188e4f1f7c393416f82de14cc297905882df3ddc2958f7882d705ac0d1816ea1ab041c2484317879e0c5a203c02f080e01c4869c6bf0ebd43460178406a19f1fc438e50cd8f3e1bbe3f386eea197074c864c13b02d9431e0cd80d4a18b13940e790c509e21d5c3d1c7a50f4543160e783e6a18704e40e9835302d943062f58107055542fe16280e9023542f629481eaa177152c029841a8f5f01cc366c7070d7f1f8436646538eba102207cc75f0d7e1ebc07c464f8ca61a04327440387ee100a85cc3f708151f4e0e981688f6f1f4c3db50b78cca17fa85ac1d307811b0636087cd0bfd42ce3158145064d1dce3b987df0eb942c60af815b037142be2988039081542b63158145096d42ae38486e78f721b9a854c19f0f261f9c37d50a78c86191434c50a581ee06e40ae812a81f313e42b640f781f203dc0dc50a38e4e1f7c3e450978ada1c3e84b870ea0d313bc2d984688e2b079c17790688d8f1b1c38a50a18e261dbe3cd876ea13f19f42e187ef213b1fc43dd509b8fbe1dca84cc3010ed314ec84246bb8d761da284bc7df0f591c5e3ef8716a12b04ec0dc47438d8e1d0a3c2c6c10f09424e2a08418a12315b4847c6bf0f5d42362b684f90bed1dae35f876aa11700bc016908980523912843c7df0e1d1cee38787df0e7542160f081f0a107150c2b6508181b241fe3d086db8f861b6a83ec13f0286009283dc141027a009283cc137026a009283bc0b101ad41d63a287f10fc541ce1e583e4a0e30b8407d82aa96c302a40674a17a0e22d8419f8333142d2d868388b61066228f2838c33d065e0cec511506f83c609dc121506b885611ac216506981f617841555067a0d241ac833506d9cee390c1618e9ca0d741ac7b782b51fed41a683482cb05660b1c7ab506b85720b3c7a55067a0ce41a683482bf05aa3d22834cf6505763fba833cf591fc60b0c80d506580ba01840dc440587ee1012831d06320ca00a40168e22a0cb418c6d980331b39418e0158031006e367a830c1cf07c5) (ReplayFast.packedGroup 6 0x1a4c32652458f5617f291ec3d507ae0f4c15482a723be17840718c8b19fe0b6401b853303d61c2c38486e90f56046491e81490c5e0dc45098ce0a48717f43d58708a48333ec12e8c54a47f17442fe523d87aa0f5c15485cd0bc217f467f523b87aa0f5c07180e9054e337291cc367246f04a40b452358b4e1702919c3af0fb545ce3568b1f839645ca2f4ca8716720ea458f44bb891e12ea2f2c5e90bc948c632c866a88c702ec231522f8276059a883c6570d42070c56f83bb220d48b60168533059e48ae03a86cd03d548a6024802f00ea434c2025227817a02fc0125159a2b20f9a912c1770cb20de2547c1cd151d488e1de82332331488629a8408a43f13342608bf6a43b16942e0521b8c2a0ce432052198992133425f84b314850c6619c812f0c2a0c6290bd217205618ec82f52178c6e18fc81650fba1f629a452384c314b143ee87c90fb17dd4836082920ca42b132c26489ec820b132c08252138b4a1bfa337c59d0cdd48460a284baa41f195c885520da4162f142668a42a41712fc2608a4a820b132425e8a5c8203041408081b8a41312fc4f3520794e212fc52f4b918cb2195c5c85205838e0ebc351833b07c546463518657232145560e7874f22a9477609991dca4070bac8d652018b0208ba8e4d1c9081147fe0e79154a3fb0cbc4d3465d8cba0dea8fdc0b3037e47e656f91f7a0fe03528fac121024e00928f9d1bd01a947c602481faa3df164412451ed821e06f40c651eb83862b7a8f4c6570cd5479e16882c5062d47468e8818ca3cb00f404651e3816245143f851e18efa1e828efc0fb054d473e0a284b8a20f441c334510b8d42442a1bdc23321ce473c1bd51dd8c2e0c5a8edc79d09e14316862816d02d6049c83c50c580fa020483c90c4a3b302348ebc0170255475634f81bf0b3a4236054908ca3a745b40c751d18dea1d228e7c7470e3d47368b7818ca29716748a551cb8092150c85e51c98ada471e847875ea17f00f485f8024a38b0ec45a751c38ab210aa8e0c74d02f2195c0cf84a309bd46fe377818ea34704e40b45139a2721fc28cbc2310721462e3c9879e969f41cc59bc18f16571bd43ab4a8f816603524cdd18708110a264cd8b37169e0a2459581cf169e468c5474b3f82ee2cfa8a4c71d0b812d4e8a485c0966f2d3c59b81cf237e2caa59bcb37169d2cfe1d49196966f266c2378b3f166e02ec8c54b3796a6266c23b8b3708de2cfc8e08a8f237e2cac1d89154a383169435587570eaa1dfc3e08465086e170a8dfc283133546f636d86f8a377433c8d851b98d5646de0e691b5a26e46be2d380b10f3a1e8486786db0f82439c8d780d4a367188c34c44638b52118a2f2c5e50d3146c62d4826ca35f095c2e051ad808242128d5c56d2353423c38351a78cc20e428d2c0b10b4e42328b2c3b522c9468e1d890d0a33b02c406a499b93362a3a56fc6a109e1266e4cd8b4f15be2cac1d8919ca3430ed48bd519f8462439a8cec99b169e06fc8684adf837e0a1413d8b5315be02a48cdc0b101aa1b6c3d09136a33305dc8cbc65906f54656860838ea12b13b484a51938d464646839866b231f1ee43a8518d84660dea8c5c27d15bd46160549184a31307ac8c3c70d0ecd4616058823301aa439c8c1d0cf0dad460605d8464a2ff06fc05480b10b4e1a7c8bec59d211945ee0e090d0a2a7070c054913722a61e840cd86db01a945e609c8326a2ef02cc232843b0b8545d628482aaa2e741cc8ac80d4a2e31f1c2e0516f8dde1bea8b6c6f70fd945ae0c786f301a945a609c8328a217442c2785167a2b241ca8b2c6a320e5033e37980cea2c71694231515b8aba10aa8a9c1c322a5452e34f915b226d171632c87f10b4e08cc3dd90cf0e8a452c13645bf8b8a19cc2df5161838613c28afc1c122b9456e3cf87a10f721f048ad515d8d5a41ca8adc66b0cea17028acc6dd0ead455e0e790d0a2ab1abc8395153a26e43340c751518d721b8c08c50d18d5e43428a7c7c10b851f1e3ac87c6a29b1ae43ae514b83360dea8a4c4f1228f1e8c3e251458dbe035a8a1c5a904dd450606b86df0b851bce36d86f2a27f1e143b1513d8cae137a89dc0b30d8944e6872866aa22306cc0b6510b8cd6441e3dc879ea1c744dc83f80d6a1c30fa41e450d1a1a241ca86bc3e321a31d5c3d184f0a18f1d9437e50c5804a04840b450bf80ae01640dc50bd8d861bf2840d081226d424e0cf8700a11b03542e086df8dbe1f1a835c531224d418605980d696c3041c2f582ac942f19a4295866a8ca714c432947f9837e431a3fbc52521191fd621d910a880f0fdc20347f38056435a3f8c69f21c51fbe1e590c48fcf06fc5b047e5805e285a3f0c1e322211f7e1e891068fb70f2c870440b87ee102a3eac3f721a11f361fc90928f87076485e47a5807242fa14bc1df052d0f9e1e583e684db0f44136423983ba08e2278c4e509e110561fc841488370fe420d4319879e0c620fdc1db03f507e60ed81f883ef076c0fb426f87a209ba22bc3fb08ad07ae0ec81ea8537077c14d479b879641821f1c3cb07c50f861e583e087bf0f2c1ef479787fe41aa3adc0390809121e1fe8486882f0fe420b441987f21062241c3fd090512161fe848489bb139c26e44e189ce1382231c4eb08c51b863ad86e08eb31d6c3ac474b8eb61d2a39cc75b0e711b7e3ad86de833f)) (q (ReplayFast.packedGroup 6 0x7aa664d1650d8a1d3a5a7c1c1169d32a61ea83d30789322e29a9262990303cc2ec848898f7096c63d4c6f861e0d123eec7590fb9025635483e6809b076c04a804d0011316e86e82989897434c03a47d18d8e1d9a16fc7d105be314260fc4450b010b7e1ea83d705be0a9c154800f0a12421216fc2df18b632a41728c7b24f234146458c6318960ac46378cc901d600e462f8c1f19021f3a664c21f1b0531be15886391992173c6374cc98bfa1f3c3b290ae99530b7c158927f24f234143e88ced195234f4664821f1b2642dc10e8c44a16f054485b527f87aa0f5c2f082ed055149e61ea83d705d6477a85bc441221d34163e88d050a4a14c46b0821f197d34163e88ced0a4e341466a821f1b2534161ea83d70bc20aa41768c5099db0a3465f8ced05da35aa3e8c7d10a6a318a640c6e924a11f4664583d507ae1f44631803b1a0a31bc62580eb216e32042f09279055e316c93f800f002e07ac38586e90eca0464204814902a210bc0468c12a16f318c3e88c4b191631bc01d90b6a4ff0f541eb82b1059a0aa42f08d3c9a0b1f44625927f18c634149404cc981c63322940c7290076032416681eb0e161b4467d8c770456304a93fcc6300761f446458c6f1896316c85b9279190142de16c90b6a4f30f541eb85e105c60aa285bc1eb0b9e03ac382870b0e121e0437487ab090e046426385fc99f701240a8806e983f173c85b47d198c60f5c1ea91df056200ec60f8cfb0fa1307e1eb83d523be0b8415892910b9a1c546408c1f18b5498619b834113e135ce2e485809aa7012403a4d0587aa0f5c631803b1a0a477c15892609a1b18e42fe4d059896318c01d8d0524c134260078017195934161ea83d707a60ac416c82d3055217841e18d52986f10ec9464c2387b20f4c14547298e52341493c8729252a30dc1278c229a0b30dc39492951a0a34342948d091ae53416631824f1a09490631f856c9a131ca494a8c371a1a14a492092811a12094493f52798422304a686d27918ee30dc93c8729049e4a5468652a58126115a6b9cc37005a35cc2044c378e52084461b92a5183600a462852a9a55200bc0148c62a55330cc01a8c12986f1ca41038c36a54f15042b54c37986e32fa952c2070e5130de93c8729186e081c6664c378a4e1ca49208211186e10243af908f040e083c6618cb70c7e494a6b9d2790e52490422084351ae54a8e07581189b172d6419c8b9c8497145c1254cc981d60f541eb8c8b055e17846c54cb39966322c66452a18126356294fc2cf03d54a76017840921a601ca94dc6bb25331d742045297805e1d9c3af86d3211e01d419c9102986f10cc2208c36a52b0f541eb83d9223f091488f8242a5274a4c2948527197d4a4e6b0853519994a461ea83d701f60aba38ed2350e3a1f7a947c0e902314a360258074a51718e41445289806e054491552878a2e183292cc14924b146a68d48568933700ec4cd81eaa50b012c0a88074a507005c1024ced87aa0f5c6b58ced1a2d308e1088c22a50300b42a0843b00960f641e987670ebe1b4c84780730ad603242db828aa4ff093c63d527da35215aa93dc5870a0549e61098728a4ef13345f452678a4a0b1493352758f0a1db28d5c52923561f0a939c02d0f8549c626384cd139127364e6897709822752937c5250c6e1fd2936c4eb0176067a935c96b066e25ba934c15300e942ae07482c12155499e2e88ce0a4830f5c1ec923d8aba01941025189806e0b340a890aaa23f143c00a820499ff0ac48c490b899f71c340f54cf7807614d4218840899d3056403a4ce580b610aa04dc09b0b1a1162670c6370bf93376572833913e932b606f808c8e531ca49208cac99170f541eb8c55820e17ac1574c1f8c7617f2503cbb506722d7a394c21b19c2281c0da8687034e1a4c1e98ce505f60bf46458cff0e52087c67b864b0c72087460f816502a228f2394c729043e33da394cc55140e339417d8c8b00620bf467f82e519ba086c67082b10a4a1ca2672cc5519ca097c67d47298ba203a467482990e521c9c37487c902320d042fe4ce9866e0cd4590c119223e17f2503cb2119164974672923d19d232b40da83d5034e0f4c10e821b183e0594670815114120e64503523d87aa0f5c16b82bd19fe3374676c5e105512c8667d8ced19fe0f5c1ea91df19ba0f4c92e8ce5057e19945968a9107362c82676cce9195a01043b44ce9a47a337467482bb24ba3392674cced045233a2932c43f081133a667b852919d2498e01d92618f861c2c3b2925f887a1022541ca8515060e74548525d87aa0f4c1e1525b888615c2855c11921561f0a92cc62f06e1495e21d854124ab012c20d4ced99da33a291dc03719e7046485581ea99db33b40a48535007607ac38586e919e6322c91d8118a4a710cc2a0910299e733b491e8cdd0a6a00ec0f587050f021c2c3b28cf2a49f00ec91052498aa210aa679cce10d0e1a4c6798cff0c9a18ec1444cf3a4920a2424b840919e6130c926c5d901e6121a924c1b5034e05b43438693248f08ac3284ced99c206d41eb869307a6284c9239249249e15fc2b9924d19d214d421f843103d6307c676870b00b610ac37484b724a6125c6455253a47649460aa8118a49f0f5c1e98ce114261a1c3498650a49b0f5c1e9924b962a282c19a8b22a49300ec674524787ae0f4c6708a130d0e) (ReplayFast.packedGroup 6 0x115c32d856d0ad61a942d280b88c2313b4277842f0882109c02d8c1881731d7c847875d210e15b430887010efe119405c80bb03f1304664d80050126149c01a843d08121d7484d845917b716146534b4989da13bc2a18541191a447464e4a658c6e18fc69f4a618902104c35c4a55888201d23dbc4ed09de150c2a087a599d644746ab4799a1221f2a3cac22119811d2e10a844c8ccb13b42778d01223a35e22ffc0fb0559175e29d82fd210911862f080fb05de0ab2026c62f220500fe29d803e800b01340028499194a054c61f8155044e34da01fc03f21091066029854b083104162668bda809b358c026803518f101366cb853121721d8c3d5804d0b9e041423085fd05b20b44667821b1a6d11860028d97009a173c29890b90eba1e0408280eb257104166cb804d0b9e14c485c87630f5600142768ca5020a11842ff863b098e133469b8b4314ca2b0a230c461020911fe02786b888c3365c2f9800509da131c18cc4cd17e104166528d97009a173c082853121721d8c3d5875d0f020fdc0028c110d0a138c34884ef0bee17f46c886650c920c6407180fb090e348409884c103be2f8456780b5037a05e48e64319856200140a490f7199e097463c404d820a365c29890b90ec61eac3ae87270ece001460884ed09c6361420090d51a421edc2e886eb0a620fdc16287a501d217fc2fe81bd02f2175c14d829909be0ea409787950f321ccc3a586e1063201348cc41059b2e14c485c81051b0a365c276840121aa34842e887630f5614c400292070bfa131c93b41059b2e14c485c87630f561d743c080050b9e320424184891a4203ac2308105098e17da230cd97000a1a14348832d0c96130431d8bfa820b32946cb80050d0a1a4469b82e109822d242f9864917f500166bd8005012631e2002c461036e06a40028ca508fe3614082816688ff358c01c8a610ece1bac276840121aa124c6908d4d1b2d041608284ed09de127c6ba8447258900166bd8d910b0a358c530875d2136116429683fb020a12546c2848108fe127c52a8d75000a00bc2818c3f0a7e4ba602d90da94c336446b1852d14c2100a360c6c10ec5298653084311ae9353607482c50231295627784ed020a127c6ba911d19f2076c6bd83fb08c21ae40228049084e022c61f485d8a220aaa42cc3e907891ede24a8ca48ab7360c3b3446190b20414608868509c61a446b18a551b2e1edc32485310cae21742ad86a1097e12f44f68857080605e40e187630f5635342fe83bb240e361424d84a30942042c0c686ed0f221b1437f846109c1481e27690d5092a34841628ca49a9b13b423f85d11b0a4354690455b9ac629546cb85310d221a143248859020a13b4427855b13d229a415884c30c7634dc5328ca50936443c86a92f094cb0bcc1de8d4c94ab358c0828499092632946c2849f1aea29843ad8a550eb9298627684ef085e10fc213805b187d29566bd84ef09da447467c81db01d6358c01c83f718f2024c35c80450092109c2238c3e90bb13bc5304859a5d232946c881051822138c2778a6510b2217452a8a6b13de05e40e192070926358c6c28039081603ac24f84a30eba02d436286f90f3a1df423286738ce613c205ac0b501721ae2903c6850d22192453584ed240d4ba634284ed0d2212645358649240d298652884bf14a51ede53081050d0a1a4432487b6a377182450a4ac989da4b3a554c3e9135f0df41e047b7897e298a2adca6b141e17cc53441059ac613b42ad8a5925d234dc34286910ca2041452e863b1b2e12642498ca51b0a00e4075875b0eba1d9c3c086eb090e04642e682b1059a43ac667455b9ac631e497484ed1b2235ec2d087610ab62fc42ce8bec8ab716141fb90ef0eba426c049845902f248443b386d5006a13b40e187b717ea2b7c054879f13961bbc06f818b0216156a3dbc0930b4a4bb23b0cac90b3a2b122d0c58507ee43bc3ae909b012648443b087b70ece1b54296803509da16dc23c85a104ae097c9799157135e02ac55481cd01660a0456f8a7923761e724d7c1c301522b7c4d7879d0502433c4c591b1817646c2979c4ed158602a44e452f181d23482977c04121314bb696f86ab01564bae0e19147a28e13c2974cd9118f2097c12e8d4d199e0fa417883c8a5cf43a408a52e58f121d7a971c6ad0b4a072c970d14f07cd4b7e3559137228f451c2e152dd8d5a0f828a7d14f0ea94b6e0e786af0cae0ebc91992d9a31e19a296bc4ed0b9a173c63980fd09214b563d587b0a5a70e945c552d1898e2d0a967c40121a94b3616c81eaa59731a488e8c56a5930bec8d652c789da13bc21784410866305463492c580b6109a961c52709da13bc9298c69223a315c2a1856d085e1104213805b18294b061da83a9144d175e2eb86590535456e032915aa57f1ac4328435786ae0ca295ed1c70ad54aee21e8527248149c693889cc99c3149467052b9898e121a95bc05303f137ae1278dea9b6b36d416182c51b6536d66da82d91b914ad612e8ddaa567154421452b18a2e0922957c00708354ab61be8248a55718dc2b352918a8601240fc528186fa0ab2908c0930b0a115a86ec54323e142de2a0843b0ad90c6e18d82aa9b071bac08c4ca98c56484262fc033005a36a2628cc511952317a69ec4cf159d31ee116816898bf31ec62f4d05875217fa676c5350076))) (q (q (ReplayFast.packedGroup 6 0x1f943b386d30882158468d818b18da339c0158153221e0ac4026851122e902ae68d818b01560bb42f0804d9aea449c3d283f70fca1d7c8478d1b031635d489384410172013487540ab8cca346c0c58d75224e158463680ab02a2086c84840ab84120ffc3b487a51aea449c22085611a36062c6368ce7221e0ac416882d72122351c05584ef09da082488e87a507ee35d489387e50eba02e46538aa919b508263d28d75224e11042b08d1b031631b46738cef1b2e1994840910f05a20822840ccef1aea449c2b08d1b031631b40a88209841242426cbc5ef0f4a0fdc6ba91270fca1d9c37584410ac2346c0c58c6d19ce00ac08581b70352059c2268153148e29148878115220e29320c5c4ed09de062a055c4ed09de02aa68dc5611b2e346a3d2c4ed09de1e92673c0eb01d2339c6b885eb1691351e27684ef1a8d365e6ba9127088642046cb9090a10314a41669189000e4a226cbc20f19fa09746cb4d758f6e4662673c4ed01c603ac2488d708f6f111c6ba476989da173c2e88d7121aa2d2227dc0372599115e07592508173158429f85430a8213ec89392e90172313c22b90910f6e339a22bd2e9240d02e62a1854109f6449c05c8cef0ed2082c22b4769859a085484844fd8922126a27dc0b9056215042a1853f09f62d2427e8cef21b6002c84082c5058219943b4845689fb150c2a084fb169213f484880b90ac2082422b82c10586313c673c4990cc913f605c8561056a0adc89444fb888601a405c82b10a82150c29f81b70d0a13b40d4869109de158427d909102da19440ac87b70c7e292c33285e109fa447422644fd836e1a44677832921b6005c15544fb817215042a1908109f6199416c821b08ad13ee84085430a822b246b880eb02a602e429f85e109f60b4c22b802b1b2e061c08a82090dca33bc35f917489f7150c2a08ac91ae242040758153005602e415884fb09fa14fc27684ef2132447486d917519ce011400b86cb1b2e1ae4156809106fa336a840c5410a86158468dc0411b2d2d2627684ef1a351ede05c8561059e0b4489440b98a82150c2b08b490cca1edc84080b9225331b422b40b98c6e13cc27c80b8a10318dc27984f9087a44a25a4d1bd0a82150c279853f09da47346b884970bbe2d243db8491087a038c00b910f21b6054c8408ceea4571afc3725207842a33ba8e6c5410a8613cc3db843d09322d24075910f02a647348934d479a8e447467351cda37a13cc931822108ad46f62b091bd18da115c27992630f6d02e601d80b8a37b150c2a090910c7e1a442b086850ca206dc27681a909de042c0aa816910ae46f407580e91ae2435468dcd1b223a337a8dec1b70352042c0b485410a8642440aa86910ac21a14328863f14d213b452e84bd09e6443c3db4d7189da13bc67a911d1ae146661088ceea2eb13b4277842521b610bc0228074a24f13b42778c39223a308284cc20f19dd424627684ef1a5e44746715081842a30e26cbc4ed09de4b2a6c8d0870d953616024856d0e1e07e222bc4ed09de115a6bdc6bb255d35d627684ef2589358e36987709a9b01249154d3789da348669092d1141d348625f84cd1419313e0208c4e9a0b32849678c9098ff17f496a856898db01040028c4f18fe3414636820918ad31b6291849518e60ff424c8c67190a4b1c96b8c6d0eba100a636c54303b6148c6364d05800a31fc291849518e60ff462e820718ae076c2a18499190a18e496b8c6725861eb4636c5030b0a31b2667c1cd2101329e0ee852324f5329607d82eb22ea480a64fd1c72205320621e91c898f3006c0954bdb81f604aa386c3a11a091b568e384088c2311043ea45a18ec61e2c88040ab9aee447467e4041815600143468685035206c43488bdb0b42354412c8cd30082426410d8d9b1a76192c1f982cb0c720a24175838f170116862d08499000a35a43088c7919a642e43b3870d0daa298469d80050d0a1a446cd864b0c720b3c1444c79800a18446b4821b217234ec3ae8207043a421c67e8c4321ba150c0248c3f88824a5a5edc25d04be095c00285230156168424a81b70d222f6c0209099043630fc6a18d491aaa34a485c85cf0c721d8c3d585fd05620ae48d68d150a12081c07d8329055530fe05580050b42148c12e825f04ae2f6c10d81b709da06a427782fb235a1414285821d02da0f2487b8283050a005c87f847a98230f3c30a86fe97b7001465e8cb1092a332c66084992172336453087630c6e173c65c87ab17b617f22d0c0330b41302627c85fc97b70ac415c83c706fa32d2530c3e905e60f2236ac2b10f85184629485270a4a33049778d6e8b4300d40148cc1043a30d222bc5430a82062e657911d198902e621e91268157327c05c8c9b006a0014293843308121d741fd8b49194e16140c58c911592328401a80050a4e10cc204875d2136024c653858508b213645a487670da61b54908845f07f63024055845714c207640ed8c89040e323222bc035000a149c21984090eba426c908845f0d7613b4271841b0b42012c0288761037e46f406b418b83be140c2ec85d11942124c65540ab8d76302427180ab04ba05e4644818b043a30620c5c04b00e2106c0de813122de062a05ccc9b193e00d4002852721721d7c847875d21361d9464e8611182213bc276911d191a076c04983fb169230242718bdb0dfa) (ReplayFast.packedGroup 6 0xffc25953318afe1942023c04700e54cbe7bf84351ee94cb62f5849aa657122c2595329838625f2993c09d048d4c9632b81790cd245b40c653238e8e1bea98ec34d26394c861be8244a63f006c00b80c6a63b0a74859432b828a0caa98dd0811e3a10ec0ca53178d061a3c32452f78d061a3c1b0864aa22f445c27852d586aa192a840d08125ee4c5c7c64195832a4b5298cc3bf055e0c1a98bc2c505b23d4a966d2cd256d2dee1a0833516f54c5609791748d7b1afc35e50d78d5e435a97bd0811d9d3c7678e92f6a627110421d8f70a62300ec85c530f899613345ce530d8c1614f2985c14506514c2600b808ca0ff387c82a843520b5034683f80d0a56f152c95b52d182064b42983c1c1076a1f6a982c7930ea137de6e082c11bed474e0bc91d323d136d66da8e1d0862385a6dac43f0872414a0cac1e91b6a370c1608df883270df41834191832206540c953038e6645d2866d1eb219a064a3f9c0e90fe5471e88191c708054c065ff8a6d09822fca97fc37d078925ae4cf8333132525a697f930112d20ccc4b5530186720cfc4c852ff934e0a241988976a5fb4bf41448b1b0672284297ed2fd067e0ccc51052fd96f60cc453652fb94760cfc5da528185d24a0297cd02b1c0a110481052f79f063b2c1628f4ea5eb132c51d52f3a1a601e2978c4cd12e949469288204a5db012494e52d78a864a44387856aa5ab36d46ed52d186fe0ab2378c72d0de1424e30a812f21254b1e7ad92c71b953c9e1628f26a59b1c4c3b790baa5974b2c6e784311ba14b2e21c843f1ee149b6006926ca58f10d47ae52c38eba1aec20d52bd8092312a95dc0fb05554ae607b812aa55f10ec2209052a52f1ecc0395289820212421abc1fd06ad4a16224805b256549ee86987d48f7f1f643df52778eca1842936c0150119498e02d8428a4bf4af42044b4981d22d22928c015048d489604f82468ca70fdc3294c818a4e320283ec62320f934362928d0ca43300e485c50ab806e42aa38ec5a70e3919be34f866e8b8b0e9c2e2519b839a466a31ec0370c79482e01a90b89087149c42152078a864aea8f0c3d124d9473e1de9152a1a3073486851cd8762457a1abc13906ad317e01d8c5e8977188c25d51c5875248928b2c1c122c943be1fb90ee8f371abc3cd51bd821631b267cc04f19f118462938610a33314c49324cff807633fa83ec51d0a3641f401284210971462631591cea2ef15342a7869898df0ad463751758c2a0c5a894c4f123c2119287cc2cd05a2376a86dc063084d43562aa8428a133017c0dc4f1da1320b0c1608f1ca1333bc416c9008a103420480882d91de9420616182c11e41212e2f282ac90932124425851e9b2f07040e581c712c935d60e781c714d1351e58680b113a9346e2d280b30eae1d5436e877f0f8245dc06b45ab8b56147a67ec1c30d5e47123f7c6af0fdd33ce2ce869f0b8133c605985a508c9339e304864e99bf169496f4c0f82f2303a66dc1c30319303e0e1818e980f0cdc19a8a689693174414c4a4585b20b1465a4843886644ba3b4c781090d19de24f924c829f15840a78aa889bb03ac0748d1c882b137c33b86c4842b0d4c0b4414f809e08442498215021606a40db8167009a10342b0844d029e10dc293803908121d7c847875d0f021aec27681531876127c0758bc10392103405c84e30d2248640a984c10ace30ec6038415090e169435585d30baa0c6e37f91da842b042c0d481b702ce01342068561089a053c21b8527007210243b386eb0eba013c34284ed0d2213bc5218a451482291c4218493042a038c07580e91a3a482c2f086510c120c6a10ac41307f2045405a86b9038605e422884e3094e127c60790a909b9053e0268437081a06dc27681a90ac22d24085814f186a11340b381531486127c2498d5e829f2d2402784ed029e357c2ef8491042a082c660421581c614a401b876919e60854027414f9692013402784ed093e082c660876918ce09646a18cdb02aa053c69682f5168643441f48b2499b714a462bc0eb247508560aa821496931584554c499189d24162f0860c8f070df4121476186fa118231ec2cd03d5136626c8cb505a6345226cc2c1057a32f20c2c37d078d013e6758561009e010462b404f8ac20614293804f009a10dc60683f9017213b427184ef021610243ae87670ec61aec3c086eb0f561e2c3b0878319ea127c2438485120a2eec5e0841b0bb202d40288cdf0c7a126c0aa84d919c6043c1718b308c7b10dc08a91010c7a05e40e187e58d8a476a3c1c4ed0802435424987e48ec313b407580e919ea4b3c66f44d9809e013421b84ed0ac22ad43428691093e43e467a84930c91013e026843709da15846758527009e100486a8cdf030a10243b187ab092a313c93384931a01061601c803b18da32ba027cceb0a4e013421b80b919ea127c02787830f0a1dac3b1841b00021022027c04d19ea127c67585270ac233c421b8c0d017213b42718c57008200c492f80eb0eba1d7c24384850d76423c2e9865b09b2106c20a8051009e117423a8cfd0ec206140cf87010c7a16ec2b347e599be499c680403f85fa00fa3b4c2cd19d6085610a8d2c84131dbc38540ab80564a12026c04d0a4e1e92026c7a507ee35d489387e50ec61eac2b08d1b031631b40558b49009a499c332404d84121e941fb8d75224e)) (q (ReplayFast.packedGroup 6 0x3b0a0ccc5f30cb21a74147833303321f8a3e9c3690fa50666397874503314fd605891f28c07181c301851ea7e70bfc17a8168a7df15442125301a7de199a8c7c669231e4c029f8c36d03a60fca9f7c7ed0eb241ca9f6d2d907c54fae2a88ce4a7334e645d753e986ce05aa9f3c3670c994f96867919ea7c708b432645e78466179a9f0c03524b61dcc2044d0d85a2343292dc4eb09ce496a638c49518e144fe89f8408a65f173c27384e909054c4e3c5876c88a713ac273858508a5496e0498454a21318fc92d407b80f644228f8c58508b1435e0148072987f150c024875d187e421c8f846c9844a14e48d6822302d5039e0e790d681cb039c07280e90d9147be03291eea0cb41941024fd19f9a3f4421d8de49ba33744989932ea3df15742144dd19bae373c2198dd0a3a3189c25c4b3f870a47ba2f3c17723a22cfa2f1c5e70bc61a622edc5dd0bb61a629efc1bf077a02a40c753dd83964f6e1d99072a11b06fc84651438176450a9ecc6ef0ea20f7a9ebc61d0c36147a9eac6750ccd01e60e58078a283072c05986ad0b4a45028acc35b22d115ee2bd92be80f3456406b407780f2000403b53d3884a48349e8c5590d314f3e0f18278a79b072c9da53cb80be109a9e4c5a726e54f1e0e590729a37072c3568d1b20e54dce3529372a403078c28a850d03c248029e2d3c516460ecc59c53c587560ee45cf53c38b4a4ed28b3d16701b1474e0df83bd0152474a9e0c3af0d464b6490253bfa362118c9d6c77f0e4945c60a7800498af1ab48b883e0823b14d462b4117823a000c08b52eb8d564baa9b6c0eb01d23fea9a8c6ab0d422eda932c02b24c933ee0158cfaa65714d49d6531585da4d42985c6a526d90a8631282a0a3830ce498a51998c464caa8c0c5a9230143fe0179198a1ab18ac98544bb827e12ea7efc4e723813f2e9c590fe9e7b3a3474484331d0d119e23390d49cd3097479c4e678b6a3f2a6e3cdc704ba095c79e4dc79cd2094472245b59b8e16d2721cf8b1fbe3ae26e3c25f04aa096c71e45b58b6a390c1288e668b6b09746e3454d8a9a16d24cdc53513354eee9dd93b8a6eb4dd45d84b538d562d4a9c7d38f07cd4ef631b91aaa7773ce412b8e40a7733d8c747824f1f8d371e12b825f1e7536866d0825704ba371a9dbc55508ce16d29dad38f22b94ece6d284411d0d36ae6d584331b594e3e3e3938ea17b014c85e53b18a623e32797c04900963cba9d7c52920bd4eb629685271f154eae294852f0a6a41529d4c02f20d54e9e2e7906aa74b04a40b351478d56451a6d0cda104a2367a50dc33714353f7e1278fde9bd736bc6f58dd88f5f00b43d781eaa74741e40b652f38faa00bc97953a18096012472d539f807241aa9c4c52f03d54d8e296816e96ff4e7c55283a516fd457e9c49362a29f1ab48a7915ea73f0ec41cc8a9ca70f07840f6802496b70ce45ad5369a05609747b049df93be4e1a9b1d36926c54e7674c938584ba3daa7e5ce9b1f96093c7b649df8682277a9b9c5650b85301e60393850682287a464c8c926e5336e0bc8cda87cf1ab41f35375974e131c51c48c9a6ea0d04464539996ea0cd4533530fa7324c3a9cdc4351d554c3e51e930f17614e669cd939914714e6e26684cf17314e662648a32a72f054c77d53958a8646aa9c9c6ad0b7a4e463e3915ca71f1ab42e0538d957213344f2538b87fe11329c4d369038e07044f44107820e126a9c3ca99066a27b29c2cc0716ed4dce9b98856a70729c419a8b7c86f306ac0d980a120f106668ba819906f14e0602981faa6f70e841d18ab0a4d71bac3da47358e461cd27f1cefb1fc60b047ac40d181a213c28fed37b14652b6619e833715b126461978ae692d726444b589b4932347f419e8337132147f68fe8288933f4e0493583410672267a9c0c9b512ee0cd44d3537f8d4244a2582c4c116094df626684c7160149c60a49270a6f70cfc591537987462a729bbc433254d277e4f1833713bd4dd6464833710794dce47e833511ad4dc68f08756a6031aa41f14a5ba6024dc452d8a66a6e313342638bec94b712fc52d536f8bc20aaa9b6c6a70d522eba9b5c0bf00cd2dee51083371475281e5bd8a06a6d3073c0e181c913c54d9e9b3843d088638229b3d033087e38329b2d18921f54bee97d8b28a41b155421250fba41a43ea5b2c131025e2d921cbc397075a0ebc5515363947206f4555536186820cf4505535ba6b64d669ac9361097e24229add35b12a54d862649358a6bf0cf45b4535d8d5a2f4a579c4c9097e2bca9adc933097a24529acc92f0986243a99ec4c9097e2e5a866c4bd17511a5e0e190cc8d2b1a5c34586950d0645dc99e85070b694d5e296929ca6ab29cc1da8ae0a6a70eb41d78a80a6a31784875534f8b1e091a5f9c09f03712f0e5e18bf3097a2f4a5e1c4c9097e2f0a911c08b268d41d6911907524614d3600a8428971f195c5c751058cae05e4882534b8b1e0912464c841067223229a4c77f0ead4d1e094934586c605aa9a1c1c1075a0f8a8b6c5110a2e16d2882c18d22da4412981c33b051148961c69225071d1b2698186c8a683078c0f383248fc71f8c334533fa38a0ea40bb91d0a67b15342c045ab8b5e16aa99dc57f0c910a8e151838ea6731d4c39682da85430d340fe82a0a66f04a414442a185420c9299ac4b70966050c21453338802) (ReplayFast.packedGroup 6 0xe541fa83ff02f6127c2518481118204747ae8e471d963dec79f803502aa024c12b858d08ae20e433686e302d645643f587170d7201a40f98055016e08e208ed40d116a127c1ff8d831d1238c40aa811c9b07503445a8d831072130445e4d83a346074440580a910c923061ff8e9f1ee2093c7e6417b880222e41ca817b1f9e3a841278f7282f7231432b862108024db4458857b118243cc75a87eb1ebe3924766874d02aa00d420284df0ece05ec6c14eb588023f6c73682511d694db6a0688b5201712f445e4fdb8802093c12e8fda8fc7402c3f1521985ea0ba43f1500b8a36142c20082f50c1a503432388b52432127c7fd8f511916402a90cc64707fe3fe47a78c8b20091f8e20093cf2432127c3f18f4d1cf23bbc7f2803326da115c37186e70f021c2424384f70c791f8e9e792190fc610c4a13899b1d85509e21880eb284e3d2422b90e90809509e2188535221e055473a942584ba3fb290cc3ff1ff23d3c7788fe70fc614d490c90e908ad4f3e1ff84011ff63d448018ef31fd210c49e754238c420c92a10d09b0eba482a23fc1290935064629a920a812f025c23f40cf832206fc06748b387e62322239c0b308e622cca04888ea83f0db42544473816202ec40584731165507647d82469acb0a7419283230d123592a05c2fb09354e0661f86108bf318842fc527b82924a328fbc50b00264212854c2cf1335240629687d491ef169c2d28927281222aa479d27b00e923c6344867f0c9923be43b9165125123ae2a59380895312a448048978162073406a486f8942137a420c1cd23ee13c2254c4a910dd204e2d38b52895323dca05881311f6225c1e888f709ca1a840e1940d11e223cc0bc865710823f7c475846b11de16a438084a1095242a426f481391f6225c05880bb102611bc47748fb84fa23eaa0dceed1df150660e68b52a2df04bc1e7916f23d9505e1ff840109d213ac423940f1235356634f8d58a4631674918541583420fcaa09d41312a61aac4ad54138d4a1a9c4a648fb84f623ea9c5c4c1106123f614e83049083100426484cb097a23f4420927911e123ee13f940911f611ec03494130afe4e2aa09c8f7281723f4a059411097e23c2a08c3ff0802503e09d84b4a81723f447b84cd108123eea0488ef11f6502c409540d8c3e4ccaa05d0e311ed50262d99408a1c702cc0e690e2a8130ffc0628468951f2a3c8c191b0a0d30314834540784fe091a8d1c35b2345064e0c9830aa80b3de481182cd1e31500ea0182d51df1500ea018ed3057e3b0aa01c2bd05ae3d5aa00d401099e132450754019666133450553ff82720d4c194862b8ab218ac67253fd8386445a885c1c322154fee2ac861f19c94fc635080bb250f16a48944985876226125afc507250d28865108b5f066a0cc459453cf859a266a9d8c68f0d0619429d5d3ab26563ddc2918f7499331acc64c4b5f94220cbc51d4b1b827e12da510cb1b14420cec5af537b848e090c2c8838ea5e34bbc32752a9a5e2274a247c3ff083e04fc25b848f0a3d497e293854324bd4a867b086371ec949e609d861f096d49060bc8a82a3a743942de42998ba20ae414c432b8c560caa64fc441193e18421d1d02d07463a428d9c5432481462e0ac928c99d3012467451858aba083c8598204a2e700540068caca2cf1ecc2b64ff78a2214242c040f581ea1bea776c2c305aa0b647764ef99df20b041698ff69df33c4415d8ef8a2b318848ac515183960ec40549166a13b169c84e90e6a1bf0cd49c74fd38d664fc2541c1c321be462c26f439795060e5c9bd8a9a9ce313b48d94dc78bca0aba6b5d06705112c862e780eb16410dfe258842c832f0dfc15740d9940e29b2069c0d3032e0362370c3cf025e1b826b2c1ab071d35863518179169d3576059917289c313c48c584e09ab316748e942a38cbe0a8a6a0c5a926fd34ae2938d1788824a7265fc3b922950e8e12b8fc883330e8c0cc4bf3848602745f94c9986aa18843284c63837e4612619c5730aee147a5abce4d049a39c2574c5150a1a1602571c25f1c8127ce29685270a62417a4f8c5272761231e28785070b011c460f293ce8d870cf41d785f305b517e62be86b106b2194214fc29f06450b7e045816a852b371c7e98f77049e3a92149cc63052632fc12e8d6485271ca410f8d610a860b7c68b821b1a560c3c10e8c33009207ec38981db18c64aa495088c705261b0c1fd8d5885271ca410f8d610a860b7c68b821b1a560c3c10e8c33009207ec84387ad0e221eac4f88293052a03a464c92ef1ad618e429285f90b8a15a2463cc63254208749548729043e35842a182df1a2e086c695830f186601240fd871303b60f5434383d70d26231c36180e919324bbc6b5864b0c722d5a16fc2df043634aa4f8c21b0e520f541eb83d907a634ac4f982df1a2e0c3c57283991a8208744f882fb078127c66198d2b036a069c1eb83d9193205940a889f085bf1ca41ea83d718aa0b7c93f92791aba4a846b58c9907fa03ac01882d115c608746194ae383b601240a8915093e734ac39481b507aa069c1eb83d907a62b8c574830f066a345c4f99279043a05929fcc3d507ae0b8415342998a860c3c2b687ad210e1c9c0fd800705314fde0ee80910d71101e0548406a45748ac03a50bd83b642f29eac49f24ad315e351859d27aa315a3f1c03b0072)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c0cf86fb0eae1bbc3ed815503191b0e059847710451686273819f0df61c043c9886e8af7195c0bc84e711f612a44528fd307a202ec4278131037a1bec37c87930efa137c24f918087c70ffc2009039093e410a00cc00307fe10046549333096a5034a08860f0d021a3c09681a3036611a400c811d062e1cdc397874f07c6215c4a08927110e06f40bc91e1115623ec983896287c7000c1ff840119525034a0893330d0212d40d1801907c613344189411099a0ffc20084b503664ccc3478469108e2134307812d023a0c5c397874f0e6e070c0bc91e106a620d21f1c0032666183c1ff840119525034a088681096a068c00c812d023a0c5c397874f0e6e06cc3478469109e24ec490887f037a05e41a991e111490d4e04a88fa823b0ffc2009411281a32a441e88d7099a234a00cc32d1165000e00182b100325034a08880b0a36142c08e40558c42193200cc0030562146c28580550c5e006408ec60d2219006602a801910f212fc43f40198006126402a80190a2604741ed88fb06a608141f4851b0562008c15583ff08020f8c31d8f971fca39d47f38fe91e92014c2a584310322127c96143e38a360ac401182ab1fde168419988ce86a70ac400980230256042c1ca835321860f8c2bd8937125644140df808510350f8e1a9821122250476085839509520cf435481c107c61d4c3ab872d0dea1b0c34d894480ab000c15883950046004c02a832d023a042c09583e909521bc41ad88870f361d5c37a869b12811e6e3cd89528de30fa4254810b065a0e54378887903824f64398c69b12551bc625483950de2477443481c107be1d5c37a869b11a11bc625483950e6e1cbc37a874f0e621a6c44586a307c11a6e0e081790319047602a832d00060ac428d850b221a17bc30686f10d3604741f48731872a12a449588d123ba1cbc3a7879b127504760018055221a17bc158851b0a161834378869b065a0e5408e836d09521fb43f489370e6247723f4d2db0bea1fa439991dd125d1fb646d92db11a51cc6398872f0f721d3c3cd89570beb195c3518668823b000c02a910d0bde0cb41ca85f502391a6e196839522361a6a378c2b1221a146c285860d0bde0cb41ca802305560d6c34dc355095217d62fa888b10be2514087817905b61bc48f645f58bea195c43d884d021e4ce498345f58d464f0433488310fda1d6498342398a36142c28c8513109224ac49b86572781015600182b1072a146c011850b0a32144c11c8055055615ec49988490c4217d48d181d3079117d6495887902f2042c24c864d0d364ff4497457b8a360ac401182ad06fa0ffc44784990af622e42fa824f1d120b3471845f59f820b34772457b8802127c2bd85f508020b34719824f1dcd223e28d82b100460ab41be8401111e230424f8eb71f12093c7ee48c187fe3abc7c1824f1fb1223e1ff888f11720b3c744824f1f8122e61ff88b19e7e391c12b8f80911f100424f857b059e17d67248f4104ae3e1a2bdc4011ebe3a2c1278fc280ab000c1ff840100aa22c42bd84990b420b3c44745a187fe1004806849f2011015600189330a32144c11c850b0a36212445c84992236233c1ff8401126e0154254832f1fde3f9473a8fe71fd217d490584310b41015649b88b909320ac41ed86b311f619343448055118239d41678e3e918321e400f8519078e091c05483931036037c87648b9a21a24dc2f7805491630ffc20088b10af60b34447cfe7093e3fa22bdc3ff08023d4424f8f4e8473000c1588149101644342f78239098a13041588149101615ec44788b187fe1004779849f1de115ee2bd888f821e21fa2bdc51b0562008c0a4880b221a142c30682ab0c4217bc1ca887f1276255c48781bd264a15ec34f894c907302c48ea480b8046004c095423980060e5449b892b10f2043c0de932502f71a84497405590f224bc883892a800701540bd8239080e0b9c0018f571d06120612e9012800701540bd8239080e120428c85130252142c28d88490b1a0b9c001866d9e9a39e412e8ffe8007000c265892e800714c433685cf0bfa41ac3e480030ed11636266892e890305ec02a8239080e04a417982e702165034240858d0ffb221c4188717899a21fa2c6d40d07fe100465487170b1a1f8e73a94251e91163646483bf0b1a18ec4cd8f568e2f50341ff840119523f9480088c90c760efc2c6c85712c6239c0de933e890304a400c8013085e12042188439195a37ba240c3ff1ff23d3c239c53519fd101e01180130256504445a4239872a146c011801304720b9c5ed8865055622e4805858d02f213a408588b1080e021c40581bf08e6063437684150d8a128c240458d87960f4447d888e89030ffc20080a91d5110563c884e9093e129c20a440782f2430c45e84a90d5e4ff211cc0230026100411c84810e2e0bcc09588650292058c2c6849f1ea239f46f985350096101a2c6c8b107fe163423b880a8e2f120411c83ff0cda127c7a78fe7201200ec31d93a68cdb10044cd8f508b1b02a473d448184720ffc20084c308623d3c8018e7b201214d42e79125241508e61ff84011ff6127c7fc417b80aa443208ec3e9095102de0548b4e80ab0e5428d80230a1617bc24c92190c1a23143f182ab055a0df445c865700aa0cb41ad8355107212a435181c727d9015646288b90cae0dcca0688b50ffa) (ReplayFast.packedGroup 6 0x130425e895b10a6244488d895f110624fc46a8179079e04cc0e1847708d647ac4138925082b44ec3ce4085881e460200fc561010a105424487bd0f72115400f8519048e128473384a392ae0ef443f44a1872a255c2ce91e91275122620984550b85116635685c288ab1a7c4ab4415810a006420a827d1045105647d86ad0796502449084130ac213a40e580b30b861f143dd877f19e2458c25284a7213e1b1426d893a882716942d3892128122292042c5610032000c1468085049a073489b879d25be169c66f84bd08260d4ca048876882712f497585a7015a0d4ca04891c86a7226c2358898815b169c2d1867b0cea13a41ff81791506128c36280ad08d224a444d85f511f5093625e84c1097e13a440088151052446c406882d100a207c1e786170cae060c235881883071aac2d28182810b006425e84c1097e127423b8845010a0a0c439890b268e12a41e486c28033006411cd40d28221ff408ec3ff26661a3c20084b5036611a408e83cf0c1e5044a068239049a104c23a941306a6254c4a0896312b623dc27286570307060c3804353837a0ffc23483cf099a0ce449d8921129a255c27381790b4a195c84986ff01761d3c1a988a48827243c2668914849b213c42b884d108e505c42f88450d4e195c23a916110a6484c3ce4239a81a08e426584cf12a508e6a08940d109e132442b40198a36142c28c851300320e5411c8933125e1334424817b10f108e649780030032146c28585190a26100412682390c12126c09482f31092193c1d7c4cb0afe242211cc4a9039e24dc1ca828d116a24ac11c82b9058a48cc3ab88790dea336a11cc92b126e08e496d911b065e233a126c937072a146c28585190a26093442481c9075e202c45a910d0bde21e40e486a1021e4c9449543af87b623ec44f839508020efc30488e110f2126c08585e6849b100412683e31169093649b86a1072a24ac43c8179220e0b149fe4019926e0ebc2548019126621e4001828d0a36142c28c8513125e24ac2668849049a0eec45a840782520d7c18143af803224cc43c851b0a1614642898937076a1634424817b925e0934495401990f2000c00c84a9126e0a3428d850b0a32144c1da817b116a0ebc467911b1092043c9028b2b0e610ebe35183b5065e4c1c3ab875112561bd43dc86570d360b14334417b876a1004304849b060a042c196873116564c1a028c3b523da2cac90240198d6624dc0bd801903420eba00cc87907b624dc47d889f00060a3400f8519048e0ef41c585b520ea2382001c01900a2000c43c43af86d60fca001c051111601440018413080e21fc1d784bf110d104e9c5887e880f21fc25f88871fa6455c25443af88023f4c25483af10ca0f8e304847e80a301441f18003097e24ec0bc84c7109e130c31783ff0802255c34e83bd0b42064401a84050ece1bac1fa8499025222f42f99049093e41021fac6570a36142c88680f50bde183433482b10fd604643a680eb09bd0f8e02880190a36142c28c8513125e1334424893712560ef4126c93703861a9c200824d0936042c0949105080d093649b86570bde19a43f581838f46458207ac3ff08023c2424f8f0a80a30064028892b00a2000c49d80f50b42007c28c84010306127c72483b1049a23ec1238e6c8307007c28c83ff1c8e09341d8941d1cd503d61f180f504b20ffc2008f7b093e3e1207ac187097a0ffc07a849f0306126412c8eca8307127c1ff818304b23dc20c1c09307fe00d4202875d0ec6426c3d5845909ea13fc0c182591f05060e83583bb0bed03d61ff8401082a126407a82591ef903d60c38183097a070c25383bd080203d412c8f7281eb024c27483f5080200d4202875d0ec6426c3d5845908aa13d427f85010826117c2fb86b91b1203d220ac1870802096476643e3897a0ffc20083e30126064401a84050eba1d8c84d87810f5611648f884f509fe16242c59047038613a424f84a10912351407580f1031a3c2437684990dfe410435085f683230ffc2009031093e40ba028c019000601440c88953125e24843788fd309520ec4236894d0382502445283d102f21ab48398415016211bc41146f1909e1314235890e8323014400c8003032218661d891568ba70cb43f745a187fe100474a849f1d2d105627383ff08021d5c3a7819f082a128c81d41918952064426084bd0b424d6c23589268b433f4c423846b10890646254851b0a161464289893312363f4c42484cb08d62422028c17909ce0064001851b0a161464289819103861b0c47d84a90b4224cc49b889f1fa6195c3508adf07a216a405d88490f3a1e9c89484cb0f221b1437f86e109be01442a485d30c321db420d45a1898212f42d086f108ea4d6a378cfd308ea21122d0c4bd0982070c0bc872f0e5a02cc2d08fd310be20d435085a90de244a22d0c1c302f222ac4ad941312c60f442d486570b42128c541472f8e5e11dc9ad472f9fa611dc422472d90523f4c40046c38d8624dc2fac3b50d5e070c0bc911709e2042c3cf910d0f7217bc2fa46c389821b0c8ab46f1882a476a361c3b5075a258c42f88c50c1204a41b3830a832305e41fa83ff12a624bc3ff89570cae15ec1e581c1076a0f8c36186f50e9a3f7c0c6818f09be117c01880eb1ed240bc05a875d03211b0e3ab916482630ed40e083cb02f2139c09884c5121e)) (q (ReplayFast.packedGroup 6 0x143434d84070c1a419c46146f783ce078c1a886f1864a0c8c376c68103460fca362c65502e2139c849469b8d861a6c4aa46c383ce00840f181e500220dac3598fd30c1e0fcca11885b1186222409581a111b2043c1c58331073e3bea2d0d1d323d116263bf91808a330ef443e40ad815a168428c827b11e91466056827f015a09f42d08949015a146448f858910423574054887c8b13168405683950b12238c361839911e91b0e13d80ac8b4302b413e85a0880f079c0f084068c1f079c0f083610c1d1af641784cd11091a6e42d84cd12c10e7e1cf88af074e230a1cfc3b9073e23a22faced1056e3d522f3c561045d168e2ce93b48b431af42d080ad0a3209fc23d85a30bce203c1cc91568bcf1a6c05645a3815a179c8ab8519072a16242d145e7885e0f6c05685f50bce35722fac5a5039e1aac0f081e303ca029c2fa859b04be097412b91ff1e4a1d5c3aa86dd0efe1f048308cf10b864b3425f84c10fe917d62fa93b48d7b1684056827b102223fc8e7886c8b4302b413f827b11f21a6c47c85a122ad1a6e2c4867b872a455a334c34d064518ae35193dc8c1f182418245f5815a0e542c485f50732238a2fac1cf16a5179e1ca85890bce0e641d8886a80f302cc03c43e783960f9a2f3c8ff074e23722d1c39911bd168647c839911c916260f381e507160e340d6868b0e21146e0e593c28a3303142d98710815b02b444a851b0a3115ee2d281cf2769146e0568895076622b2147c57f045d02b614780ad0a36224c45688610cb205dc141880727be1bd43f590f30af50f1e1278e60815b02b4147c51b11260e9443040ad90c222b428d88930b120f1c41981bd051e042c05686f50fd616842bdc285114d0a3e2f7851b11260a3c1b083e90af50a3e0f381e103c6508c1838891111a0cc4147810f1dd50f1e2c485ef078d168634f9230878f0db47e9851b078e079c0f0858b82520c1a2c4c5ef03ce078445485f3111a1624419812906be0c1a2c4c8a9099a228a28dc1e703ca146c1df838b071a068433f835d07e5146e0f381e510c21474286888d0a360e2c1c688ad034206b40d8867f07760fcc2bd858b0b1a18342c4836d021e20ca2c6c1e703c23be47b7458983ce079428d838b034206b40d8838d0cfe0fcc2c588ad0af6218444683bb0b11162e1e9801106d24ae22c4c51d0a1a3c441b5860c8af7218444683bb03ce00840f080110be622a41b688330256043c7768ec68a37223443088a102f20e54456857b106647b437b851b114515ee44688a3115a218445085890bde17cc454836d0af6146a2c4c8ad10c2441c450457b8e721bdc0f381e303ca1acc47894230c9a0e34448860f0c3e142c1ca889d111a336c09991e68a371a840e187a709e114668ab88a28a2716b413c40798d5201e2285c6890d020efca0a838e8a031c4c3b2840889ff169425244f5a2b613a6315916889bf150c294856c89b700e4973840889af2ccc3f78b2289531a8c96c83e0894f070c0e081bf1361129635692e08947128c704843b2065128e21a84331c1912862988408891310ec80e447f9bfe10cc7014479886a1104812445588d211ea20ac6b10afa192a209c22b19cd10066d08dea87ff1cf438343f588823f521f1c6b30d620a2a1d7c57f19cd0ea61e5817919910bde3108328831f02c40c74239805e23ca0c8c6bd00e9060e0e383e682f71e04926413187d2399a08ec205045d03d61a09306815b0ea488c40238afa08ba009c3b51ac1000e28d850b0a32144c0098239000612fc266884910f224dc1de817a800708e4009802300064d6c49984c12446215a00cc1ab02d1000e01180130006100400c860909360bdc32780ad098212f42bf8844815b004c11c802300321824001840109360bdc327851b0a16146428983af1091008e8fb80028027000c2858013023a24bc01180f512a6131c056884e81eb008c001850b0026421420086092815008e43f893b12ae04744978003094606442d080350306254c0118019109e1bc449081310af5008e0c8887f00460ffc45e83f507c6052408790f701e90fd621e8431087e40f41128e0a87c7135c1a9d2e50809060e0c8803502f2255c28580130c5e131c261869d109e10143b386eb03060fd2126c57f0c9d060e0949084823b5034a088953109e047438b40ada10a100417e847e803f0dbc16f401988020f8a001c01f08ea006405684bd0982007c274849d00060a349ad88452236232c48c887312160f3c09986a102f2070c236847922c2240c20a8814815b007c00c849d00060a34056890f26b61314427911b11a6255c43f893b026605e40c184e908da11e44908823037e02cc0c7c6fb031b1bbc9ef40ad88ea007e00c800308aa007c056824d0306104c274849d051a243c9ad9359098a213c88d88d312ae21fc49d86170d3e05e432b87010e061bd43a687b909be063c879818d0bde0704a0f864e831f0e541da8fd30951063634f8a17031e06348798031058a2c82126c455003e02b423b846b104624844ab887f0166104c8ea418387960f4447d88a4815b0064001828d07fe12f4056844d08ee11ac034824d039a44dc3d087a70db61d6406b80b301620d4c47788fa815b1aac25e84c109d212749ad88452236232c48c887312160f3c30b91eb0386195c3ce8183015a1bfa22ac01909d2000c146894d097e) (ReplayFast.packedGroup 6 0x2c4008839502621f9c0348b3700220e540f081e3278e0f7c354832d00462582098c943111202a400883950db21bbc60789548223026c1ba80ad046602c4098811109ca2552088c0ad07a2079c0f1819f025a044433488d88223078c0f28111025e0c4418a885b06c63e4a098c0ad046600441ca87250e9209b433a918c822300441ca80ad07a2079c0f181e506ee3e443a4819f025e0c4c42d83631f71026e04d846b013611b40988111104906760e785a2826304c405680b1033a252444085f1815247e20cec69f015a09a400881e703c207942ce87f1234a1c743e287bb0dba433c83b90e705160fa4034824f277248047aa830f033a1bda2d4c57d0c9d043608682b100220a141e4438b9c8217c4748410d871600441f4810d0d3616a433d902d04ae3a4233dc69b0cf51dd616c8eea8ed7187c326469b83ce07840f2869b059e0ae471f86f39e6e095c7aa469b821a078434d86f3049e1d1e12b8f8e8de704340f386f31d051bde05488668de704340f082b51c9d1a6e0f381e103ca3eec15a8f4688c7423c86e830d08c519ee34d810d0b52079c12785f1858639d22d4c1e703c207947dc8f3905863f22286c17923d90436086846d01350436158851d0a1a04343064131839a06fc43e410d821a20944ae86f31101043609885a9015a09a4145810d0cf6245c2f888708cf70dac359867b0996216c25e89352196187c923467b839a0dac355819d015a079c0f081e50b3a1fc425e84cb0e3a46941bd87c5049e1b749dc8f5520ee0c3c034883b219623322f8d17f015916a605688211292255405885a723aa21f20bbc6ab0b8504c6235809a821b2094098882a8137026c0868177039a02b42cbc6ab2369026e415810d02ee026c098c0ad100647ac3d087c10fe1026e08681770d5602b42d38011072a02c40e685970b3a17048d2920f0f8a1eec36e877f219e035c0148131015a026c476413182ee073408686ab015a167405885a70b821f1436e80d700220e5438e85b703c20794098847b277210bc0ac92290529165e33d817782ee21f2231c56d24b201d20bbc955021a02b42d3883902231a7c0088395015a207432b859d22710436056810d01621ffc00883950ed604440e6817710ea21b48ff87570dba1dfc06b918108ea10e44384177839a00441ca80ad0152467436d87a10eaa47ac8ff88fe822302b4008839510fa02a40df919d12721b640bc91be821b05dc0088395015a0f4440188170ff6208440781c309d602ec2d4881d02f2118c1df882b101247ac350920f0cae4dfc883879d09c24ff42cf85970dfe17c437b8451022204342a490bc88c700441ca846282ef1dd40088395015a200c40b8821038605dc11991b10e4a1c7c3d18747231a19c42784775815a1dd448f887d046606fc05491b1230646723bac0ad01621ffc0088395050a1dd443a880111d91dd60088395015a08cc54791b10152433c8aa886c8ed70a143ff4463a2ae204204dc463230246c48a1843901361de43ba86d30ed64a3426090ba8fff1ffc440467b8cf600423ffc8251292248c3ff895c90031abc3f447ff815247ea379c1bf015a24f40bc80a927be1bcc8ce47fd88623aaa3f6c59d27251fae03190988fd302a458f47db9ede0b147a547a982f244f4982930689c305e40e184e08f3712cc8c48623055500060008007023115c60e2806d228a4dca2b7c57109e615ba3c9c02b24d115562aa93d08f23428495b477d842609e2001c0031865180e00186028e9b000c9eb473d80064e8a1bcc00306f11ce600193868b57000c2d547378006489a398c00323e916c600185b08e5f000c85f472d8006431238bc00320f51c460019078804b000c012451f8006147a381cd2105111bee00190a70b22180a37bc1e703c2078c16c8f268d8b1b14489890d097e241a362c6c5099212f449846c592a2130c49646c384a2097472846bd9c76095c79243c7878e3e5234dc1e103ca4eea32ec61f257d11662d384588ca70e54a01406580ca4612307c529253d0dfe2ac837e832f040c0cb45a18a6a27c214fc5290c7901ee09b807a827b04f414f458d8d5e4d4228cc0fb27f1030e0018269015a030a203c3cf212503460e680d0873f00ec329438d87b6277a0bec17d0cb90e2e056826905150dee2d386ab2292439a008c1e500220784733401186f600441d983bd10d90dee00888ff06f60ec4444437b83c20794733437582ee22220cec1e703c60d64a1140218d3e1682008c2830d36004437b886703c207941de8e6680230784008860f080e1a6c0f28e67077a1af428c4011850a1a6c0088021117d0046008851d03ce078428681e520ce183435983f303420e2c1cf8e668043202445d91cf10c5004634d80ad07a20da41ae836b0d86169c34f801110120a2441b80b10c2a0714010838d115e19641bd819d0cfa1ea4391873921ce0dd48e0437b815a169c05881c5071a0dec457438d815a0f440f381e5071a0e2c36288b680431a6c1de886280230da41ae836b0a1a147430681e700420784008858d0256500a2c6c69b06d20d741b5850d0a3a18340f3802103c20044095858d0be63bb44428855021e3b1a361c6fb050a1b0c41246fb850a22fa361c0ad0162079c0f2828510a225640e2819911ca0e2c49e888102e2139c1dd916e8d371b0c1b4869a8d871b0c28e81e703c2))) (q (q (ReplayFast.packedGroup 6 0x3c405981cd0fc9207e0f887e11996363416a8d488fc311f42498495103907c610d8185802e07c469f81851a520b5416b881e830b005c69d8017030a32e43f082511a051f8600b81f11a7e061465c82d9192a082c68982b1036e1a441be91df0bfe0ca428b87e0830b087c0c2482784f6090a111c01b049106160028017044631b469d8d2d0172005c276820b1a264b3c69981f11a7e173c1fe82b1215e1d7465381851a05088e00b81f11a7e32e416c804118b907c600b820b1a260ac40db86910bc2088c8b881f306521c5415481f110be32e41be8d0304a234ea0f8c0170416344c2f082b10d2206dc111917103e60ca40f84223802e082c68982b10a6e241400b84ed0416344c9678d3309323254277862f1a5a00e410f8cb904464a14697843124421d7435d88230432338a111c535185a201421f92650ec61e2c88092292121082e00b820b057e0af415d88510446207e65c842d843e31b2111caa9044621b2105c20b05820b1400b881f1a7e32e42168005104e08346714827802e089461684931a66205c6978439109910b600b82c51a7e124c69982c11972053c21687f71a5d10b600b8c5d006214ec2b0801702160ac40db868509da06a434884ef02d2194430690fb0a2234b421792e9085a149c2048c2d100a0114625481f84160b04085828d0452001410d8749092645c466587f70ffe307402484430f261b4c3b3861119811ffe3db8cc48fef10dc426453992e625c425f897684170a3400b820b0a7232541148c4e8a73005c3ff87f70a7232e23fbc01709321fdc3ff8851092a0ac410d8ccb18a6209c6608531006a214c427881f1989214e00591d6904f086c24a8ccb02c6307466090ff0eba1e0433b882690a334fc10d8cd8903f10c489f86768fff0b0c24c801714c234fa3fbc04109320a343ff91bd105d082e00b8d290416207c10d8cbc8417126464b4017802e087c00b8005237a31b4168885122e233e40268d6f0866210c3b386d304160cb443187f71891214600b8c6d05a200144288d6f043a4e046244851865a1a4400b8c6d056e00143428651043a4c5461393811a311f9e665849f0315005e3f3886b10a6336400b818b092a332c428832d056206dc34284ed03521a44326849f0c7633042188bc510e205b460e815914b921c601e808b17b5214e3f38017059e34043328d6f0a6a00ec21884090ece1b4c8c582111891214642888531a4d21b624c8c888fcf005c8b8853709260cb415881b709da06a4277849902d21f9c88e821910e232846448c9d18320ad424f8159087221b46484871802e45c424c87e704320cb40d481b702d214dc24982b109da0b3415b8ccb0316307465a8805093e10e4436c9050afe290a3f3cc8d059a32ba00bc32d056206dc34881f306521f9c435849310da0b3415a8c4f194232442f082ab002e326c427853500763274218929b104521b61968691036e07cc19487e710d6124c1588ccb1912055415b8cb50bc20aac00b8cc110e214dc4278905198a18bc43648718fce32246608039000a02e4437c63f190121ae4358cd905a23222435c2cd059e32aa3f3c32d0d2206dc0f9832909322144435849910a232d466c82cb197a0ac48ef837d19621f9c629486d8862208c989910090d70ac416782c71a4e35548ef837d1a2209446cd41f18556003c0f84869858a448a433c6d32519219607482b702311fde015807501561fda431cd3f10c632aa404d0af0eba1c9c074880890c7054462448098ba22d2429890af10121d8c19c924490c3218401c802f1831218664d802b1869217e42f8861192a0b1c64b4861859a0b4c694485f997232241648cbc90b7332c9518c8890af0ac48d6484f89da13bc427455b82aa00e42ad875a90ab05548874853859e32d2428c2b9056a3362427c5510859213624f882324ea493240ac535059a2052424c33116b9211e29a82b51029207e40f8d550576349a422c439086230d241ecbd11016293241dc217000920e605c92aa906b20d46ab483789da13bc9f74835887208b461a483384520012418c43709da13bc6ab8443258a30d2417c04118a520b629391c69057361c4118d768aeb15d428f48299046209e40b8cc4904b308461d8823893e42ea410d2b719e9207e16182d51a2920762768749259e1de4650481989da206440dc4c9097e2f1a40cc4ed17e2130c5e8481789da13bc2a888169023173c2e888111995205e2228424902b4c448c38cec90232b2465a480f81d2349a406cd55247e3452405c4c109962f1a404d0af0072156a403cced0a6a461c988480582a605546164803816616948be4801806e46aa29cc2fb0a711ffe64282c318b114e68d6853923791fee1b786508fef012402647e784ae334a3cdc1b70352191c0b447799b1a0b6466547498e9232ac64482c319211d265228d270582336238ec6d10f251bde024804b00991a6e2e785d10cf7357c5648d188cd74b044f0839d13c519a634f83bd0b3a19aa2d1cebd049e3f821bbc12927d10dd60828a53097e293a082c4c1020908ce5dd84c11481078e1688151164107863cd813f096904c629b86471209044631b843d0806026e3b1875f0f56423c3fb40238136008c415410d88da0a2a011c09b021a230c04d8023037e2222011c09b015a09a4008811111d20efc1458943111205e405488ff015a) (ReplayFast.packedGroup 6 0xca410680048417086c0db81a902d90616249821b093206141058c2d183230d418c8c3a8417061424c84930436005c1058d331a5a325440280eb221e14b469d420b830a12644308493041632846af82ed19d202ac6b842ed8da61d9c3ad420b841600140c2849910c20bb418dc01719d21b2c36786bb0dce208c22b881719390bb610d81a9036e12640b48861030a0bb427684ef06360c6436586d3191a1aec3b3911d08123274279849f24a90c6e0d481b7093205a417684ed09de0c64646911d2316327218cc01701d6156a176c499002e326c0a884570dc61b943c086bf0f1233a43d291010cee34dc1768d188417124c10d80170ac231b48de820b1a5a218461a8d5f02aa20ac22b86f72455082e0a7849304161bdc22086110ece0b6e3698792841700e400b8c2d1876481c935845683e3173c6534185908a218a098c01709da13bc59e840f168503c61fb83f91aad01c62768c27259e30ea00bc1850436005c3f081310935005e03880170562042c42980f110623312078c1f100e2005c158886310a604c40788c49186a21ac299803b0da903c603880170562214c078884f022b31a412e8d7681e307c40388417002e0ac44318853021604c40c286850d2200143248041009a0fa41b8830d21ba421c633839f109901c600b81f10fc204c420b818504160ac403880f11a3a20743bc8c3b17b600b421c8d5f18e6003491080410eba085c843882104d2093c3c18d0a81e307c442281f1002e01c408a87e101e20b6c00293d518690b6e08a88230fc207c400b807101e206140c5c21719d503c6098849b086200ec910875d0f02208c24f81850216062c2e78487000e106c05c800501e2085c41240f18862127c01d92210eba1e042e78487000e106c05c800501e2120c3b1878b0f56208c29a8417072a061416d8157042e10c420d85490a8a138c606831909a217dc32b86a106350c6627685f306310b6e24f84ed14b2279c880863527f9062e0988185189234049ea883a822b01c40f886bb0eba045467b818a822b1db43c587850ee21bac24f807103b20fe400b81f1026213b4277874905b632ac62480eb02a600ac08a804b08720024243848514b2293c88084510baa1a9c27042db882e061416c85330b9e3064627885100961dc4363876f03b20fe42a586fd03f2160c13482372642323a0c5c7710d8e1dbc0ec83f90262105c0c2820b021635bc61a8d190a66173c0258c670082085c675854b0dfa07e42c18269046e4c846834071998207c460e84390fc2332c0988cd9030a43fc3ae86bb10464f5441d8cae802f07c43f081310292062c422801719b2332c6608c1d0a6200bc204875d0ece1d8c35d87810da61e2c4118070802f21140a48017186a357c01682db2202219c3c742db826235bc31b882f0009005e0db81a902ce211408581490262105c1ca820b002e00ec29a84090eba1d8c35d878b10be363416d8c49093e4f54880872b0096134c35387d708361524320485f8a6a00ec42284090ec61e2c0a4818510be30ec88088338c6e20ca42fc535007610243b386d324f5062e0f881490262062c431885f0ccb35bc62484d90cc9218e217882b000a20dc61c843f1aad217e0db81a902ce052442f8c351aae1e9440f86d30f6a205c431485f8a66061401d84090ebe423c42f886b09b20134002884f042e33ba435d1271872213c431c0050c6e137a42fc03b08121d9c369810b10be305461c88170081217e022803b00e9062e0f88149026233646608c1d031600bc87f843f257920a64148004906320c4629484d9af23214418c84f00811ffe6b1882289b300b442f922083e3089c0c24131830a0ac424984d90ffe20c44268131000a45c40f88ccb198200e429384090eba1d9c35d86d3104633143db8c1d0dee1e4a426c20b0ffe061410d8cb4906310bc3ff8499030a082c15881b709da06a441580050c8e04c487d8cb50442059a3ffc82f000a1ffc415c42f087a20c23ffc7ff105e45c400284d90a5220ac4268c1502a6499442fd0d3103d213612e8c4302a648a2366c6cd103d1ffe3ff882b98ce09746b447ff905e001421e882f22e2001429484d9006e124c15884090eba1d7c35d908f09be18bc3ff89050a0a4ba4415825d18e6208c63447ff8416316412e8d2489b312640c2820b0562313c0988c90882f105c26c87ff109a0b4c554484d8ffe354412e8c608fff07c420b884d09b245c43f08ccb000a330421e8527155200e4204875d0d76208c3ff44d9882e061415881f110be04c426c485f882e1264277884d250a06140f887e1191232746508c9b086200ec29a84090eba1aec4118851842e3232426c41703e221346188c1d05a6126460c484d905e001422184170dee07c424c8c4f0f261b4c3b3861119820b4c6a14417882e07c466c8d550fcb096c6cd4417882e1f94417c2290309207e0168d528fcb07c465e82d90082318220bc1f105aa0b5c41781f105aa330416b8c89030a207c3ae86bb082e1f9240fc20b196a061415890ff183a00f40b18bda882f07c416a881f198213bc20b9285198a10c4411441785aa07c460e881f1982061487f875d0d76105c3f2c217195d105e60e843f105103b660e90ff0ec61e2c3b386d30eba1e0435d843f005e052441480719816173c271818b0fce012c8808487082e134c038863501da)) (q (ReplayFast.packedGroup 6 0x77c3f785030f9a356c2278bac815702ac63340eb889601c2055c4931abe01c400b84ed09de126464d80ab01d6045430492850c8e355c696849f02aa2832075c07101d613b4055844b21f503ae27680ab21f610bc24c8c9b002e06dc348800522e202e40f980eb1a5a0ca431f81551002288c660830f262a3462075c005017202ac24c8c9b00e2005c27682211982200412c8d2105ea350a055c4931abe126464d80eb006202ac1fe8071002e06dc0d4814902d2046411086e30dce330438481d90d7205943e1800482cb01c427792851aae014c0c54115800a20ac05c8071002e1a14348862f0ca220043ca40ab8126356a038c115015605ec038801702b205944cd8d6f015601c400b899b0a6648b4105804b0f4905ee24980ab00e200b400b81650932266c00b8d5f02f6326c36786e708ad05ee674918b0f4901c6038817b191212640388c1d02ca02ac00b8cd9102218ec9d48cc082f701c460e8165021605ec2498ac9095633620bdc071183a02ac0ac817b000a3304015810b02ca005c665885b01d644b418d86e309ee1f9c3b4417d90224e7a0bdc0171982149c220912d1996124c5648cd902fa32d2055c0ab022b30d408a843110c504560388319183903b62ec829a8157059408a80ab06ce03b42078071002e05ec0d882f919b2266c6b741b182ca0d9c20784510d1a13b40d881e314ba054c65582f505c62fdc64b838f074e2e320f1c16506ce103c038801710c2078c66c8c891982124c17181530905078e34681b103c6054c2608cab05ea0b8c6018c97071e0e9c5c9417b81560594076811506ce103c0bd84c705c201c400b886103c633646448cc109260b8c241c4dd19961f9c42d910f0dc6149c35d882883c7121411481e285c301c424a82f91b1a336424f866482f705941b3840f08a21a3427681b102f629640a9848305e60b8417c8d55071e4b4c56144838d1a13b40d88cab05ea0b8c5f88c97071e0e9c5c5417b899a05941b3840f08a201c400b848310c2134c66c849305c6332c42d8cb502f61b8a269c68d09da06c4242849305ea0b8c52f838f14560e9c00b8d431a92325c29a912c890b005c6b78cab093614d48878ac9101d120e34684ed03620bcc17082f91aaa0e3c4f383a5145511460db81a92749103e0388017036e13b40d482891a4205240b3810b092a126466c8d8d0cca127c5a08b4315121f94353821782f24ff2076c0ab02ca04541b3801708a20a2431b800509da34840db81a902ce03b429981490416005c10b899b19d503b624a810b00e2103c0768cc088a302ac24181290156120c17082f3021611440b28071002e12142078cb5198232f4079802f21fe41ac298875d0ec61c9c3c087ab0536493438684c7097e27a2242c165002e00b4114800501724ef2241c4830bde126a241c16500e212545648483090a12ae2558cb4890b005c299820b1336054c64d4483892a05940388483090a12ae6448cc1090f054c0be4485890612542428153090d1216242848790a2313a242c533002e03a491d4483959211f40b28071002e32d44cd867a88a30594038801709da13dc2e688110ba2173c216845102a6082c241849101c6443c34d4483885a11440a9802d19ea35c410b926f000911462768d04885b12541708d1c881f332c24a8c8886cf15fc0b280710d0a1a443248aa902a60d9a1cfc02d23550d9e2498005002e078c6608ccb1552149c896411582ca005c0db868503521a4408a839f0c92126430481670467103c5054115815604542b08165002e13b41cf82330b9210b43f78367166a2a1c2d292ea885b005c2768bc117922ccc55c8bd1093e0d843d48b9886cf0d9c1b08417972e13045194233802e13b42778b2f177a0d9c119440f802e13b459884c116650e7e00b81b709da06a487d816702522cc4106cb33097e0a2208ac83700e2045466241658872218a055c1b70d0a13b40d48691185a02ac0858165041a10bc87d84390ca220dc697420d815601c465c880504190c6600b899a841b34b400b8535225a34cc2498ac91a7e05f468940ab81563252105c02d1a99078e00b800522e21b3493940ab836e06a40b680711972005c24c80ab1a5a10bc4cd41858b3a296a038c42d043601c40f18d33030a082c61680ab085e005c015880501d6046437286bf251a1e4c024909083c7086c0c2820b00e202ac2178d3f092a2b2464a8d131a5a20140bec53110d102ae34284ed0d22193487d4071843e061410d800514ca31b40c2869104361a14325800502fa08341058017036e01c40a8802b147a078c1898d5505ca0c9c6938a2301d20c3c08c804d0dca10ec35f80aa86270ec44f641e384160614348821b0d0a192c0be8c6d00e2054451e8d7514d21abc2768a5d005600140db852503c61fd402681f30652288c189861709561e1c8ed407180e2081c67c4071800a06146248525017231b400b81db05da01c41fe85cf1a1a31fc3e485030b2a310a176c5d1061e2d248518d0c82fb0834105818504361a140d4869107e60a0c1df827b050a0e5410f80050c9631b4176880512ee28045318a2f02fa29b2176c18504362992106c20b030a086c00b81b70d0a1a441068285043e081c002864b237a0ca467c828925fa218431c85650ac631246b78c3f0811083610581850436005c0db86850d2219341448a1314ca) (ReplayFast.packedGroup 6 0x30e08f8125018508b6a0d87db1d8d08961be8b608443021c0028466841b04ec0b44061818609e202ec06100ba01e20f1c525210506e6298912e836f027c03c41b18c424b520d4c3650c9d062e30f865082fb05f40ac81531d8905f66e581551b65001600287ea82cb00142aa4163800a1bea0a7c00517e5052e0028dc682630014425411b800a176a08bc00527a504560029064820b00148584101800a45da07bc0050bc903d6002810081e3001439740eb800a155a068c005214d02e600290a48157001407b4087800a1a6203cc005037101c600285e32511013e3a6864c809b00143f58428808314943cc85fc802f17849404005815601c43428691009a10c4027849f000a005c24993e3092a01c422581b709da06a4043401780e2112c0558c73006a010465080ab00e2005c34286910932363403c862f0c9a41ac0b185d1085a062a03cc01709da43ec094820c808301c422581b709da06a4085804100f2021e63d90fa80f318243cd818a8083042c24d4005809a013c24f8005189e010424a8c72800b02ac0268431009e127c03c8087000a005c05c8cd90c6e05f205cc0ab009a10c418c40878926021c6654079800a0134027849f015610c40388c6d10861d9c3b1875f0dd61eac84780790172124c8b88221240e34ca05cc0ab18da00e48de80050a4e005c34286910c9203446c68ac91a4e03a408c88550236131c69f818701720a22068c0ab0a4e005c31b939f24ce0a242e6849b015600e400b84ed1592124407188550236344c0c380b985e2203203ccc7309262b24642926718b10136055807100f2001421e8527009a02e40438cc518da00e4204875f211e481c1108d2e81731edc0384087863202aa03cc07109de4a146348d7700e213bc942825d044a3312027c0ab00e213b42188079009e021c5e0844b000a02ac21880b922e242ec35d875d10862aa205cc0050d0a13b434886491b0218dc5f74087815610c403c804f010e0014055843100e2005c4cd8cc718da088405c81551a61021e276808701a203ac87d40d1810e02ac2188079009e01c4068844b015610c403c804f010e03440d481b701e205a4196801709da2cc41af87ef172d03c60558431002e13b40758129166103460a48071000a02e462781631a6218fc00b9336817302ac29380b90862005c421910f1af61d72043c0ab086201c400b868509da1a44043864d0ca2112c3048b30810f005c27681310ba60dac5924079802e1a14276869109de2cec5ec8bbb00f21824326832d06c21fbc5d0407980e2022c078404f815610c427684e308be117408280d1009e01e408a86a1022e021c8f5879d0f4e1d140a58a5d14ae195c07a81b709da1a44193828d053a4714515414b838606dc27684e30d2213345f581790dc22dc4193828d053a47145c64117958e13344f3411597ee133452f4087865a13b427186a123d61e743d38759260e021c52e8a57146e195c1a580f598222872043c1c309da138c2668beb175205e41a586e116e101e60db84ed09c61a445f78a5917d22fc456186570d3a05e40de840716de01e4193832d06962e9c1e580f5076a463c3a786310dfd01e60de84ed17d205e4271828d053a2e2c1e6933f238a052c991404f815610c40688071036e13b40d4804f17de2f0404389c9246e01c403484ed065a0d7c03c8ba6809f02ac21880d1036e13b40d4804f178a04a440c8169156a0cb41af8b97076a039a027c149015610c420680710896001429384030eba1d8c35d878b217613540a7804f0e962992068c07100d2005c276828916622d0c3538d21010e265406880a915110416055843108be01c400b84ed022e05940828b311686021c4ca811508ea2d120b2c0ab086201c400b868509da138c348813116622d0c50681c915122d1c0bc91eb0f4e1d643708b1702ca112c3284165802e13b41968355260e2c92098c0710d0a1a44304864d045a192208bc0ab086201c400b868509da1a445df8b410c120592082c1b7035248e2078c4ed09de04145ec40ab815601c400b868509da1a4427780f1085e4b146ab8117026212f426484cb05122834326836d065a1fbc592411781e220ac0028071085e02ac08b84ef09da4b1441a4117836e1a1427681a90d22193491b90fa81e31a14055869109da03c408b90fb0c924f8c038418b802e08ca0bdcb33097e2cc208bc0ab1ade045c31d88331a59045e0558017036e1a140d48691022e193499b8168822f02ac078817b029201c46b7869b002e1a14348832d02c6126c64d847d0cf60d8c144864906da08945918cc1031603a400b87c90f9e1c9c374829b022e0e6c073417b802e1a143488bcf27ce2cca078c071011603c4055868509da1a44277817b17b22944263933b17c1062e29985fc82f703c40558d6f0d3601c400b86850d22112c22380050c92355c2928637129e05ec5fd844f1ab505ee1fc85fd0f921f3c281878d08221342078c0ab00e21a1434880f102cb112c32440f180e2112c078410589da13bc1ba40f1815635bc34d801709da13bc00285250c6e17f43e5908f107203c40b2810514a505960558d6f000a18dc03884ed022a037c4e6411580e201a487140f1815635bc292863701721a6c00b85fd0f9e1ba43e486bb051201c40db81a9029204a424d8c9b02d211f4000832d06be111c33d80f11aae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213612c8eb890974e7482548499d463dd412e90548f532ae45e487a917a11e9e76d82c11f3116d62da87a6908b1aec20c4843a0be097475d46538ca60b5415d90008ca73de415f8f4c845b194c116483b946e12fc51e46f78d1e1bda3fec505225503fe07f87fc8d0f1a4c343864a90733c047b082c11fd520de2e88ca680a31fbc5998bd11572291c5e4817900a11f3e9b785e10553040c07f87cf055120d683086df2439046e8b6811a90670d049814831876e20be1de83b11659041e07d8106905720ac80f8431204920ae21b843d2039208601d8820905319d48c94209841242ea125c38704960aba412d32d09f91cae185872b060d1f5e01a87d6904300cc01b8e2e9013145c12342db887e0b6a04dc44101350a6e21e829a85db0b4417642c5858a20223f4c43923151df61d887e8812f0fe404b43a983820ea2366c1c7104109de13b86cc8d3b16cc3be44498d4a1a721bfc44927d50226031837e80ff020c03f808900460092075c1f301d5063e0df818e8753139c1d448218b4e437a1e7c3b318ad03961e780e4816f0ec405b481d85a60b547824819813a027c0824197860e065c185481786460ca40f3862890230cec52545d38ba60cbc9af480f88724072406c341066e28922c1cc070b051a6e34d8335866a283c1978a1e866b0cd419d8b18900b492c197833b14312006535833516f11ff608180788fd7405c6fd8441202906665438199157919de33b8bd0898b28e42628ba68fcf27a42628ac283332a7455f819915291a6634c80868fcb1aa41f04125824a047c01240eb8e5203aa3f0c1650dc11f6e0d580a10e2d1bee1db8a8507662a4236aca330df628e22b3c5270daa159a3e1d1a90f850d3e1e483c5053a0d3a3ebc0391c451236313855e827f04fc246441f8c4e107a3e7c3d500f10f1e1e38f348f9700ec92f47c984a2097473747b785d224123d3ce6716ae094c12c8f448f4b097412f8f6884ab399412a8e848e231c4401280ab02d11db62c8824487331db41cc8a9b074e2ac23cec04b00923e923cdd0211d0e095c7df47999b4a372c12e8e048f2b0964747478f84b60974742478d84ba40823c5ce4b04ae3d0a3c4c2430bb6053a3c3c78704be094c7e34787a032095c7de47839bc6095c7024781a1f64d948f7832a8ef34ee43bc82571cd11de672082511cc91dc609d862c8ed30e143b483d502ca1da41c1804c8d7f37442a4825d0d7d0e5e3b6839687330e641d98aa28edf19ac4f7476d87620ef41d28b828ed30914121850f26991d8e953870f11d51d6e3ac8a4b14320cdc51943b787560edc1dc8ab08eb3362c19a834116d119260e289808c8f192432345d9900e176225dc01b0485123624684b4891f41f424784ba8e9727f49be8b0c8d3b1a9c34e8c008e9314c429a93631f1d1d1619e832f15311cbe5578a8506662a4a395c29d07891c3634786830c991bfe32f866100051bf62a891d08def1a2437b45d58baa053a37dc4bd146d0e162c883848def164c31445db802a176a1c2c38504891b9e5cf8b230be62e7233bcb8516ce19dc59946e584860914006850721091b8e08d90ea83631acc0d846e1800a10aa367d28305551b3694a81a5264e143c08a46c79eca3d241628ec48d7f1afc6d584412735178e7b185e31e050d3e1a791788d7f3a7c751843b1b51078686081e08d372c9c4248a388d3339c4313851e889f113c5d84691934a0cdc4d8468d8d1a3a7c21b8ea28d1b10f43fe46858d0a3dc421b8f748d0b10f42188f7e89c7138c5dc441f883e157a33dcd9100e9160e5ae8583176119de0cc8bce828f07244b740f58bda03d424581468ccb198428f465782b205546e04649962605546ce46479626369231ac6371d1910a60b284288c6318c478a8dbf086a3c6a318c631088210cc6de46319b7610ec78946298c52189428f461784d202b41ec823b07061c4403c4539a4e214e2301c5431cb517f612485f78a2e0aba2f2c2f50791178e1608fec8bb7006c0a345d982aa388a07bc0f720e117561c18078882f105c5cc45d396b20ccc5ce45cfa3de15222c1c3391471158e1de8a3e8aaf369474384351d110a36031828c89e713cc31f863b2099155657383351401152683f92af1c2e10cc70e43f59fa215241fa8de68a9310cc21a8de88a8b02a455244d38946134c81744fba7663a32279d01b0c6e405a14cc6390a4a0a62277cee302a23efa020c5d10c6e0102271cb63067228fa00fd2f1003d136e26d84e289db4e5c6fd44ab89da12ac55244ed87660ec455f44db8766261216dc15324ca136c3b3800705b5138e4be83bd136d1386166923a89bb150c7d244d3a07a110470544d1a0360b6477d429ba1fe18dc14d875e813718dc04d90fe896325fc1de89c289570ef45cf449f9ed611046e6449185a23dba242caeb13ee0d0457d448381f6009222fc45f1c9a148c725445f8a5214bc75c445d8c120f22228c9a113820cdc4d5444f86662d72216c3c925fe0c1a208d4010511103e07f814681b3281c5bd80d8880f2e9419a8b6c879b14cc27d43cb97320cdc5b343678b9e490a1b0c61f26690d7e0bd82888697180c027431b81ee0aaa18cc8b106323ab41278fd68633094412e8e6a85e313145f8417b82f613242618b4285c706040bf802485c312f4592429ba11e15ba146c4b1238508ce1eb813900f1) (ReplayFast.packedGroup 6 0x23261d991928637232418d48e581522b5a471ca1b14690286876888f0141237681182c31fc922c6075820490330cc45b14109821206840b446598cb22e3a401c9e9241227b234ec8190e61030e0d281b3018605a22d7c2c71161101e46e840689071a7c401424b813e092a211c5af084508fe35193da8183030411f4277835a09da062c0c50d39079e0f3848281eb06cc07a448f8a12123a470c1bf22d5063e1e8818e91a70b3c80a486790ce234a46fc2d72576419a454c8a9071923761a08b5a8aab155457748db8b4a2bfa46cc5c5153d235e0548a8a83fb07f403048d5801a31e23edc867010d0c9e3ed83268223149408848d38446021a402c1c91009233e0fe828a903b3a1c4cd8e4089a307f486a44918c72078a16bc2d70597233c16584911d8d0b2e16582c91da50b5e268881d1eca0b5c76243a58d020e92466c5ff119923460e69328919f0b3416382cf1e2123368338397104b13cc144437986f205b2153c0ff054d1a862d285a713f119ae350866b156a13044f2439b87362dfa083c1071049232e00793088b4316847bc85251ee923261ea82a688cf016c2238466918b3c541608ffc918710cc6f848c1a06e410421a8e1087370e6c2678b80917b08b4381474b8e96230445e8a0091831d2c9be8b0480bf027402f80c6917f16944e242bf9ea63dac15f8f8c917b12fc26689fa917300bc01c8db28fa31f4486e45e99c2241346959036874317a41d09379157d0e861dd83a1171122de7b587e78c6e3dba350c7e7099612f44f3448d88921a843558c048847108c24648b5852610fc21e8c3c914b3d9c7f882c3206d1b365938b1915ba283c3668b4c8d331a04344868f0d311fde6ed82bf1b9116461e893f48afb428447543dd9f4640bc8198ff10fee40c21d2c6890d1e1a4c34c42a985520aaa1c4c3a5077a2e22111c5910712088c0a5405187ba01442be88a525e205aa452c22f0afb15f41ee4831805e012447943cb87962f3a348c0a90e5d15265998bcf067a2e6226dc8310df5128e90b825f09e5122631d863f1d750f7623a846d114a122414285c900a20a1c117827f116e11fc25184db04be02a42a4840d07ba22e455543dd839a22d41d983dd15822a0405992868947134c2518887117a43f434880a915560cdc54b48bda2ae22f405488b5839a2ac453a88b5154d22f64db898712fa26b425393f0917722e45d983bd155522e61d983b115a112262e48051050e0a1411784ab10f2122445bc8ad02d517c60e685f090f315148ab8878914b16dc2e4822f050a11d445b88ad114a228425548b782d6014245ac0b31a8122b617d83c8889f113c1448b27066e2c62455ce0f086a40fa441cb71065e2ea2227c44f065e0cf45bb45d38ba6220a0dbc09d036d220e1448b15066e2c8a2b1c563115a278a2b1c3b10ac512267498e571d32220c6d3447f88fe36b421e8da888ff10fc2218ea288f3122423c847e8aaf22ac2ab43f58a920fd41288dd090ff187443f45458a8a26aa26ec54109b922ce3519300900320045d948ad876627ba452d017202a37ec22088a4902322b49b08811051122c616a90228f231e4420c48af81520e361c68a9313c60ce455748ada3fa2e72244d01f091237f2455c25d258d1f6e0d987da91530ef41d884e2914f28fc19f8bb8914b405c6fd90151f3a00bc92f4861837e25ca402c1cd038625923acc3a517291b561de83a715411316017803b1b950146143827f050a172402884750eb2193c95f85f90c3e105c3048335900a0cd443084cb097a0cbc50e4417882e1b5426584c48eb343ec98790d50b06267c3ac86af0996132450080b10efa4852276ca5f14d612fc538429ba2ae160a028c4750b922284142829b0c9e4afc30f84170c12014214dc4750b92228411782850b6e4c3c02888a109da4bbc17d829a89db13b41ca82fd093611f48ab87a889db12ac276429b89560a6a276cdfb202a3e7427692288eb31d6450c833714950a6e80d9017202a0a6c6fd48a3855e315458d48a19142407c2218dfc914310f421f8e02913f381c16c8db6913b3d3415c8f7890c7218c16782b91b91218e6fc82b51bb5203e7f28f5b0586408a3b7c863101e37f2245c48b093519ae3f38ab8873719ac3b78a3f073628c21ffc34907fe07aa44dd3691d19221e8f788869133110c70946b583a61ad41f94895851a11a2449c2b10791058e0f28162834f069c0da816c91230fb41c28086911f0694888488d8842019a445c5510dc1222617389ae847f08fc13c4887a1aa109486d85590651220e2938882910b4a4493b8712910730fc3ea4881a5221c3c0f1487b8b6621ea14bc0e9052d21fe30f842a90fb0c94146832290f7031413c4879937a02a455c46ed89661bb425a462d810e059431644d58c520c921a9c35309a91d1e72787471e8d21de293852d205521d678188739dbe095c71547958b3a29c23c3c58f0b22034212ac78704aa3a3a3c7c78f109e1e547b1486d94921674526432187da0fac1c2911f269641bc04383210ba921ae07f82ae90d316745e8478f909e1e3c57146019806131c5f845fb8c0213dc2fd46358c6a3a42433c275269d217e3aa87c110bd218e21f84311bfd218625e84cb1419216e42d8cf290bf16742df485b8cea43ca268c4d11eb1214607f82ac909f3a147ac825d203107560ea86b307e5)) (q (ReplayFast.packedGroup 6 0x27621fec2290cbd07c61fe81f08b031604a07465f842601422fbc4db22ad15c605885a70ae1176e44391888ba73d6c257c78d1d0d116659f87da8863389c71b82511c45103e41087d687c34e4422c436188b21f1c8ff432b969a0cec533431d80ce0a1c9cc4309a492239a153c20700a1031e02b80c6845b10fc116424b957625fc559851b154908b62188e1a81b74e3455e40b99f52221481a40638452086c23780db00c6019c1b28477017223541ac8283065a136c24a936704fa16d4123850f06c2174c20b80e7017506568c093ad236102e606d836501710376433937a81b708a4141847700ce018c13e821b032a0dc423780dd01c229842da80db0f01065623b806722be0bcc196828708de16d41188195261e23b41ef87570e9e1e8c86786930b1a13c2031c22900c507862d393b4832b22ec03384ab261e0ec490a41458bee2ee41de8aae817f499c70c407b9bae054c767406384360a0c10780dd04fa03840ca80bf00c60d941ac84770b6a0cb414384db08de01ec116865f0d9a4d9c2ce8b3880f70aa403d85110099018e2da806700c605141b84063869a0c241258063081e12bc24d40bf88ee0a0c05f83650791067697a8b9a817f0654070827d0506086c196846f00ce4c3c14386b7072a10343b4811d017e0f843ab877f22ae2bdc8c08bbc832b038413e80dd0506086c0ca82a706ca0d6423b85b500ce0a1c98b846909b6067411682a903c2176c125419d89a62cbc59c8b3316462cd42d2819c854f065407080dd041e0a0c10d8067054e0dc42da8145828a22f406dc31d01b50516195814501b7036c03c42a7832a086c070827d01ba0a0c196834d061216d4125812d089a019c987846f0fde1afc05d419580ce06541ac847726c906561ca821b20c6038406e828300ce032436083710c5e1b14153819508ee1afc591915716651b3603382870d9a1fbc5048adb0392204a362c3f506321e2c3628400832b3c740ca908126361b162a0804b00e623a48b346c184360a0c196806706ca1afc23b930f093611f43f787a88bb7176c404469397c246c4586465f9652039c5a645fd82a63b420c3c1871d49174e5b28a4302662862290d2970ad90a9e1be82a68843059421543dd887e10f46eb43a7809237ea1cbcbd7173e0cdc5b54387a6320c2a0b7c74902dd0b867ff905920aa3ebc14c90208467396414c8e7883a33e8c81b8ff1053240520b3c25f1b990476200829508821e2a04fc09f01fe0e1c2fe40db813e0e1c9588850817f4c2c9ae40bd93e602f482b852b20a902f6291852520b101c60388dcc80f70e1c15340718fee0aec16a8df880cf019c0b3801100e206cc05e80bf0e62036c88a407181be019c0b5849908ee019c141816b025201c414381d102ce01ec86490ed046609f408e839723be193c10f90670ac209f4141828705c104761cb83a7023a2334463882e874f087c37293670ba60952038c06704fa0a0c0b3816b0252074487681a72192052414380710c9e158410f821311160e9c37d82e18fce455c17043a7876e213c1d381c10842455c5cf859d17350e9e96582cf118101c6033816b025209f40e890ed0466059c03d81a721920a1c1d3838f0cfe1a2c32f8071050e019c03d816b025209f41d3828302ce07440b690c90292032423790db06be237c1db821f040e46b41ee84d30a424bcc2e98dfa874f4aec284920302390e261c48abf074e2a722f4c31908620a52212c72b0791059e06f8166884323bc5e64167a68e02e205dcb99177a2bdc55c8bc901762f42093c401052a10d418c412185a24a2a05cc2830791019e06f8369043608a40b3849902ce049c090812900ce1094008873703a2108405c8693092a43c2210c6c102ce0cb40ae8129024e0484033836f041e109400881490192027c012804526d6108426d9367038217a49ce87c90dce1fbc5e746c182ce16d4212c129079105fe6e784431ee9019e23b8167024e0484114820f084a0574094817f01ba0044033802503a2052406485b5013e02e41ea8293116a4a4c1cb92f3185d109e59383b1151509e68ad827910f64832212c17f04fa11bc2138425002a143c12385b482ff07440b3815d045209f41b780dd024e04a406483c107aa02e4362817e8c4f14c436041c19eda40d470784d91f51059e1b1836903a2059c8708477245e11bc86d812d065a0a1c1b7827d0452136c269835f114a07020bfc1af035a0f042ea817f0302189c02280248c4f0a543c58d2b0801160696292630c4e43c208ec5110a12160408e48e7a2b608ba0e0cbcd0382239a2fbc3b307622b5a1d4c37d0bee4c8205dc0bb075123a629485250a463e3a170c2e116451f9e56e8b27169a23a454547c98c6e1f243f348f584be392a476c84b0c6e1f9c82787c984ba3a723c5ce430f161f24721424b80f203fc12548e791da239a0e0c8f517622fec5678b0d17c24b740bc81c091eb4c2c2b28bc915722bdc5cc8bbd02f24d0c0e0c1c126e123b647688ef09862ec456788e9161923be55c8af711d22e62476cba715862c04474c5a7229d239e5e68bed09862ffa452c1d1245e1fbc99e90cd1739051e6cb814690c3365c45281c5136106f60de88608eb3094473946d58daa1d6456b48a59b2e051c51c4591838a1642417c2450b6907868c481e08ca7194c45246fb905e1bea0a3c1cd028d) (ReplayFast.packedGroup 6 0x32444541638192058a303c0c90f0d03fe06480fe8237032408d45d5819217522c7c0c90fc115f606486e08a4f03243714429819210a202ec0c900b908860648220809b03240264005819200120b2c0c902c9053e064814e829703240a54131819204c208bc0c9022d045606481148a43032484a410581920412080c0c9020103c606480f081a3032406840ab819202aa043c0c9010d01e60648078898f05e467e4337866e2a52230cabd170e2f4c4e08c6315f510562198318880f0ad41668ef51dde10cc778435b856a0b3477a434f859e1f6a152c0a9153908668ac911b06b60a941a78461098e08640b542a5854a0d3e1a78fd3080d0a9688d82a5069e45641ad80670046181c2638553082a147c2c791a7043243b2263c34f1fa645641ad862100ce4afc46744158192154c33280d0869f0d3c35991590c42084c3fd434f8c420d3a203c62122b20d6c0338415119d0d2e328857706950f6606481b70e210f5e9aa8ada852348f4856911c826701dc78340d58c6e1f6a03bc0771b72087420340af8a96014c01d81db0a5a0fdc92787cb05da266c3ae859504a21aec84385030f9a106c95b88eb23620ccc14881330e6a45d203bc0af00ee0f6476340af9e1a01dc10f8ec680ef00bc787852d098e3c34220825d04a23b84308875d0ece1d7c35d90870e861b4c84783d71e1201dc76b87cb0eda4a4440f80b121ce07148c180d480ef3c3c138923d041e0c3477d81590c7e44241a3807500ee16ec0578b1e898f08a421f8efb02b2084c26c8ed6880f38b4787825d1d8d0f6610d82071df64e0476b43d7a4ae30dc26390b680c70324031410d88de04321eac3d507ae3dbc12e904e87af096412f8f8e87ab393c75e825b1d390ace16382b305923b0a1e9c5c7276d0e762a187c885c701f404082e2858b0c3c2be42938c721f6a06dc0db242a34f44f4420b880e238c52941a78a5e082a012c07d01020092064c1a701920a4c61e821d18a20a4c0d380c9187a087429042938526089c1ce82c50192306c12e8c40873b0b146284293858a31441628293196e097469c4293858a314414980350e520dc62a1886e85db149c8e442c581920e740d3821d04360a9c6158c2300ce0f4c60b925d0e520bf41728c4505da3092064c39d034e0a4c394804906e20a9c61180c91a56308c03380c904361ca469a83d3194633ec16286d31a3e1d9c93f90af1b250f4e1eb83d305f64bbc3438a12858b1ca418783d702a20adc1628a0505fa364a1b8cc51034e4a4c3948049052600bc034839d03e60f5c1e9852108820f64064806707aa01cc31786d30ece08bc1b882b105e60bd43d78c87037233521ecc293034e0e74290885100d21ca40f983d90df52146394802f0b6e2022290cccd04ba363a1feca1300ce25aa1eac049005e149c2a184410a410e761ea83fd043a086c1538c2301920a4c1ce85270e521db4609439d8a4e1ca41ce825f0eda30ba1fecc5107fa214466843fd84be097465d43d5834e363c0d38d4b04be31da1cec72918824e0469c41a7843e08a443082930e520f5c1e98cb70456306c1ce81a70d1610fc365875b0d76421c2228cc311d6208c1878cb2873b21b42bf88610456306c1148cb707fa32ec14983d507a6056421f8a2914660e74526486d845608a40d3486183d22184628411381d2044a430c3fd04ba214612c8d4e87fb0a4c11583fd043e03244288c1b0e520124668843f26ad214610f822905260f541eb83d918a209741278d391a1e090c00d83a9108e348a417c43f0471204e08086508fe706e43b386eb0fe52026220925e8c4f189c250476d8092345a28ed34b0a39059e6cf81671bb11b964348bcc8b5b053c3b6934b0b5a021a137c5a704dd15b62a084370ad9146617d90f6891f08740b543558a2e123a07bc51901ed007600e8354835f06b40d7454d8b1e1532362c52726ed1a2e01786e4803f15fc00f42238cfe088a2d6c68f0d89051e0a38860837b070c0de40c18b5a03020dac1cf22be019c46840f5836a03d2193d341064d14761e98890891f1474247401f86de007a111c68b044515f62be84188dbf0dbc32745758af215d2357c2c71335035e06b86df02ed1a9e35786a70d522e62357cbcf0d5e2e723f3c307032631523edcf230fb61f9c76947db90123c64791852d043a370c1038edd043e3c843d987da90133c6401d802f1da608746e147b3888646cc3d98ce88fef18fc0ac87f48fcf097471c47db84363c123ebc2b5090109e68ad887b279609e20a0c1410645118e3ae87670ebe421c3698462882f10fc296823887fb08ac1fe8c22866b0cd420b47c9a12e437232cc067050e21b2254c65909511f1e138822e8a9b09d42a641af835606bc2ea43a7874e3e723d4ce07058637b20c3c1871e2d1e363c6825d04b6395a3c6cfa904b239823c0c2d705111a6690b84de864b0b9c19243558a3e16c406040558d660d5402a44b38d3212ca3a4c1a5036605a2030c9c1137212fc4de400d8036003411d80608e6f10fc4cd47318a6600b494f46fb85160fa411746e5887e33a2240ce830dca12047ab46e78c7e0a22153c21d054d1b9610f901104363fbc10e8df9040e3e6c9c09000854f086c15346cd8d5219020ffc1ff05151b160d988948d83300c8ea8ace8d7f4a8431f863b1f1913be2778de48d27073483b465fa552))) (q (q (ReplayFast.packedGroup 6 0x1d7c847875d210e1104298803507ee1de4103913103b61db402490dd03c6033405180cb115d08de3bc8ca5061a081c86e913083bf14c401a83f7064e1de411b82571bc63ee40ef85d1043e3f14308875d040e44c42a188090b2a140a11bc3270ef23fb410f85d11f8e07747028531006a0fdc3bc902b25f2081c89888850a8608dc2819298864f08743bc41f1a10e150c86e81f1061a430474542e39fee44d2156c6f7064d079e3278780823f047c07d8d6a820b0d9c1e640fd8fa243fa04ec1331fc60b3415b8f4a8103027407e848f056202040b5822b07b61e3c0828169909605a44268f8a82d3096c47a4105829210f431f83490e7e1c24082813782663c5c12d8ec8820b0a7c7bb8f6704be391204ec0fd0032074c35a87490a4205ac7e9848f07e61a0c1af82d70ffa339404e40fd8d6a019c23d81d301fa05b41f9868300ae0874008869d0b6903f609b813b03661ad4033847b03a60fcc3418469085614442828fd3027604e4094849906be46b446f405780b6015a04ec06708a9020604081d307e61a047e9810521e204ec86484b902d20874115821127fe03f404e8c55092e419c1828824820b020435a8fd300ce01840829347043a08ac3c781990c7e212a0cccbd7179e2af48e78bd2820b074c1f9868100223f4c39682ad0036019c13d86b5020a027442e88c0820b01840cc86771786473c40d8460810302040e983f30cfe1ad4033801104f60e249a3806905c6465c082838f0962079c55c83bd17a10e3e5ea83bd1575079e0e680f0820b29dc1de8afc81e3169c0589077230609b204ec1d307e619fc008816902da0b8c08280f1013a0e42040c1d307e619fc00883a110ba23040b4816d010201f41718105071e0e4404e81e69183074c1f986830d6a019c45ec1b308a9217645e81d307e619fc340915b22d223040d58135071e21742be48c184f6074c1f9867f002205a40b682e319ca04141c8850f264d22f60e983f30cfe1a0400890f10276432425c821105c64ffc8ca44e182aa138245cc44303c513963bf84e48fa31d9c369868a8f9f1f4430844eb89d61c8c13642ada18608448b4421583a608543a487ce801b006c00682ac916b06d42538aaa915f039435c48a58a5e40823d4c7a91b95227e01d88b8913338bc764825d1e2d225611e828a9123143c2838d728cc7198c080478794be12f453546a98d521a8c60244318f0e10c4768824f1dd11ffe5368bd300da27623c9c05308721ffc3c9488b84d2091a439c2e725751f5e46d93b48e670b3c3eb4165820205942264721806200ac6d345138516084c2894291a23a12b4148471d936225bc26689b481af073406b46c38d860f1a18bd23b0e16001c38e419f9dfa3c0c715819f1b6e0874448419f912a3c0401a852d07ee324c220861104ba1d743b38ec5210e1b4c4458207019a032c76a81db0a86202402490dd2522327c03a812f0c2a21cc11890e71dfe1c8439280930e66067c35c80ef062d225612e821f1d892246762825d1e05222e10392ed1da90a8e1be86c6848300d4017803b1b3d08061008131113d08066e590f91b6506061cc84db03020a8c28f8241234d050610081408aab15549308cdc90f31674436c867076621ae33a93b490cf1674464485fa1ca19ba41dc5ef079d00660d08018842b074c09c82148d2b18dc01b82d9079a46ac38484f90f5633822a6c46f050e153434a821f0b691a5611482830d2a1174386469584fa0a1c23786948f0b2ce42ce8b348eef128405b46f98b8e021a1eec3dd087e10f470f43dda0aa110c70b417f87ba05fa2d8ce87087a3a321eccdaf1b3e096c6d3405780ae11a21a7c15f07b101360d581a308da0132098c2cd069d03fe37c8131003616c407f4701843616d2086c87b021916c61398242815b09a405685b08df309d49a54591a6ea20ec26084cd175109161228590831f09140c740e5848a039233ec24523e513ae12286f8833f09140cf44e7848a19f2272c2450e01118e024854308c5016602c91e48943129c43c8619173e26ac8f585f10f3e066c8df40b797a226f455c8b990d461df40cd80b688a714dc2a88c1e848b139c2728acb09d62f74122846f01522742122c453189a1264122445398d6319401c8c7d08a61dcc20542458942091463e8c6518d6114c3bb909b0f0a1d748578c4d265e31c2250c4a109d6139c2728bfd15962f74236846f0b3a02a44e944a19ace09142988d7d2842496a07cc531094203e483542459b3235fc1228d6d0a5a4f846414245848a335c10f8d9510be110c6234861806a1dc242fc245043a335a3b8c52d0811091612e8c82829f091428e814f0a1e145c09c877090a318fc3bc460f8c7246a4307481387ce4d2467847fb81164d12116c7fb087a08b23fdc7fb087210dc70a47fb913241421b6c85f0c550a3e145836d0116007c14747e182f223823e6c00525651f2e11882608f9316745a947af8f1a38ea3c4c8af133d1e1e218825704ba3b023bacf1f1d9e097471a4735a5920bcc11746c78d8e1cd43ed82c109011cd616187748e5314bc2958f648e23043c09940c98192204a2d6c0c90b591b8e064886a836f03240db44b3819212ca190c0c906411166064845881bb032406e44218192108204fc0c9013d1b8606487888d3b032434e46878192219a111c0c9044518b6064862c8ccb) (ReplayFast.packedGroup 6 0x8a409f9199055e44d41f085e70dd90f8605185c908a60a0c171847b233244d417f82b1069610bc13d821f0c4608ac1148561055a05f4323825d1336195c25742ad8856189453382ad13f90b8e24c846b0c46028c87d80a30a6e35cc2a785c905c63fdc1a58043043e08a4451866307da0c0a1a5c0a30c46153423590fb014614dc2a6846b1ae60a0c011827b07c20d2c2d585c908a622f437e454d81460f84114821f0506188c11585c908a6084c23d842f0926061637681848697145c2ee834a87c309ec2e480a30a6e0fb41df82e30c1a11ac08d434b8bc24892156c9e918c628b20e7d0d30fd1010e29b82290146084c1418023055a010c0e742ad8c3a135437882ff16bd073e05185c908a6188c9b240438a6e028c2e48213045209ec10f82830c4608ac2f78561039e1bc41ca802321aa010c15682310e9614e452d85a721ce4b7c38f90cf0f721eec33785891805073e217853701461724109822921aa087c311822b0f6e06160c2878f02b2059a0c2c80309da0ef40c281c081471724051821f045608a40e781e5880205643bc41cf8ae6190c322822903ca181c1a540d1947e070c4f140a38c4615fc33880a30506158413e85b3039e28fc41f89f50b8a289c37f854d01a1073e0e7817707c20eac8dd45b3947629bc0bbc3b322ad028e33886230c9215fc338847b0146188c2b085b312f2259c2d381770f8a1e8c8f589648b6719c42bf847b0cee028e2b986430c8a08a406285b3014519de31185610cee280c0e189dc8cef07342d3914687c329bc1f08a028ce3188c53385610ce20a0c13e8a3922be27f42d385630fda29aa338c62313d2299c2b0897314d619c41b68a388ce309ec8bf89fc81af169c05880d68c4b2014312864992ea27ac0c68a6e8c4b1a848a34187830e40d2311c229045612640b546158c2a025230ec2ef1209025636687dd012917fe4bc89d7099a276a2f8c37517c10b166f08e13058a37ba0d3d3890e161b440d3928d1f59161e2d285868bcf125c18145898b4e161e35285c28acf087c3cc45358a6a2292298c6710cea170a178c83d0f0e202c17842ed8a860bb2210c05b08410eee1dd8710837b06f44028648894312ac05b84a10fde2a9228acce521da15f21bcc1d306f11186359846088831acc0274435886a230c6fa4435886a1104802438b833e36cc3458ebe83f70adc18781fb0e760d1218bc52f02a60c5c9c4419b871641b20c4c6ad039602a48e683b122a21df43ab806903361bd40c4810b02d514369f287ba876b2e741da8abc8a071d1c12e87588a033a4412f901a80af4d3c02b403b8456417c82c843d043a3e3c01d816f08121d7c84782111f6e481c113902c897314bc9d7410f80ce0a1c51d8aad021e2ca209dc13b24f212543e9448f8c3e1acc1b59330873b0fac14543918d8e0e44167839c890f1e5453644618e9a1942215c97512f225b42e2896684a7094c12f837a865308c443d42b98e66058c3a382b90de507c60f8832884673a9c1198ea2881f0eec2864143828622321ecc02f1011032630e80c8864309c419043558c460d520eec51503b906be35686a8834306840d7409f835a027a07ac1a301e90f3639988dc87470ac446f409f8342027a1d0c1e50d390a7614e832285470a8c16b439d85720b4476143918fb6120415b86c6833306644e0429fa4fa0a7a1c7cf670ace3daa1c5c3e902c70e2c39981631c9d0e26203868486cf20a49da418d8be247ac0cd818d0f3d0d7e2ce85a72831070e1de81c30b3a1f2433a910a84cb0ec405482648307169c0e38183094a1d5c21b8588864f054c0cf40dd88b2037218ac8510f1509ae3c5843706310916200877902a210c2120c27b0409059e1ec816704ba09647074237906629c419e8a1480ef0b341638076846b0b441678ed083e7169c36b86dd219e1f1413785c303e6179a101d2fb1066284419e8a6c83e3444c31285fe83c7078c56c89910511078e5728adb06662bba0eec5050a1e080c26a4163857238fa0b0c36519cd05760ae816100f1056e1208c5f2112373a072c227082501660ad80588063103c4108e4500623b22066c54105d9032e1df81d68147021c87a81630c9902460488e8701221de4051821d1b49028e05180911d1e14b41fb8e650b0e07743bc802f0882032c43a92ef0746081c898854300921db43e781df046e4a4473a82350ba20c5428191cb0d9603bc12280748197028c220802f01223a3c29683f71cca07743bc8255019603341d185d7040e003c898804901ca39d407481df252208d435c929883bf1104017852d0a01039698a936f0c5e0c341ce40cd8122028c22080cb1cca3a3c3bc81b90eba121c73a81f1040e44c2065c2550ef20ac417e82e507461fcc73a40a381221de410f8e8c81231de412a8091074600fc17e85d725de087c103879b001e009c0cf913110ee1e0c0518fc504ae40aa051c3f70092110494c908721ba0c349b780a304ae4fdc0748fec8147110402481db07ee3f1c7dc876d0ee203a4051914c81231e6c193877903be087c0658e052056024443a8ca5040e0c343e791308123032c7e3809103ba1de410f832725f240ac702803507ee06e43ae87670ebe421c369908f040e44c4442804921ba078c13586b921ae033407240cb8ef2077c10f832704ae378c7e286110eba421c11b819f0c22)) (q (ReplayFast.packedGroup 6 0x2b3456881838b3a062206ec28300ce457c00984db07be1d5c37a80e708de11dc070818304fa03720c1c067050e299c600840f17f1037607380dd00ce0a1c0c481a30b3a29ac0c18b0e81bb0a1c37280dc81c3038411480e108ee004c14381a50f0a037c23f825d043605fa070c47700260a1c0d2878508de0a0c06f809101c2069c27d825f07921faa0d3c21f0f1e0f0c1c187cd0aad06960d2801305060a1c23b846f034e037c11483dc834f4f145998b23166a15ec59741a5a042037c7028013050611dc21f84d6832f08ec22c40dd8506004c0338287148e2e645e88bcd278a0372046d3910b7d004e141806722be004c04688bb032e0a1c6008baf23222fe20cbc46f08ee023445d801300ce457c06f818917662e645d1869f0b4a17043e2877f04fa2bb48c0840d1b69062613e8188811b004c04681970c32019c8af8013011a065c43689ef099a2b5c1b2860904fa2a040f084cb049a12aa0cbc2870b1a019c8af84f116a61e7c33a85a70f72065c334827d14e9065e13e8af0810b019c0688477010a070c0bbc4cb173d02162658aa48027004c042808d832e06940bb808d22ad069614384771735065e26581a4810b004c0338085032e021400980670996158c8ab419789960342042c59d08ee004c13e84ab0cb22bf45cf84cd06c22f5c2b08160802711dc009886900260a1c2378477117609f406f8197069a221c0d1859d0b4a2b445878bb3229e47342b0875709a61dfc1e28085263a2fc20cbc19700260a1c237827d00ce068c2ce8b0f14d6060c5d94013850e11bc13e8b0b18022b345ef8baf22ca1d3c86791b104ae004c5fc41a580ce0a1c2b189eb14ce45ec51d41a397be16745f14193860e064c25d83a8832f019c18e859d100106260f087d6830f13b490f860081e70f1c36186bc81db03cc07640dd838e0d9a065c63b02b20d12046c28715aa0ec45db404d888e43ec06f82110456032c302860b0bde016c046802724da232c39c91e508ce0ac40118493009a1a0434483a50852164c23680dd026e0ba40c3850b1129061e41383c4826f1e3c31f816881bb036c0cc8137099643f42d884cb21fa176406e413792ee29a453891cf14d903760aa84cb21fa38ba026c0db21f6435424e8023096e06ac0d1804d08f6108c28f818904f603741f6878f02d218fc0cc843d030e121c0aa813681bb0374048878b052a10c431f843d02aa0d4a0c4d30f0d6e0884330839b22ae160c2548c0314d6133c5e8404d8356172c13f804d01ba14fc3c5829510de1de2065c44721f6037c936805b11961ce48f283070616122c24d84ad0422435462a8197070e0e040658221030b172c35b417d905608ac3b741478bea3d8a09fc1e904ba178c08dc2cd056a3bda080c52918120e7a051c30b060e0efc62a409580ce2af44e08b9d03122f4a021c21f00223f4c359862f07b601541b581d507e61dac478870d0c9a06942e4822b0202186c1d1815b02de010c23d84690f2e011433582f10f1e059c1de815907fe20bc7b3404386d60934008c147056208a405185c90426025486a813f0236004421780430c4615844cd82ad028e0ac404a849d02360044217822b0146172422982130452159c29a8f9f203a00b410481ea828f028c2e4809508a6466489a4095827e046c008842f012a010c311822b0146172422982130b22296c29c8147056205f440181e9030a00b439b81a70ac607020c2c6ad22a105f6158811b002210bc11580a30b92114c109856102fa05540ac914113360b141778dba82fb046c008842f0456028c2e48453042608a42b085670a6a4b8c03581eb13361c147cf88452039051e0518623027e14e42e480430b22046c0f48011012a08ac229821304521584381814710661e3a0a3ca5b0b221ab40f4842f10060eb40e0852f22a206143ce8239202904fe23b80108237126410f82290456046c2b3819f0056054c008842f0146172422982131eb63d8c797852d11e5046e008842f012a08ac05185c908a6084c114821f023604fc6e78ec91ee23cb43c984931ee504fe0be813f1b663764164852d225a124c6ea413f913e04fc3b384090a5a3b4479a8f810f26124c7c3413f913e1bac3698ce907160b2422b84931e61046e7b38f691eda3734017852d039e1022008c0a30a6e224404a80110c461724229811a812b028c2e484530a6e188c04a8ae91122046e08d90fa812b11dc11480a30b92084c09f90d50086188c2f78561028e0ab4128846b012a2ebc5ba861517fd02560a382af012a22fc2524095855e12949718679012a2f82157cba314722ec45ae930b0b0e1efc90d42518ac2188c05185c900860e548ab871d04a211ac66f8a35099a2e92156c58301b2267c2358cdf0415094651d8bb5099a2eba09fc13f072a010c2e480a30c4615840c2c59114b61ab423b846b028e45743aa87c10b8616941ba8a5106822f8209fc3950086028c2e486230bde15842c88a5b0d5a4b743a987550fb21f042e186790b4a190423585f08237124c25940438696010c13d821f0506188c11580a30b9208a42b082e308f610bc09f8185073a0fb4370811b226a0ac417f82ad02fa266c86c84ef04a2385a0c2c0a3043e010c1a582af05061724171847b085e188c1158453042608a40c242af8452177c24b8c55060644d209fc5c90696010c10f80a308a6) (ReplayFast.packedGroup 6 0x1640f0403f88ea00ce10e804d023e00fc2e4878b01be1ac406380530066079c104824f059a08440a4826a818f172401f878b01be11b408f804d050e00f402c815f0c9e4fcc0db80c7047a0a041e040538b92037c10b803f05060844799854b00a61e2c358862f023e082402681491d9e07ec0f180e70c9d037e0c980de83c73d4c73f825d201d037e10e804d00fa00fc2e4878b0742172401f811f0f1609fc1c28209050a01840f184c901be113a0f1c04d0b9200fc3c5827f023e0e14104828500c201f40f1846d0b9610a434241e3807e17241048033049e0b341444193843a088201fc24903c600fc08f8209009a01f410e827f04420e840c985cb03ce0e44373424983c608242e4828500c208740ea41e3807e16a20dbc1b7018e448430b8248818f06dc06385d481cf0ba40f3403f807e047c142845c807f047c01f827f04a208c4142822104120a1c03480e7089e25ac0f181cd01621a4c36b86db219e1e84339826c84a3047c142820904a211740304251823e00fc2e481d481cf047c01f827f070a0a1406fc2510067047c0f480df05fe00ca06fc0df03d2088413e80e7086109f6094804c849f38d412e8f1e81bf07a411085c90216037c3c5803301cf09fc0c940df83d20844073825d049e00dc0858221056208242db852904fa00ec31c860f01be150c7d987e71f2909f60f4810b0065039e08581e9044208442e4820901ce397c0798033021607a41588e630fce18e406f8e5c81cf17240f4845f041218f4383908f0b6e039c2a1863f0ad1039e2e481e908be082431e870b0dd200dc11082b1023e01340a4878b01ce4a3c73f40e782160ac417487e708ae3aca019c11f05d20ac410885c9041201340a4826b0b6e00cc22f8e251c5238d42a1830f0c7e0d142b4873f0f6100ce2db825d00663b6c0738f1e84d700dc135825d04fa42ac0748fb509c2046418784f718b509f62db8f9901ce403a135c0370b6e117c91d80e91ca639fc073c5430c7e039a128c2090b92058403085cb009a01f412886848443047c108804d02720bdc889826b053a0b9c174822104fa1092141cf7f1d56097482d427d8502053e0e9814e844308440269113023e09ac17484e9061a17242db878b01e60c6411088e90ec509ae2e48211009a45a4340911309d20c3408f85b703ce1e2c079831911d6421c3d6822127564a9a110c5c904220134274826a83cf0df485a80ff86fa03fa08fc2110b92082402686b5023e04e417b84e900c208740f3411f823e126402686b50412087411080610b6a01f42e585c903ce04dc13e844f051212f404e8883218211b42c0427d8606088c128c46d0851088602680310b924eac0b486b5042208242db862f042e079c255813309ba0a7c1c741e782d210f421b868d0f4a414a08fc21d0b9205a410483d50c72047c18581e6823f17240b4820907aa18e42da804d050e008c02c815f0c9e06dc08f802484130a142e48208842f4fec95f420981b6087444d843d0ba5036e14384a0809b0a1c104804d00b2479402d90fb092a12d2026c209050e09fc108828500d2085c0268221072a15544cf85830d261b6c3aa91ff261d01361288287042e0e5410482850b92104406d804d10561dda128c287041209fc10e8211050a49b415882510ef2501c1218b5f054509461588a130443435487d421784120a1c13f8211050a01a410b806121f64c3c86a8555133e160c34984cb09921b6c538875507c9085e10e878e8413172410e82850cba17e43278ce7066a11743c741e1807a0d3a0c9c1930615075614a843d0f15073e14a878b06e203ca0e3c2e9135d0706267924e834f004c4d541a587a213aa0d1c73905d605020cec1ef05d613520bbc73905ca050204ac06102ee0cb40ce84d10186204403393c5012a068c19e817a834726ac5cd91531549030e0bb832d09a243ec0bb83570d1e0cb413e84d100c2030c9a384f508a90676353806102ee2be42428aeb15f6019c4c4819d278e1d540d2863f0f8242b4298847d14ee490457a419d95d60ec453b4061833a01840d1827f034b2bcc57d41a380c209fc57b406180c21a9c058819d03461df455e8ab5097e2ae20d1cb9d172e12fc5cc4061833a0a1c030419d88da05dc19685da8307455c05b4177872e05dc1e540a58d46072c83987570efe1b742d28d5d0a364184678914f014a16643fa417782ee468419b83b522f62af20bbc17715d6060c1cb8189954a070c5cc418384fe2e6a0bbc75b00ce11440588b9d02ee1a9c42083ca82ef15140548336821f0b944d74105878a0c12073c5290f850196032911c81c322cc33a93b51721027604e82b3033e0b4c15e8f4881bf14cc08240dd8a6612e2068c80f087e1ea2042d35307ad018e1d5842680270a0c00984db00ce457c031808501a211bc06e818316a20cec53540dd8026019c143832a81a3021400982830bed021623b82830026136c1e48063065a037c0338287010a1a6c5cc8bb3175e11bc2ce8887115640d2042c2830026136c143858d010a0344087821717550346042828300ce0342042c283050e0212031c283050e038423b80dd00c6039c042c0851559039e141828700ce0674068c1c302ee0342031c2830026136c1e480df00ce0a1c5558a3917662ebc1dd859d0932018c80c40dd88de0a0c00984db00ce457c14380e701ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3b606f8e4481d3394c1608e24813318dc1ea40979b624ad41e5406f879206da019c2270065012e3bc80db024210c201fc47508da0c6c01f803300a100fe8f782110b6e019c01f85c9054e374201fc31b007e07a418d827f00a21724025902b039e11b423a85ce80970c7c21985c90636096c029825d0a5e0fec0f481d9052231d4746828504fe03b471a80370c7a1c1438587270dd21b4421683c9078a0ba41b981e301d20a5c186830f0622397c108923d1b5a3aac0a8804b012e044c35c806f037e026433e40ed8b92097412d805308660a440f482851112078c1e28373086a1c1439380ed092a3aca21ac5c9086607a467688488867172418d8433059e0ad4166825b00a60974148824f1d761d8473f443384ba3a3218fc5c920ba172412e8eb086370c6c2db847500ce172410d822702ff05fc12e83dc863716dc23a80670b92089c23f42918b920a9c3c541cf8b8e172c2e490551f161abc4cd805305620ad4166878b049e0e1480780fb072e0c7c18d40318ef200c40e7408784f62bf2032c0911d1e3a1c04984fb12021d9c369802f1d1a019472a822f05da01242078a5525de2c4a032ce8709f6081c1388e41010e266c3c782b1073a0fb407f846b00c9021e11787c701263a34221828b00c211c422685c70b961e3c1488385010d1066034822b0125095e2e9821d012502d616c819e812738143cc80b5043e024a05ac2070f31024e6fe8e031bba369412b82310a86076c2968c2921de1d743af86bb210e426c84780b51bfe11e485d84190d8a494c95b86130b4a16ec8d893bf0e46024c2c291f109ce196c02c40b59bfa3694877875d1c06377401a822f0a86076c21985b90b7610f464086330c5e18dc70380b504be060a05ad2ef033e14ec2068dfd18521edc6f680e91c02426c01a852d07ee024c2c2921123e2016405a865b09ca1192219cddd1c06150c3af908f1bfa14b421e856a84af378c12b8da4869714542a885590ca104d6596834b164e06345424109826a0422057c433015d10ae24f8f6687af00f41eb4057802a015a213c63711710f2e01d8e20837b05240de43c38b920f0a0c0c39503010d0643187a8854b0a941a043978b961be20dacab901520b22026c397036a01341e544258d4a16f2068c73301a1108e41685410c05105e57e8af705c6473c53b440f891218d2196c46b06590a4e149819e88173cdc12b8e3e833b074c1b4808b219101360e582488027004c0264023804606721f2c0130cbd0f8e00985fe8333004c0cc43e1804611820dec01303790f7e0118440804b008c012437980460de21ebc01323b10e76009839c87a3004c25843cb802622d21e3c013263d013e011804e8787004c28943c180261ffa0c0c02303010eee0098788816f004c05b428f80260a3a02fc01300bd0ed601185748763004c467424b8026092a1d6c01323c90eae00986fa8753008c37f4125804604920ffc01303fd0e9601184d48737008c31443978026129a1c7c01307c50e2e00992a88007008c001438780461d321c0c0230e790dd6009927086e3004c4cf436f802625a21b3c0131a8d0d860098b1c86b3008c38b428b80260a2a1abc01308f5075e00981d686a7004c4ba434f802626721a5c01313250d1600989968683004c4d443378026263219ac013138d0cb600989c48657004c4bc431d80262752178c01313850bbe00989ba85c7004c4c442c9802626f2162c01313910af600989a28567004c4dc42af8026272a156c01313a50a8e00989b2853f004c4cc429d80262692143c01313150a0e009898e8503004c4bd427d802625ca136c01313b509ae009896484a3004c4c1424980262602110c01312fd085e00989a68413004c4ec4205802626d20fdc01313ad079e00989ce83c3004c4db40238026008a0dbc4db0305064e0a98d9e828f0bd45af411b8bc6046c0a341839c12047e08f81830436373208fcdfb030637346d38035023e014c10383711bbd060e0f4816682f31674033411f9c120044708821f1b9a08a46fd82cf100d019e030811e80b30fdc8638860808b148c2b0936710c21d7c847825d008a37ec6e691b3040e377a022c56126ce05240b5825d10c21d7c8478523047201240228f2b1f3a44242ce92ef01363eaa022c2070ac205249b3825d006a21843b386d3251a05e42918239008a1d7c847875d210e019c7b480592212157410285b72186233a0bcc2071eb104be81682c31fd9036e3a385030b4502ee21a8ffd1ff210ec6f74061850a02ec03080da81770a1413f846d02f2060c196835906de1fbc5b38a47025e02ea0c1c5c90c9e05e414282870c124f140c14179850a2e641428aa5050e0a144d5818d173d047e0098bcd137e07345e58bd515be1e7c55d86ef02f24f7a08cc011045d037e12d82591d4901de29180290f650166134825725223cec1388f2a80a73a64825938500a640cc8258059026600e420587670da6037c706868b1f4e046403b82071ed5037e02c80de8233047c02c8133206600e4825840b0ece1bac22b904502aa04640748ff30bd6038c19684f309fa037c24e936706a5047e02c8133209640cc01c840b0ece1bac22b8493208902360e5808c81cf056420b40df843a04cc81988151ed5031e0a9813280b305a424c904d20660874706821b040e405c07e8fa680a7086c80b404d8046) (ReplayFast.packedGroup 6 0x14fc831816902ce1e3c0bf816b026e0564437839f06c23912181c22304e222c400a868683e709c4109828b19320c34103827104260b5c0b4821102ce083c3c7828b07b608c4181817f026e0564534834703c204ec50087410d5602c40f9837b0eca225c12e886104a63d9a181c2710422430c14542d784e20844109820f05160e140d0839d07da0c84075805d022a0df485987971932430c8598fcb26c90b2e10385b4816f070c05b409d86060274031429f860e0e4403140cd852a1e2c20086110ece1b4c0ad8319019a0cfc61b42899c9a38f441b8e3e8503083c3bc41b18d664bdc0d8427d88822364568426b8b3a0f92132c4470abd089616b830b00c507861b98435027606340f0416585e60c920afc63f0c763ae40088ebc827709ac1a9827d03860caa09ad0f5002223c2031c135053e018c18f818d08ad04d609a834f00c6070c140813580c604d454886ab039a44dc8a591af0276136a09ac0630152473c5a584c7026a466c13d8ae0827709ec539406396a2018c09d82cb141e0d1409a81cb07f61ab41b683b30b3a08fc2b093b50ea219d43dc86670bde18e436f828880c7018c1fd8345041e057c0b281350516072c1f3938f0ea2169438c8b3d10f608c41328a8a82cb057c03183fb068a0fa41b5827b05122b7435292350f76433c8cf870082bf0d2c1fd406382be018c0b2417d8b3a0ecc80c417ba19e439c118809080c704ec09a806302be0d141fd8a8b02f61584201417b868a06fc1fd84ff044904ee545827b07f60d1456e85a7016247545a84063868a057c0498b3300da283c09d828900c6432c0bd4063868a2a2c0df810b07f604d435683e70eae1bd4031847122661df20afc01702be05f409d83d682bf005c1fd82890d4a01a41a2817b08222a2c0af820d03a6454409a415f802e104410e815f07020e843bc417d87f60594034801704ae2ccc21e817d20560d2e2ce8b5082fb10640b2c19f012605ac0a98a0e8277059409d813508360d141fd813507ce1d443dc8b511076193a09dcb330d6604ec0e9834b02f9106e1a283fb0ac20db45a841658afe005c876841b21ea113409a86b30276074c0b280051f95106e00b83fb068a100e1f387570efe11342068cf104490e269778118859704d41fd8345038a21e45a8422588d62cf20dcc017012506c60d8814a81c70e240be40cd82b6049c18c878b019a0a52057ce8f1d7a39347528daf059e1cda025d291009219ea01cc4e3101a4e0a01bc21d00361afc2d08017085e00e47ba8ecf1f1a00dc0dc8855273e111c3ae800701c613e42e68f7f0d76106c24e84fc8073193c01c821d002e0ac41c882cb093608940254039888e087400d86bf0c9e0a241858395060e005c24d81072312028c3fd846e806f3b3c1688f8c8037005c00d842f026218ec31f899b20ad006e00d8017026210bc01b899b1e2900de2178c8b04223b6441093948037005c10e842f006e04c401c8849272a006a01cc1311335006e34a82111f61005e057842f0072100c10e844b1d1e01a40cf82592032006c16c80170795006e034899b04ad005e158811b042200c400b837d135e006c41340af843a02bc115889a815f00e4034825704ba111c10880ae807301a412b8403033e00e410e842f1ec614b4204875d0ebe1aec847821104563ca47b0854322061afc2238f5d1046124c7af40af9caa02bc744440380d2095c23d821d08060974108822b1caa226c05784471d11100e034825708f614b410e842f088e112c7ae8f610a82100c416875d0d7e1aec24b8f5f10460844794447b80d2095c10e842f1ec6493c3ae86bb08f6084424b8fa12052208c223902688f710bc10e8f6300d2095c927875f211e08441158fa10d3240aa23bc235015208221d5c779059a10c2137d23d07550316062828a808f09bc3ef804688eb11d405489ef0b3a0dca23ac32b0b3a0d4a0bcc17905e111c646b834488df03642c1838d22a60dc21c0c00b002a01f41c0434d84d20a2a178c06517a1021e1a690d480cb2afc03386ab05e207348b087a10db602a48a9919d010e12aa019c03300c9038601980e087cb00cc1f24199806606621cec033073911b60198486840700cc10141af806606ba1e0c03307810a3e019828e876300cc1d8424b8066092a1d5c033075507fe01981fe88cf00cc24644498066112206cc03301b111960198a20871700cc1c544618066163222ec03314b50a2e019828a86af00cc1ab435380660d4a22bc0331519115601989fe88a700cc5f2445180662f7a227c03314d911060198acc887700cc5fc44358066299a219c03316050abe01982ae855b00cc15642a380660a8a14fc033053d10a60198aac87f700cc5a6439780662eba1b9c03313d508260198208863f00cc5aa431b80662c2a188c03314f90a9e019894a852f00cc4a3429180662ffa142c033158909fe0198ad4846b00cc56941e1806629ba0e7c033176d06de0198bf482bb00cc600414780663012090c0290fed045e472826c80c30d64191405f83c202a455840518576120201fc131046a3e3a019c475007e17240308033045900fe09082a70b9211d4030811d08da09fc02f812108ea47bc0288061054e172c01f817f070a06841cb8117085212b430f8015048e05740a3849a82bb0bcc0ae885282ff110c0b34121888e00ca089c17f08fd)) (q (ReplayFast.packedGroup 6 0x4354310822b0cca049c13d851c814704bc1f4804f0146126a04fc12f07d20a7c00a804f077e0fac0cc86b3000e06ac0d6810305ee1b8c0a5809f0a2e08ac13d83d3024e0082027c015033204bc35983e90aee06cc28b804e836704bc1f580150332087c1f480630722001c0d98055055106ce0d982f72182126a0ccc015025e0fa4327412f825e087c10e8021031311fc9b3825f07b904be097822b02d2008421e8141024104be010812f02ce10fc0a0c0df01da097c7bb412f8306050401040bb8c6211e415b80ba81d7001c1c4406d9fea097473b4015825e005400980eb004201b4114836300de0f24221805282ff0c14833806280db04bc00a801301d60084003816b02fe01b4117417f81d6087c009801502d60084097812900de0f240a0c43f023d01b64569366802b03ac0108141002a04ac0368205076609b2095c313147900560108141078204ac00a80eb051609a40038fa9009205fc029821f002208a47b6904f20321cc4382908703ee07e4186854706e201b49e68a3c82ff00842218141802a004c0c1812f81d6051200ac01506ad01f6229859d17cd0056075828b20d2005410d82290026044c0104015802a01f400980930782087c01092f902571674236806d04d901f600a80eb0516001c03e90d504f2043c43e407d802a07a4206839501d600841dd837101b20a2c003807d01a601b451e86ad0396346c839820b0ea221ec38c87ca80fb0dc406c828b000e1b5c36c877b0e3233c4130832904150056075828b0026001c1178891002a1584010807d024b1e6421f85d2802b001c86a827906120054956814080fb01f4265858280fb0dc406c8a3d06da29c2009c12500fa03ac1e28383051609cc00991730456089c01081d7030a01e422c828d10561a349b283ba8213095c21e889a80fb03ac02ec28b004b001c02e40138456087401081d501d601f4113828b04e6004c09280eb02560a2c11383c9078a0ba411d802509260422095c12501d6089c10e842c824b0874115816901d6008421e81450243087408fcf671d26097481a411582fe05a2075c27b01d6045418e8251038609b208ac0eb022a169c05891b90d8104560758b0d14fe070c58840eb8522082411a818d028d03360038fa1013a40aa062c0070f16027407940b78ef20b3c06d40a18e6604ba026c2cd0265008605082f102f217bc010806900ce0314026827b019a105a026c067009a02da066c2f100ce217c3f840c585e2019c25583bd07a209ec55c8a77039a478a05bc0b710d622ca05bc18900cd028601082270456193c0cc4021804201ce10f821b007900860cc80730ac2028413d8043072a019c20b85a70041028603982290022001c0508179095640647d4904f030603f481a40a180e606641e4817901420b9c2bb8395051600441e283a9016e031411e8387000612542f640b785e2019c05b824a81430a2c1148011000e10b402e403f807e3d8c05a902c80e70664003822f06d60d9414584db04d20f24039409d851609a42a18d8480e7001c029818302f23db47d484df0e1e4a42010c2f102f2019c0108bc9156e473c177405d90f60d5a023d2ef0d961b4c84387b521ba1244186830f194a120201ec35703d200f4003828b10f608c4178817900ce013425582630e361d5411f8188807b00f410e827b00ce105c17887f10f76433c2d3817900ba0274039802f033210141c7876707e61b4c0dd804716a60bb40da8eb880bb05e40338ea500ba40d2039c06705e21fc43dd90cf0b4e1a7c0bc809d005e10143b386d3008e01249148073037a13340da91a4813b05e4033811f1b5e01761e88253036900f61ca817904f60bc40f48067082e1fc42e287bd0e32099c0da82a503860efc1108cbf00c5009e24c80da800f0274013820708620a041078211048a1004109803d05620a549d5811d0472001c2ad403d81d60f2407583eb07d2018c013809d040e0a042188155056e0b4406d803d00221e2c31f80a10bc2085496881e1027601741208c9914d232fc53840a18756102c08d403d8a0a143c2a983e10ff9009e075809d0142018c08a83db07d2081c1408121004e00f420081e5052a084c13d843f26561e2c06684090c7e48f43b3830d0e860d1a090c499013a03ac0508115040e0a041f480630572084407d83790255045605083c901d502860758395013a0bcc17d82ff0502036c08a81ff0762084c108878b0c72193c0f280a1053628f2050c0a10249045608a830d07b603ac17d809d05fe036c14082b1042608443c584010c720d0c3a087650c220a5208ac0eb05f6027417f80db05020b9c1588213042209ec3c58401247a18e4474831907ea42dc1fc85410f5a0e7c090828881d70b2c04ec271040e0a2c10782d703e609dc08a83070606027411182a90d9e0fc407543078a22145c928430380c612641d1411585ae083c1038115013a12641824115856207cc138923d040e084c16b8169041e1e3c108828b07b6045438a83d50c7223a40b3817f02b20d243a0873f0eca1c243d887d524e615b47b38e4704be3e0208ac20705ae083c11281150c1209c414582d7041e1a041f981d303e609dc91e868f08d2081c10881670f1e084c118813702b228045348a5302760d8454740ed81da3a4a08ac1f304e20a2c16b820f040e027c158821104260c0c1f886b3022a) (ReplayFast.packedGroup 6 0x2a41de840f043e056c222818f019e4e840b981750321038e0458369010a05840d08ad103f6300c05482df021603ac207821f01c608c487387250dea1b743fc41a1810a169c04583690b3a0b7c07581a103460c741b386c08347167404285a7242e158410f842501c602bc3dd82310152433c8d8832c8343169c1248acf242e158410f84250a1a038a0b0c08502c2022c0ce83692186022c16f80eb0b3a0d7c9118063031212fc2f982bd066640b20c4c1c304a10586355819d236e079c25f826c82a3488c031414f800e024406d80f3080203f414a414b82c2018a09ac153037102161458189026a18bc042814f02a1021609a814f010a052a00fc57f0432007c045826f0899021609a8189010a123c260843314f2473c1434085810a0666317800282a3280c001848f02a104d609a8189866e0c6c53d8b0f1ab22c220bbc1a900c5053e003862f029d052e09d845513fa280c8e789dc826b04d40a5415189822c1a0a7c28f0005052e0428b10826b021409a84cd140504d604284c9097e0bc40ce8b06810b0214141828b099212fc26682e3050e067409d4085831a29fc04284c914ee133425f89dd033a29e2042c31114ea021453b856506d9021653a84cd13ba488c0429156825f339c0314127839a072409d4125877e053a08ec62f11224c8208bc159064d043e22481af08ce2ec2084c5230471040e180806281eb001414540d18252018a061c13b09820aba02dc05300b6060a05dc0071d1a39547488525013900ae00380931d223a3472a802b0a563a3a015c28b04d20274025802b052502e61ae806280bf1404816405d8f223ab2012cdcf04ba385a00ac21f043a09a4003801500de0f2426d8053004a3a6c72b800b1d250096012821f002a0f2426d8053043a01bc031800504d2016c2ce805f06760cf423a801f022d016e00380b8804b087c00a83c909b6014c10e806f00c60014012805b05460174054842880bb00142178269000e3a6c72b859f25ad016e10f8053000a10bc134800706760cf40f0856f003e1eb423b90872522395a012c1cf06760cf40f0801f028d005600292230436016c012821f19ce0052012c05b0436087c002800700a6488c6738025006a008c09940298052012a02dc00703de086c172808d043a087c39a80bb000a0b7c1268035871a0dc406c8039239e160a011c13d004603040d14025843a060c002842f04d2001c390815100963ea423a8e568043077403082a100390016002821b043e087402e88a104f600140618021021e0092010c27b000a086c10f821d0186000c317805d000e008417d81ef017605ac04683bb081d008610d821f043a000c317800700c60cf4116847f10fa1a441fe400580ba034400280d100ba001c11780690212000c068831504f60174061863f0c7602544248035038e008201ac847102a078c444824e8043000c31f884927560c54003822f099e392c342803500b600841d083ac81c7036c31d877881a30044001822b04520174092863b012e10fc753905904ba3de2061c0030186034410e8227026d0346061818900b903262ce80388187000c114821f00221e3c31d83d481770bd417e811881473bdc761825d1c5102564218f8c811b04f40bb80c10749017613d84ab00ba023403382f122962e6202ec2f102f2019c001862f00ba0252046c08d059102561d987e50eaa1f043a887b90b7e18dc1e7408d834e000c31787ef00bb09a404a80c30a91005610d800707323594454400b83be4a42001c00b025e0f24001801501ca0dda010c43d03c6226c3ba90b921d22192001c01500061824097800b0791000e00180a3002a00843278005844e044a001c05d025e000c1be80ba8007004411480150042000c21f800505621584051812f072a001ca11908b02de174c0ac813b03c203241ff808d06da09745128e59061e39e2064c0a31c8a11d47bb40058146018c064880f079a2272001c22b04520044051800300c603241a040038022028c0b7800b0456056c158822901260a2c1398015026a1c342bb812f000e038c06882e728460d5c23481d7017608f41c18003070e01e400280f481c7056c6cf8dd31b9e37641ab85852172116c3b992a481a307ac38487ab100e386470b8dbb0bf605542ce81e08193002c4d7812e80bb002c02e40bb80160f1409740a38016087c097821b002a193c17e83c880ab07ec2ce82ac801704bc00a83e900160154977821f0c9d015609783e9002a1acc0108055052a028c05d876b0bd210fc1bf84008177008402a80a3052a04bc1f480150d66192c08e878b27f61052051c01103a90156005812f07d60fa400a86b30042001c02a801105fe018c07f81350ca208bc051861f0841028e41586850d1a0ad412e81e3086e401a02ac015025e0fa4327822b001604bc00a80550d660fa4326861b10e604d4064876b07d6008413d81a10afa0d5c96585ad01a2027e1df8062809f001c08c400b825e0fa4003804f0022002c01880a300c6027c005804f002204bc1f583e9002a1acc01080ff0ca24fec07140a3802a1824027409f809e0044005812f07d2003e003822e8017013c008812f002a0bf42eb800f001632649b7400b809e04bc2eb800b05fa018c10e801500220fa43598021017621fc328404f8332087c00a804f025e0efc1f5819907d20084003809f0146))) (q (q (ReplayFast.packedGroup 6 0x7a4027816902ce22143c64043800200e40f482b10086266c0274043885e001201cc1e90086018c000805700ca0b5401c871507a900e6026803880cb015c03280390452083c00081e900a60a2c1a88715009e0f543c686370a8620b202bc0650072083c021806300f20b4c02b40798002004c0f481830266054c02784d90f19019601c81e904520004009811480af096412d8e36809b0d44145404380720d74145403f83d2013201cc03901f600040f480430e2a01ac02b8063055600fc28885170a120a2c1ef8d73085e0f54854878e80af00e402187150002004c0f482b118be05bc0f5870b0eca004c0f483d502ce43fc027c141023d010e00081e900d600440218063009b0f54167878e808701ac008800103d20ac447e828b0086013436a825904b6057c3c7404d8026317c0f4816f03d61c2c3b28183023e43fc1ea403f8b5e234c81b4039800207a4112801303d2013a000c03914c2000201cc06b00220004173803907d60fb407f800105ce018c0f480b68073000417383c8806318bc2bf8002800300041748039041e0fa40e381e904524eac0099063006210bc01f924f0f16100423180f2807f000401c83e9038e07a414a4031806200e600981e9009e00060008229007210bc00083e905ba07a40b78013135e031201cc00100630fa407a4001800200e4217801303d2266c1008131007e001c12e811709b23952000c04d007210bc0f4801320c605bc0f5870b0dd21b4402b90d9103e01d40008213006100060008ed88063004c86c81e902de418c02681eb0e161b4421780750e121eac3748065000200c2026c1e9026202d4a02403983d200e440381e9009a01ae00981e9001d01960f4801320c6415418b8f1480af07a40098025804a36a2026c0050006047414a40318fb60a4c080401985863fd2009c227003201a40dc801300c6013401882c7059e12640348e9d04ba0f2a026c013009a018c00c8069037221c424c8732809b006403481b90026018c02683ed07d60b3415a81e9075603fc051404d803201a40dc801300c60b3415a806303d20eac4d780a28033006424c822b044e000c207825d242d006611381e90026018c00c80310f1d0066026822b0026018c0f480570e92006407a81d307da0854290811b000a0eac09f83850b1e05e42038f3c80af004c0f4819900c645cc02680f504f60eac5af8246809b004c03181e9007304c401f819f05b209747484031858e013200dc1e906b620e2009c0130252004c11582270422006c03481b9056210bc4cd803101be0482018c2e705fe0b8412e8232803707a40098357075a0ac440380f504f6015c14a4013844e004c0458013085e0ac44cd8069037207a400d827b003e055444c401b8026111c2358211082608ac0f4801b0516457c2f7806903724c34302810f015a00c41b880d90072082c2ce88348063457c0419189027a07f42c8845d030e01fc11d83b30b3a0382009c0130562039407a827b100e07a414a80df024a0482009c06522e6084411581e901ea09ec0188137002500c60f483bf048600c2032c6090456342410881e906160a7c1ab8065077e06c2032c42d02190176083849b010e315201ac40f0175009e13d801e80170174054800b004e019400381bf006a09ec042801f233a1b5c867806b045e04640f2857f015e08c48d890e700fa1334228406b84f6021421780a9000e0fa411487af0b6a059c0b4823100d603b4873925e806b001c1458269006a08a403c85e50f5e059c0b492910e261d9430880ec80f308a422f828b085e042c0628859079209cc1c1836306ca075c0c28079032e02242264035851610bc003822f023215fc2bc810b029e0f2421683c511120ac411e83a5103a162c01a400b804e02a4003821f01560a2c134801504363a3c72a80931d1a002c74340ab80ca087c01380a904f6086c00f80850292191c075824d081e02cc1f58519078e02aa059c027015202cc1de8c032336051a059c18302b23a12013c02700bb11ac032402780d2019421780a9000e06fc0598447004e478c2ce848300ba3982013c065089602cc03480db043a001c0df827b044e021407882310f160a540188111004d02ce06984510166038a069c0690152034c36d87a101ae119c8b040d781b60194317848f04f6021400f80690152034c36b90cf031a10bc22380d7098206da06bc21d00d202a400390e701ae08c4211829481b701a405480db08c206348a88ccf039d036e032822700d2022c00b80db049a17bc45d80a901a61b6436d86dd0f721d543e28127239a18ac0ae41279766216c1cb40db800e043c01a915121aa1642062c40101b61e2c31b80c48217001c1ea81670f5e042c114845f02d218dc04e410b800e1ebc0b3878f01fa03b2067c27b010901960018449000a021405880a9037e467403280cf0dba1f149e480e382ba0ef405487e10875033e002808500ce05e48d24065815206fc0028085233a1b6c3d08003099247ac032401f803e078409d8085019e07842d3813b016229ac34f859d211a27a2067c1270b2d007e067801f1fa5033e071819d019e110411a84bf0509033e071819d019e042c0a384bf036d042e1b482df02160ef409684770d2d04b60ce818d097e0aba067c08b03a60da4071816d025a0b7c075810b000e10bc04282ad02ba0a5c15382910162) (ReplayFast.packedGroup 6 0x1c404a80a1004602bc02e8060809303d400081b9085e00bc1a68051000e046402580430e5201242e984c521fe4a743ae87670016421c36981f900ea13e49d48627099a16742204025888a01ea000c06301ea00bc1a6800700fe087c0088041004a026c2228167009e00040734041809a010402b80fd007d026e05083b5016e03540468689064603240d5808f07250186062801d00c101fe003802f045e0d3400a406380c603d2017c0d901ea005c01780f504560874108834d014202a403f80bb013602b400e839b04c90366115812e81af035c19d881881af28fc1978a24810b10bc0dc85d31062012a03bd03500ee3a4a022cfa91f46011472b4037843a00da00ac0150109018e1d78062804702140118062803f09a400f405d80ba018a043c08700c503560b2806280df0ac403740d3856203fa065c2b103e103260828062818f0ac411b40c583ba0212060c2b104050036158800d010902b60568084803b007404240bf8562235205dc0c1010902de3958062816b0ac439740b38562149a058c2b108c902be6b2806281570ac436440a9827a018a000c0011e5d029639c806281470ac41fe40a1810a0a84031409ba61a018a04cc2b106dd025e1758062812b07bc031409384ea0212047c23d0109023617380628113048c031407d85f6018a03dc0011eb901e6139808480e307b4031406d80023b42035c0011f1501960008e4080af00047bb405180023d8a026c0011e69012e0008f28808700047b240418002376201fc0011f1d00ee17f8062807300047b640378126014c80c9015074e0422014ce8500a64064022901480430f2400283af0012020c108808b0516001400b821d00520b9c17f853d004200ba014c083002e00dc1748029005f160c1b880d3071900b6000821d1f1600ec7aa82991e6900a615081dd00c2182c00e40258192036200dc87705b5004e743901f00523e7a004c89300120014031828b040e0b940f7808d05fa0bec1ca824d05be006c2358013242e11d4207401b8c8e0eec00cc135033d00260078005844e001410d8112800b086c002800900320fa4178800102f20ee47b6401981ea0026113801b04f6007c1a883ef07d2086c004844d003203dc012907080130004002820f0436006c1f4827b003e006424c80090ca601c415f83d50772026a00cc039000200b400c401b800a0ac410d815b2756006c107842f0002136c03780531ece3cac2318408804b145c1e9401b91260016031835d044e018c00282f905e6086c00d821b05e60be41b28145013205a200dc0010856006a004c0010856002200dc00100a63d9c0c188b71ede00bc07c40098002014c7b38f2b116e056c176400585160014031801b051609a4107842f001200e410d81670002086c012801880130004031821b00f60b7417a80091b8a37246ed854300810026000807b02a6002475f88810fb500660008018805b059c012c25f0bf9006e1078363043600942b1801a804b04ec1ca800b13c643444f4401b80024d9c79580011ece48a40c140198326388a009c13b13da113c5388a3d014a294a004c00100f6054c06a4001802607a400080430049000602582130022006c00080090562006401681e902de07ac384873f100e40847ff8faf20b20c3c065401b807e012c109801100320024158899b005a4e24384873f04ba006a01fc03f009600442178005000200640f4817f085e0024009828b073a0fb41df814f0b5a1da2025c01900d500fe016800905624e24382908700320004009822d009609a4109843f087200fa025c013045a10bc00c8009000207a4008828b02fe0fac1f683bf0bd216b41ab403f9f5a40747fc8049061e07da00dc0011d4e39647438e790c760564637401980120ac400c801b002608a41ee899a8033004c00d8e17005a00241ae82b103d208a410793ab20aa3ebc00c81ea8037010c00d800905e600fa021c4730011006e0f480130036059c004801b056207a4009906327121c2c3b2852f0086499412d81328087006c01fc1e9009d006e00482f50562004c114820f0036266c12e847e8037002415881e90026418c9c487090f56000400d8e151b7602fc6f7401b80120ac40f4801320c64e24383908f04ba3a8c75384271cb100663829087069a4a42004c063001200fc00c801a807f07a400480130ac2003a00dc00103d20e44008801a8033126400081e902c60974050400980c6004c114820f003209ec1f4800903060aec01f400983d205a40f493ab005a021400081d90886013c3c685b507ee0124118803f07b208e494e924f0b4e055c0a680b10ece06940b880ef26f6023c004403f800200fc12c825b1d0100fe000806c8033006410782290932018c0008013009600fc12e8042809707a49d5806300020134028804b03c60b041274051800203a412e87a680970a2c134801318be07a4025809d08c6054c0e08898809b000421f84431189010e6ce82c11b4500fe00080131bed0066031800103d200fc02183e9033600fc00081e907aa097400c40438452083c07a842f0026317c06e806303d2010c04a8097009a10242318fb704ba398a026d05904ba3a9a021c01318be00040f482c30cda078c31b82ed1f320974729403f80020b540284039818e060a000c04300c600e40088001045200fa01cc03904d20004035820f0026)) (q (ReplayFast.packedGroup 5 0x2400185f30b3a003c10e821f07ba01ca007c03f00a2004400740138292003601380008013000405c8001019e00242b0821f002208ac1098031002a0034233801b003e0524009826b07c5006e00184c902f1003600a800d00a9005602080508027002c26681e50462427411a400d8002002c006801f0025003600581e504622b3c224909d0881002600080cf0012003400a84cd097e132409d801f0566074c068820c802b00040068003003e052400d801d0b3a005410e802125de05dc0c440218cae006200ac003085e001c117801702aa013403580150a8620b4027401d82960f8a00dc14b04110056036803b011a00b2006c001000e01540a5831d242e0034164801f06ea021c14e833900a2040c00c400d80020ab42b2806b099e130c10e813b21960b12004c001019e052c0048001003e003400584cd038a001c11a8ad70b3a478c1bd8069022e0564118822f00fa0952006c001003e00340e2800b08822b4456791e30b3a045c9779216801b000400f81c50016001c1178069001a04dc14891e31805003e31f806a801300040678003001207342648067007a0bc4007806923c50026000800b0012004e006808113d10036000809f04f90026001800b157215c42204001801200040a4834d000a003405580110456084c0b7816b111e03d42bc857f010a004c09c88170196023c1e140138146002c3a280b4801b001400080f5085e022c01082df001a081c0048001076e01bc0298029008a01dc023868a801b0014000808b001d0026000815101e90006002834d0002003410f80110456084c07a857f002600243cc4013818201042ce801c801b0d34000800d043a081c00980f5085e008400a81b90122024c00d81850165006e05e80350946033412f8053013a3e7200ac0c1003a16741dc805a80270034103834d0c9e4bbc07a842f002a06e40cf80190276004c005801a801b000400680f50042001c11780170182008c00ec0c7114d0036000864f276203d4010800d003a02c406b80238b3a0ee401c401d876e213a006c34d0762508c17b81190bc20034041835880030004002c229000900262e98043009643fc3ae9087256e0092000c0f5085e00bc0008049040e087c004801d25de00642b18036803b000407a802f0092087c004834d00c609540498079040e1134206801d030e0f8c20e800b15822ac4409827e803b11340158089012e0614011805f00e202540dc842f003a144402b8355030200cc0299019074e13cc0e89357014e03e202bc59102fa117200ec09500ae050c20f801d0149015e8af859108ba18b432a8866805710bc00c802b006e097c90b812a8047) (ReplayFast.packedGroup 4 0x140058003000e0004104800d02920e2a000c001000e000c00586b30062062c00980c30559001e0008003001e002400b800d003203ac26680cf0016001c14e801d043e015490b400980060044004400f8002000c005800f002e033c0068019000e03ac1268375042e007410f844d0122103420e8231032a0cd2007c0030026002c004813b0662003c0008009001604ec19880030982001c04c848f0579001e000800b000e43540108374801f0004005831d00420a72001c00b001e0ab400780670992000a007c0030016003c0fd84c905e1004619f800c80170054008801f00160574266800c8017007c005801100360032010c0311931007e00f800b002a004400684cd15a1007e00880130002004400480cf003e00841988019003a215c2838091017e222a00ec001085e001c0048051009600742ca859b03b607d43c7877900ca174c1f583ed01a601642e887e28043000400880cf003e0054010800718062df486a921e8043000400880cf003e0054018848f19322dcc2608b78803b005c08c8042802b00440058015003a004c0f084cd088100760088013002a002c00881e10037000411a8441091e130414240158002033c008800d038a1fc48f187bb02b205ea008c0110016000c17884c915a100460058003001e019c2648440801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29461 : (runProg 6 (evenMask 217) (s29461,get4 s29461 0) p29461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h102 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R Z7596 u98 98),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z4964,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5870 u112 112) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2991 u42 42),(R Z6821 u101 101),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4178 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1217 88),(R (R Z5101 u78 78) u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2096,(R Z6098 u70 70),Z2096,Z2096⟩,⟨(R u127 Z3249 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1334,(R Z5495 u112 112),Z1334,Z1334⟩,⟨(R u49 Z2520 49),Z6292,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3465,Z7115,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4764 u78 78) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,Z5661,Z1480,Z1480⟩,⟨Z2694,(R Z6628 u101 101),Z2694,Z2694⟩,⟨Z3697,(R Z7263 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4034 u112 112),(R (R Z7650 u98 98) u118 118),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z4988,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1800,Z5968,Z1800,Z1800⟩,⟨(R u127 Z3051 127),(R Z6883 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R Z4350 u109 109),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1265,(R Z5136 u78 78),Z1265,Z1265⟩,⟨(R u44 Z2192 44),Z6148,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3267 63),(R (R Z6995 u70 70) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4636 u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1387,(R Z5531 u126 126),Z1387,Z1387⟩,⟨Z2541,Z6440,Z2541,Z2541⟩,⟨Z3539,Z7171,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),Z4828,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1506,Z5726,Z1506,Z1506⟩,⟨(R Z2774 u38 38),(R Z6716 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3761,(R Z7341 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,Z7704,(R u65 Z69 65)⟩,⟨Z1069,Z5013,Z1069,Z1069⟩,⟨Z1834,(R Z6022 u118 118),Z1834,Z1834⟩,⟨Z3093,(R Z6905 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),Z4412,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,(R (R Z5171 u78 78) u126 126),Z1296,Z1296⟩,⟨(R u44 Z2249 44),(R Z6196 u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3324,Z7038,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),(R Z4704 u109 109),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,(R Z5572 u109 109),Z1413,Z1413⟩,⟨(R u49 Z2597 49),(R Z6494 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3586,Z7196,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z761 15),Z4866,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5775 u112 112),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6746 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3829,Z7425,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5047 u109 109) u112 112),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1993,(R Z6060 u70 70),Z1993,Z1993⟩,⟨(R u127 Z3165 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4492,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R Z5430 u126 126),Z1317,Z1317⟩,⟨(R Z2319 u46 46),Z6246,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3403,Z7071,Z3403,Z3403⟩⟩,⟨⟨Z603,(R Z4730 u126 126),Z603,Z603⟩,⟨Z1433,Z5606,Z1433,Z1433⟩,⟨Z2647,(R Z6558 u98 98),Z2647,Z2647⟩,⟨Z3635,Z7235,Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5833 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2947 113),(R Z6769 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3868,(R Z7488 u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3994,Z7604,(R u1 Z18 1)⟩,⟨(R u84 Z998 84),Z4968,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1736 u42 42),Z5882,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u106 Z3007 106),(R Z6829 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4186 u78 78) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1228 88),(R Z5109 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2108 u42 42),Z6104,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3253 127),(R Z6973 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1339,(R (R Z5499 u109 109) u112 112),Z1339,Z1339⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7119,Z3493,Z3493⟩⟩,⟨⟨Z692,Z4803,Z692,Z692⟩,⟨Z1491,(R Z5671 u126 126),Z1491,Z1491⟩,⟨(R u49 Z2712 49),Z6669,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3726,Z7282,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,(R Z7676 u118 118),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4992,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1814,Z5981,Z1814,Z1814⟩,⟨(R u127 Z3062 127),(R Z6888 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4362,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1283,(R Z5142 u78 78),Z1283,Z1283⟩,⟨(R u44 Z2199 44),Z6166,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3271 63),(R Z7003 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4648 u126 126),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1392,Z5539,Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z6452,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z7176,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),Z4839,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1510,Z5741,Z1510,Z1510⟩,⟨(R u63 Z2826 63),(R (R Z6721 u70 70) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7351 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,Z7722,(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5018,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1854,Z6028,Z1854,Z1854⟩,⟨(R Z3118 u108 108),(R Z6911 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z353,Z4428,Z353,Z353⟩,⟨Z1300,(R (R Z5182 u78 78) u126 126),Z1300,Z1300⟩,⟨(R u44 Z2259 44),Z6210,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3347,(R Z7043 u98 98),Z3347,Z3347⟩⟩,⟨⟨Z565,(R Z4710 u112 112),Z565,Z565⟩,⟨(R Z1420 u20 20),(R (R Z5577 u109 109) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2608 49),Z6512,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3595,Z7215,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z765 15),(R Z4890 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R Z5779 u109 109) u112 112),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6751,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3842,Z7433,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z141,(R Z4140 u78 78),Z141,Z141⟩,⟨Z1129,(R Z5052 u112 112),Z1129,Z1129⟩,⟨(R Z2029 u101 101),(R Z6068 u70 70),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z3200 u46 46),(R (R Z6936 u70 70) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4510 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,Z5443,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6254 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7080 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z614 u108 108),Z4737,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u84 Z1437 84),Z5615,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2669 u20 20),(R (R Z6564 u98 98) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3642,Z7239,Z3642,Z3642⟩⟩,⟨⟨Z864,(R (R Z4917 u78 78) u112 112),Z864,Z864⟩,⟨(R u88 Z1643 88),(R (R Z5853 u109 109) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2956 113),Z6790,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,Z7572,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,Z7631,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4976,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1782,Z5942,Z1782,Z1782⟩,⟨(R u63 Z3019 63),Z6838,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1239,(R (R Z5114 u78 78) u126 126),Z1239,Z1239⟩,⟨(R Z2135 u109 109),Z6120,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u127 Z3258 127),(R Z6981 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z476,Z4580,Z476,Z476⟩,⟨Z1344,(R Z5508 u126 126),Z1344,Z1344⟩,⟨(R u113 Z2531 113),Z6348,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3503,Z7127,Z3503,Z3503⟩⟩,⟨⟨(R Z696 u46 46),Z4813,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1497,(R Z5699 u109 109),Z1497,Z1497⟩,⟨(R u113 Z2744 113),(R Z6704 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,Z7294,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u78 78),(R Z7691 u98 98),(R u1 Z40 1)⟩,⟨Z1023,(R Z5001 u126 126),Z1023,Z1023⟩,⟨(R u44 Z1820 44),Z5988,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u44 Z3074 44),(R Z6892 u70 70),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4384,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1288,(R (R Z5147 u78 78) u126 126),Z1288,Z1288⟩,⟨Z2235,Z6176,Z2235,Z2235⟩,⟨(R u127 Z3295 127),(R (R Z7013 u70 70) u101 101),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4686,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,Z5545,Z1397,Z1397⟩,⟨(R u49 Z2549 49),(R Z6464 u101 101),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3574,Z7182,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z750 79),(R Z4855 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1514 22),(R Z5748 u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 Z2850 127),(R Z6730 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3797,(R Z7361 u98 98),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R Z7738 u98 98),(R u1 Z103 1)⟩,⟨(R u22 Z1083 22),(R Z5032 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1886,(R Z6034 u70 70),Z1886,Z1886⟩,⟨(R Z3122 u108 108),(R Z6917 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4452 u109 109),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1304,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1304,Z1304⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z6226 u118 118),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3357,(R Z7051 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4714 u112 112),Z579,Z579⟩,⟨(R u84 Z1425 84),(R (R Z5583 u112 112) u126 126),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2623 113),(R Z6528 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7221,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4894 u109 109) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5785 u112 112) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2921 49),Z6755,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3849,(R Z7450 u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z163,(R Z4150 u78 78),Z163,Z163⟩,⟨(R u88 Z1156 88),(R Z5056 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2062 104),(R Z6079 u70 70),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3232 63),(R (R Z6944 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4532,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1325,(R Z5463 u126 126),Z1325,Z1325⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6264 u101 101),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3454,Z7098,Z3454,Z3454⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨Z1443,Z5641,Z1443,Z1443⟩,⟨(R Z2673 u20 20),Z6580,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3651,(R Z7248 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R Z915 u86 86),Z4953,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u88 Z1652 88),(R (R Z5859 u112 112) u126 126),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2972,Z6809,Z2972,Z2972⟩,⟨Z3881,(R Z7578 u98 98),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R Z7641 u118 118),(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),Z4981,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨Z3042,(R Z6847 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z212 1),Z4332,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1259,(R Z5125 u78 78),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6130 u98 98),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3263 127),(R Z6989 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4588 u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1366,(R Z5517 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z6412 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3528,(R Z7136 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),Z4823,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1502 22),(R Z5713 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2764,(R Z6711 u118 118),Z2764,Z2764⟩,⟨Z3741,(R Z7330 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R Z7697 u101 101),(R u1 Z44 1)⟩,⟨Z1049,(R Z5008 u112 112),Z1049,Z1049⟩,⟨(R u44 Z1827 44),Z5996,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z3086,(R Z6900 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z318 15),(R Z4404 u109 109),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1292,(R (R Z5153 u78 78) u112 112),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6188,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R (R Z7034 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4694 u109 109) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,(R Z5550 u126 126),Z1404,Z1404⟩,⟨(R u113 Z2571 113),(R Z6486 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3579,Z7190,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z757 79),Z4862,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u22 Z1518 22),(R Z5752 u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2860,Z6737,Z2860,Z2860⟩,⟨Z3823,Z7411,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4117 u126 126),(R (R Z7768 u98 98) u118 118),(R u65 Z116 65)⟩,⟨(R u22 Z1093 22),(R Z5043 u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1896 u38 38),(R Z6052 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z6922 u70 70) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4466 u126 126),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,Z5418,Z1308,Z1308⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,⟨Z3393,(R Z7058 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z585 44),Z4722,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1429 84),Z5598,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2634 113),(R (R Z6538 u98 98) u101 101),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7227,Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2932 49),(R Z6762 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,Z7460,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4168 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1181,(R Z5096 u78 78),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6092 u70 70),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3241 63),(R (R Z6961 u70 70) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4542,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z5470,Z1330,Z1330⟩,⟨(R u49 Z2515 49),Z6284,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),(R Z4750 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5649 u112 112) u126 126),Z1470,Z1470⟩,⟨(R u84 Z2689 84),Z6600,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3670,(R Z7256 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R Z940 u20 20),Z4958,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5863 u109 109) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2987,Z6817,Z2987,Z2987⟩,⟨Z3886,(R Z7588 u98 98),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u78 78),Z7599,(R u1 Z5 1)⟩,⟨Z961,(R Z4965 u126 126),Z961,Z961⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5871 u112 112) u126 126),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u106 Z2994 106),Z6826,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4180 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5103 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2104 u42 42),(R Z6099 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3250 127),(R Z6970 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1335,Z5496,Z1335,Z1335⟩,⟨(R u49 Z2524 49),Z6304,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7116 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z679,(R Z4766 u78 78),Z679,Z679⟩,⟨Z1481,(R Z5662 u126 126),Z1481,Z1481⟩,⟨Z2700,Z6662,Z2700,Z2700⟩,⟨Z3699,Z7264,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4036 u112 112),(R Z7651 u98 98),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),Z4989,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u127 Z3056 127),(R Z6884 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4354 u112 112),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1268,(R (R Z5137 u78 78) u126 126),Z1268,Z1268⟩,⟨(R u44 Z2193 44),Z6158,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3268 63),(R (R Z6998 u70 70) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4638,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,Z5532,Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z6442 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7172 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),Z4832,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1507,(R Z5728 u112 112),Z1507,Z1507⟩,⟨Z2806,(R Z6718 u70 70),Z2806,Z2806⟩,⟨Z3762,(R Z7343 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4081,(R Z7706 u101 101),(R (R Z87 u70 70) u98 98)⟩,⟨(R Z1070 u86 86),Z5015,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z1838 44),(R Z6024 u118 118),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z3099,(R Z6906 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),(R Z4418 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R (R Z5179 u78 78) u112 112),Z1297,Z1297⟩,⟨(R u44 Z2250 44),Z6198,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3325,Z7040,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4706 u109 109) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1416 u20 20),(R Z5573 u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2598 49),(R Z6496 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,Z7199,Z3587,Z3587⟩⟩,⟨⟨(R u15 Z762 15),(R Z4867 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5776,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6747,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3830,Z7428,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5049 u109 109),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2001 u40 40),(R (R Z6062 u70 70) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z6931 u70 70),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨Z406,(R Z4498 u112 112),Z406,Z406⟩,⟨Z1318,Z5431,Z1318,Z1318⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3412,(R Z7072 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z605,(R Z4732 u126 126),Z605,Z605⟩,⟨(R u84 Z1434 84),(R Z5607 u126 126),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2658,(R Z6560 u98 98),Z2658,Z2658⟩,⟨Z3637,(R Z7236 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R (R Z5834 u112 112) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2952 113),Z6781,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,Z7567,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3996,Z7620,(R u65 Z19 65)⟩,⟨(R u84 Z999 84),Z4969,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5886,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u106 Z3011 106),Z6830,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4188 u78 78) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5111 u78 78) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2112 106),Z6106,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3254 127),(R Z6976 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,(R Z4572 u109 109),Z459,Z459⟩,⟨Z1340,(R Z5503 u112 112),Z1340,Z1340⟩,⟨(R u113 Z2528 113),Z6328,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩,⟨⟨(R Z693 u46 46),Z4807,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1494,(R Z5694 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2717 49),Z6670,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3729,(R Z7290 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u126 126),(R Z7685 u118 118),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4996,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u127 Z3063 127),(R Z6889 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4364,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1285,(R (R Z5144 u78 78) u112 112),Z1285,Z1285⟩,⟨Z2215,Z6168,Z2215,Z2215⟩,⟨(R u63 Z3272 63),(R Z7006 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4676 u109 109),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1393,Z5540,Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R Z6454 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3564,Z7177,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z747 79),Z4849,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1511 22),(R Z5744 u109 109),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 Z2846 127),(R Z6722 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,Z7352,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R Z7730 u118 118),(R u1 Z92 1)⟩,⟨Z1075,Z5019,Z1075,Z1075⟩,⟨(R u104 Z1863 104),(R Z6030 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3119,(R Z6914 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z354,Z4432,Z354,Z354⟩,⟨Z1301,(R (R (R Z5183 u78 78) u109 109) u112 112),Z1301,Z1301⟩,⟨(R u44 Z2260 44),Z6212,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z569 44),(R Z4711 u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1421,(R (R Z5580 u109 109) u126 126),Z1421,Z1421⟩,⟨(R u49 Z2610 49),Z6522,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,Z7216,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z766 15),Z4891,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5780 u109 109),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6752,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3843,(R Z7442 u118 118),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z152,(R Z4142 u78 78),Z152,Z152⟩,⟨Z1141,(R (R Z5053 u112 112) u126 126),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z6071 u70 70) u101 101),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z3201 u46 46),(R Z6937 u70 70),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4516,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,Z5454,Z1322,Z1322⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7095,Z3420,Z3420⟩⟩,⟨⟨(R Z615 u108 108),Z4738,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5616 u126 126),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2670 u20 20),(R Z6566 u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3644,Z7245,Z3644,Z3644⟩⟩,⟨⟨(R Z888 u20 20),(R Z4918 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u88 Z1646 88),(R Z5855 u109 109),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2958 113),(R Z6791 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3878,Z7575,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R Z7632 u118 118),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4977,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1783,(R Z5954 u70 70),Z1783,Z1783⟩,⟨(R u63 Z3024 63),(R Z6839 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4322,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,(R Z5116 u78 78),Z1241,Z1241⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6121,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3259 127),(R (R Z6982 u70 70) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z480,Z4582,Z480,Z480⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨(R u113 Z2532 113),Z6404,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R Z7128 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R Z697 u46 46),Z4815,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1499,(R Z5703 u112 112),Z1499,Z1499⟩,⟨(R (R Z2750 u101 101) u118 118),Z6706,(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,⟨Z3735,Z7295,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R Z7694 u98 98),(R u1 Z41 1)⟩,⟨(R u22 Z1025 22),Z5002,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1821,(R Z5990 u98 98),Z1821,Z1821⟩,⟨(R u44 Z3079 44),(R Z6895 u70 70),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4392,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1289,(R Z5149 u78 78),Z1289,Z1289⟩,⟨(R Z2236 u108 108),Z6182,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7024 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4688,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R Z5547 u112 112),Z1398,Z1398⟩,⟨(R u49 Z2550 49),Z6472,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7185,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),Z4856,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1515 22),(R (R Z5749 u112 112) u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 Z2852 127),Z6731,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R Z7386 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R (R Z7739 u98 98) u118 118),(R u1 Z104 1)⟩,⟨(R u22 Z1084 22),Z5034,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1892 u38 38),(R Z6036 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3123 u108 108),(R Z6919 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4456 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1305,(R Z5190 u78 78),Z1305,Z1305⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6228 u118 118),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3359,Z7052,Z3359,Z3359⟩⟩,⟨⟨(R u44 Z580 44),(R Z4716 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1426,Z5584,Z1426,Z1426⟩,⟨(R u113 Z2624 113),Z6530,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,Z7224,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z790 79),(R Z4898 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5786,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2926 49),(R Z6756 u101 101),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3854,(R (R Z7451 u98 98) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4152 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),(R Z5088 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2063 104),(R Z6080 u70 70),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3234 63),(R Z6945 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,Z5467,Z1326,Z1326⟩,⟨(R u49 Z2509 49),Z6270,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,Z7101,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z619 15),(R Z4747 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1447,(R Z5642 u126 126),Z1447,Z1447⟩,⟨(R u84 Z2682 84),Z6590,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3661,(R Z7251 u98 98),Z3661,Z3661⟩⟩,⟨⟨Z917,Z4954,Z917,Z917⟩,⟨Z1655,Z5860,Z1655,Z1655⟩,⟨Z2978,Z6812,Z2978,Z2978⟩,⟨Z3882,Z7585,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,Z7642,(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4983,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1789,Z5962,Z1789,Z1789⟩,⟨(R u127 Z3045 127),Z6853,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4340,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5127 u78 78),Z1260,Z1260⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6132 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3264,(R (R Z6990 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z484 u42 42),Z4628,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1369,Z5518,Z1369,Z1369⟩,⟨(R u113 Z2537 113),Z6416,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3531,Z7142,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z732 15),Z4824,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1503,Z5714,Z1503,Z1503⟩,⟨(R u22 Z2766 22),(R Z6712 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3756,Z7331,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,Z7699,(R u1 Z45 1)⟩,⟨Z1063,Z5009,Z1063,Z1063⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨(R u44 Z3087 44),(R Z6901 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4406 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1293,(R Z5154 u78 78),Z1293,Z1293⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨Z3318,(R Z7035 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4696 u109 109) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1406,Z5560,Z1406,Z1406⟩,⟨(R u113 Z2576 113),(R Z6488 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3581,Z7191,Z3581,Z3581⟩⟩,⟨⟨Z758,(R Z4863 u109 109),Z758,Z758⟩,⟨Z1519,Z5762,Z1519,Z1519⟩,⟨Z2870,(R Z6738 u98 98),Z2870,Z2870⟩,⟨Z3826,Z7422,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4118 u126 126),(R Z7794 u118 118),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),Z5044,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1977,(R Z6054 u70 70),Z1977,Z1977⟩,⟨(R u63 Z3136 63),(R Z6923 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4468 u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1311,Z5420,Z1311,Z1311⟩,⟨Z2315,Z6236,Z2315,Z2315⟩,⟨Z3395,(R Z7066 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z593,Z4724,Z593,Z593⟩,⟨Z1430,Z5600,Z1430,Z1430⟩,⟨(R u113 Z2635 113),(R (R Z6540 u98 98) u101 101),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7228 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u113 Z2940 113),Z6763,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R Z7477 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4172 u78 78) u109 109),Z172,Z172⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5098 u78 78) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6094 u70 70) u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3245 63),(R Z6962 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4544,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,Z5471,Z1331,Z1331⟩,⟨(R u49 Z2516 49),(R Z6286 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z631 15),(R Z4754 u78 78),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1471,Z5650,Z1471,Z1471⟩,⟨Z2690,(R Z6620 u101 101),Z2690,Z2690⟩,⟨Z3680,(R Z7257 u101 101),Z3680,Z3680⟩⟩,⟨⟨(R Z941 u20 20),Z4960,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5864 u109 109) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2988 u42 42),Z6818,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3895,(R Z7591 u98 98),Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3980 u78 78),Z7602,(R u1 Z6 1)⟩,⟨Z969,Z4966,Z969,Z969⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5872 u126 126),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u106 Z3001 106),(R Z6827 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4182 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5104 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2105 u42 42),(R Z6100 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3251 127),(R Z6971 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4565,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1336,Z5497,Z1336,Z1336⟩,⟨(R u113 Z2525 113),(R Z6310 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z7117,Z3488,Z3488⟩⟩,⟨⟨Z682,(R (R Z4767 u78 78) u126 126),Z682,Z682⟩,⟨Z1482,(R Z5668 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2706 49),Z6664,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,(R Z7266 u101 101),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,Z7657,(R u65 Z34 65)⟩,⟨(R u84 Z1012 84),(R Z4990 u126 126),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1812,Z5978,Z1812,Z1812⟩,⟨(R u127 Z3057 127),(R Z6885 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z258,(R Z4356 u112 112),Z258,Z258⟩,⟨Z1274,(R Z5138 u78 78),Z1274,Z1274⟩,⟨(R u44 Z2197 44),Z6160,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3269 63),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z499,Z4640,Z499,Z499⟩,⟨Z1389,Z5536,Z1389,Z1389⟩,⟨(R u49 Z2543 49),(R Z6444 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,Z7173,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R Z4834 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1508 22),Z5730,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 Z2814 63),(R Z6719 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7344,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z7720,Z88⟩,⟨(R Z1071 u86 86),(R Z5016 u109 109),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z1850 104),Z6026,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3108,(R (R Z6907 u70 70) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z346 79),(R Z4420 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z5180 u78 78),Z1298,Z1298⟩,⟨(R u44 Z2251 44),Z6200,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3327,Z7041,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4708 u109 109) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1418 u20 20),Z5574,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2606 49),Z6497,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3589,(R Z7200 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),(R Z4879 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),Z5777,(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6748,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3831,Z7431,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5050 u109 109) u126 126),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z6063 u70 70) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3195,(R Z6934 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z408 1),Z4502,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1319,Z5432,Z1319,Z1319⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6250,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,Z7073,Z3413,Z3413⟩⟩,⟨⟨Z612,(R Z4733 u78 78),Z612,Z612⟩,⟨(R u84 Z1435 84),Z5611,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2664,(R (R Z6562 u98 98) u118 118),Z2664,Z2664⟩,⟨Z3639,Z7237,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),Z5835,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2953 113),(R Z6783 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,(R Z7568 u98 98),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4000,Z7622,(R u65 Z20 65)⟩,⟨(R u84 Z1000 84),Z4973,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1765,Z5890,Z1765,Z1765⟩,⟨(R Z3013 u126 126),Z6836,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z189,Z4314,Z189,Z189⟩,⟨Z1235,(R Z5112 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2113 106),Z6108,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3255 127),(R Z6979 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z465,(R Z4574 u112 112),Z465,Z465⟩,⟨Z1341,(R Z5504 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2529 113),Z6338,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7125,Z3496,Z3496⟩⟩,⟨⟨(R Z694 u46 46),(R Z4809 u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨(R u49 Z2719 49),Z6672,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3730,Z7291,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4048 u126 126),(R Z7687 u118 118),(R u1 Z38 1)⟩,⟨(R u84 Z1016 84),(R Z4998 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1817,Z5984,Z1817,Z1817⟩,⟨Z3068,(R Z6890 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4366 u126 126),Z300,Z300⟩,⟨Z1286,(R Z5145 u78 78),Z1286,Z1286⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨(R u63 Z3273 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,(R Z4678 u112 112),Z512,Z512⟩,⟨Z1394,(R Z5541 u126 126),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z6456 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R Z7178 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),Z4851,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1512,(R Z5745 u109 109),Z1512,Z1512⟩,⟨(R u127 Z2847 127),(R Z6728 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R Z7353 u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4104 u109 109),Z7731,(R u1 Z100 1)⟩,⟨(R u22 Z1081 22),(R Z5020 u126 126),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6031 u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6915 u70 70) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z364,Z4446,Z364,Z364⟩,⟨Z1302,(R (R Z5187 u78 78) u112 112),Z1302,Z1302⟩,⟨(R u44 Z2261 44),Z6222,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3352,Z7047,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z574 44),(R Z4712 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1422 84),(R Z5581 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2621 113),Z6524,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7217 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z767 15),Z4892,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5783 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2912,Z6753,Z2912,Z2912⟩,⟨Z3847,(R Z7444 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z159,(R Z4146 u78 78),Z159,Z159⟩,⟨(R Z1153 u24 24),Z5054,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6072 u70 70) u101 101),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3202 u46 46),(R Z6940 u70 70),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u1 Z421 1),Z4522,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1323,(R Z5460 u112 112),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,Z7096,Z3451,Z3451⟩⟩,⟨⟨(R Z616 u108 108),Z4739,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1439,Z5630,Z1439,Z1439⟩,⟨(R Z2671 u20 20),(R Z6567 u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3647,(R Z7246 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z904 84),(R Z4919 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u88 Z1647 88),(R Z5857 u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2961,Z6806,Z2961,Z2961⟩,⟨Z3879,(R Z7576 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R Z7633 u98 98),(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),(R Z4978 u126 126),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1786,(R Z5956 u70 70),Z1786,Z1786⟩,⟨(R u63 Z3025 63),(R Z6845 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4326,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z5117 u78 78),Z1254,Z1254⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6124,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3260 127),(R Z6983 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4584,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1355,Z5511,Z1355,Z1355⟩,⟨(R u113 Z2533 113),Z6408,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,(R Z7134 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),Z4820,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1500,(R Z5707 u126 126),Z1500,Z1500⟩,⟨(R u22 Z2757 22),Z6707,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3737,(R Z7305 u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R (R Z7695 u98 98) u118 118),(R u1 Z42 1)⟩,⟨(R u22 Z1026 22),Z5004,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1822,(R Z5992 u98 98),Z1822,Z1822⟩,⟨(R u44 Z3083 44),(R Z6898 u70 70),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4400,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1290,(R Z5151 u78 78),Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z6184,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3299 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4690 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,Z5548,Z1400,Z1400⟩,⟨(R u49 Z2551 49),Z6482,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3577,(R Z7186 u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z752 79),Z4857,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1516,Z5750,Z1516,Z1516⟩,⟨Z2855,Z6735,Z2855,Z2855⟩,⟨Z3800,(R Z7395 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z113,Z4114,(R (R Z7766 u98 98) u118 118),Z113⟩,⟨(R u22 Z1085 22),(R Z5035 u126 126),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1893 u38 38),(R Z6038 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3124,(R Z6920 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4460,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5191 u78 78) u126 126),Z1306,Z1306⟩,⟨(R u44 (R Z2266 u42 42) 44),Z6230,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4718 u112 112) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1427,(R Z5585 u126 126),Z1427,Z1427⟩,⟨(R u113 Z2632 113),Z6532,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7225 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z792 79),(R Z4899 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5787 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2929 49),Z6758,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3855,Z7458,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4158 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),(R Z5091 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6089 u70 70),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3238 63),(R Z6959 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z429,(R Z4538 u112 112),Z429,Z429⟩,⟨Z1327,(R Z5468 u109 109),Z1327,Z1327⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),Z4748,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1464,(R Z5647 u112 112),Z1464,Z1464⟩,⟨(R u84 Z2683 84),Z6592,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3663,(R Z7254 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z935,Z4955,Z935,Z935⟩,⟨Z1659,(R Z5861 u126 126),Z1659,Z1659⟩,⟨Z2983,Z6815,Z2983,Z2983⟩,⟨Z3884,(R Z7586 u118 118),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4030 u109 109),(R Z7643 u98 98),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4985,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1796,Z5964,Z1796,Z1796⟩,⟨(R u127 Z3049 127),(R Z6854 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4346,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R Z5128 u78 78),Z1262,Z1262⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u63 Z3265 63),(R Z6991 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4632 u109 109),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1370,Z5519,Z1370,Z1370⟩,⟨(R u113 Z2538 113),Z6428,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7144,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R Z4825 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1504,Z5715,Z1504,Z1504⟩,⟨(R u22 Z2768 22),(R Z6713 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3758,Z7332,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,Z7702,(R u65 Z63 65)⟩,⟨Z1064,Z5010,Z1064,Z1064⟩,⟨(R u44 Z1832 44),Z6018,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u44 Z3088 44),(R Z6902 u70 70),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4408 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R Z5155 u78 78),Z1294,Z1294⟩,⟨(R u44 Z2247 44),Z6192,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,(R (R Z7036 u70 70) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),(R Z4698 u109 109),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5562 u112 112),Z1407,Z1407⟩,⟨(R (R Z2593 u98 98) u118 118),Z6490,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3582,(R Z7192 u98 98),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z759 15),(R Z4864 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u22 Z1520 22),(R Z5764 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2881 u24 24),Z6739,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3827,Z7423,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u126 126),(R (R Z7815 u101 101) u118 118),(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),Z5045,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1989,(R Z6056 u70 70),Z1989,Z1989⟩,⟨(R u63 Z3140 63),(R Z6926 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4470,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1315,(R Z5427 u112 112),Z1315,Z1315⟩,⟨(R Z2317 u46 46),Z6242,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩,⟨⟨Z594,(R Z4726 u126 126),Z594,Z594⟩,⟨(R u84 Z1431 84),(R Z5604 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u113 Z2636 113),(R Z6546 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7229,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1619,(R (R Z5828 u109 109) u112 112),Z1619,Z1619⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3864,Z7478,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4174 u78 78) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5099 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,(R (R Z6095 u70 70) u118 118),Z2083,Z2083⟩,⟨(R u63 Z3247 63),(R Z6965 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4548,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,(R Z5472 u126 126),Z1332,Z1332⟩,⟨(R u49 Z2517 49),(R Z6288 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3463,(R Z7108 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z634 15),(R Z4757 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,(R Z5652 u126 126),Z1478,Z1478⟩,⟨(R u84 Z2691 84),(R (R Z6623 u101 101) u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3684,Z7259,Z3684,Z3684⟩⟩,⟨⟨(R u84 Z948 84),(R Z4962 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2989 u42 42),(R Z6819 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3918,(R Z7594 u98 98),Z3918,Z3918⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R Z7603 u118 118),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4967,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1735 u38 38),Z5874,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u106 Z3005 106),Z6828,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z185,(R Z4184 u78 78),Z185,Z185⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5105 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2107 u42 42),Z6102,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3252 127),(R (R Z6972 u70 70) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4566,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1338,(R Z5498 u126 126),Z1338,Z1338⟩,⟨(R u113 Z2526 113),(R Z6312 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7118 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z688,Z4802,Z688,Z688⟩,⟨Z1490,Z5670,Z1490,Z1490⟩,⟨(R u49 Z2707 49),(R Z6668 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R Z7281 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4040,(R Z7658 u118 118),Z35⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4991,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1813,Z5980,Z1813,Z1813⟩,⟨(R u127 Z3061 127),(R Z6886 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z259 22),Z4358,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1282,(R Z5140 u78 78),Z1282,Z1282⟩,⟨(R u44 Z2198 44),(R Z6164 u118 118),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3270 63),(R (R Z7000 u70 70) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4644,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1390,(R Z5538 u112 112),Z1390,Z1390⟩,⟨(R u49 Z2544 49),Z6448,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7175,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1509 22),(R Z5739 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 Z2815 63),(R Z6720 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7350,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R Z7721 u118 118),(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),(R Z5017 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z1851 104),Z6027,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3112,(R Z6908 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z349,Z4423,Z349,Z349⟩,⟨Z1299,(R Z5181 u78 78),Z1299,Z1299⟩,⟨(R u44 Z2252 44),(R Z6204 u101 101),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3328,Z7042,Z3328,Z3328⟩⟩,⟨⟨Z562,(R Z4709 u112 112),Z562,Z562⟩,⟨(R Z1419 u20 20),(R Z5576 u126 126),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2607 49),Z6500,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3591,Z7201,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),Z4881,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5778 u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6749,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3832,(R Z7432 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z139,(R Z4138 u78 78),Z139,Z139⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5051 u112 112),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 Z2009 104),(R (R Z6064 u70 70) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3199,(R Z6935 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z411 1),Z4508,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1320,Z5441,Z1320,Z1320⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6252,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7076,Z3417,Z3417⟩⟩,⟨⟨(R Z613 u108 108),Z4736,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1436,(R Z5613 u112 112),Z1436,Z1436⟩,⟨Z2668,(R (R Z6563 u98 98) u118 118),Z2668,Z2668⟩,⟨Z3641,(R Z7238 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5837 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2955 113),Z6784,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,Z7569,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R Z7630 u118 118),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4975 u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1770,Z5930,Z1770,Z1770⟩,⟨Z3018,(R Z6837 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4316,Z194,Z194⟩,⟨Z1236,(R Z5113 u78 78),Z1236,Z1236⟩,⟨Z2125,Z6112,Z2125,Z2125⟩,⟨(R u127 Z3257 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R Z4576 u112 112),Z471,Z471⟩,⟨Z1343,(R (R Z5505 u112 112) u126 126),Z1343,Z1343⟩,⟨(R u113 Z2530 113),(R Z6342 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7126 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z695 u46 46),Z4811,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1496,(R (R Z5698 u109 109) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2739 113),(R Z6702 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3732,(R Z7292 u118 118),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u78 78),(R Z7688 u98 98),(R u1 Z39 1)⟩,⟨(R u84 Z1020 84),Z5000,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z3071,(R (R Z6891 u70 70) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4374,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1287,(R Z5146 u78 78),Z1287,Z1287⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨(R u63 Z3274 63),(R Z7008 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4680 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,Z5543,Z1395,Z1395⟩,⟨(R u49 Z2548 49),Z6460,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,Z7179,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),Z4853,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1513,(R Z5747 u112 112),Z1513,Z1513⟩,⟨(R u127 Z2849 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,(R (R Z7360 u98 98) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4108 u112 112),(R Z7732 u118 118),(R u1 Z101 1)⟩,⟨(R u22 Z1082 22),Z5030,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1885,(R Z6032 u70 70),Z1885,Z1885⟩,⟨(R Z3121 u108 108),(R Z6916 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),Z4448,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1303,(R (R Z5188 u78 78) u112 112),Z1303,Z1303⟩,⟨(R u44 Z2262 44),Z6224,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3355,Z7050,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z578 44),(R Z4713 u112 112),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1423,(R Z5582 u112 112),Z1423,Z1423⟩,⟨(R u113 Z2622 113),(R Z6526 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,Z7218,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z768 15),(R Z4893 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5784 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2920 49),(R Z6754 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3848,(R Z7447 u98 98),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4148 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),(R Z5055 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6078 u70 70),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3203 u46 46),(R Z6943 u70 70),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z423 1),Z4524,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1324,Z5462,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7097 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R Z617 u108 108),Z4740,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5639 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2672 u20 20),(R Z6568 u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3649,Z7247,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4920 u78 78) u126 126),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u88 Z1650 88),(R Z5858 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2965,(R Z6808 u98 98),Z2965,Z2965⟩,⟨Z3880,Z7577,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,Z7640,(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),Z4980,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨(R u63 Z3037 63),(R (R Z6846 u98 98) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4328,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1256,(R (R Z5123 u78 78) u112 112),Z1256,Z1256⟩,⟨(R u106 Z2172 106),Z6128,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3261 127),(R Z6986 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4586 u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1364,Z5515,Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z6410 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R (R Z7135 u98 98) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R Z4822 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1501,Z5711,Z1501,Z1501⟩,⟨(R u22 Z2762 22),Z6708,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R Z7696 u98 98),(R u1 Z43 1)⟩,⟨(R u22 Z1027 22),Z5006,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u44 Z1826 44),Z5994,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u44 Z3085 44),(R (R Z6899 u70 70) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4402 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1291,(R (R Z5152 u78 78) u109 109),Z1291,Z1291⟩,⟨(R Z2238 u108 108),Z6186,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7026 u70 70),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4692 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,Z5549,Z1401,Z1401⟩,⟨(R u113 Z2569 113),Z6484,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3578,Z7189,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R Z4858 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1517 22),(R Z5751 u126 126),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2859,Z6736,Z2859,Z2859⟩,⟨Z3813,(R Z7397 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R Z7767 u98 98),(R u65 Z115 65)⟩,⟨(R u22 Z1086 22),(R Z5042 u109 109),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1894 u38 38),(R Z6040 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3127 63),(R Z6921 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4464,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5192 u78 78) u126 126),Z1307,Z1307⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6231,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3392,Z7057,Z3392,Z3392⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4720 u112 112) u126 126),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u84 Z1428 84),Z5596,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2633 113),(R Z6536 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7226,Z3618,Z3618⟩⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R (R Z4900 u112 112) u126 126),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5788 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2930 49),Z6761,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3859,(R Z7459 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4160 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1167,(R Z5092 u78 78),Z1167,Z1167⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6090 u70 70),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3240 63),(R Z6960 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4540 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R Z5469 u112 112),Z1328,Z1328⟩,⟨(R u49 Z2511 49),Z6282,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,(R Z7105 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R Z5648 u112 112),Z1468,Z1468⟩,⟨(R u84 Z2688 84),(R Z6596 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3666,(R (R Z7255 u98 98) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R Z938 u20 20),Z4956,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5862 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2986 u42 42),(R Z6816 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3885,Z7587,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4032 u109 109),(R Z7649 u98 98),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4987 u112 112),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R u127 Z3050 127),(R Z6881 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4348,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R (R Z5134 u78 78) u112 112),Z1264,Z1264⟩,⟨(R u44 Z2191 44),(R Z6140 u101 101),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3266 63),(R (R Z6992 u70 70) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z488,(R Z4634 u112 112),Z488,Z488⟩,⟨Z1382,Z5522,Z1382,Z1382⟩,⟨(R u113 Z2540 113),Z6438,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R Z7170 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1505 22),(R Z5716 u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u22 Z2771 22),(R Z6714 u70 70),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3759,(R Z7333 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R Z7703 u118 118),(R u65 Z64 65)⟩,⟨Z1065,(R Z5011 u126 126),Z1065,Z1065⟩,⟨(R u44 Z1833 44),Z6020,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u44 Z3091 44),(R Z6904 u70 70),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4410,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,(R (R Z5156 u78 78) u126 126),Z1295,Z1295⟩,⟨(R u44 Z2248 44),(R Z6194 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3320,Z7037,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),(R Z4700 u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,Z5564,Z1410,Z1410⟩,⟨Z2594,Z6492,Z2594,Z2594⟩,⟨Z3585,Z7193,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z760 15),Z4865,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1527,(R Z5774 u109 109),Z1527,Z1527⟩,⟨(R (R Z2882 u24 24) u40 40),Z6745,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3828,(R Z7424 u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u126 126),(R Z7852 u118 118),(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),(R Z5046 u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1990,(R Z6058 u70 70),Z1990,Z1990⟩,⟨(R u127 Z3163 127),(R Z6929 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4482,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1316,Z5429,Z1316,Z1316⟩,⟨(R Z2318 u46 46),Z6244,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3399,Z7070,Z3399,Z3399⟩⟩,⟨⟨Z602,(R Z4728 u126 126),Z602,Z602⟩,⟨Z1432,Z5605,Z1432,Z1432⟩,⟨Z2645,(R Z6548 u98 98),Z2645,Z2645⟩,⟨Z3633,Z7232,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5832 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2946 113),Z6768,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R Z7486 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4176 u78 78) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5100 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2095,(R (R Z6096 u70 70) u118 118),Z2095,Z2095⟩,⟨(R u127 Z3248 127),(R Z6968 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4550 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,(R Z5484 u112 112),Z1333,Z1333⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,(R Z7110 u101 101),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),(R Z4758 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z5653,Z1479,Z1479⟩,⟨(R u84 Z2693 84),(R Z6627 u101 101),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3686,Z7262,Z3686,Z3686⟩⟩,⟨⟨(R u84 Z949 84),Z4963,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5869 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2990 u42 42),Z6820,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨(R Z3958 u112 112),(R (R Z7595 u98 98) u118 118),(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29461 ok29461)
