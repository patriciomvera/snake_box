import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s18565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848888547098652) (lf 90117) (lf 90117)) (node (lf 11437260579116744491030) (lf 891820484734795844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7449731119) (lf 1098993765584797778) (lf 7449731119) (lf 7449731119)) (lf 3473789)) (node (node (lf 95117487743115) (lf 113261241024556) (lf 95117487743115) (lf 95117487743115)) (node (lf 12175328519692063694914) (lf 990899676335603720) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 135805928259798) (lf 138551552344118)) (node (node (lf 5704458261) (lf 14227767350) (lf 5704458261) (lf 5704458261)) (node (lf 121510330785941) (lf 936830091722620948) (lf 121510330785941) (lf 121510330785941)) (lf 3440913) (lf 954842291477331984)) (node (node (lf 2214830097) (lf 8855392031758801862734) (lf 2214830097) (lf 2214830097)) (node (lf 1925351) (lf 97863514603568) (lf 1925351) (lf 1925351)) (lf 3195211) (lf 1135002771930857496))) (node (node (node (lf 872488965) (lf 85769960620060) (lf 872488965) (lf 872488965)) (node (lf 16980074653) (lf 1062960569982378058) (lf 16980074653) (lf 16980074653)) (lf 62129454063665) (lf 107212047974416)) (node (node (lf 9731956875) (lf 8855401020266358947884) (lf 9731956875) (lf 9731956875)) (node (lf 1071971074416656526) (lf 134148204068872) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16846250203) (lf 1135023667417153620)) (node (node (lf 14429642887) (lf 102262635036730) (lf 14429642887) (lf 14429642887)) (node (lf 14430036119) (lf 891794097059708948) (lf 14430036119) (lf 14430036119)) (lf 3522845) (lf 79172890853392)) (node (node (lf 1053944579064430763) (lf 114355585286152) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1941733) (lf 1062963868517138480) (lf 1941733) (lf 1941733)) (lf 3227987) (lf 1135009369000722456))) (node (node (node (lf 13355901063) (lf 9298239962830412316700) (lf 13355901063) (lf 13355901063)) (node (lf 1613893) (lf 891789696731021320) (lf 1613893) (lf 1613893)) (lf 16846332147) (lf 131954482479128)) (node (node (lf 26940249612297) (lf 7896044228741662457902) (lf 26940249612297) (lf 26940249612297)) (node (lf 50033618231379) (lf 936825693676109836) (lf 50033618231379) (lf 50033618231379)) (lf 1056887) (lf 6420169578360718196752)) (node (node (lf 14698127515) (lf 14362001480) (lf 14698127515) (lf 14698127515)) (node (lf 68725718605909) (lf 1062942977795899430) (lf 68725718605909) (lf 68725718605909)) (lf 3178801) (lf 9298239956233342550032)) (node (node (lf 1941677) (lf 1098955282677751820) (lf 1941677) (lf 1941677)) (node (lf 7315742795) (lf 9002902918560800620594) (lf 7315742795) (lf 7315742795)) (lf 3228003) (lf 116556286296088))) (node (node (node (lf 11476770955) (lf 94566053494828) (lf 11476770955) (lf 11476770955)) (node (lf 98531217821735768159698950) (lf 93465468026888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 112434676557187077582389332) (lf 94562832187427)) (node (node (lf 10134659219) (lf 9298086850338686091310) (lf 10134659219) (lf 10134659219)) (node (lf 1744981) (lf 9002956940865608237068) (lf 1744981) (lf 1744981)) (lf 3187075) (lf 7822194185559232315408)) (node (node (lf 270363) (lf 131955220676686) (lf 270363) (lf 270363)) (node (lf 16980353181) (lf 882798990016774186) (lf 16980353181) (lf 16980353181)) (lf 3473723) (lf 837764092583575576)) (node (node (lf 1369155862660497424) (lf 936842187357421610) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 13429734148749317144620) (lf 990899677141106756) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539313) (lf 7895981168451274506268)))) (node (node (node (node (lf 1106053) (lf 1134992876326273052) (lf 1106053) (lf 1106053)) (node (lf 11584834533905444192282) (lf 990899676537126980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16175194287) (lf 3383707)) (node (node (lf 702640716170477700) (lf 131952938975276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053955576127045770) (lf 936857579513495560) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1693419988264583272) (lf 1597512)) (node (node (lf 117108525670533) (lf 16912449590) (lf 117108525670533) (lf 117108525670533)) (node (lf 14832803989) (lf 1062930883168043028) (lf 14832803989) (lf 14832803989)) (lf 3326229) (lf 1134986279256506384)) (node (node (lf 1417349) (lf 1080980466855444564) (lf 1417349) (lf 1417349)) (node (lf 1925315) (lf 936856480001851440) (lf 1925315) (lf 1925315)) (lf 3359055) (lf 116553870131224))) (node (node (node (lf 4630618117) (lf 117658213859356) (lf 4630618117) (lf 4630618117)) (node (lf 138550948757660) (lf 990907373118521426) (lf 138550948757660) (lf 138550948757660)) (lf 111225898279995991998988336) (lf 1080971122617221136)) (node (node (lf 11745222795) (lf 9298239971626505338924) (lf 11745222795) (lf 11745222795)) (node (lf 44535523123217) (lf 7231790286609372577804) (lf 44535523123217) (lf 44535523123217)) (lf 2072701) (lf 774698303697911824)) (node (node (lf 10330320810210796666888) (lf 138550948364346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1761493) (lf 936830093333495828) (lf 1761493) (lf 1761493)) (lf 3162407) (lf 131951059927056)) (node (node (lf 1417261) (lf 129749620613128) (lf 1417261) (lf 1417261)) (node (lf 7986815079) (lf 1062964968028782640) (lf 7986815079) (lf 7986815079)) (lf 3424599) (lf 131948912115736))) (node (node (node (lf 40133852274697) (lf 783720897994670124) (lf 40133852274697) (lf 40133852274697)) (node (lf 97926681115941660810297348) (lf 765693303332175880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577880243) (lf 774704902311346204)) (node (node (lf 82209907429036952849072136) (lf 11677532206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102158438020455122562727954) (lf 801717706465624076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1007711) (lf 85771570872336)) (node (node (lf 51129237020685) (lf 16912449608) (lf 51129237020685) (lf 51129237020685)) (node (lf 1567320846287716436) (lf 120952453464102) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3424565) (lf 85765531074584)) (node (node (lf 61026184060967) (lf 891794096455729172) (lf 61026184060967) (lf 61026184060967)) (node (lf 16846266603) (lf 9003074055346641010738) (lf 16846266603) (lf 16846266603)) (lf 3309929) (lf 1135024762163740696))) (node (node (node (lf 11476885643) (lf 7822257251347178405932) (lf 11476885643) (lf 11476885643)) (node (lf 1035945575395639430) (lf 108856349163528) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 138554908754148) (lf 107214061240366)) (node (node (lf 12013723795) (lf 1135002771931463726) (lf 12013723795) (lf 12013723795)) (node (lf 64327135158341) (lf 9003074034455920082956) (lf 64327135158341) (lf 64327135158341)) (lf 3285391) (lf 9297933711458680799248)) (node (node (lf 221207) (lf 119860995244116) (lf 221207) (lf 221207)) (node (lf 778319) (lf 1098971775351783466) (lf 778319) (lf 778319)) (lf 3178821) (lf 954857684640038936)) (node (node (lf 3691405331) (lf 108858027065392) (lf 3691405331) (lf 3691405331)) (node (lf 139104396091627) (lf 1098986069003403332) (lf 139104396091627) (lf 139104396091627)) (lf 3408249) (lf 783712100693688348)))) (node (node (node (node (lf 1138823) (lf 7822257242551085383708) (lf 1138823) (lf 1138823)) (node (lf 12550824107) (lf 909835982755938374) (lf 12550824107) (lf 12550824107)) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 774704907479523460) (lf 7896134299634698403884) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100949364644900102929432590) (lf 111057654333448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615731) (lf 14631329882)) (node (node (lf 116558232961156) (lf 116556286296118) (lf 116558232961156) (lf 116558232961156)) (node (lf 9003002017000365523092) (lf 8707664924895688933396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473689) (lf 8855274904083629555728)) (node (node (lf 10847144907794593103878) (lf 9298239994716249522262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315726437) (lf 1062957271447273520) (lf 7315726437) (lf 7315726437)) (lf 3178833) (lf 138546787041304))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 565315) (lf 1062970465587028060) (lf 565315) (lf 565315)) (lf 132507124990160) (lf 107213926793240)) (node (node (lf 1187857) (lf 11677384750) (lf 1187857) (lf 1187857)) (node (lf 1513254010252492816) (lf 76969035481100) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 14020102025499227619420) (lf 79169669234704)) (node (node (lf 1261025489527668744) (lf 954865383637680186) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 121510733439179) (lf 8707809040083765051412) (lf 121510733439179) (lf 121510733439179)) (lf 3326247) (lf 9298086833846011674640)) (node (node (lf 59926672416781) (lf 882782499154460684) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040911047) (lf 1098999263142838320) (lf 16040911047) (lf 16040911047)) (lf 3490139) (lf 14362001432))) (node (node (node (lf 1812045835) (lf 783720901215895596) (lf 1812045835) (lf 1812045835)) (node (lf 125357547602052) (lf 990873288056143880) (lf 125357547602052) (lf 125357547602052)) (lf 9224480056519836713138) (lf 878304192388087836)) (node (node (lf 13959831694) (lf 1135002771931070510) (lf 13959831694) (lf 13959831694)) (node (lf 133605361377491) (lf 8117450174931155845132) (lf 133605361377491) (lf 133605361377491)) (lf 2056439) (lf 702640714760290320)) (node (node (lf 10478164982626875768844) (lf 116556286296136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1567320846287667228) (lf 1098976173398310950) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3408183) (lf 927827290380009496)) (node (node (lf 15973343402) (lf 990873288258060308) (lf 15973343402) (lf 15973343402)) (node (lf 16040943787) (lf 8707755023276515573828) (lf 16040943787) (lf 16040943787)) (lf 3260781) (lf 1135039055815114776))) (node (node (node (lf 24740957921293) (lf 9297996777246626889772) (lf 24740957921293) (lf 24740957921293)) (node (lf 57729796874311) (lf 6979715080) (lf 57729796874311) (lf 57729796874311)) (lf 138554908639444) (lf 107214061633582)) (node (node (lf 14161436819) (lf 589878) (lf 14161436819) (lf 14161436819)) (node (lf 51132995510293) (lf 1098959680723795988) (lf 51132995510293) (lf 51132995510293)) (lf 3227913) (lf 95667175669776)) (node (node (lf 778263) (lf 119861129461846) (lf 778263) (lf 778263)) (node (lf 876645) (lf 882798992432857130) (lf 876645) (lf 876645)) (lf 3293509) (lf 94566053412888)) (node (node (lf 16241811602) (lf 120952655151152) (lf 16241811602) (lf 16241811602)) (node (lf 9298240007368016167084) (lf 990900776652734534) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506553) (lf 7600842270470639566876)))) (node (node (node (node (lf 1597579) (lf 9297996768450533867548) (lf 1597579) (lf 1597579)) (node (lf 1126002723126591642) (lf 936859779543466058) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129722695761) (lf 878296495001272336)) (node (node (lf 5301739535) (lf 8043735273822407524396) (lf 5301739535) (lf 5301739535)) (node (lf 114912858267791) (lf 1098993765584617480) (lf 114912858267791) (lf 114912858267791)) (lf 16980599003) (lf 1080977173353726030)) (node (node (lf 3691192343) (lf 1135039055815114806) (lf 3691192343) (lf 3691192343)) (node (lf 14430134471) (lf 8117450179329202356244) (lf 14430134471) (lf 14430134471)) (lf 3375389) (lf 954842291477479440)) (node (node (lf 90068884532267570048622626) (lf 6375735304) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315693637) (lf 111057654333488) (lf 7315693637) (lf 7315693637)) (lf 3293521) (lf 954865381221548056))) (node (node (node (lf 2617319431) (lf 954848890963263516) (lf 2617319431) (lf 2617319431)) (node (lf 1614019) (lf 666609712007053320) (lf 1614019) (lf 1614019)) (lf 16175169744) (lf 1597464)) (node (node (lf 18143082815497) (lf 1080959575597170734) (lf 18143082815497) (lf 18143082815497)) (node (lf 132505178595473) (lf 765688909446594572) (lf 132505178595473) (lf 132505178595473)) (lf 16980549853) (lf 1080943082922508304)) (node (node (lf 6107127819) (lf 9298239979323086733370) (lf 6107127819) (lf 6107127819)) (node (lf 1126020867820241050) (lf 9003001981259928535060) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326251) (lf 963849493148254224)) (node (node (lf 11611234445) (lf 945832893937762316) (lf 11611234445) (lf 11611234445)) (node (lf 13282196222757368004680) (lf 882803390479368242) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342685) (lf 954876376337989656))) (node (node (node (lf 5033385995) (lf 927836086473244716) (lf 5033385995) (lf 5033385995)) (node (lf 98531217821735768226848834) (lf 3221536776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68727597867093) (lf 783720896249823267)) (node (node (lf 3422724115) (lf 131953073193006) (lf 3422724115) (lf 3422724115)) (node (lf 8043744303020015894674) (lf 891789699013197836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8658067577) (lf 6862963493724590800912)) (node (node (lf 121506572181645) (lf 131949449314376) (lf 121506572181645) (lf 121506572181645)) (node (lf 139103053766869) (lf 1098993765584617510) (lf 139103053766869) (lf 139103053766869)) (lf 3522871) (lf 85769960259608)) (node (node (lf 62125695688749) (lf 1098959680724262932) (lf 62125695688749) (lf 62125695688749)) (node (lf 1941613) (lf 9002947964452679057476) (lf 1941613) (lf 1941613)) (lf 3441009) (lf 774704902646890524))) (node (node (node (lf 9887652997286160605194) (lf 963864884029227052) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 44535120437257) (lf 1062947375842476040) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 116561319460918)) (node (node (lf 1946329107) (lf 131948912115766) (lf 1946329107) (lf 1946329107)) (node (lf 14832804051) (lf 9002776801278559600660) (lf 14832804051) (lf 14832804051)) (lf 3244301) (lf 837748699420868624)) (node (node (lf 1269903) (lf 14630715482) (lf 1269903) (lf 1269903)) (node (lf 1892581) (lf 1098971775352242218) (lf 1892581) (lf 1892581)) (lf 3227975) (lf 95662343831576)) (node (node (lf 20669939732) (lf 129749620613168) (lf 20669939732) (lf 20669939732)) (node (lf 1135039063399366828) (lf 9003074066341757288518) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3375485) (lf 8855220867485170778140))))) (node (node (node (node (node (lf 90119) (lf 963856087936057372) (lf 90119) (lf 90119)) (node (lf 11437512784544503578646) (lf 909834883244310596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16175194347) (lf 1062970465587101788) (lf 16175194347) (lf 16175194347)) (lf 3506557)) (node (node (lf 86321394720901) (lf 116559775957036) (lf 86321394720901) (lf 86321394720901)) (node (lf 12175256455500754599946) (lf 107759119400968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 70926621122665) (lf 13087752250)) (node (node (lf 5704491029) (lf 14362001462) (lf 5704491029) (lf 5704491029)) (node (lf 117112149942421) (lf 945837291111579668) (lf 117112149942421) (lf 117112149942421)) (lf 3457297) (lf 963849490866290704)) (node (node (lf 2214797329) (lf 1080977168320561230) (lf 2214797329) (lf 2214797329)) (node (lf 1990887) (lf 1062947375842476080) (lf 1990887) (lf 1990887)) (lf 3244363) (lf 4832280600))) (node (node (node (lf 1409359877) (lf 1134992876326420508) (lf 1409359877) (lf 1409359877)) (node (lf 1417373) (lf 945870277333106768) (lf 1417373) (lf 1417373)) (lf 111225898279995991999184976) (lf 13087408144)) (node (node (lf 9731956871) (lf 9298122878036193493036) (lf 9731956871) (lf 9731956871)) (node (lf 1071970524325265550) (lf 1099008059235991560) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846250171) (lf 1080983770423492698)) (node (node (lf 117657878806662) (lf 1135009369000837178) (lf 117657878806662) (lf 117657878806662)) (node (lf 16577650839) (lf 8707754996888236507156) (lf 16577650839) (lf 16577650839)) (lf 3359007) (lf 1134986279256653840)) (node (node (lf 1053937981860438154) (lf 115455096930312) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443547845) (lf 1098992666072973360) (lf 16443547845) (lf 16443547845)) (lf 3277139) (lf 589848))) (node (node (node (lf 13745036271623) (lf 1134992876326813724) (lf 13745036271623) (lf 13745036271623)) (node (lf 11953940565910847266882) (lf 76972793364488) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16443662547) (lf 13087211544)) (node (node (lf 44533509398537) (lf 8855274920576303972398) (lf 44533509398537) (lf 44533509398537)) (node (lf 102158438020456222141603906) (lf 76972793659404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1056879) (lf 702640710331105296)) (node (node (lf 14698373275) (lf 14630469704) (lf 14698373275) (lf 14698373275)) (node (lf 51133398294557) (lf 107756703318054) (lf 51133398294557) (lf 51133398294557)) (lf 3244337) (lf 1134986279257047056)) (node (node (lf 15906218125) (lf 81370236108820) (lf 15906218125) (lf 15906218125)) (node (lf 7315742763) (lf 9003001997752602951730) (lf 7315742763) (lf 7315742763)) (lf 3309923) (lf 1135023662652096536))) (node (node (node (lf 13624254603) (lf 1135001672419295276) (lf 13624254603) (lf 13624254603)) (node (lf 1035945575865442498) (lf 1062942977795899400) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104664576213) (lf 94562832375852)) (node (node (lf 10403094675) (lf 9298122879135705120814) (lf 10403094675) (lf 10403094675)) (node (lf 51132995625029) (lf 9003001976861882023948) (lf 51132995625029) (lf 51132995625029)) (lf 3195139) (lf 7895981161854204739600)) (node (node (lf 270359) (lf 13825409102) (lf 270359) (lf 270359)) (node (lf 1135028616763703452) (lf 936842186350526506) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506491) (lf 94562832187416)) (node (node (lf 1369155862660481040) (lf 93465468461098) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 13429788193594314407980) (lf 8707854102468317904964) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277173) (lf 8855211860285916020764)))) (node (node (node (node (lf 1138821) (lf 837755297430192156) (lf 1138821) (lf 1138821)) (node (lf 11585104751532957909034) (lf 107759119622212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16040943791) (lf 3408255)) (node (node (lf 774698310208405636) (lf 11543707692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1053962173196812426) (lf 108858631045128) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1693423836756623464) (lf 13826023502)) (node (node (lf 85771907383428) (lf 1080977167783411766) (lf 85771907383428) (lf 85771907383428)) (node (lf 16443416773) (lf 1098959680723877908) (lf 16443416773) (lf 16443416773)) (lf 3375385) (lf 837748700360425488)) (node (node (lf 1876141) (lf 9298239993616737894484) (lf 1876141) (lf 1876141)) (node (lf 1990851) (lf 945863679390810160) (lf 1990851) (lf 1990851)) (lf 3440975) (lf 117653515976728))) (node (node (node (lf 4630683653) (lf 119857237147676) (lf 4630683653) (lf 4630683653)) (node (lf 516155) (lf 115455701016658) (lf 516155) (lf 516155)) (lf 111225898279995991730552880) (lf 107212048367632)) (node (node (lf 11745222791) (lf 1135001672419835948) (lf 11745222791) (lf 11745222791)) (node (lf 62127843434513) (lf 666609717644263436) (lf 62127843434513) (lf 62127843434513)) (lf 68727732019293) (lf 783705503086870544)) (node (node (lf 1261025489527685140) (lf 8855364999165921312826) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1753300) (lf 8707800032884510294036) (lf 1753300) (lf 1753300)) (lf 3211559) (lf 9664659472)) (node (node (lf 26941055131661) (lf 134148203995144) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047274567) (lf 1098993765584617520) (lf 7047274567) (lf 7047274567)) (lf 3473751) (lf 138546787188760))) (node (node (node (lf 9740205138888510980100) (lf 95669054717996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11953940565910645915652) (lf 81367081844744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315731) (lf 107212853133340)) (node (node (lf 114908697059469) (lf 954858784151896110) (lf 114908697059469) (lf 114908697059469)) (node (lf 102158438020456222074355730) (lf 8707664920497642422284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974959) (lf 7600761199080276983824)) (node (node (lf 10477894764999764770828) (lf 1080977167783411784) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1567303803656110108) (lf 6979715110) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3506485) (lf 837755296490422296)) (node (node (lf 91277957943850287122169870) (lf 909808494965243924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906726091) (lf 7674737355146901635140) (lf 15906726091) (lf 15906726091)) (lf 3178861) (lf 1080983764853276696))) (node (node (node (lf 13624369291) (lf 7896044227642150830124) (lf 13624369291) (lf 13624369291)) (node (lf 44535120453701) (lf 114354578391048) (lf 44535120453701) (lf 44535120453701)) (lf 138554908754132) (lf 13087653934)) (node (node (lf 14161207443) (lf 102259413696566) (lf 14161207443) (lf 14161207443)) (node (lf 46734814781461) (lf 882786895388786708) (lf 46734814781461) (lf 46734814781461)) (lf 3350935) (lf 783705503623921680)) (node (node (lf 221199) (lf 131955623329876) (lf 221199) (lf 221199)) (node (lf 1810641) (lf 8707664936990316838954) (lf 1810641) (lf 1810641)) (lf 3195205) (lf 963864884028997656)) (node (node (lf 7718002739) (lf 111057050353712) (lf 7718002739) (lf 7718002739)) (node (lf 139104396091621) (lf 9003074065242245660740) (lf 139104396091621) (lf 139104396091621)) (lf 3424633) (lf 6862972507520915324956)))) (node (node (node (node (lf 1204359) (lf 7896044218846057807900) (lf 1204359) (lf 1204359)) (node (lf 12550824091) (lf 990900776048754758) (lf 12550824091) (lf 12550824091)) (lf 1974385) (lf 3539327)) (node (node (lf 1171471) (lf 8043708252224643252268) (lf 1171471) (lf 1171471)) (node (lf 114912858300615) (lf 114356189265928) (lf 114912858300615) (lf 114912858300615)) (lf 8389615707) (lf 16107724912)) (node (node (lf 954848892909928580) (lf 1080981565829988406) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1761367) (lf 9002812830075578630164) (lf 1761367) (lf 1761367)) (lf 3490073) (lf 837748703581650960)) (node (node (lf 10847144912192639614982) (lf 1135039055815180400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852597349) (lf 1098986069003108400) (lf 7852597349) (lf 7852597349)) (lf 3211601) (lf 102259413696536))) (node (node (node (lf 1220741) (lf 8855364982673246896156) (lf 1220741) (lf 1220741)) (node (lf 581699) (lf 129749620686943) (lf 581699) (lf 581699)) (lf 16175186156) (lf 107214061027352)) (node (node (lf 9346855575561) (lf 927837185984872494) (lf 9346855575561) (lf 9346855575561)) (node (lf 1513271052884049936) (lf 1062926485121449996) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 14020102025498824900700) (lf 9663873040)) (node (node (lf 1269787) (lf 8855401027962940342330) (lf 1269787) (lf 1269787)) (node (lf 138003542139091) (lf 9002956945263654748180) (lf 138003542139091) (lf 138003542139091)) (lf 3162411) (lf 8855391997673941401616)) (node (node (lf 1417387) (lf 891789698409218060) (lf 1417387) (lf 1417387)) (node (lf 16577781959) (lf 129749620686896) (lf 16577781959) (lf 16577781959)) (lf 3178845) (lf 16107044888))) (node (node (node (lf 2885787659) (lf 9297942734051098345516) (lf 2885787659) (lf 2885787659)) (node (lf 1026937276495052932) (lf 81370839941128) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007157) (lf 13087506460)) (node (node (lf 13959831692) (lf 113261375242286) (lf 13959831692) (lf 13959831692)) (node (lf 120410953375891) (lf 882782499758440460) (lf 120410953375891) (lf 120410953375891)) (lf 2056431) (lf 9297861653864642740240)) (node (node (lf 10537361557) (lf 1135023662652096584) (lf 10537361557) (lf 10537361557)) (node (lf 14832853205) (lf 945863679390810150) (lf 14832853205) (lf 14832853205)) (lf 3424567) (lf 963856087935844376)) (node (node (lf 130853629149326) (lf 81370840555540) (lf 130853629149326) (lf 130853629149326)) (node (lf 16846250187) (lf 9002902928456405270596) (lf 16846250187) (lf 16846250187)) (lf 3309933) (lf 138546787581976))) (node (node (node (lf 80999653353768227677749252) (lf 11543314476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 44535120453641) (lf 129749620228104) (lf 44535120453641) (lf 44535120453641)) (lf 8121147507) (lf 107214866432054)) (node (node (lf 7748434236364146507923) (lf 113254932742198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64327672045589) (lf 765693303735009300) (lf 64327672045589) (lf 64327672045589)) (lf 3293449) (lf 8855220860888101011472)) (node (node (lf 778255) (lf 131955757547606) (lf 778255) (lf 778255)) (node (lf 876647) (lf 8707746001783609655338) (lf 876647) (lf 876647)) (lf 3342661) (lf 1135001672419213336)) (node (node (lf 133053390676114) (lf 6979838000) (lf 133053390676114) (lf 133053390676114)) (node (lf 1080994218402152620) (lf 9003002008747719229510) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321) (lf 7822203199355556839452)))) (node (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (node (lf 1532077) (lf 945866978798223434) (lf 1532077) (lf 1532077)) (lf 62129722695729) (lf 878297594512916496)) (node (node (lf 5301723147) (lf 8855392013067104190508) (lf 5301723147) (lf 5301723147)) (node (lf 131405666967695) (lf 120953259130888) (lf 131405666967695) (lf 131405666967695)) (lf 16980598971) (lf 113262784872526)) (node (node (lf 5838675991) (lf 138546787582006) (lf 5838675991) (lf 5838675991)) (node (lf 16577650899) (lf 882786897804951572) (lf 16577650899) (lf 16577650899)) (lf 3391773) (lf 963849490866438160)) (node (node (lf 90068884478223274941366282) (lf 107758515421192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852564549) (lf 945870276460675120) (lf 7852564549) (lf 7852564549)) (lf 3342673) (lf 963872580610506776))) (node (node (node (lf 4764803079) (lf 8855401011470265925660) (lf 4764803079) (lf 4764803079)) (node (lf 1630403) (lf 765688905285599240) (lf 1630403) (lf 1630403)) (lf 7852679251) (lf 113262784528408)) (node (node (lf 26939175837705) (lf 95665565122606) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174948497) (lf 9002776796880513089548) (lf 16174948497) (lf 16174948497)) (lf 16980484317) (lf 79172890460176)) (node (node (lf 6107389979) (lf 1135009369001230394) (lf 6107389979) (lf 6107389979)) (node (lf 1126020867820175514) (lf 1062930883168501780) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3440943) (lf 9298122862643030704144)) (node (node (lf 15906218155) (lf 990868890211549196) (lf 15906218155) (lf 15906218155)) (node (lf 1925227) (lf 8707746006181656166450) (lf 1925227) (lf 1925227)) (lf 3318163) (lf 963883575726948376))) (node (node (node (lf 5033517067) (lf 954857684640120876) (lf 5033517067) (lf 5033517067)) (node (lf 98530627489893313900199942) (lf 93461709930504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389599349) (lf 783720897659125804)) (node (node (lf 5570207763) (lf 11677925422) (lf 5570207763) (lf 5570207763)) (node (lf 8929188018558074372242) (lf 9002902897670079692812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8658067569) (lf 774698305577123856)) (node (node (lf 14832345237) (lf 1135039055815114824) (lf 14832345237) (lf 14832345237)) (node (lf 139103053766813) (lf 129749620686886) (lf 139103053766813) (lf 139103053766813)) (lf 3359035) (lf 1134992876326060056)) (node (node (lf 62125695688721) (lf 107758515421222) (lf 62125695688721) (lf 62125695688721)) (node (lf 68727060930667) (lf 8117513256112264724548) (lf 68727060930667) (lf 68727060930667)) (lf 3457393) (lf 94568469331996))) (node (node (node (lf 9887652997285959254020) (lf 1080958476085690412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 57729259970569) (lf 1098976173398310920) (lf 57729259970569) (lf 57729259970569)) (lf 7986667575) (lf 117660831105078)) (node (node (lf 1946361877) (lf 8053653558) (lf 1946361877) (lf 1946361877)) (node (lf 14295916741) (lf 801722100888240148) (lf 14295916741) (lf 14295916741)) (lf 3293453) (lf 79169669480464)) (node (node (lf 1237135) (lf 16107110512) (lf 1237135) (lf 1237135)) (node (lf 1925349) (lf 9003074050948594499626) (lf 1925349) (lf 1925349)) (lf 3293511) (lf 11677319192)) (node (node (lf 20670480434) (lf 134148203733040) (lf 20670480434) (lf 20670480434)) (node (lf 1957999) (lf 1098992666073170000) (lf 1957999) (lf 1957999)) (lf 3391869) (lf 783712105122873372))))) (node (node (node (node (node (lf 155655) (lf 1080949679992520732) (lf 155655) (lf 155655)) (node (lf 11437512784544503480342) (lf 936856481008582724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16175194343) (lf 1098999263142936668) (lf 16175194343) (lf 16175194343)) (lf 3539325)) (node (node (lf 95117487743109) (lf 117659287601196) (lf 95117487743109) (lf 95117487743109)) (node (lf 12175328519691862294538) (lf 1062957271447273480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13872528070710259515496) (lf 107214866939962)) (node (node (lf 83418980732527781374738436) (lf 16107044918) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14832804037) (lf 990873288056373268) (lf 14832804037) (lf 14832804037)) (lf 3490065) (lf 1080943082922754064)) (node (node (lf 319523) (lf 9298239990318203011150) (lf 319523) (lf 319523)) (node (lf 1892547) (lf 1098976173398310960) (lf 1892547) (lf 1892547)) (lf 3260747) (lf 442392))) (node (node (node (lf 4630585349) (lf 113260167282716) (lf 4630585349) (lf 4630585349)) (node (lf 2072749) (lf 990906273606893648) (lf 2072749) (lf 2072749)) (lf 111225898279995991999184944) (lf 927848735286345744)) (node (node (lf 11745239183) (lf 9298140892434703007788) (lf 11745239183) (lf 11745239183)) (node (lf 1712209) (lf 666609713215078412) (lf 1712209) (lf 1712209)) (lf 16846119099) (lf 138551552344184)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (node (lf 135804116164807) (lf 9002902902068126203924) (lf 135804116164807) (lf 135804116164807)) (lf 3440927) (lf 113259361976336)) (node (node (lf 1053944578930204810) (lf 120952655151112) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 2007269) (lf 990907372917112880) (lf 2007269) (lf 2007269)) (lf 3391829) (lf 116553870278680))) (node (node (node (lf 13745036271621) (lf 783720896786710572) (lf 13745036271621) (lf 13745036271621)) (node (lf 11953868501719538221060) (lf 1062926485121237000) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16443662515) (lf 138551552344088)) (node (node (lf 82209907356971112272592904) (lf 837765196256067630) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102157552558725185994768402) (lf 1062926485121531916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1007735) (lf 6862891436130552741904)) (node (node (lf 8043618171440365453450) (lf 16107044936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68725718605853) (lf 108856349163558) (lf 68725718605853) (lf 68725718605853)) (lf 3375413) (lf 774704900767711256)) (node (node (lf 1433647) (lf 81370236190740) (lf 1433647) (lf 1433647)) (node (lf 7181262891) (lf 1062947375842918450) (lf 7181262891) (lf 7181262891)) (lf 3178857) (lf 1080981565829988376))) (node (node (node (lf 11476787339) (lf 837764093523214380) (lf 11476787339) (lf 11476787339)) (node (lf 963883583311200390) (lf 97859890708488) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104664461525) (lf 13087637548)) (node (node (lf 12013707411) (lf 1080959576134516782) (lf 12013707411) (lf 12013707411)) (node (lf 64327672045651) (lf 1062926485121990668) (lf 64327672045651) (lf 64327672045651)) (lf 3219847) (lf 8855211853688846254096)) (node (node (lf 270351) (lf 138552290541646) (lf 270351) (lf 270351)) (node (lf 778331) (lf 93465468076074) (lf 778331) (lf 778331)) (lf 3350935) (lf 11543085080)) (node (node (lf 1466419) (lf 1098971775352168490) (lf 1466419) (lf 1466419)) (node (lf 13429788191944845590572) (lf 9003002007648207601732) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3252619) (lf 774704905868115996)))) (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (node (lf 11585104751532957909018) (lf 1062957271447494724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040911023) (lf 3441023)) (node (node (lf 774704907479523466) (lf 138550008840236) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 43435743043599) (lf 1062958370958917640) (lf 43435743043599) (lf 43435743043599)) (lf 1693423836756607080) (lf 14228676692)) (node (node (lf 954848892909928580) (lf 113257751363638) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295802005) (lf 7305712375291212873748) (lf 14295802005) (lf 14295802005)) (lf 3408153) (lf 102264245534736)) (node (node (lf 1876101) (lf 1135023662652391508) (lf 1876101) (lf 1876101)) (node (lf 1089999768121016514) (lf 990899676335603760) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457359) (lf 131948911968280))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (node (lf 516151) (lf 1062964968028889170) (lf 516151) (lf 516151)) (lf 111225898279994892218925104) (lf 1135014318145765392)) (node (node (lf 13892968591) (lf 837765192095285294) (lf 13892968591) (lf 13892968591)) (node (lf 62127843385361) (lf 9002677717688710758412) (lf 62127843385361) (lf 62127843385361)) (lf 68727329366109) (lf 79168461275152)) (node (node (lf 1261021641035644936) (lf 927843785873408058) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 51133398278219) (lf 9002947938064399990804) (lf 51133398278219) (lf 51133398278219)) (lf 3227943) (lf 138548129792016)) (node (node (lf 59926672416811) (lf 666609717040283660) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047274535) (lf 120953259130928) (lf 7047274535) (lf 7047274535)) (lf 3490135) (lf 13825064984))) (node (node (node (lf 9740205143286557491204) (lf 7600842279266732589100) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125358554259650) (lf 882786895388639240) (lf 125358554259650) (lf 125358554259650)) (lf 16846315699) (lf 837755296490479644)) (node (node (lf 9731948684) (lf 1080959575597318190) (lf 9731948684) (lf 9731948684)) (node (lf 133605361361107) (lf 9002812825677532119052) (lf 133605361361107) (lf 133605361361107)) (lf 974943) (lf 7822122127965194256400)) (node (node (lf 10478164982626875818004) (lf 113257751363656) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12839492372788973043740) (lf 129749620228134) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522869) (lf 85766739034136)) (node (node (lf 131403384971407) (lf 936830092729516052) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906726059) (lf 8117459212916736180292) (lf 15906726059) (lf 15906726059)) (lf 3195245) (lf 1135026961187029016))) (node (node (node (lf 13624500363) (lf 8855274919476792344620) (lf 13624500363) (lf 13624500363)) (node (lf 57729259987013) (lf 115454224236552) (lf 57729259987013) (lf 57729259987013)) (lf 134706416615636) (lf 927848737299611694)) (node (node (lf 12013756563) (lf 12482723894) (lf 12013756563) (lf 12013756563)) (node (lf 64327135158293) (lf 945837291111497748) (lf 64327135158293) (lf 64327135158293)) (lf 3178761) (lf 6862972500923845558288)) (node (node (lf 778267) (lf 14228062292) (lf 778267) (lf 778267)) (node (lf 1802448) (lf 9002812842170206535722) (lf 1802448) (lf 1802448)) (lf 3227973) (lf 981879282806915096)) (node (node (lf 12483715218) (lf 114355585286192) (lf 12483715218) (lf 12483715218)) (node (lf 139104396091565) (lf 936857581124190278) (lf 139104396091565) (lf 139104396091565)) (lf 3449251) (lf 783712101901647900)))) (node (node (node (node (lf 1597575) (lf 8855274910680699322396) (lf 1597575) (lf 1597575)) (node (lf 12550758555) (lf 108858631249990) (lf 12550758555) (lf 12550758555)) (lf 62129856946281) (lf 774698303698001936)) (node (node (lf 1140973579) (lf 927836089292013612) (lf 1140973579) (lf 1140973579)) (node (lf 131405666967755) (lf 1062963868517138440) (lf 131405666967755) (lf 131405666967755)) (lf 8389615675) (lf 1597560)) (node (node (lf 116558702747780) (lf 1135024762163740726) (lf 116558702747780) (lf 116558702747780)) (node (lf 12618104422856248672278) (lf 7305793440084505690132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522841) (lf 9297996761853464100880)) (node (node (lf 1400875) (lf 76972189384712) (lf 1400875) (lf 1400875)) (node (lf 7047258181) (lf 108858631045168) (lf 7047258181) (lf 7047258181)) (lf 3244369) (lf 12482723864))) (node (node (node (lf 13221666949) (lf 927827293198991388) (lf 13221666949) (lf 13221666949)) (node (lf 614467) (lf 134148204068959) (lf 614467) (lf 614467)) (lf 132507124990160) (lf 13086670872)) (node (node (lf 26939175854093) (lf 954858784151748654) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174948559) (lf 1098955282677284876) (lf 16174948559) (lf 16174948559)) (lf 16980599021) (lf 927820693310210064)) (node (node (lf 3959660571) (lf 8855419042361449857082) (lf 3959660571) (lf 3959660571)) (node (lf 1126020867820241098) (lf 990873288862040084) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244331) (lf 954842293893496848)) (node (node (lf 11611234445) (lf 909804096918732812) (lf 11611234445) (lf 11611234445)) (node (lf 66528037642313) (lf 134148204068912) (lf 66528037642313) (lf 66528037642313)) (lf 3244381) (lf 983064))) (node (node (node (lf 5033271307) (lf 94562832269356) (lf 5033271307) (lf 5033271307)) (node (lf 1630279) (lf 1062930883167813640) (lf 1630279) (lf 1630279)) (lf 68727597867123) (lf 107212853674012)) (node (node (lf 1204243) (lf 116559910174766) (lf 1204243) (lf 1204243)) (node (lf 133605092909203) (lf 8707745985290935238668) (lf 133605092909203) (lf 133605092909203)) (lf 2023663) (lf 6420241635954756255760)) (node (node (lf 10537361549) (lf 1080981565829988424) (lf 10537361549) (lf 10537361549)) (node (lf 16980353243) (lf 1062957271447273510) (lf 16980353243) (lf 16980353243)) (lf 3473719) (lf 981870486713761816)) (node (node (lf 15973343374) (lf 1062930883168428052) (lf 15973343374) (lf 15973343374)) (node (lf 16846250155) (lf 8707773037675025088580) (lf 16846250155) (lf 16846250155)) (lf 3342701) (lf 774704901438930972))) (node (node (node (lf 9887580933094851559428) (lf 927836086473392172) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57729259986953) (lf 134148203610120) (lf 57729259986953) (lf 57729259986953)) (lf 8121147495) (lf 13086818358)) (node (node (lf 1220629) (lf 117653516124214) (lf 1220629) (lf 1220629)) (node (lf 64327135043605) (lf 7231889370199221420052) (lf 64327135043605) (lf 64327135043605)) (lf 3326217) (lf 783705508053106704)) (node (node (lf 86441664369572614215221262) (lf 14362280022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 942187) (lf 891806191687614506) (lf 942187) (lf 942187)) (lf 3162439) (lf 95661135872024)) (node (node (lf 133053390676114) (lf 6980100144) (lf 133053390676114) (lf 133053390676114)) (node (lf 1135039063399415980) (lf 1062958370959196230) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3187075) (lf 7895990175650529263644)))) (node (node (node (node (lf 873778601320824964) (lf 954848888547246108) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1532061) (lf 990902975072010314) (lf 1532061) (lf 1532061)) (lf 70926084186161) (lf 107212047826960)) (node (node (lf 5301723143) (lf 954857687056285740) (lf 5301723143) (lf 5301723143)) (node (lf 1071971074416656582) (lf 1098999263142838280) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846315739) (lf 1135020368882270286)) (node (node (lf 5838921751) (lf 12482838586) (lf 5838921751) (lf 5838921751)) (node (lf 14430134423) (lf 8707745989688981749780) (lf 14430134423) (lf 14430134423)) (lf 3440925) (lf 981863889644355600)) (node (node (lf 90068884532266470469812234) (lf 108858027065352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443613413) (lf 990906273405468720) (lf 16443613413) (lf 16443613413)) (lf 3162451) (lf 1080966172666970136))) (node (node (node (lf 4765048839) (lf 963856090218020892) (lf 4765048839) (lf 4765048839)) (node (lf 1663171) (lf 76969035268104) (lf 1663171) (lf 1663171)) (lf 7718199347) (lf 117660831105048)) (node (node (lf 44531361882121) (lf 1135002771930923054) (lf 44531361882121) (lf 44531361882121)) (node (lf 131955422773392) (lf 801717702841729036) (lf 131955422773392) (lf 131955422773392)) (lf 1139548161054703836) (lf 1134986279256260624)) (node (node (lf 85232590957988797898440714) (lf 13825065032) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126020317460381850) (lf 1098959680724336660) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457327) (lf 9298140877041540218896)) (node (node (lf 130303739125901) (lf 76972794044428) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449976939) (lf 9002893911361545863218) (lf 7449976939) (lf 7449976939)) (lf 3514795) (lf 1080977167783411736))) (node (node (node (lf 9597722763) (lf 963864884029079596) (lf 9597722763) (lf 9597722763)) (node (lf 98531217785703672605851654) (lf 882798990016725000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121131093) (lf 107213926875180)) (node (node (lf 3422773267) (lf 138550143057966) (lf 3422773267) (lf 3422773267)) (node (lf 8929206032956583854226) (lf 9002920912068589207564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8658034801) (lf 94567664025616)) (node (node (lf 14832345229) (lf 138546787582024) (lf 14832345229) (lf 14832345229)) (node (lf 16980353237) (lf 134148204068902) (lf 16980353237) (lf 16980353237)) (lf 3391803) (lf 783720896249823256)) (node (node (lf 62125695672337) (lf 134148203995174) (lf 62125695672337) (lf 62125695672337)) (node (lf 68727060930605) (lf 945863680867319876) (lf 68727060930605) (lf 68727060930605)) (lf 3482023) (lf 7600833263271384809500))) (node (node (node (lf 9887652997286160605188) (lf 94566053642284) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 57729796874249) (lf 891820483057057800) (lf 57729796874249) (lf 57729796874249)) (lf 16577880279) (lf 131954482479158)) (node (node (lf 46731190542357) (lf 138546787188790) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443416787) (lf 882786895388868628) (lf 16443416787) (lf 16443416787)) (lf 3326221) (lf 9664118800)) (node (node (lf 10335993998) (lf 138554572243056) (lf 10335993998) (lf 10335993998)) (node (lf 1990885) (lf 882803388063301680) (lf 1990885) (lf 1990885)) (lf 3342663) (lf 1080959575597105176)) (node (node (lf 169332575715348) (lf 134148203995184) (lf 169332575715348) (lf 169332575715348)) (node (lf 7584211023) (lf 990907373722501202) (lf 7584211023) (lf 7584211023)) (lf 3416479) (lf 9297942725255005323292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85769960472604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1531963) (lf 945863680263340100) (lf 1531963) (lf 1531963)) (node (lf 16175194319) (lf 1099008059235991656) (lf 16175194319) (lf 16175194319)) (lf 3359103)) (node (node (lf 6346382602072256233604) (lf 119858310889516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99740291233317385788735498) (lf 1098986069003108360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1693423836756623476) (lf 1135014320964337722)) (node (node (lf 117108525670547) (lf 983094) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443482325) (lf 81370840170516) (lf 16443482325) (lf 16443482325)) (lf 3522833) (lf 79172890705936)) (node (node (lf 352291) (lf 1135020364117508174) (lf 352291) (lf 352291)) (node (lf 1990891) (lf 891820483057057840) (lf 1990891) (lf 1990891)) (lf 3342667) (lf 113254932594712))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 2072733) (lf 1062963868517261392) (lf 2072733) (lf 2072733)) (lf 111225344864161882050265136) (lf 981891930814890000)) (node (node (lf 13892722831) (lf 1080958476622889004) (lf 13892722831) (lf 13892722831)) (node (lf 62127843434569) (lf 666609713886167052) (lf 62127843434569) (lf 62127843434569)) (lf 9298289549712696230074) (lf 702640708586242064)) (node (node (lf 18143619751945) (lf 12483231802) (lf 18143619751945) (lf 18143619751945)) (node (lf 1108003719927611542) (lf 9002920916466635718676) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490079) (lf 116557896908816)) (node (node (lf 1053944579064422538) (lf 6980100104) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1876165) (lf 115455700910128) (lf 1876165) (lf 1876165)) (lf 3359063) (lf 117653516124184))) (node (node (node (lf 40133852209157) (lf 6862972516317008347180) (lf 40133852209157) (lf 40133852209157)) (node (lf 11953940559313576148996) (lf 1098955282677071880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577880275) (lf 774704900767768604)) (node (node (lf 82209907429036952849072140) (lf 9297996778346138517550) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102158438002440724053245970) (lf 1098955282677366796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007727) (lf 702640711539064848)) (node (node (lf 1286173) (lf 983112) (lf 1286173) (lf 1286173)) (node (lf 68725718556701) (lf 114354578391078) (lf 68725718556701) (lf 68725718556701)) (lf 3391797) (lf 783712100156669976)) (node (node (lf 26941189349415) (lf 882786897200971796) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040960235) (lf 1098976173398753330) (lf 16040960235) (lf 16040960235)) (lf 3211625) (lf 117655797940248))) (node (node (node (lf 13624270987) (lf 102266124582956) (lf 13624270987) (lf 13624270987)) (node (lf 1035941177349128326) (lf 107756703318024) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1135041812513980628) (lf 1135014320024813612)) (node (node (lf 14161191059) (lf 9298239972726016966702) (lf 14161191059) (lf 14161191059)) (node (lf 51132995624981) (lf 1098955282677825548) (lf 51132995624981) (lf 51132995624981)) (lf 3227907) (lf 774698308798349328)) (node (node (lf 778273) (lf 117661971955796) (lf 778273) (lf 778273)) (node (lf 778327) (lf 1062942977795948586) (lf 778327) (lf 778327)) (lf 3547567) (lf 927836086473162776)) (node (node (lf 3959873587) (lf 107758515421232) (lf 3959873587) (lf 3959873587)) (node (lf 13429788193594314358828) (lf 1062957271447568452) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375481) (lf 9297933718055750565916)))) (node (node (node (node (lf 1597573) (lf 7600896313666168111132) (lf 1597573) (lf 1597573)) (node (lf 11585104751532957843482) (lf 1098986069003329604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040714415) (lf 3473791)) (node (node (lf 774704907278172292) (lf 7822347323339725979692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100949364644900102929465358) (lf 1098987168514752520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056315) (lf 14362894422)) (node (node (lf 116558702747794) (lf 1135020364117164086) (lf 116558702747794) (lf 116558702747794)) (node (lf 16443416725) (lf 801722104512135188) (lf 16443416725) (lf 16443416725)) (lf 3424537) (lf 7822257235954015617040)) (node (node (lf 15302230148) (lf 1080981566367072342) (lf 15302230148) (lf 15302230148)) (node (lf 1876069) (lf 107759119401008) (lf 1876069) (lf 1876069)) (lf 3490127) (lf 8053506072))) (node (node (node (lf 1155205) (lf 10469965852) (lf 1155205) (lf 1155205)) (node (lf 516143) (lf 120953259155548) (lf 516143) (lf 516143)) (lf 132507192107217) (lf 107212852920344)) (node (node (lf 7600842263877932630150) (lf 95662343897134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1513271052884099144) (lf 765688905285812236) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 14020102025499227619436) (lf 837748699420622864)) (node (node (lf 1261025489527685128) (lf 8855392020763685584954) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104576584825608357357961242) (lf 8117513229723985657876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863) (lf 927820696129224720)) (node (node (lf 59926403964941) (lf 76972189679628) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912794663) (lf 1062970465587003440) (lf 6912794663) (lf 6912794663)) (lf 3539287) (lf 14227767320))) (node (node (node (lf 1138699) (lf 7822203208151649861676) (lf 1138699) (lf 1138699)) (node (lf 116561454579844) (lf 891794094777597960) (lf 116561454579844) (lf 116561454579844)) (lf 16309182643) (lf 837755297094647836)) (node (node (lf 114358941237388) (lf 95665565270062) (lf 114358941237388) (lf 114358941237388)) (node (lf 120410819158163) (lf 7305793435686459179020) (lf 120410819158163) (lf 120410819158163)) (lf 115457138689183988937637950) (lf 8855139796094808195088)) (node (node (lf 10478164982626875817996) (lf 981901273039798344) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1567320846287716380) (lf 134148203610150) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3359031) (lf 10469212184)) (node (node (lf 11745443982) (lf 945837291984273428) (lf 11745443982) (lf 11745443982)) (node (lf 16040943819) (lf 891820485338775620) (lf 16040943819) (lf 16040943819)) (lf 3244397) (lf 131949449314328))) (node (node (node (lf 1155085) (lf 837764096744439852) (lf 1155085) (lf 1155085)) (node (lf 40136939708425) (lf 120952453464072) (lf 40136939708425) (lf 40136939708425)) (lf 1135041812513980628) (lf 963877534318641198)) (node (node (lf 14161240211) (lf 1080966172666970166) (lf 14161240211) (lf 14161240211)) (node (lf 64327672045637) (lf 1062930883167961108) (lf 64327672045637) (lf 64327672045637)) (lf 3211529) (lf 783705504831881232)) (node (node (lf 188431) (lf 138552693194836) (lf 188431) (lf 188431)) (node (lf 843877) (lf 7305793452179133595690) (lf 843877) (lf 843877)) (lf 3260741) (lf 1080958476085461016)) (node (node (lf 16241868979) (lf 115455096930352) (lf 16241868979) (lf 16241868979)) (node (lf 1135039063399416036) (lf 9002947965552190685254) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473785) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 837755300651417628) (lf 1204363) (lf 1204363)) (node (lf 16845856939) (lf 1062958370959122502) (lf 16845856939) (lf 16845856939)) (lf 70926084186217) (lf 774698305241579536)) (node (node (lf 3154255887) (lf 9298086849239174463532) (lf 3154255887) (lf 3154255887)) (node (lf 131405666967751) (lf 990907372917112840) (lf 131405666967751) (lf 131405666967751)) (lf 8255135803) (lf 16913031292)) (node (node (lf 1237015) (lf 131949449314358) (lf 1237015) (lf 1237015)) (node (lf 12618104422856248573974) (lf 7748515297854340235284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244315) (lf 9664266256)) (node (node (lf 32438747504683) (lf 81370235961352) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852630117) (lf 936859778536783920) (lf 7852630117) (lf 7852630117)) (lf 3260753) (lf 927843783054671896))) (node (node (node (lf 1613957) (lf 8855392004271011168284) (lf 1613957) (lf 1613957)) (node (lf 680003) (lf 1099008059235991647) (lf 680003) (lf 680003)) (lf 16175186128) (lf 107214866432024)) (node (node (lf 26939175854089) (lf 963865983540707374) (lf 26939175854089) (lf 26939175854089)) (node (lf 14027448465) (lf 7231889365801174908940) (lf 14027448465) (lf 14027448465)) (lf 16980549869) (lf 981863889643962384)) (node (node (lf 6107144219) (lf 981886981401952314) (lf 6107144219) (lf 6107144219)) (node (lf 990912328639266970) (lf 8707854076080038838292) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309867) (lf 9298113855443775946768)) (node (node (lf 15906218155) (lf 936825694683004940) (lf 15906218155) (lf 15906218155)) (node (lf 13282160193960349040712) (lf 1099008059235991600) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277149) (lf 16912449560))) (node (node (node (lf 2885902347) (lf 11543167020) (lf 2885902347) (lf 2885902347)) (node (lf 47834058006599) (lf 1098959680723648520) (lf 47834058006599) (lf 47834058006599)) (lf 8389566579) (lf 1135014318951071772)) (node (node (lf 1812111379) (lf 119858445107246) (lf 1812111379) (lf 1812111379)) (node (lf 8929206034056162730178) (lf 9002893890470824935436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16779231470) (lf 774698304369164304)) (node (node (lf 10537312397) (lf 117655797940296) (lf 10537312397) (lf 10537312397)) (node (lf 14832853149) (lf 1098986069003108390) (lf 14832853149) (lf 14832853149)) (lf 3506487) (lf 1080949679992307736)) (node (node (lf 26941189365777) (lf 1098959680724000788) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772246187) (lf 936856481612562500) (lf 15772246187) (lf 15772246187)) (lf 3285391) (lf 6862963500321660567580))) (node (node (node (lf 9887652990688889487364) (lf 954857684640268332) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 57729796874309) (lf 97863514603528) (lf 57729796874309) (lf 57729796874309)) (lf 8121147479) (lf 1597494)) (node (node (lf 1677893651) (lf 119852807815222) (lf 1677893651) (lf 1677893651)) (node (lf 12544308438262509879316) (lf 765693307493105684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178765) (lf 9297942718657935556624)) (node (node (lf 1269911) (lf 138552827412566) (lf 1269911) (lf 1269911)) (node (lf 106994141370981130044981282) (lf 1062942977796407338) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591) (lf 837765192095219736)) (node (node (lf 7852154901) (lf 129749620351024) (lf 7852154901) (lf 7852154901)) (node (lf 1135037413930598572) (lf 1098987168515031110) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847) (lf 8043564128240474112028)))) (node (node (node (node (lf 1089541) (lf 1080949679992668188) (lf 1089541) (lf 1089541)) (node (lf 2072763) (lf 111057654505546) (lf 2072763) (lf 2072763)) (lf 62129722499121) (lf 878304191582781456)) (node (node (lf 5301985295) (lf 9298113870836938735660) (lf 5301985295) (lf 5301985295)) (node (lf 936862535504150670) (lf 129749620686856) (lf 936862535504150670) (lf 936862535504150670)) (lf 16846315707) (lf 116561319755860)) (node (node (lf 14429642899) (lf 1080966172667084858) (lf 14429642899) (lf 14429642899)) (node (lf 16577650887) (lf 9002893894868871446548) (lf 16577650887) (lf 16577650887)) (lf 3490077) (lf 1080943082922901520)) (node (node (lf 837765199746654346) (lf 111057050353672) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15906676933) (lf 114356189265968) (lf 15906676933) (lf 15906676933)) (lf 3195219) (lf 102262634922008))) (node (node (node (lf 13355835527) (lf 1080949680529866780) (lf 13355835527) (lf 13355835527)) (node (lf 1728707) (lf 882782497342062600) (lf 1728707) (lf 1728707)) (lf 16577896691) (lf 119859854393368)) (node (node (lf 44533509398541) (lf 102266258800686) (lf 44533509398541) (lf 44533509398541)) (node (lf 1728595) (lf 882782497342357516) (lf 1728595) (lf 1728595)) (lf 1056891) (lf 6346382602065745772560)) (node (node (lf 10537361555) (lf 14227767368) (lf 10537361555) (lf 10537361555)) (node (lf 1810525) (lf 9003074038853966594068) (lf 1810525) (lf 1810525)) (lf 3506479) (lf 1080943083460100112)) (node (node (lf 1417357) (lf 1062926485121916940) (lf 1417357) (lf 1417357)) (node (lf 8255283307) (lf 891810589734125618) (lf 8255283307) (lf 8255283307)) (lf 3162467) (lf 1080980466318344216))) (node (node (node (lf 10403029131) (lf 1080958476085542956) (lf 10403029131) (lf 10403029131)) (node (lf 98531217821732469624815622) (lf 891806189405683720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389566549) (lf 878304193461829676)) (node (node (lf 5570453523) (lf 927837188803641390) (lf 5570453523) (lf 5570453523)) (node (lf 8929206034056095482002) (lf 8707800028486463782924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3162371) (lf 7600833256674315042832)) (node (node (lf 990878240020267148) (lf 116562057658446) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14832803997) (lf 1099008059235991590) (lf 14832803997) (lf 14832803997)) (lf 3440955) (lf 94561624227864)) (node (node (lf 1369121227842879504) (lf 882798991828877354) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13429788193594314408036) (lf 9002956971651933814852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506545) (lf 7822194192156302082076))) (node (node (node (lf 86321394720907) (lf 1135001672419442732) (lf 86321394720907) (lf 86321394720907)) (node (lf 1663051) (lf 936856480001851400) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 13087211574)) (node (node (lf 1677893637) (lf 13825065014) (lf 1677893637) (lf 1677893637)) (node (lf 14295916693) (lf 909808493555744788) (lf 14295916693) (lf 14295916693)) (lf 3375377) (lf 927820693310455824)) (node (node (lf 2214830105) (lf 16912449656) (lf 2214830105) (lf 2214830105)) (node (lf 1876163) (lf 936846584397054000) (lf 1876163) (lf 1876163)) (lf 3162443) (lf 95665565057048)) (node (node (lf 20670480404) (lf 936846585403932722) (lf 20670480404) (lf 20670480404)) (node (lf 7584210991) (lf 9003002015344788996178) (lf 7584210991) (lf 7584210991)) (lf 3441021) (lf 10469425180))))))
set_option maxRecDepth 524288 in
private def p18565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117c0818b388a37146c0a540c789b606041ee8071018d162e62d858a926f12542498936993f147c2b14c9d826230cc0624c9b8a1e145a64cc077192f13f42b943b987723256272856a99270dec0d14c918742063a647c119025d323661980c899170f942eac4fd0ba932262358450990f11f426b44498892135a642c033031d31a6014807a989b0db40ae8c4c98b716a418b4c498092032261ac1cf03aa102c0d24c338a1e1402612c09f05210216252833c81030214040801c8c0b06fc06944c38a3a143c095432f865e18121b0c36106d910b60a0833a884f10b4261842683a702940e9461382922c1a308c3fd04ae0a42307c14d0a37146c286408386d6020a306c4e90add148e2b885228c1705d42e040c7818e10a428385e08863101c2184609813203222fec407086d17ee1748afc8bef28f453981af14b517d65618bb3035e2d922f6c3dd00e22b122f2c55b04190b3e05082ce8bbb08c461245bd872e30d2160c365058116ee0128c688b6308c462d4567846231220cdc3c503350a1e0d78c32839708bc0e54199830e066212cc235050d08ce119825884bf08cc12f4205845a08120c9c185032506460c28190840308b4100420b8456082a123c231048d090e1188242849708c412542c7846e0b1a12dc23304b50976119825c84c308cc13042c3846e0b0a165c23705950b1611b82c4851f0da414745598ace15622a6c5670a9914562b385148a0f159c28341758b7a05d228fc5bd0a3d163e2de858e8acb16f42d845058b7a1412289c5bd0a2513f62b284fc89eb159427a45998b76166227dc5bb09f5176e2ee85da8b1b17742c6453d8bba14f22a4c5ed0a9116a62f685a88bc717f42fd45a58bfa16922aec5fd0ab9151e2fe85468a4f182429344e78c12139a2d3c6090b4d162630485888ab718242ad454f8c12153a2ebc5d70bc516de2eb85b6827b179409e45b58bca16d22cac5e50b29160e2f285828a8717942a144f98bca13e22c9c5f70b2514962fa852489bf17d426f459d8bea1672267c60f099d181e30984ce8b87182c26745c18c22133a2dfc60d099d149e30384ce86ef17041bb45258b7e0dda291c5c306ed05d629381748a2f14940ba44e78a4605d209ec5170279001e273800689c7138c00344df89be001a104c22b04110836115820c841f08ac107431586ce0c5218bc367062d0a461b48290850708d41414285846a0a12140c23505010b2611b82c898f708fc63d4c5f878a317a622c23d1889307e1188c1e988308ac6204c47847a311a61cc233187100c601885348a630e9c2984c11806a3042127c239049d093611c824c85af08fc16b42df847e0b7a16cc23f05b109a611d826884cf08ec13342638476098a132c23b04c90a2611e8288851708f414542dd847e0b72287c5ed0a1d320e015824899030e0c2344c7f8aae16b62de85ac8aa717b42a94b57881210ca575caeb16ad2d4e1f483eb07192bb605580a900390926118824895d72bac57682f516a52bae17682e915d52f6e1768bda8a430bd41768bdc865f159c29042c18276125c160832e97ff1014201838c8bd717b42f54b5996722f941758bfe89a3134425e4b5795e22d641758b5698fb2e4c58582eb175514e62b2853898f7039c16e42db847e039c16d4c79847e0b6a63bc5c909e716ec2794c7587ae01b40d24c7389b2116c2584c71874a063a633cc67033931be1ca83b898db1034205838c848b08c4122419d830e014c0ce4c6b8e2e206c03888728a6706bc2994c6984f60e541244c678b4613da632c0330215318e26d84b098c300a462d4c5f830e016c0ce4c5d837e315a62dc399049514ce1cc83c30462061c0298029033a14cc12545718b7615c262cc3a508d1315e017818e98ab0c3c0878c53844e11aa628c4b915330c1c23545098aca142254bca9705e60b9c54c4a97952e0bb454e4c4f82060532150c2b7014e0a82626c0a5019d312e1188399048d30ce0298c328337016c0cd4203845a080a277c4ef0ad5312601282468a3717f428d4091814a0342046c08d00160242623c06305113116031828a9887127416683389883125c09d820c987f129426b4c3d889e03c40f84c3b814a0332616c377185a0f9261cc3af007a097a277c5f709dd30de2d386090a1530d625683e49867008405e8076986313842b44c2f89760f4a616c5cb0bea16fa615c3c107c130a61e181af07c1309e10a817c984b091c611c3e5184315b42e7c5e50b9d14ce61085328aff15fc610c5f50ad1307e1cd802b05ea092a60ec57f0bea13da60dc11b08ee04bc60cc48b182f144c2de85f0982b10240ea43e7845a046423c8205091604562a786090bcd043e08a800d021d0f8e030808681c708f4071437187ce0dc41f14c1381c2042a2e2c3c107c9038e1eb806d0511038607180e102f914a62e285288b8f010400e4531874a2fa2275c4eb0a6115ee2dd857a8aeb17d42bf44e189c215d22e2c5f50b89168e2fa853289d313a42d144e589ca171a2bbc4e50aed304611c830d049d094611c83a704a114ae2fb852a981f0e9c1d08be684a708e41294c0d8bea14a229ac23904a1140e2f2853487f3177428140838106057a1fac11f024200721e9c3f906f60fd2167c0a7014600741678339066e0f4c1444c0b82820ce2238c55b0c1217e2235c47106fa11aa604c02d0225) (ReplayFast.packedGroup 6 0x1f9c07d812b0a161624273828f026604dc13f833b114929e643181ef10e2079c53c80bb15953616455813f0dcd334e0c6837b06f2361c6c2815d19a6364e2088d8f814e0adc0684cd399a635b26c2c3a51ab636146c7845b111536461bd8d6d1b1b3574030821d011d227644f845b1139361e1d28d7f1ab636146c68d870dd136361d28d5b1b0a36346c7c8ab076a21fa6c6c45b027d362e0ab810b1b13005c0434d8788b61b9a6c2c3a5074e0e3c272cbeb16be13945514d8381f605460bf81509b0312f46bfc15d011935f607582de9af703ec05a4d7997d62d7c5748aa3017613b26bbc1010fbd35d61bd83791ad203346b180a5082113e627c852c80fb11e4245407980fa000403c4d73804a012c277c4ef0acd35c626e84790846122c6b7c5eb0bb135b605281ce9ad701840454d6982f20332276c02504f600e46a484ed0095359e697824689cb0eb42724d138bce121a272c02504f62fb401c85690ae615ac60684f509ca344a167c179059d130e1b384c29acb02ac0ea45dd87321772230c39708c10dde1cc83769a3f0e4468f4cf7872233da647c183191d32861a38ca09a9700a412545c587321712308c2a70c2110f617f843c98c308c463045bb846216ea0cdc18703352fbe0078bfe97db0e546a5428b86620a2a089c03302b6044a5ebc47904052f2e1ab836c966b1354269845117fd0b56009811f05a92a2e1d88266951300fc0be4a7f814605f253ec2ef05ea2cd2139ca7d14fe2a2c13a827294ff29f45448a7f04e22a0a53eca7d15162f2c1394a7d951229f25e5ca8b04fa2f2a139c27317ad2a2e13c8a8a979f2f3c136826b17f52f3e5fb827717dd2a2e13d826f17d909ce13e8273179d2a265458a9304da2a22545c27704d62a2a6b1c0a702f918f631e838c8b4316d42d04d618eb2040441c41fd83ce07f26afcce70871357603081a49ab7134c25e4d59888a11a21bacd45199d0c5618a8ccf065b169c2f34285865a0dd414243a3874a11b2185c30b0745355e2b685cf07bd35561d3803089db30342764d53870e0df41fb4d5180c2068a2bec4f50af933ce0c3839119e5353e0f88218985b32546374461895a11821bbc02904620f0c0d7818706ee149461684f90ad201ec1a38c609a9b051c089498b88ba262a6a5c27b0acd35261d680390321325e64b824699db33b42a54d47835e01ec64b85b09a8b17ac2df4d43801209926a0c57f0b6134fe0df8d3a9a0b0de4682439f873e00c269ec32d05c625a22dec305049909460d785bc813b00dc128409b8136027426f4d3b874a315a69cc1490e9d34de0198c7099ab125c66a8cb09a6b0f341e9821f034931960e3819081cb039463242d981ce0b62689c3b71a26012a699c1c11a630e846424d2f992a0eda01ec03d03210a1602a82849a5b1574106437586ea0b22695c4bb037534a624c833483770f340dd83f69a4f0f2c14443d787ae0a2a692c05500ed014602884de9a4712b41a4425d875609d401d825c833b0f0c0d7819c9a430eb40c94d1f84fa10641db452b856e099a271c52b09c5347600882889a37005c0474d198a4e345e2f3848a9a2b005c0454cf199e21702689c1db032113ae27585729a230f0c1f04d0f8022022a2dec3c30b790a1619682849a1b012c63b83b69a17174c27d8cf88a6f14dc27d807a9a13009412484ef009533f60108cfc9a0f00240c74d0587020fda681c5530a2d340608d8ccf19ff305c0954cfd8176012a67dc38708d133e6029807699ef106c1db4cf58b5a1702679c3c30a4933c61b4809f02e933be14980e284670eac1194c45866231121d1c3a3049933b6289812a99d700dc1274ce9888a07ba673c3a10386315a03dc05300f53396170824c98130564604425f84ea0eac01d825e887b0c6416d40df887a037c163411181ce0442214c3ff0851113611584950a4d0b561c1826705aa0c9a224c44d0891338e15d836c99c3118c2328c6c99bf00e4012804d09de09122e3c17d01d6171a66ec0a10146007266dc135092a083266cc21d18690c5608d84770629335e2a9855e99ab15742e14b95972a09bc5c74cd380c2023a668c11908f20812667c477090d03be08c811b10b903ae07780eb02f9333608c811b120524d624a84931269332e0048011011d323e0248c8e994b047465243b98772091a664c3cd0345331e0d1806500c2033a662c44508d9323609b8343189d130e08e847b02ea155c10140b7830203ec0248c8d026102d609a822b030202dc0a580b50176145c2878128816f147428c850f09ce02dc094413f898604fc4bd4cc3873a11a20c9c0390325329e2078ca699830124097413f843a04fa65fc3d5034904fe2548927197e0cfc11183d3111607741ee890703ce2e0c0f6800d002e04fc072808b02bd32fe254822307a6222c0ee83dd175e0d7c235896d08be2eda2f6c2bd06d9130e395897b0952130c10d808d07a617b40ee888a8bdb20bc2f6888a8853076c2144cbd811a0f4c5624cbb868e25b2261c4c3105d32e62898556898706043da8907124e03ec08c81e7092a04d4095820d0aba14320a8c4c302a132de07d8cb583ce32ce24a8135041a327c0a64cb183ce3102655c11d195532be2a3850c995b03940f64cab86ce08ac23d81e7040615662ac860699532bb40ea4ca7815a0752652c47b0405328e009810a9943)) (q (ReplayFast.packedGroup 6 0x361e2f8807c9b0b1c840ee887c9b0303ec6b0461190aa1f64432813519a5162e2c582908b5f046c64d8c37025d16ae08c825708f60c5c2d585af0b1a14543088165025d2f665e78bd89937046c64d4ced82322f5a669c11901f6146a64dc25708ee0c5a64ac4db15bd146e0bf851b025531de0b7829098df116c4ad40e181c2048a62dc02d18ed30e664d812a81db03b40be4c17982e04ba613c12f182e121a60cc30902b5303e13d86da97f7047412b8c5a8cc7198c43a86db10aa21fc11684790232001a54fca9f17ce09bc5fa43af96d621d415586da807b0ebc01e4b6b855a0a9c36f4acb88b6136c28e851f0bd6180c63984b3098a2b2a098c48d0be2144c096c13102c604b2587c1e716d52b2e20d8484954331bc64a8242951f0ed444a4a8791ca075c39f48e791ce075c3a046e580be1b92541c0630115262e1ee89488fcb050c10c477d88f230646474607807235ca2bdc5470aa114a61d68d490a520eda09fc4d30fc904f6541810119d9035e08d81191225024622d898a809f06c45564045809e01141bd837901ae02445878acb082200bc0658d8d039d035e1d283a70af60af420782970c0e1df439481d70092239402c845b06d6356c47340c182f203040e74059951e2a841368a86808704fc4c9400788b6136404c83690306121c2f885e70a26163c0ba844d0a4e04ac097828f01ae016424980fb01fe010c09e80068283050c0a082288af70e9c2bd840f119b2334394477d8d72075c3be48cd83ae236238fc041064209a2303c71f03ae23322bdc37b06f210442bd89448a9b15343034bc58eae1f4465087be96bb152428e4b2b82062c4a54ac50f0aa617ac54a4adf892a32aa54acbd7025607dc243418d95be2a52027c045031a0dec1bc8b2b009e2b2a595c1d903ba0e941d38b5d0dde1bd435586eb09ba0ed4595811908f2122c37b85e7043e153c3768b7983ce2f5a5aec717081e0e9c1bc82bd0af7103c2bd4b2b87ba116c44a8aa316be13b45f5457b84e6098c207832115160044055857a961f0adc0484a7d963629f459e4adf8842107c59d4a959656106c5944a9382021174548cb3d08362cfa541c10108ba07fa44ac3dd08b6301a43dc4790a16144c2a785f10406079c436821f1152218626c845b090d182e23c81190c151dbe2c785f08dcb05540434615889a179a2e7c17f01f634022e2cc210b6115ee61a8c27039d14c6297857b18710f9e20782bc85370dac25e429580be055404742138d52076c3ae4199908a076c36b40f7912a1b6a048c37b06f20242060c21500d230d2022cc0f008a0e941bd8379114e063407b8a950ede0e940608acb074a2fec5508b5d0196040463b8b3c81ef1b940cc80c101ed06663b786e510f62f1207bcae701762a82060c4d310c1011614d8c0f01820112071c1f103de084c074817c81830634565837b06f2013e6c78d91082101160c683a5074e1dc40228aa11506107c549837d071e117422d804f148631842b685cf0b8a0f9454883c3052a038c530404f9b162b7c52981f714ed01163b28771031a10741d2837d008a334c2f885e70bd2144c2a78547009e07fc22e845b01ee03040bf86bf044e1ba207bc12b0236046404dc85d0652216a027c12501f6013c05d86d70d7e026c5eb404f81ea2b9c564845b03ee07bc5eb821f10c501161be83fb1b162b7c07b804f06f6354420e83a519a617c42f385130a9e01140ed86d702320f9c5eb812b038e07dc5bc4045808a1b52027c0f707f60714207804e81ef0304093817f0dae2c3c35f809b83ce087436c404f883a107c66985f10a26163c02286170c2a1b5c0ef86df02320f9c2a0812b0072303401180f70322026c1d78290808b334c2f885130bce0124021804510aa153c1d2837b071e08b423c811907ce04ac5eb8185020203dc0fb81e70a6228d411882490a4e15a41df85a309be06640278b79010e08740d24cd3891611e436b804910a9056e0ad810e96bb02c41d2837b071e0de42988bfb16ba032c01c8d0904de334c5fb4d7984ae0c5a6bac21f03e52b265738aab03ee2b22607c29b083622225e2c85f0ede0df45e28d8b15be295c53d80fb03ce1f8c10e886c96b7089c046487b809221ea14dc29b16b52f16269845b1b0222a25adca9f031a0e946038c0f06f60de45e28acb012202c45ad803906f60e3c1bc80cb18ee2cec17a8d0904de2fd4669c29704ce104400880411ada309c61a4c7782ae304a5e2ca9f031a0e94603837d09a62f1457280bb0dce117422d86e10fca1ba25e2cc071b162cec56f81f717892b7e0f781f1043a36223b8c86f081e1dc2565cd7509cb05ec066429b8536139254ac2a50123024406880a7082129e613a827b17a1226e63b804a89cb229c1d283a7071e134c272886188b61174454889b0fcb0d7425e429b86f60de466987e51876034c066829b08211f961d283a7071e29e43f2886f152a139422e845b10c12a561da889583b62122437c6e703b621423f2c3a5074e07142078d790ee2117422d87e510c31ba41ae86e08fcb10841b58a948ee31b9c3b88861112a361408c8369044e087c3f28d7b10dd2a5656f80bb152929e61d283a7071e356c6c28a7909ca116c42981db0dd129e61d28d5b1b0a10841d3837d09a60fec0e2840f1af2116c374889710c61dcc1b48099045a04640c18a79043a) (ReplayFast.packedGroup 6 0x26c35f87e70faa0bde0c188a68137275c4ec84070806134c26a817f0cce026c3748853113e218c04b81190256142c286854f09ce16945eb8133026e079410c88a508a2068c036833b057e0cfc17b409b82fe1364680889901361b5c42c8ca106d621541548b2c8ccf101420186670cba229e26c8899823211e446b487981ee222243ac17b01a1197632e8bfe8c2b1854667437588ee0dd20a0c667114a050462146678cce0e32435c11908f233c2105c347041503de07b876490bb0e242084745826a313a260c463097903de07b813109820e0c20983871b25173e07d81e7025632e45eb44c1911603dc1fd84dd0982089c10e85cf06520d7c1b682b70e89173e26e889d10ae046423c84870bce153c5eb81e710cd1306209804510ba087c0cc8875027e114c19480ef05c2137426083b50912179c2a7887917ae079c3eb85cf10d521e63ea85cf013521d6022841310ba066410f84dd07f611b46bb810f1ab62a441aa845d10b621a4453889890bb137442b81190fb605fc07d885d0256116c289887f0be221be1da807c90bb11e408c84dd11ae03ec3ed484f805a042a2fcc3c707e112c622684950bf212c2109c347196506661e383f281ef04c443784dd033204c4109832901ee0ed442e86dc833304c4427821310de13740cc811908f21b640c18d16909f213c0ed86e08b5f060c2d747718552162a098c13108122222166c2cd18151d861688c0a8263222c3b2813109ba103c1fd8761043a089c19487458e8a21e442a887f15be21923b4cce1027d1d862048045081604c41f984dd081e0ca42608745876a137444283af110113063ec887902fe03ec680845308b604fc43f413189ba103c09887670ebe1d8c3b4836908f211741da84870bce17a443a85470e8a043c0818b3d03fa11ac10f8760826304c420480450816220c1f984c1044e11ac549876d82ae30ea260c4dd10ae1f6c246c11908f205fc68b411d823a35e21d7c48d193504c6204840d008a0ebc2078b6b08160fec3b883b509ba04c43b384c10d521d7c1b4809908f201f42c585f10bce17a43b5851f0b1e151c147827f10ea0ca43b4845d0ed921d61fd821d044e1d8422687728edb1da43a2810f0302040c6468b2903fa2cf43b6836b0ec2110c0a18336826304c4194885d0dbe1b8c36b8c9b065a01f242ec0ef0092060c0978c1b0a26361c42e413182621b5c37081190db104c6024877d0262216a1d7c40f07f621d41d78d850db60da43b1885502323634113821f0fb235ec43246d988f2345c080845d02fe121c35f85e9043a151c0fe86d89a2f040422e88d68c63315c06944c18c620e32246c4770b4e345a098c10108ba04c2244c48d098212226d5c4b908d5186630c838c9b53134c14d454d88f215326d3c54f17ad227622e889c9b4b0aec21c4da380ca068a4a9c95d08ba254a6d0c96f08ba25fa19ec33d02ef05dc1934d9f813e162e08e858a841712c4197814c818b117c59f4045818a082c022487b88b621ea2c5c25708f6162a6cec5530405082e15d820a979f2f3c5f4827117a5366e1d383a517d53276232813e8b5f01242d740c5818a1cac06286b3008a031420383fb193a087411386598e4a1bf4396870d06d2196264ec045018a134c64e83eb08720e9414d4c9d8e5a2f2e26c845b0dfa046423c86c902fe03ec46bccff090d198e10881a08c8f087c374455986d2046423c8558818b191c0eb80450812031415280c308720f641f588db0ef60a94204840707f6198c10e8bcb10f9229e23c83650af921f646988dd117e22c446b836909b211e42be46638fde237407d88a70259031632381d7008a10243bd86470cc601240c181d7008a101c204837d06f621c410e81a103de082c217887d16f214441fc80c50132234a5bcc049030604b40978c8f0202046c587c8b7065222d243ec1d7036206ac45f8b0f116121c60248183109a196c3f880990fd203146198c8e8cb7196c07d816b02de146a331c64703ae198a426c0710fdd198e02284091191196e0c1807101f63272323c647008a0a94105465988f2136422d844d1a25191e3b2865b0cb2191c44542018a9e0802323c647043a089c330850b0c92153c4388b7910c519860248183191e04b409781010236026a324c45b09b2144c2f8848708f2215a323c22f008a101c1fd86610c8e1f7432487d5023211e464780070a161f9c2a7821f17ae079c3eb4661809203ec440836910ae046433080b5111a087c433466181f604b4286854708b607fa32dc763008a196c43e8227080e0fec6c6420b874210e2100c55b0402071c105465b808a101c1fd88750cc21f641b480fb10aa046443e80b510ca087c3314659808a10243ae8d9b080e102442682a90cb619641fd8845045a04644288479191e001c28588530a9e087c10181e7108d366e20488489b330a9c6b84d9781f6040441b4d7781f635da2acc1e7092a13642ac8bd699ab02ec0a5457d845a335212fc03b04be15f40254d959b2a075c45c8b7911853656382871116f304645bc48a788b6136428685130bc617c443dc4af098a121a3fcc6cf03ae1fe242fc8a710be1f8c08c887b02fe36526b8c3b51ae1365607d812a808b0e84022486f90de36460ec81dd0de9363633086629b170ca442e419983321bbe0ec81dd0dd503de07b81d903ba1bba298c5310079))) (q (q (ReplayFast.packedGroup 6 0x1af41ee8d990d6100c601e8031081225ea018c03d081e011426983fb0062089c10e80c5027a0ca41af818d0cba078416682f792fe136c49b8907045a25d41b3847b195616fc5fd892c83c3257449088fb192a255a09ec03d006203140228409044e17e4626846b0eda04f4080896c827b0114126865f1522106c58e836b166e0bbc4b640c5808a102411385f9043a026c0ee83fb0e861c4c1ee84db092a1c1c65581e70e720ca439a846b0202117c5e48cad167d00c62048045027a066435f80450812031409e8199007a026c206840f03c203ec410883510860f74403832904c620f412b85ab17ea09ec61d803117a10786022840903321034207818d0cbe106c19482631646251c13a8a54831b029462d8c3a827b00f420480451b02043c09e8199049a197c0c6841b163a0dac10f840b081a356c59b846d08de110c5888b3105c624c40f38910827b102402285f908d62a4432f818d0836093458e813d06d62cda09ec2ef131a32ec41c40c58136077401e80450da21c1c062821f0e2604c60f380fb023205fc095850d01af151c0fc40c58da203ec08c817f081e1cbc20485f90e860f7406283290e421ce4095847b08a103163a18735021e11ac062403d896604f42048227043a103c0e283fb05ee02c40f08541181a17b419480d70dae136422d8661026211e424385f10bce16b42a7820319a2079c01e83171265198648f88f915be25520b2c6d708b6136406b854d026211e4330848702ca059c2f3844d1256162c499413189b2242c477891306d208ac09846d781ae24644ad8985127226440f38c9b18fe2f5a2f6c4090dae10241fd897d0122136448284790232198424381670bce1134492454d9296247c4ad88f906d208ac24a81fd09b2153217bc13d0812103c17b835f0bd90bde259813d0812089c04882f70daf04044b546cd892a136465546618256226428684d90a8e07f449c42f792fa241417b8728827b198409e46bf8ed20546007818e827b1024259840f013604f419481510d9e207c41985af1075054619480d701f60af41b6833f02a201c4394413d881212cc2078d97009e087c09e86cf103e201441b8815191e117465781fc827b087c6cb8905023204f232dc04900e2196a30ac4d90c2904f60bf813d0e6624bc4c0866786d202d2027c0450bf2026c6cb810f012211ac59f8c57009d0dd647988eb11fa23d41b4822b092a116c1ba44b38966198602285a28cbf026c0228b3b0362315c555464981f604044004619823211e426e817f01f6235c0c684531b5118560bf80fd08b222622f1c915075e243a211c4dd07ba116c44a8489060e17bc1b685db054a108a259c0450812026c20783fb0966089c10e85f909ba07742f1832906be199c330836d07ba0a946b8871b15be1c2a2f1c1dd08d6186437d8a8f0e1112ce04d84b3043e102420785e306ba17b21f3c40907cd178e26e81dd021e178c308c1190c22192436286cd17ae117408085510a8e07f22f1c1dd0df61b0c38086f9076a05fc07d845d026a2cf424484b70be22cec28f81b1029512ce02284090bf2137404d81dd081e0fec30a83290cbe31b433384790cc20f7422d84870bd2178c25984af067e124c060836d18860a946b8871c8cc3137439187310cc21cea333c4dd0df61bfc3818661876a0eba32fc6210c4a187431682a707ba35c230ac1dd021e11ac54986cd01f6185232ecc6d08d208fc11c83108c9318440f386c48c3311e40ee846b0e5a13741ee845b146e121c2f3844d0e19185639b810f08d60f7422d8b3e8c2305fc08c847901f6345c095870f0a16079c6d345a398ae30ea1f1c02f07c5145e08c8479152911be222846f071a006c6ba4451986e047208ac11500f90a6e269842f05350cb65e78bd881ef0d5c3b0409b8eca222c04d80f7065904c664d8477092a33d207bc32906be0db415280f707f6089c10e8451080e338c09888970dd2228c2d7887e82630fec07b8227043a114420381311b1a145c36a86df0dc6367c36b45178c921982228c8a1115221b41b3847709b2116c30a432d813621e42018045044e0fdc6d2809b044e223404d8227113a1364441832d02c6060c36c86d6865b220c26c8857020222620a0c46d025f0e0c1c38410813703dc022809b02820d7410f836d0652217c201840519c610bc09f84630c32060c077865d065a079c5eb85570a2604bc64780bb0c210cb632f8bfe8283026c07b8451080e05043ec87dd0fce136422d83290fc2333c1968c9a8283100c02285a30a2e03ec0bf8405080e100c0988045028213642d2cd011132362a2d1c2bb07ee10e228bc0fb080a101c2018131008a116c0a0c17f10a6225c43186e9045e0da404f8119028204dc28b84e70a1e146466a8128828322941a9814088a31f8c454817f09b2116c07d8d0106522282197c14d065e31ca04dc09b043e35dc22887df0faa1f5c22e811908f2079c0fe857b0405114604d887908a2338c15d84bb087111460bf809b1aee043c09888790806087c0d08407008a1354228845d0b4611b4221832b031e04f4004811715160c9a2d1caf91096071c57844518dc2223c42d886903c70da408c80b4813721e4203840301ee04c40878d7708d62274114809b040e02c415d8cc715f2078c2a085a318be2c9c62380d2813708a444e846b1aee043c43c8131008a) (ReplayFast.packedGroup 6 0xfec6b480cd0126028c0508cdd1516063407880e70676057c10d81b3027a089462c82a502820a9418b816509ba078407d80ff023e0c5440183751025047e22d81f7023e208a0f0c2a503fe07820b2c1650dae03ec26c8935107620146558814862f0a941f38317076a047408f8ac91a7207fa18bc7c50f1a162c3de413d86d635a40af82b7025e0c4c194846d1ab604f419c8d81062e2a444bf845f12d90c5e18b883e86731f043e98ca10eb104f615b812f08da356c0668d6902be028c54580b107f60ce409e8a9306ee2a4407d80ff0c9220441bac1e706e90dde22d8da0827b356c0668d6902be134c050818d067602c41fd847b152204f455a8abb038e21f209ec02706ea04f43a481e70e950dd653d8bc1178e047c12f433981222f146cb8b250a9a2cf413a8a5682430c44195411f876a2efc5dc826f14ed02062a0846f056e0a2401884d506720cac193817b023e048404080cc867300c40c4818b0a6a11bc15b812f06d60a9426983fb065206fc0d98d69019a089410d8339012631640f7831101ea07840a081ff854a0ddc0b284dd06ea116c0ff85490a8e17fc2f48489083621ea1bac4dd08ea248c0f3837488eb13741da85e303ce24a21bbc3e705ee136422d81ff0a8e17a42448ccf076a1f1217bc79103ce1e820f0c3770283050417b81e086ef07e42a585450a92151c2d6854f0ab617fc2f483770b4633b448a890f193623f21bbc4d908b621ec4308acd177a2db45e1847308ea0dda2d1c7910f4232c43e6454188de0adc1d8803f082203341bd8c5c8967360408187c088f7117422d87c288df00c40df83ce87cf1eac3d387930d9a1e0a1e7c2bb01a50c5e4c48ca113250a261c2885c831b0f3c144414192b2260c4c7858b122d04c65f28c0504da2fca08ec3b515362fc41378be080bf017c02e817c81ef002400580ae807f00fc133409b88ee095c63b831681070f440d1406983ce3292027c06902f900c604d804f006206343bd81d90f65013e041804f031a0f9c09880f706ba0db415b8329054a0fec23740838062013c07b8045031a06642698631056e0dac0a084bc809f013c07b80450c62063c62b8c851ad2020a027c18d026225ec07b8229008a063401884d3009e04741c383d108f5047602284d3023a0adc208838308f6068c10a8011002e01940be8329024511ee0c78c57001a35a46a7446f928a25844b98d9f1209013e0c68131009d114620183f6881b03ec19743e7826200c40c688d8868b0d54671418d81ee0aec08ec0450c6103de07b809b023a075c359411d80621dec07bc11d01ee026c0c6811d01ee00c446d42098022099a0c6c1d70e550476018811d01361cac0eb88da823b047404d81d7044e087c36481d70dfa05fc07d81d7023204ac285854f17ae079c386411d81ee089c018821f013604c408e808d0412101c0c686f0841301141ae836d0536118c1f3418d844e213410f810f116204640c687f10fda0aa4438418d81f626b405a88be823b1fe40bf80fb1b2a155c2a8851f0aba04740eb87110e0a065c09a81e70411047646186f3026a01c40a540f7813603dc0eb822f008a0fec0c68407081a1cc43168709013e2ffc08e83450da5047608c84790e620da439184d309aa05fc07d812b0a16153c2d384e719da047409b81e50e761cf419482d11911103604d80f703ae063420383fb17960d1610e8658831b026c07b81d7026200c43a0870508f2108c43087f90bce08742a78d9481ef026c018813111b2101c1a2821d119203dc194818d08f2103443086f711c216bc471440d8be2179c289854f16f233b40f386ec831b1bac45985af116d03de04d8031026223640228345043a100c1fb88dd081a11e42358031031a026c1fd84d908b603dc24381ad0bce279422688be881b00c44584345880e0d143fe86c10fd21fc426c818308f2046468b87f30fda0ca42d787f4868b101c2068345084703ec0bf84d908b622621a2c6f711c20d1446840078552001a206c6eb116622bc1a2c2a90cb50cbe2498345026e0cba205c54703fd0f9e5f7818e859b35bc244413f835a2ae2098c2cd0062026c0ec8227043e04fc3fd88c5026222ea09fc2cd0062026c20980450332137410f822703b204fc3f487eb08f204640f38bd70aa2153c2ae85e71962121c3fb845306aa356a09fc17f09ba089c0ec80fb07ce04fc22983291132340445b43e783b2043c30c88b0859b00c404d81d911b600c404d81d911ba00c4022809b082617e40ec83fb07ba03dc21181fd876a232207bc03101360114235845b11aa03dc10e818d16f606ac62b8ae8831b0f440d040f7821e040459f40c583ba076437840ab802202ac61a403d88ee046c67f848a806301142d180c50062011401e821d044e102420784d307f619043e787bd0fa21e74636836909b212543c684790afa32ac3e580f70f8904f608187ae818b01142d180310812103c04d803d0f9e1ef43ab86b9030201c404c878d045a031410f879d026a079c26187c5027a0ca43df413d826a117408181fd16ba052a062c409007a00c404d86b90f1a103c3de80990eae01c41fd80c506521ea43b887c4818b1f3c3e8845b008a1d5c3df810f08d6040c62b8aac807b00c4207809b07f6077435d86b509ba0da43568479007a087c357857d0d6e0d541f3836c807b103c35a86bb07f6)) (q (ReplayFast.packedGroup 6 0x2b820dbc409074230540e883cd0376087c0db85598152069207fc1e701fd15360bf81810d6514d601b853485670acc2a5c5950ad9151e220843f09ad126e24d82188a8b084c265848a85730ad42fe40d183063302053c2b9014e03421d9c3b309ad148669b8d310979143617182ef18010cbe197852114f90b361da82cd04271374109409b87fa13741da842b0bb2177c2d4858f0135134e1da848a865f0cbc5f4437586ea2e345d882f51609133e1788b8a849f2e3413d8a6e82c72e345d282eb1609058601a824e8103058c0b080808993134c219447b8b1e14fa1d5c03b08360e441d582751a1905663098ac2805b0564016446f8742366a227c40118490b5623e82d4882308ec2e34297852e2a2a205c34907cf16d42b6427f84fe206a197cc0105d62cf20b6c32f02da31f21bac37516160bbc57e437585e60bc45c9435d87620a5c2084359948209b4521434784f609bc5fb433d976e0bd4584418d883229ca016c02d06020632197c32f18f90ce657f8b0515fa34f4581432f85da0bd45c54305801a346a17bc2f714d62e7c13d8b8885ef0bdc13b827d14cd0bde5388279171d0b7e16f8a7114d209b453342df972a09d413d8b8685a30d741b642bf807600e45a240f1889e03c2147c3c3035e014c645807684ff20b4153882484af03f40bf889884270ed42154201965e0ba458c416d8bf62c0a0b4c26f15b105062ed8424825b0cec16f4129860a33aa07fcc41193e3232040c21317ad010e5eb81690419004e1ac84bc800f00c411180ff006207040948043000e00c410d8081031605b404b822f080e004c202840307f6050410084d9051e0a9412b87510c5e1d343a4874b06d2116c1c68479092a04b42be84cf0ea61d542c682d104fd0a3e21c804285130c740914257880e08bc04b820102820fec1528257051e18ec31b82890c690a3e203840508060fec1c68329021e11ac59a82d106c632843dc87890f320a261b4828e84af116c26c822f07ce095c1b4812d0f360a3c3c542578f0e1e5c3dd8367051d08060a0875b0f221e840c082f7026a130c3e48329021e11ac3e1847b165505063ac878f0f3e06040a081e7026a0ca426187c682db0dd43bf412d84ae0a246674129800e010c203808100620fec35386ab0d761af435a822f06d21ab410d828f0d5d001e021803104360afc094812d0402101c1fd87ff09b208b423c816d023211e4116864d0c9e203c003880a840304b4094803104360afc40c880908f204640f382030aae144c6478822825b04a415f803104361fec4218807102e04640f384950402142c4038c8f104104a601882bf0252078c0218405080e00c410d842309b203ec0c1845b1a020cbc04080130806062c19e812d11ea19d419c88f6867b102c2864339871a0ca4168846b1669078e10d81e2802707b400b801283c7242418b89288253010c203803104360afc0f180fb02520da419c8119120d0ce605a89268253060c46f894d121a24b40248119092a079c09482010a15078e07d89871236078c49d42bf808600c410d840701020fec15f86d10d821b4c36586c30d8a08bc2ac42bf808600c410d8081080e0afc1fd8658857f05fc37a87430e5e1c1c389822f013e0da408c813503ce05d42b18cda851f125426c847903ce170c2ae8cda85131dbc612427f87f60a44147825504fe0a22021c0310446010a096c049025903b608d8c17199d010e040803107f6086c11280ed00860cf419c822d08f20d1c3ab879d0fa2079c24a84d9057d0d1e0ed8374867b0cf4482818309ba076c3f488ad117a03ec09a845b1a0222dc19488b5068e2b2c627433d87f608b423c833d08de210440a84d902db079c24a8ced0aa2154c2ae85bf02da0832237c18301f60c5c49c84d90c2a116c4978d01065224ca18bc0fb02320c5a19ec11908f2060c1fd84dd03b611bc68b833d06521fca237c1db084611ba23ac57b19d911be08c88c701f60c5e0f38135016a33b426482139a5a1542021c317008611d448b40438426076c0214213823223143fd88e903ce03ec66d80b50abe13346ce40ed87f6084c07686b90d5a1a9c35786bd09ba08b423c81e7092a0afe66d855f0aba154c2e1817117ad03b61fd821301da1c14361870909ba05fc07d845b1a021c0c19482be81db0fec08c821308f211bc36086d30d8a21840f380ec88df108c0bf81190b9e1c52109c3170e7e1c1c36887130e8605fc07d81e7092a136c1098cab0e6a0ca439c401383da004c237442d86ae10b22a0c04906d6294218ac35d193a0c545ff43758e8e1e043bb83750ee914c62f38860898314c45af44b382fe32da23ac1db117511be05780e881e303c416e440d86aa12f20a0c1410eb21f043e9879f0302079c109437788b6117439b437588f2218409a849503ce17942f3433d8fd21fac3fe8adf0fe90afe15f84dd0c221b0c38087090df205fc1a38acb0e890ce63c681db0ee90c5e3e7877f03b61aea15fc2bf0e7d0c5626984c0857f1b3c3a084230e090a2626984d5067903b624a82010bcd03a607480ec83ff05fc20640cf814e0adc06741e1883e300a0c6c0e70219020604081c100610596053829e828312cc6b0413d802e07ca08fc3b104c5020601880810c0903fe1128030810300c40c58c5d0062062c0c4853501020afc23782b7051204bc1b580b109a6) (q (ReplayFast.packedGroup 6 0x94a016c96708be25da000c02d04e206f4025800104ee0d941b3827d136202fc50182810b2216740e18a0708760b0c16582e105da035427841c38632070a140c27708320da42d382ae817f09dc20c85a7017d09f6016804b000209dc20c839306d20a2c15785930b3217342e4827d06e60f840d889e684fb33dc4f3402d805a09c613880010832012c1b4828105060b8417d8a290586167c2c982af04fa2692141c27100da0932140c0010832012c0368369050209f415785970b6e33942e3428180da012c14082e105e6094c01a89968503012c0008419095a171c2db85d1056109c6025800104ee28242d3804b000212b420c839306d20abc2c985990b9a17241ef8373076d06f6025800104ee10641b48271037a0a0450041bd80021064138828300960da415785910b2613842e681bd142612b4158c371054306a42d14283850609c6138827d13390a0e025800104ee0a0c0948a008507000420c8369050308cc2bc8595055d09de20c839304ee16fc05f85910b2613842b581bd0ace267c12182e90ace26744d1824305de159c18c89a503870d941b3833112e106f61388232800300040368534805b01b42de40018516012c1c9836506ce0a84000802d0052029c2e18247144228b42b481bd09c228c41198331142e0c644b8402d85160a84000804b0726160c4df8a2d037a28c417c893f05ea00b44ea41bd87260bbc2da8242800300040de80250052070c4ca41bd80960e4c1b485c3048e15a42b584e10b2608cc157842106ce27a420f89ee814f00a42a5857f048d0006036804b06d20a941a2800105620abc058841307e60eec1c383cb06c20234635839306d20d944da82810b0215d42bb8569037900061c9836906ca16442c984e10aea15ac11982470ace307c121801f000200a41748283078a0fcc4cf899500c6311c053808a878b0e1c1e58a1b142210f44e5434580960e4c036836906ca0fdc1e983bb070e0f2c20982af0b22164c27085750ad608cc1408c1f048628444e582e9087a286a12cc36906ca016c1e282588543283414582a119ce26c2150c06d03820da41b2834507920f1c1e5893d12860a842168c6a868b0d9415283f307ee0d844a1834518d5107e18c894086b70e041f9428b80da09dc13e8535133501b61d3806c850f0c6450a40c3873e16ac2e340bf86d20e7c15785930b0101b61d0835b0186012c2d48369141a01b405f8591083e0aba05fc37b0aea16741cf8a03188a1684503406d818626c40618a0d009616a41b480bf056216442ba839f1406166c27e859d06b60dec1b2836713360a1c4ef806d0516281c21d82c305960b8417680d50226271a05fc0c3017d0d6e0618a0b0186012c1be85a914120d6c1d08a0c86b70da420c8349055e281c2c8859709c216dc11985c714020bcc21e89c68187012c2d4838f01860d6c1d085e30056179417782430ad216d42ce82c28bcb0df41c78a3113a216fc2c8859309c215ac119824314260ba421e8a288bc70e842d4838f0b86091c2dac5690ad613842c982330b7e28b42da8a168b7f0da420c82ae8b6b0c641b3894086b7030c02585a906fa0e3c1b4835b0052170c12385690ad613842ba85930466152c1578419074228b450b8a2106620c6417c82d686b7012c2d4838f06b6160e17482c309d215bc121435b8742012c2d480c30bc60cfc1b483670b0608cc1ad82f5183e15ac2c982af083228b450b831905f2259a2c1c37b071e0da41b2857909c216542c18569055e091c20c8001050616fa1adc37d06d20d6c1578419145a275421e8a1686b70df41bd838f06d20d942c885930aea15ac5f6824700020a0c1ad85b5143610f450845b586f616d22f1c37d071e0da41d089bf08320abc2c8859309c215ac0dec233183e090c17481bc8b6b31144d1454b86d20d942da40c38186012a1adc9cb188a273a0dec9b9135a10f44d940c38b520e3c4d381bd145e0bbc2a580c313e906f61c785a9004a170c515837d037a173c4e982f505f2178a0dec36906ca0cc450f85670ad215ac2ba8593073e0a0c15882af1466015402d80b1082626f44f181bd011a0d6c1e945e386ca253a2e7c30118f5171e1b28d228b870ba4124860d058516fe51889bf1442311451642c386ca0d9c21d82c28a970da4158854b048516a62d4827904ee269a2d4ca0b0b4f09f44cd45a188760d941b382cb0586035406d82e109e330244e340bf817e279a1a4c36506ce10ec17283490b420b0a1a4c365095a0b941a4441f883e279a186c36506ce0ba421d85b10c1a0b0a025c04b06190e7e1b4836507820a02186c5a91469012e4ee85a7146a16642e4859b09ea0c344ec89ab004613c45078039075a012c68f80bd146e0e7c4e0423386d20d9c11945a98b4e0da42d445b580aa0a0a2d3c5a7135516be0a4834a858b0d941b380db058916ae2ba85b28b530abc21089fc861b13c4507816109e20c3450744f1935600942d485a709e2012c01c89dc89e30da42788595056116a606189fc8b4f09f451a45a3806e0e9c0c7458f86aa0db21ebc06d07ad163602284368b17003468a457d96de2dc413a8a5c8af7085c65f4559881230542ac81d08adb254c22f845b12a1157e2af86a108ba1a922afc45f08b61a7a225c1b90119111e225844709ad15764b7845b12d906de0db8b56879b2b745718ad71a7a) (ReplayFast.packedGroup 6 0xec41d9400f801e32a20dec00f03790a0e007828284bf003c18a4249801e337211fc00f16a508f600782ce8477003c1fa401d801e007211cc00f071908be6c88a86841f13741a240138932004a105c39b0591081600089cc83e700044f641d3800228120e4c001134106e60008a24832f00044ff4165800227820a8c001136d053e0008a26829b000450c413b8002288a09bc00f15d904c613a825e823b08b4261411b87320f7a086c5db0851042e23c8119045e0d9409d81750c16155c0e4820481fb04d410540ad86be057a03ec3731aad00d6217854680370e6c124401984f62dd200ac02502c9003e00d80150032003c14f807d006a042c341868d015a19dc11081190ca605fc07e8343026e183c09540ad806a08f411f8683005a1a4203ec07d07160dfc08584670d2a08e411d8689015a1a5c22c832c815b1a2403e838b06fe042c23380350d2a08e411d823d047e1a0c34b802d08b21a441a0836b026100d634a8035008619da01ac697029e00d203ec10b0d1900d611586950d220d9424b803500fa046c085868d06861a24311868d028e006c00a8019001e0a7c08680fd0a8101f615d86930d12137405683b50cee11e46a2807c818f13740e9403586da1a4409d8497006a1a4c08e868b018e19ac04f8225097619940cb820f0ac214f41578434806b042c34683610ca61a4434a80c709ba0cfc09d849706ca08ac00d80150032003c11d823d047e02b4335814d0aca0b043478035053e19dc345817f10d5053626e80ad0b8211e433b411b844e194a08bc049184d042e0a882250d2e045c117838b06fe0e241c2810b0c8607cc26c88610bce0ca431e8367029a149c226811a829b0ffc2008641023a18ea085c14d07160dfc234800f0036051c0858151047208fc188833f01f605fc0dc84d908b6108c68083290cf506e633f8cb504361a1208dc4930371045e14380c70c66116c26c823b047a19a4194866f0236333c2f885ad0a26326c068866d022e186a143c0c70ce107ce23c863483a70ed43be41b9847a08fc19a40ad87fe0ff433580ad0d150596277804c823b08ec11e8407056a0a7208bc2b702c9031e0638531023a003c00d810b0716054410d81f3015a0dfc11c823b047e11a408b869b0caa1a943428643045604d40bf80fb0cfe079c65b8119161a0cfc188836907160dfc234823d0abe2c9c1468c38822f003c00d810b02a2086c08b81b90abe0e2c1bf84690436103c1c5801b043607cc0e985350c89074e09a817f01f62c4c0f386790d02125426c820a822f18e41c5837f08d2045c61d41b98ca2195c021864a822f003c00d810b047208fc188833f02a201bc0dc81d309aa194c11d823f1b06045c08d83270d1d053e1aa8286818f031c0a6c5310ca5031e0638623067e060408e814f043612ac15586810ce603ec09a8495029a147c3018c730cfd0aae255814f0436188c056801b071607d40a384e70d3a1a1c1b482aa89cf1a0c0c0833f196d12ae0a786350436191431b80430c85053e33281b7029d0cd631f802d0c6d053e3118071028e00640078087067e02b41bf838907e2053c0ee8ac507ba1a5a0a7c071028e08f411f86990cfa053c351802d0451053e116809906d2060409b814f0a32139c08c8640823b08940a840c7818e06dc05686250c520ff41b48621054e18ac30e8479045a18841da84dd047208ec11e823f1ae201f408e85e70a4e123c25583350c5a087c31384970c3d031e29880c68a6b010c31a453186fe003c111818e881f19cc31b868508461a1a143c23d047e34a2063c0ad018e103c143837f07120fcc1fb821f0ab10a1e06382250a6206dc1434531815a103e3498409010a10d2063c0c702a2089434b42ab83ce195c00d800f0c8a042c08c80fb016a2bea0a8c37f02a1031e056840f0cca1a2c32981dd01320aac1fe80c6881f136c056821b0d061a2c3298677045604d424a836901320ff40c0801b002a0064007829f0c161a52151cae3153a02ec5d8420b8206117c10540ad881e08ec11e80ad054513c61498d2689c7111c16e41a787aa085c0d344d39b2e040c3ab44a186f633ea24ec57b09ad090e12183ad1a5d10960148246883f00ac12343ef80520f1e1ca83ad1acd0f160188436877702940ea433184f630b45f640f1866203c20cec53703390eae5db8ac7035e2da21a9c1e71962335c65241c38042070a140c1c705010d1623b84d2859704646818cec85930bbc6a542bd838e3522158c2e1021e0dd2157c3fb0062072a032c39504f63422027c19f00ca013a129c2530ab90a7e31c801c81c303840be428b87320e541cd8c06850f0e241bf83ee85072ffc219428189c6064213ec0bb00ed09de00b800b021509c62008d9e84d70f0c1f2424d830e014c26f41c381760eaa0a1cc990acd02fe06d82ed08760b22042c1b70579010e0f38479092a010c298408183ce0202021c54f0ab6010a036c4af098e1092000c0bf00020c1c05f8dab0001012e2208443181500d614e829f09aa05ec193402d82860212000c00100960d9c05f803506aa0d4c016403586ca0d9c4b84001838601b4194824d04e200040258365006a282c1aa82e9128628ac135828684e3070c025825388ba117c4bf41c3817e0ca4025836512d20d542ae41bd893a12841c640bf854a0db201aca2f05de0bcc50589d3006a))))) (q (q (q (ReplayFast.packedGroup 6 0x334c3f64035888e321c090402d850e09a423e823e803f06a402780ab003e00d4661401f813a013c0d480ab085e003c0d584d71a0a00b410e83a103760fdc1c383cb09020c4c0d6842d0652339c699818f07c6003400f82dd06d604c40eb88c8835b06a4682804f015610bc0d584d707420fdc1c383b6805b06a41d081bb009e02ac21781ab09ae0fdc1e58d05070e12040d48229015202340078329063e0c6c1b583e3005a15b40e883cd03ae2132098c0a905fa0cbc1008a9715d60a8c098837f05e62f4a0d5c3c907bd054e10b81a0827f06a404840ab886e163422840a9809e0f3c0d4804f19ce02460188432809f02a4113821d001e013c0fe80ab045e010c048871103ae230a048c1dd03b21bb2027c1a90152089c1e98321001e0874272804f0b4604fc04881b1035a28ec55b8aaf04f60dfa048c1a90152089c1e98321001e0874272804f0b4635a453f8d63035602440a982350956057c1c0838306ae129a0d5c1a90152089c1e983210b4604fc1c581ab07622d02062c4c31ae902a600780a9018a2332115c19f0342002c1bd818e83fb1bbc22440ab91ce07740ec86f68153003c1ac8321001e13940d480a9043e013c2d180ab027e03340498d691ac607f449287b3120a20b44b0822b026a079c0bf8369059507f600781d903f902ae1908d6909ca358c0d4800f043e013c06680a3096a12ac1f1851e8153003c1ac83211ad213946b181a9001e168c11483d3019a028c05480ab09aa1304132813f07460ed4194840e815306a4018800f064210d42d183d31ad213946b18c8509a60de411a809101521464637435991b607644bd4153990a054c1ac44c3801a31c2260c4c3042e12aa224c70503ae22e221ac54718b10e8e26083a30356292209fc435027e2b9221ac1ab03622dda055c321001e13b405580fb0f5207643bc43219aaa06a42248b5b035200bc22486e51ad602341e9808b043a017c62e843506f202441908530889334fc01781a909de087c1138c5d19ce11241bc8ccb060a023c233805f02461c7c0488329128a003c0ec88cf0ef22a4c4654531808209a2277c1a9005e0a540078c5d06f213bc251837b1aa20f4c38f80910a3f251428cc1d9119113be0d4802f10ea017c047815d06d913b63f681d9103d0516251805f0289130e00480111926063a260c4c104f6130a26ac3b3036205a217dc2fb19d5134e0198c8506f6368c60944a3819605f21f1c019035605a21acc379046905a61f1835904f605a2236c04104c9119e182884e87c72b3c5698275147d003e0db800e871b0bc4100437784020bd45ac435f990e11fc11c4323870e069217ec7370e6a1c04021870e84e70dac19480e083a31ac436387210e321bec30a872281830cac191817c8157147c0d882fc812300640d683b2801f003c0d481d0810b128c11c400f8352021410e84491876168c11384d3194e030400780ab001600cc0d2815f070212841338435076606c41af80910a6902a626a80a9036209cc60340a995ae2b9c1bf8a46810b06a401881d50152127404283a50a8e3164236821f034a0e042774085835200c40ea80a9093a15ec1dd83e31aca329c2d184d3038a02140d884ab07660e3417e8033190a003c1bc837d043e12041bb831308cd0bf627682fd14aa0dfc58e427396be2fac1bf8aa2810b06a401881d5015212742bd83bb07c6359465385a309a614642558531010a09ca29acadb15ae09bc5234531871a147e2768aab14720dfc554451983523214087837906fa13be194848087472aac51c827b15510bf655581b11675011617e83a2801f063c1bd8045001e0692224c44918b913b655281b115dd139e0758c7889ab2d7c0d88ab489a706a41d0818f001634d40e8c03103a1130e57b81ab1555130655481ab15e90a8e260802b05ea301454e8bf3054604c2260ca8117c22f345688021017604c2255c28704cd124e2498b1b14a609bc5904493892609ec1368a4e8927293413a8b14871b0e3407d881f03ba1b1a233c4c117f10e3635881dd0f510dde1bb845b071910d61bb8435071a010c48f81dd0e1507d61c381f488bf162c045812300bd11362a3846c88930dec6ae443591f2077437d413781e604da1bbc72103ba2562070c17d0656038409180eb0621024621a80910e6a07744c4409186ee0774048443588be11743a181dd1325103e6cb84d30f5d0fd625a84d687bf0e841fb43b7863e12021d9ca9f14f22a141368a8c803315f41d9801914bd0ece136826f14c10ec6531837f16e50e2e5228ae515662b541bfc38b03b20dfa1d3c3ad00560e121c6c72303ba256a1c5c37f03ba13b21c4c32104c90e161ca8d6686ff00e41d68025072a14a41db81d711350d866338cf886ab1d7c3ae87630ece09c43b5400f802e003a19dc44903e106f60de833a853b10ec14e42c7804a0b1a1a2c39b19050806100834516660bbc58b434585c60b9458f420184022ce21a1c8730683262c4a2433597660cb65c8827b14e50c9e5618abf04f628f2140c4471af908d6020826680b708d40c2805b05010c560da8d5106f6315a167c43b19e504e66a1818e823b04e408e42c98012328a142c5750b3a0a12163c0bd02850b061ca802b04950abe1c3837d07e50aae0048d0e853f0e9c642429d81b60bac163428d81f62a9a020c041151103f624a80fc850f) (ReplayFast.packedGroup 6 0x241c1a9897881e723744b2897704e22422075c8731106222c084888881c70064065c157037e119a060cc65038e077c29640a991161d94446885708461f6a047c17f09ba042a042c42105f9007e4bf83dd12f5006600c8ce7003d01fe21081e080c30ca4132401f803e01841b6401f80c2021400c8c5d06fa35540df802f027e0a94065808f062203ac0718295003e128c03f8cd9043a08ec20882b701520b7c1a1838a815304fc0078355111602a41d9805908b6225c45488a3083a106c1d740a990fe21540218864803f332c144801e811f00640308c5d06fa0dec1bc8d55037e00bc06582b706560a5462384a3018208d4056823b03b205dc03f87af01e6003c16f82bb06710186042801918ba0df40df802f02ba08a405480cb01c6332c182801f011e048c030803506520d8a042c0191aaa06fc017808509a2356c07f8311020e032c0758227043e07440a2831d050103fe00c81bf005e03fc083c875044e007a07fc0190196021462e837d1aaa06fc01782b7052a128c02080ad03b2089c3d780f3001e0b7c49f40ad863a139a042c36b10ea00640df802f02ba007a027c3b115f900660278d69027e00640e083a10b4630bc0c78311001a06641e982af07e6054c1fa83cb063604b200cc04f1ad202b404e84e5019a30ec02780ff010a0c4461e832906c2041c0c48019047a0b7c0ff4107816208a40838207006a077200cc00f05c202c40c481b3047a07fc14783b300b2124c0b48019051612b40138cf905ba070a07fcd6909ca358c61d80d3027e02c42548225043e08ac1b584bd0652123c1b0828f128a24f44a38941123a0c04478404f809e35a40af808586d6034a027c0d319d635a409f82b706d6033461d80a1009e070413483a10666332401f818f033206f400684e30676076404287af01e6003c16f80fe81e721dc6bb8492809f034c675832b056e03340508c3b06d603cc0d3825304920c6402781d901ee220a124c0d306560334050825306d6092402c893e849308a410380b105620764018831b093a30fc0eec2b303fd069e05884a9097a356c10f81a7093203fc14782d703b21ebc441882701f60d5a07fc93f0f46206c48e88f1128605fc07f40f3819a034c15b832b19d613946b481890492089410d81dd01e60c6416981ff04a60162083c0a10346041c1c0838709020a9a1e2c4c50909070e5408bcd15a22f840e18be287570f0c1d5428f892605a4013828e87770ed4244428b85160e441cb8be882130ed408443b785160edc5f4839717cd0ede1c8839317d50ec6583827b14950eae1cb83e51842307a14bc29705bd0e8e482804312490d866b48360856705a4249802705650a3e1d98059072e0a3a159c19f003205a415983b2851f0ecc0b4828f003107d610881f50cc50e760a48350871b221444588731112026c440438b976e2e0c0fb8b0887132dcc0298ad487070afc684437f954e2b1c0fb8abc868f0e84683432f85de0b8c5d540af873a354c234405d80ba02ba0e6cba505d22ec2084c347065d041e1e881cc81170094045401d8212041c00e41cd839a368a180c3fd09ba32aa070c30101c103a607481ec85470a8c5ce4377872a2a821b8c21b03f90d866b1846c849f093c5d640e1888e038219bcb8b17260b945c6431f82c60b9c26741cf97122e7c535831f168d05e62758d20826f073c0bc817b026d0cce0338d2685b70ed42138d6f015503862e7833301c20b6a086c10d0aa90b5e18c82d682ef05dc19b42db888e0b6a1a3c50d17ba0b945f4432f980a2f841748bfc84eb0cbc1f0405980b20d1c5e9827517d10d7e14c823486b717141b84359801a3622131c26304ca0e0468e411b85de12b408d408b84f60e12008c08b0022117a08fc319023d0d5e00783568237046c2d8435796122bcc0d78aa6865f3084123407d848e01f41c2411b9842046a192c3991aae312a11cc46308ca08e216bc44705ad0c8622b8524863f0eb41984313820604043a742fd88322eba10ac15502f908061bc8c8083b3076410082f30429077e2a181de85bb13f42b9824a85ab2bf41718b0285972c1c5da81f717010b1e3d282bb81f62072097c12f0a8d0a1e143802b00522a9a159c3c306c10a9e26b83bb034d0a8e58082f317450a1e55f802715f909a61bc835a847f09e4163422f801e17d204dc2a7013508660148d4683bf003c0ef413d84220df40d9837b027a0692085c4970215050e0128142842f08b4165419d835e06720ffc949128e206c3d181ff12850856173838d17bd04ce09987b4841334942ea8c2a83fb251c48e8949008623c20eec1ed05aa07ba0eccb5906ee2f6c10041d786be135a0e8c49909ad03be077812a8377342c61441b196c209ec52d41ad960207dc5bf41ab85661092020c041071205f20cfc169003206bc1d9404f809e0a1c0cf8215046906864a3845b1291067e0d0819f070208220a9c4b507920fda09fc3cf0576357a099c7b70f2a010c3c24131872a0e445c84121801e17da07bc00f0755038619284d68157137424540858432127c04240a990ea007a027c3d502a500d625287e4805b0e7425083f0803f017c047400f809e04fc04e80a9009e007c1f483eb096a06a425b803109ae0f1410f800f0342089c04684bb1a66063c004802d07c60ad407b8035047e11fc07081330e2e075c4268779115e)) (q (ReplayFast.packedGroup 6 0x45e396892912fe242418b8830816b136c05a86fd120e1ffc0c1845b01f6068c076cd010652240a05ac11901ca1cac493882f01f6068c05a836702ed001e0db8006803308940474007800e006400780ed022e00c444682270fb603ec219888b00120fac441810f08ba11340914117844a006411180ed000e04fc396883103c625fa076c007001e1edc1128764800f006409f800f000e1b743b281831116215c43984d908b611e408c8116800f006411184a9027e001c10d8437056a07f407686fd0e56010c38640ed895204cc0768907105e249c4b1811901f6199a076c4a9026601240c184d908b603b407287ff12060ca40d140e58086108c406401981ca00640da81bd92fa25ec10d83a2836b0894072401981ca00640da822511b906d600c80e5036a086c45f41b591b6010c458401981ca00640ed821b044a1c34396872b00861bf2072c019001e039200cc00f003206d43ed8227111a222c10e88670086215a0dac019044a088c4188019105e086c40680430ffd00660da82250032023e10d8132803306d4112808f0032236c4bf897b07fe136c0ddc22512fe086c4938907092a32ac0bbc32912e900660bf81b5044a023c00c897d09b203ec22d8d0102ed00660da8225011e137410d81fd076a06ec494890903ce00620ddc3b509ba05fc19480fb084600f448141b5811e003c444888b09ba03bc44681a58eca05fc44580fb08b61692077c00f0eca05fc445821f10ae03ec43381e719da0ca42ab851301dd023e007808f034a1d944448883111613742468856834b023c11281a2811f003c0d28227011d06963ed874f104e20bc112883108b2043c23581010285068e0a3810f032611ac12981428327051c07d83130f5d05de194897281ab089404640c18526098a022c443008902ee0bb84ae80f30e541dc4073860e331202dc073028e016c56a807903662a145c8800f0176030458e8c851a6e0dec237801304ee1b9c0d2845b0c8d030603c81b3172200c402d8ad500e605245f180c1097210d2060c079150a016c56a8b910176003c0d98073002603ec3544079950a2d5402d8ad517222f9c1d6803916e602ec060405b80e6051c5f381bf1a7e00bc009808717222d5454281110896018c01c83ad163a2dcc5ea802301f2016a039ca8516aa2e440078be700e62fac69f8ad5017606d40d987db18e2002c03c852f1a92071411581a30442128203cc4fb00f101ce5c8800f150a2d545f38453002601cc56a81bf022200bc58e80d516e6071c15e852d0a06066c5418bd481ab317409e81f7177501ce22980131722003c5428b5517ce02ec0da81b30fb6185c039805517aa31d4373822108b61ba2039c021075a00e40c2807309ee303426f8d49032603540e281e903ea2eea0dac021017601bc0078b7307120af427c8072834f09ec1e3419f872a090a0ccc02104f905f613c856682ef12fc1e2407d872201f20b4c39904e9054e24c840c822b087410d808c80330454676400d803204fc0e0887307a60abc006401983820064439800f02d2247410e808d1a66054a0b4c20703f90066439800f096a12ec113808d0a42054a006c227096e06a469983a118ae063c0068d750032003c0d48c6b06fd057e53880bd173d050e578809d163e050c59f8a57167a056e01c802507322fb413d83ad0ad20f1c6b980150662303420b8183113234820a1cb3d14ae2c2c007809d163e339c55680bb04f60e540a14145800635ca0a1cd730006050a09cc3990375048e0918ce71559048e0e08a57027e2cf4585800f0176168c6078b1e80c302f43034009813a12ec1f68145086e0a941f582b5044e002400787db065204e40db835501f621cc698849280130fb40918145086e0ad409f83eb044e34c40c7800902a6018416f415398d61e8c146881a828b10bc1b6412d844e31aa091c13f07da2d6a088c157021706fc046410996fa2bf40fb8b92820f0cfc1b640ff85ea0d12045c09d01162e1453d8bc719ce2b3405d800f177a09ec00981c10db5022e5e3808b14f609ec07f408b94f62f245e3839101162ef42d18b8516a2106c1d680390a5233dc0e385c916da13cc0da8cfd1599022e5e48bc714f600940458b8481ff02745de40f3873209e413a408b84f6106c1c8800f01160dcc13a40eb86be0852072c84b1112076c36e40e387ce092a066c337065e0732058c07b0baa09aa054c237059d028e15a843081430bfc088402d896e00b2047c46b0025005e0f681ef002e0c8a02cc029192e31a201fc0c710c500d619e8b90803b2e4c53a827b1769004e07180d30032016469880e30032004c61d8059027e02c406781610066063c08880cd06f20e3c1bd803f1b46056c075800f0242067c15f8d73066e24fa009c0e3003235a4272801d00b20064019818f06f6038c13b80131876068a009c01901ca0b2402c8033031e0e3c1bc829f01c613946b4817d1ac6024c01a80131ad2126c6b682e1054a02c42958329011e003c090819f123a23c41c181e716f9023e09f888b071a0d543ed88891096221c42b808f10cd00d6072829f045200d41648033031e0de429581ff033e02a200eca7f003a033202cc01900b2088c087401d8142007202cc0e3003208946b484e502fa0284051801d00660a9460c809d1876033c272823d065207fc1b08059043603cc22d892712ea) (ReplayFast.packedGroup 6 0x3941788a2f00de03945f689a480c7018c00d8c53021e018e187801a80ab0b9c162401b813a006c05a806f0026015403189b114120bcc08889c680c70154009806f003602d41778067022226ea02ac0e9002601bc031802501ce0444037806301d2009405a808901de03b42ce80c30586015405a80a701c6001c4fc40a781c201545188a29014e030450e40ef80c603a401280b5073615a412540c380aa02d450980e3142d022602a80b513a2038c4ea4063802601bc00d8055016a0d944d88a0d141212b40618a0300c603bc2d9834d028e00bc04440ef816a16741618a0709c2038402a8a0d00de28240618a0301d203bc0608a0081d3266c03780b501d20bbc4d240e980de269402a80b501d200ac07189a881d3004c078811101d103c600d899481c70e6c07140ed84de00ec61880fe81cf02d41cd801b00aa26fc4dd80e381c6171a053cd41073d01be1b580e08037006c05a8055029e029c09d806f037212b407681d301ce0814181816081cf12b407681d305e60e742db85d104a205940d985a280df006c05a8055029e029c09d82f901ce01bc67581d280df029c09d82f900de090408380f103ee065a073c01b016a01540a780a702760be410280e70225029e05381d3069204a40dc40a780520c3200dc0b500360394014830d022e02d400d80a701ca00a41cb824b0ade16dc2e3856909c204b4060836b142600ec4d2412d80520e5c125856f0b6e171c06b812c81cb027407240a786d6029a08bc00713dd029e05382e1016a0bbc17282f3022e281c60889ce822f006c05a84ad022e33ac02a83671402271c18c82d902a625da08bc4ad06ca33ac4e380e7022e0d3c2d984e101de266a08bc0331a9903be1b4825d1415006e02a801b013a283200dc0b50736015400d8a17022e28b40608a2101de035a08bc055016a0ba416184e906d615bc1058a30803701545198029016a015400d80ef85de0dac5184055813a0154072c00713cd015607280b50736045c06b82ef00aa029e00389f080ab03bc02a836b040901560728117014e07cc00780550391038600381f2814f02d41cd80e5022e035c17480a70382001c617842f13ea27bc070826d13d1045e67380ef1a6626b2072c0e5029a02d40e08ce7136a027450180ef1396045c096c36b1439045e105856909c2045c508803b133d045e07682ef041615a42ce82c3143612a46a9843c81df0394077800713d503be05a8ce701ca027409181170726041c077812d05e60dac504412d824604b42c2854a825b048c08b839301de16dc0958a09025a161c12c813513bd04b61c980ef0b6e04ac504812d026b0e84695412d8a720e4c07789df13ce003c0cd81c713b504ae1b285ae8247001c4d74117937a048c08b8a1e82470bd4505411794160e6c06b410782a205340e9839b01df0bd406b40e9800e2712072c1c119ce02d4072815101d202740e940e981d212a407684bb037103a61e583de81cb070467380e5074203a2076c36504160bbc20540e987960fcc1fb89af133203a404e89e681d304fc4fa827b025903960e083cb074200c4007836906ce0fcc1fb80e50932075c15a889081cb0da41b282b51125015602a854b183a066206bc54b0afe352a060c3190181006e136801b00d730c4119406785de0bd44e8404189e20a4c033806b0081033e0148c4a80770da41b3803b04de096a05ac00713f9024e0c98826810304fc01e40698306312201ec227043e00f43d987850f6a01a43c2879503ce1d3c00387af021e064c22e8afb19d22c2a01ec03d043e089c00380b50126033c06b817f101a079c0408ced098e125c2aa882b0bb6163c15282131035035e04984dd08f2046410f822701ae203468b81e7104e33b4194854f103620a42f3820e81af0394049c119045a087c1138007105e249c0bf80fb026a079c06b8ca5040625d426684c506520834087856315f605d404980e881cb137407d889908a6004a067c82d124a02de07d81e701ae33b205ac907044e1ffc10f88ed026a241400380b500de033c47f80b7065223c404d8902816f1ffc07d8905000e043c47883b5160d02d611387ff01f605fc0a5851b0a3a33342f58329120211741dd88f0807b02d405b86fd120e24143c2818309ba089c04687ff00e203ec072832911e2240c1da803c816f089c05b86b30f6a1ecc05a874f011a01c403480e5800e043c0c98aa680d30ca43d187b1041e179c10f854f00d21e5205bc0b5000e03943958227105e023403880fb154e043c1688947054a02dc0b58cd281cb02d4072872901da089c41640ed80e2334c09a821f12490396072818302fe089c36440e589ba11e408c8227043e039407d812b0a16144c2a785f119da122c0f383b51239039636480c7103502d644488570eca222c36e80c710e5001e00780b510ae001c444876501ca0464113888b0fb611e426e817f1a2e03bc44140e5801e02d4445888d10ae010c43380e5043a1f6a072c0b5001e001c444888d09b606940d140d783ce035c2a840b5843602d409f82250266088c072897d125225fc48484dd03ce33b42a781fd0bce21ba072c225022e068c09980ed11da039449340ed827e03b4483897b0966136c08382b703760ff44b140ed81f605fc26c804308b603b208bc7ff105e20340218830816b086c11182250032045c00380b50379))) (q (q (ReplayFast.packedGroup 6 0x10cc20284030472043c2d183a50506063c221800b01060d5c25c8005012501962d183a51a0e0192040c2270fb6087c433808110ae02dc44540738012132425e806d86d6028a035c13f00d5017e02f894900e6251c47881fd084601b202fc0090866089c004813f000e097c112810f18d602340448aa680b7004c085401b800e06fc62b837d0b46004c088802f1a7e006c170837502da0574042805a8037004c01781bf0b46315c1bc800700be0df467381111a7e006c5da8b07015607dc0ae8b8106b207c202fc2df00061c7c02dc05f010d006e0df800719ce34fc2d183b7002604446bf80ad00b606141d68143172629d419882c1033e006c2b4405b8b46339c05683ad00b6116c1bb405b80b612b45c640ad969a2d3c2568b4881572ecc5da84ad1759006e1188bb713f6105400d400385be000c17b401b87b6006a053c13d031d029600484328147002421c408f86522352006c343076a00da004c1c1001a12dc004400d8b46001c006808f1a0a0ae416f834704cd018613c806081430eb403c408f8382023c1e98009838212ec25a836d007a002414d83e907d6075c195409b927e026c00987268137026c4b5890112da031c00c409b827e1c9c00c81830092001c15c890112be323c1548c330c11013613d804c811f12dc0574075831a29c202ecbb500ea2c1a018c03119ce10ca018c09d19ce00bc09f86e51a7e00c42048407022210e46bf82ab06ea023c02e8273127d023e09f82ab0062019203fc025034d00a6014807e810b05ec056407f835e04e2038c02501e500de00f888a80331e8c009803700321ebc03f87b301021edc26d822300de086c2a680fd0f2901b610e806e806f01fc3d987b5076a02043db80190f5e11643b283dd000e01b200cc08f01021edc03f87b3000e006403783290f6a1ec423b82db07ba088c3b24019806e1acc03f87b301021edc003807100321d92038c14703520f740388cbc806f01fc3d98037056e1eb400387b50136021201bc037011f01fc3d982ad00261aca042c3290f610206112803d00ff01cc113806f027e1acc112876500e2023400385a3064e1e8a039c0730f6e04fc35980070f6a116c03f806f0266086c08a876500e22b1a03fc21d026501ce04787a3036e1dec2358c51015e0ca41b680a30f620a943d682710f09019614b82f6807f1ba43b9887f115200fc455404b80fe021200dc01b0a49004e00981bf0026034c15b8c3b00c9004e0258d3b0025012e09f80d318760adc040804a80cb089409f804b802604bc62c4037800e009e0138063006d009e5808037008a2e7c5d1804b17120bd4013406380660282025c2fb006f00dc170809d009500de0318ba3173600dc5c482e9009500de01b8c11160100de0318ba317360bb401b4063806e2e6c62a8b0105ce029a025c027173d00de5cf8ceb004f009c5808c1906d9009e07a803714d62e24013827b00962e8a013c3a500e6009a01bc1ad006d01061d48040809716ec2b984f50ad2167460680250462079461e8b471736061401680391a92036c05f829d00ca137c026809703060472013cd3f00c6009a01bcba318a20db2016c1790b75009e01680f505462e745d18ac1004e00dc5c481f70736082c2b48c0d00960f645a381cf14d62e7c17b83c719be181c6908d49090604940868bd680972e8c5ce8ac11712082c2b785b701ea0a8c5d084ad06a100de01b85a3014a06a40d981c1173e2d8c5d08391016100b65608027008a2e6c06d8c51173a0b9c1858b9d074a2b045c4802d174216c410c806f0ad22d8c113828508d22e5c02583d6805b2e240168b4708262e7c17b83c680c703d403180a798a22e72052c4ad17420704648408981120b1a00dc4730922115426c801b1a25018e0318ac0810b02145d6402d838200b2044c10102061d3203ac2f5171d000e38f800280df1ffc3a7882f08f2206c003806f105a0ed406380ab0d9217bc2ed80750fde02940ea8ca707f609fc1094075903620bc037882d000e11e41da80ab0bde176c06386c907fe084c6c7827e80df04fc3648c8f0a220fe400381b70fde025c15c806905522092036c4db00da17ac05d84850c02132c0a0406d89b617642ff806c80cf019c6ac406b844e0352033c225088a0312031c149160100060008d1880ab000410b4041800212c201dc00102e9006e0008526800b0c7c16a8162800705540754001800234fc00d400181c20dac037806701c2048c0728365011200040018149069616cc2db859d0ade015463082c1000a010450a400580ce038450b80c11459000e070806700c6039400d8453139201044e189d5132e056c4e9400180c601ac4e9812301ca00a4000836906ca059c0b8817306ce05241a585b30b7216dc270850909fa15bc01d8d4b048a0dbc1308003000a31a403a8105001e0324280850f01a1022603189d100de019c07080e50246006c4d2804514520b142cf84e90aee15bc01d8c6114260104518406f81ca01bc17882eb1452011400d406f80c603944e882e3139e01bc4e4806b13a501be03380c101c101ae0728395024600a4136806b048d019e0378063024603941b28067143a272c0a482f1069616dc2b782c1143d019e03781230a9616142db806701ca048c06b839500c628bc09589d280cf048c2a585750ad2018c072806713a62fb44cb406780de) (ReplayFast.packedGroup 6 0x7c4a4801503422ec200ac009004600542568b9302b602b2009c01b0012008c62a8c110066003c16f824f003a12b4009810f0592304c194829904c9000601282a514e2003c5d689f3001a03d40658c1115862e3c010800918aa018c01180ab176a2e9c06685b100520d6c21d85690ade0efc1de859d0bae118426e8001085611dc2ec80df0a9207e2012c0cb1586057c01f8086801f0dac007803f0012008c0138309019633ac5618b8f02be0092007c36b004e00240078040804b032c5618a71001a0e64023401f844a00f200bc00d0075003e210801e801b003c0d48d370019003e004800f0046005c01a8025001e0a84001402580120e9400b81a908d210fc220800f004600d403284d6802f06a401e401180720042009c0070012008c1118227002e004a00dc03f0012008c0138037003602745c7401b8012008c01f8027073201240278a71009a009c0048023073205f42b785b7004a090469d80cb176a017458381f7170200bc02d801b028e05741a8804a805f0024011802f003601cc19283c316c9013e0138009004600fc20c804f0196014452c83a714950146012801b00f9013e0138419073200fc028807f156202f40d540498012008c1cc8027007e06a40df8049009a013c028ca5907de28f2027c02500e20dcc1c2404d94e22b0c0308b4a8093008c1cc8027007e106403a8ac302be011e0a2823e808300fc0354037883201aa002c005006d00ee0028888802700140094039800a0d0a01ac005068100c6002835c805b0014472402b800a230a00fc4190045005653a84ad14dd0036002803d001200340078023003e0d0c00a8017800a0d0c00f800f12fa020415680a700310056007845b0b460072006c007007a2234002803d0012008c01b888908b600345da40038016013c17b800900460edc0018287064e005400b802b16c22e3c5a1802d0b9609441b5824e805b0eb40548c3d171500ae19380090462307c2b4857309fa00ac538822f16962d9401c807b01f20932015cc1f0ad208c4011827b03622964090818707560f0c1d68320802b002c02781f70596042413d8a648007016c62e83790005002e04e801d0016004600480228017002c0f28015013a2e4c5da8395028600ac008805b02ba29d45a7837503f60284016847519bd00465b483c307b22e4c0158ac701ee00c402985dd02d2016424a814919b611c4631400b802a2da40c3809d17262ed41ca81430056022c0048023078600440d481bf158e00c402985dd02d207ac02c84db082a002c0a48040802300545b481430012008c1e1809d17262ed41ca802b00222b1c07b803100a6177410380590952051c1144031972600ac56385330206067200ac143002e022c06c8014802f06cc00b4015832a02745c98bb5072a050c01582310012008c53a8b4f030a00e420f83c70142181c00a8569082a105c0c18101181a137c0168d49012a145c29d81ca80530e6461185b0804729cc0118c11169a008c0658ac5176600c45c881310052181a018c03117223044011403184f62eca011cbb3008e0274098832d172208c45848a730046107c2b48c0d007600d40248b4d030a00e40508d211a9200a466f81c5012e2b140938031062a015426f805716cd0126584803b03ee2eda01dc453013a04c41968b911612107c2b984f50ad23034023823114e6008c4fb8b4d030a00e4050807f1a423524014804d09ba11e40e28097158a04940938031090e0c5426f85f116ce015c01d4047813a04c41968b9114e6181c5a6403181b603645c18c3d175100a61d680b3017202f40108039030a27dc0988b91065a08c403c8567078e005426e8569181a34840c88119085217642ef8553007633b406e8050800b00140df8030800b06dc04e8007000a017c05283fb01460ae4152836b00520124023806d11a6026400c806909fe162404d829080db025c03640478012017c193804702620cd40d484131a22174c2b88a6705be29bc6a5811f05c629b2014c00901460ae402f8327008e04c419a800503520a942098089010a01bc01480531a22174c27d8a67004201da037c09f00dd001602f80a305720a940048007015e027419a8327000a0214041809f035e01be037809b84aa0b7a002c0a3000e029402f8009066a0fec1528097000a06bc036c1cb0a7e01b400c4005800e017c05182a5000a222c42b8019013611e42f988608093017c0248018800b001444640af800e017c05182b9054a234c0448099003201a4280850f16f101be200844f08f6072a036c50500d1011e209806b008e001c538806f044e0064024808100da002418580aa80df001c023806f00da2eb4608801102b1011e057841300d6001c00c8a7105be2e3c024804700da093c00883270732028c209802916ca33bc5cc83c1041206a408d8bb500ca0292057c009000e2eca00bc211002d029e1da84dd013617842f985448137141c28a806902de034201fc09d05ed00f6002803c8023001c02d815d02ae027401f837501360ca41118010807f016c04e82270402000c05381fc8027004c01f40a780260452049c0130dd9024600986d4811b004c375408980261bc2043c0130e2d021600987248107004c36e408180261cb2008c013005e0042039c1b3014d01ae02f8944801708c429180ce800b0894040800900e602445ab806b044e)) (q (ReplayFast.packedGroup 3 0x3e44680038002001c00180450312062c03381b3001e0c2c00d801305be08941b84013803e128400984348007001c04e80030016007c0d0400f826e003a009c1c50061003e007821b002600343ae4013801e086c006803b10920084428400f8032004c00a801f11d2003c11187fd016e22f200ac013002a00b426c801d002d005646d84db002600541ee801d1095008604880c710890076111845b008602343f4818301f603f46808b0e802b002400380228027004c0498181118a007c463802b09ba1ddc07d845b115a340412b808f1181004e3f58223001a211a007c00d10a500060038c551822000400780f50026) (q (ReplayFast.packedGroup 1 0x60038011003e0004002845b00162a641b682a5086a0fec1668002800b007c00480050045004600680128007000c008400580060012009c0030075) (ReplayFast.packedGroup 0 0x400f800d001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18565 : (runProg 6 (evenMask 217) (s18565,get4 s18565 0) p18565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h94 h96 h100 h102 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u83 := (R u92 (R u84 (R u82 Z998 82) 84) 92)
  have u68 := (R u92 (R u84 (R u82 Z1010 82) 84) 92)
  have u116 := (R u92 (R u84 (R u82 Z1011 82) 84) 92)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have good : Claims4 f s18565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5120 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1362 u28 28),Z6535,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u63 Z2826 63),(R Z7841 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3877⟩,⟨⟨Z276,(R (R Z5382 u38 38) u102 102),Z276,Z276⟩,⟨(R Z1892 u38 38),(R Z6844 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z3068 u91 91) u124 124),(R Z4468 u91 91)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5618 u38 38) u91 91) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z2169,(R Z7088 u88 88),Z2169,Z2169⟩,Z3394,(R Z4831 u91 91)⟩,⟨⟨(R u15 Z760 15),Z5820,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 Z2530 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3663,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5155 u100 100) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1536 94),Z6623,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2878,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z328 79),Z5405,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z2027 u111 111),(R (R Z6882 u68 68) u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u127 Z3164 127),Z4672⟩,⟨⟨(R u79 Z556 79),(R (R Z5670 u100 100) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u108 Z2224 108),(R Z7142 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3458,(R (R Z4866 u100 100) u124 124)⟩,⟨⟨(R Z1071 u81 81),(R Z6003 u68 68),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7550 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3701,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5191,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1712,(R Z6722 u68 68),Z1712,Z1712⟩,(R u113 Z2943 113),(R Z4112 u76 76)⟩,⟨⟨Z370,Z5448,Z370,Z370⟩,⟨Z2084,(R Z6952 u88 88),Z2084,Z2084⟩,(R u63 Z3233 63),Z4753⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2354,(R Z7305 u83 83),Z2354,Z2354⟩,Z3545,Z4902⟩,⟨⟨(R u94 (R u82 Z1120 82) 94),Z6099,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u49 Z2706 49),Z7604,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3769,(R (R Z5040 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5350 u91 91) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1791,(R (R Z6790 u68 68) u116 116),Z1791,Z1791⟩,Z2986,(R Z4273 u100 100)⟩,⟨⟨(R u65 Z434 65),Z5487,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2136,Z7026,Z2136,Z2136⟩,Z3318,Z4792⟩,⟨⟨(R u15 Z726 15),(R (R Z5793 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u112 Z2390 112),(R Z7401 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3594,(R Z4940 u76 76)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z6323,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2776 u38 38),(R Z7763 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3832,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5126 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1468 u30 30),Z6555,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u127 Z2841 127),Z3881⟩,⟨⟨(R Z295 u102 102),(R (R Z5387 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1920 u102 102),(R Z6849 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3095 u28 28) u44 44),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨Z503,(R (R (R Z5624 u38 38) u91 91) u102 102),Z503,Z503⟩,⟨(R u108 Z2175 108),(R Z7093 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3420,(R Z4837 u91 91)⟩,⟨⟨(R u84 (R u82 Z902 82) 84),(R Z5850 u124 124),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u113 Z2535 113),(R Z7524 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3680,(R (R Z4984 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5159 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z6659,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,Z2883,Z4040⟩,⟨⟨(R u79 Z340 79),Z5416,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z2037,Z6891,Z2037,Z2037⟩,Z3177,(R Z4735 u76 76)⟩,⟨⟨(R Z586 u28 28),(R (R Z5679 u38 38) u102 102),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7155 u116 116),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3498,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z1076,(R Z6023 u68 68),Z1076,Z1076⟩,⟨(R u49 Z2596 49),(R Z7555 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3719,(R (R Z5018 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5317 u100 100),Z159,Z159⟩,⟨Z1736,(R Z6733 u68 68),Z1736,Z1736⟩,(R u113 Z2953 113),Z4127⟩,⟨⟨Z378,(R (R (R Z5464 u38 38) u100 100) u102 102),Z378,Z378⟩,⟨Z2108,(R Z6968 u116 116),Z2108,Z2108⟩,(R u63 Z3239 63),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z689,(R (R (R Z5760 u38 38) u100 100) u102 102),Z689,Z689⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7316 u83 83) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3566,(R (R Z4908 u76 76) u91 91)⟩,⟨⟨Z1136,Z6135,Z1136,Z1136⟩,⟨(R u113 Z2731 113),Z7632,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3799,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5356,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1815 u100 100),(R (R Z6797 u68 68) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z3013 u90 90) u124 124),(R Z4332 u100 100)⟩,⟨⟨(R u65 Z446 65),(R Z5508 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2144,Z7036,Z2144,Z2144⟩,Z3324,Z4798⟩,⟨⟨(R u15 Z731 15),(R (R Z5797 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7410 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3632,(R Z4945 u76 76)⟩,⟨⟨(R u26 Z1238 26),(R Z6367 u88 88),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2781,(R Z7767 u116 116),Z2781,Z2781⟩,Z3859,(R Z5089 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5131,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1478 94),Z6571,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2855,Z3885⟩,⟨⟨(R Z299 u102 102),Z5391,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z2002,(R (R Z6860 u68 68) u116 116),Z2002,Z2002⟩,(R u63 Z3125 63),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5636 u91 91) u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z2187,Z7105,Z2187,Z2187⟩,Z3436,Z4846⟩,⟨⟨(R Z940 u20 20),Z5861,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u49 Z2542 49),(R Z7529 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3689,(R (R Z4990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5164 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6695,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2906 u116 116) u128 128),(R Z4060 u76 76)⟩,⟨⟨Z353,(R (R (R Z5434 u38 38) u91 91) u102 102),Z353,Z353⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6918 u83 83) u88 88),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R Z3200 u30 30),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5691 u124 124),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2326,Z7161,Z2326,Z2326⟩,Z3506,Z4882⟩,⟨⟨Z1092,Z6063,Z1092,Z1092⟩,⟨(R u113 Z2632 113),(R Z7563 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3739,(R (R (R Z5023 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5325 u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6744 u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2961,Z4144⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z5472 u100 100),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z2121,Z6997,Z2121,Z2121⟩,(R u127 Z3253 127),(R Z4766 u124 124)⟩,⟨⟨(R Z697 u30 30),(R (R Z5772 u100 100) u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z7331 u83 83),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3574,(R Z4913 u76 76)⟩,⟨⟨(R (R (R Z1177 u83 83) u88 88) u95 95),Z6155,(R (R (R Z1177 u83 83) u88 88) u95 95),(R (R (R Z1177 u83 83) u88 88) u95 95)⟩,⟨(R u113 Z2739 113),Z7739,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3814,(R Z5055 u76 76)⟩⟩,⟨⟨⟨Z261,Z5362,Z261,Z261⟩,⟨Z1824,(R (R (R Z6803 u68 68) u88 88) u116 116),Z1824,Z1824⟩,(R (R Z3017 u90 90) u124 124),(R Z4364 u124 124)⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5608 u38 38) u91 91) u100 100) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2154,(R Z7067 u83 83),Z2154,Z2154⟩,Z3353,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u15 Z737 15),(R (R Z5802 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 Z2510 49),(R Z7450 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3639,(R (R Z4950 u76 76) u124 124)⟩,⟨⟨(R (R (R Z1285 u81 81) u90 90) u91 91),(R Z6387 u88 88),(R (R (R Z1285 u81 81) u90 90) u91 91),(R (R (R Z1285 u81 81) u90 90) u91 91)⟩,⟨Z2801,(R Z7791 u116 116),Z2801,Z2801⟩,Z3863,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5137,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1499 u95 95),Z6603,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2871,Z3988⟩,⟨⟨(R u15 Z309 15),Z5398,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z2010,(R Z6873 u68 68),Z2010,Z2010⟩,(R u127 Z3153 127),Z4640⟩,⟨⟨(R u15 Z518 15),(R Z5651 u91 91),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u108 Z2217 108),Z7133,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3451,(R Z4861 u100 100)⟩,⟨⟨Z1045,(R (R Z5975 u68 68) u88 88),Z1045,Z1045⟩,⟨(R u49 Z2547 49),(R (R Z7543 u88 88) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3694,(R Z4995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5176 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6713 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z364,(R Z5440 u91 91),Z364,Z364⟩,⟨Z2066,(R Z6943 u116 116),Z2066,Z2066⟩,(R u94 Z3222 94),(R Z4748 u76 76)⟩,⟨⟨(R u15 Z633 15),Z5706,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z2344 u111 111),Z7169,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3525,(R Z4892 u124 124)⟩,⟨⟨(R u94 Z1110 94),Z6079,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2671 u20 20),(R Z7594 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3749,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5344 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1786,(R (R (R Z6765 u68 68) u83 83) u88 88),Z1786,Z1786⟩,Z2977,Z4253⟩,⟨⟨(R u1 Z414 1),(R (R Z5478 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2131,(R Z7006 u116 116),Z2131,Z2131⟩,(R u63 Z3265 63),Z4787⟩,⟨⟨Z715,(R (R Z5786 u100 100) u124 124),Z715,Z715⟩,⟨Z2380,(R Z7387 u83 83),Z2380,Z2380⟩,Z3579,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨Z1186,Z6167,Z1186,Z1186⟩,⟨Z2753,Z7753,Z2753,Z2753⟩,Z3828,(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z5376 u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1831,(R Z6816 u68 68),Z1831,Z1831⟩,(R u63 Z3025 63),(R Z4444 u91 91)⟩,⟨⟨(R u26 Z465 26),(R (R Z5614 u91 91) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u108 Z2163 108),Z7081,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3375,(R Z4826 u91 91)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 Z2525 113),(R Z7487 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3645,(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R Z6395 u88 88),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩,⟨(R Z2805 u102 102),Z7796,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3873,Z5099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5121 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1364 u28 28),Z6539,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2834 127),(R Z7849 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3878⟩,⟨⟨Z284,(R (R Z5383 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1893 u38 38),(R (R Z6845 u68 68) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3082,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5619 u38 38) u91 91) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z2171,(R Z7089 u88 88),Z2171,Z2171⟩,Z3395,(R Z4832 u91 91)⟩,⟨⟨(R u15 Z763 15),(R Z5835 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 Z2531 113),(R Z7499 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3665,(R (R (R Z4981 u76 76) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5156 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z6631,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,Z2880,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z331 79),Z5407,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z2029 u111 111),(R Z6883 u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3165 127),Z4700⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5671 u100 100),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u108 Z2225 108),Z7143,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3460,(R Z4867 u100 100)⟩,⟨⟨(R Z1072 u81 81),(R Z6007 u68 68),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u113 Z2575 113),(R Z7551 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3703,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z5192 u124 124),Z146,Z146⟩,⟨(R Z1733 u38 38),(R (R Z6728 u68 68) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2946 113),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z372,Z5451,Z372,Z372⟩,⟨Z2104,(R (R Z6956 u88 88) u116 116),Z2104,Z2104⟩,(R u63 Z3234 63),(R Z4755 u91 91)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2355,(R (R Z7310 u83 83) u88 88),Z2355,Z2355⟩,Z3547,(R Z4903 u124 124)⟩,⟨⟨(R u82 Z1121 82),(R Z6107 u83 83),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u49 Z2707 49),Z7629,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3773,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5351 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1812 u100 100),(R Z6791 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2997,(R Z4275 u100 100)⟩,⟨⟨(R u65 Z437 65),Z5498,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2141,Z7033,Z2141,Z2141⟩,Z3319,Z4793⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2399 u102 102),(R Z7404 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3595,(R (R Z4942 u76 76) u100 100)⟩,⟨⟨(R (R Z1208 u20 20) u32 32),(R Z6339 u116 116),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2777 u38 38),Z7764,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3847,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5128 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1469 u30 30),(R Z6559 u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u127 Z2847 127),Z3882⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1922 u102 102),(R (R Z6853 u68 68) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5629 u91 91),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u108 Z2176 108),(R Z7094 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3432,(R Z4839 u100 100)⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z5851,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u113 Z2537 113),(R Z7525 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3683,(R (R Z4985 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5160 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6663 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2884,(R Z4044 u124 124)⟩,⟨⟨(R u79 Z343 79),(R Z5417 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z2040,(R Z6898 u116 116),Z2040,Z2040⟩,Z3185,(R Z4736 u76 76)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5684,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z7156,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3500,(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨Z1079,(R Z6027 u68 68),Z1079,Z1079⟩,⟨(R u49 Z2597 49),(R Z7556 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3721,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5318 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1737 u38 38),(R (R Z6734 u68 68) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2955 113),(R Z4140 u91 91)⟩,⟨⟨Z383,(R Z5466 u100 100),Z383,Z383⟩,⟨Z2109,Z6969,Z2109,Z2109⟩,(R u63 Z3241 63),Z4760⟩,⟨⟨(R Z692 u30 30),(R Z5765 u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z7317 u83 83) u88 88) u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3569,(R Z4909 u76 76)⟩,⟨⟨Z1153,Z6139,Z1153,Z1153⟩,⟨(R u113 Z2732 113),Z7734,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3810,(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5357,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1819,(R (R Z6799 u68 68) u88 88),Z1819,Z1819⟩,(R (R Z3014 u90 90) u124 124),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u65 Z447 65),(R (R Z5588 u91 91) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2145,(R Z7058 u83 83),Z2145,Z2145⟩,Z3328,(R Z4800 u91 91)⟩,⟨⟨(R u15 Z732 15),(R (R Z5799 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7421,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3633,(R Z4946 u76 76)⟩,⟨⟨(R u26 Z1242 26),(R Z6371 u88 88),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2790,Z7768,Z2790,Z2790⟩,Z3860,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1479 94),Z6587,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2859,Z3886⟩,⟨⟨Z300,Z5392,Z300,Z300⟩,⟨Z2004,(R (R Z6866 u68 68) u116 116),Z2004,Z2004⟩,(R u63 Z3127 63),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R Z510 u90 90),(R Z5640 u91 91),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z2189,Z7106,Z2189,Z2189⟩,Z3437,(R Z4847 u124 124)⟩,⟨⟨(R Z941 u20 20),(R Z5872 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 Z2543 49),(R Z7530 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3690,(R (R Z4992 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5169,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6703 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z4064 u76 76)⟩,⟨⟨Z354,(R Z5435 u91 91),Z354,Z354⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6930 u83 83),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R Z3203 u30 30),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨Z618,Z5695,Z618,Z618⟩,⟨Z2327,Z7162,Z2327,Z2327⟩,Z3517,Z4886⟩,⟨⟨(R u94 (R u82 Z1107 82) 94),Z6067,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u113 Z2634 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3742,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1762 u100 100),(R (R Z6745 u68 68) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2965,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z5473 u38 38) u102 102),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z2122,(R Z6998 u116 116),Z2122,Z2122⟩,(R u127 Z3254 127),Z4767⟩,⟨⟨(R u94 Z703 94),(R Z5773 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u112 Z2375 112),(R Z7356 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3575,(R Z4915 u76 76)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z6159 u116 116),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2743 113),Z7740,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3816,(R (R Z5056 u76 76) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5373 u38 38) u100 100) u102 102),Z268,Z268⟩,⟨Z1825,(R (R Z6804 u68 68) u88 88),Z1825,Z1825⟩,(R u63 Z3019 63),(R Z4424 u91 91)⟩,⟨⟨Z455,(R (R Z5609 u91 91) u100 100),Z455,Z455⟩,⟨Z2155,(R Z7068 u88 88),Z2155,Z2155⟩,Z3357,Z4810⟩,⟨⟨(R u15 Z739 15),(R (R Z5804 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 Z2514 49),Z7451,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3641,(R Z4951 u76 76)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R (R Z6389 u88 88) u116 116),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2802 u102 102),Z7793,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3864,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6607,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,Z2872,Z3992⟩,⟨⟨(R u15 Z315 15),Z5400,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z2013,(R (R Z6878 u68 68) u116 116),Z2013,Z2013⟩,(R u127 Z3154 127),(R Z4644 u124 124)⟩,⟨⟨(R u15 Z519 15),(R (R Z5652 u91 91) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u108 Z2218 108),(R Z7134 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3452,(R Z4862 u100 100)⟩,⟨⟨Z1046,(R Z5991 u68 68),Z1046,Z1046⟩,⟨(R u49 Z2549 49),(R Z7546 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3696,(R Z4996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6716 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2920 49),(R Z4092 u76 76)⟩,⟨⟨Z365,(R (R Z5441 u91 91) u124 124),Z365,Z365⟩,⟨(R u112 Z2076 112),Z6945,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u94 Z3223 94),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u15 Z634 15),(R Z5707 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2345 u111 111),(R Z7170 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3539,Z4893⟩,⟨⟨(R u94 Z1111 94),Z6087,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2700,Z7595,Z2700,Z2700⟩,Z3756,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5345 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1787,(R (R Z6779 u68 68) u88 88),Z1787,Z1787⟩,(R u26 Z2978 26),Z4255⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2133,Z7008,Z2133,Z2133⟩,(R u63 Z3266 63),(R Z4789 u100 100)⟩,⟨⟨(R u94 Z716 94),(R Z5787 u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2384,(R (R Z7395 u83 83) u116 116),Z2384,Z2384⟩,Z3589,(R Z4920 u76 76)⟩,⟨⟨Z1192,(R Z6255 u83 83),Z1192,Z1192⟩,⟨Z2755,Z7755,Z2755,Z2755⟩,Z3829,(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5379 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1834,(R Z6817 u68 68),Z1834,Z1834⟩,(R u63 Z3037 63),(R Z4448 u91 91)⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5615 u91 91) u100 100) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u108 Z2164 108),(R Z7082 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3378,(R (R Z4828 u91 91) u100 100)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 Z2526 113),Z7488,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3649,(R (R (R Z4957 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R Z6397 u88 88),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30)⟩,⟨Z2806,(R Z7831 u116 116),Z2806,Z2806⟩,Z3874,(R Z5100 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5124 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1366 u28 28),Z6543,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 Z2837 127),(R Z7850 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3879⟩,⟨⟨Z285,(R (R Z5384 u38 38) u102 102),Z285,Z285⟩,⟨(R Z1896 u38 38),(R Z6846 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3093 u28 28),(R Z4508 u124 124)⟩,⟨⟨Z481,(R (R (R Z5622 u38 38) u91 91) u102 102),Z481,Z481⟩,⟨(R u108 Z2173 108),(R Z7091 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3397,(R Z4835 u91 91)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 Z2532 113),(R Z7500 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3666,(R (R (R (R Z4982 u38 38) u76 76) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5157 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6639,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,Z2881,Z4020⟩,⟨⟨(R u79 Z334 79),Z5411,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z2030,(R Z6885 u83 83),Z2030,Z2030⟩,(R u127 Z3166 127),(R Z4732 u124 124)⟩,⟨⟨Z567,(R (R Z5677 u38 38) u102 102),Z567,Z567⟩,⟨Z2229,Z7144,Z2229,Z2229⟩,Z3463,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R Z1074 u81 81),(R Z6015 u68 68),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7553 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3708,(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨Z152,(R Z5314 u91 91),Z152,Z152⟩,⟨(R Z1734 u38 38),(R Z6729 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2947 113),(R Z4120 u76 76)⟩,⟨⟨Z375,(R Z5452 u124 124),Z375,Z375⟩,⟨Z2105,(R Z6957 u88 88),Z2105,Z2105⟩,(R u63 Z3237 63),Z4756⟩,⟨⟨Z669,(R (R (R Z5758 u38 38) u100 100) u102 102),Z669,Z669⟩,⟨Z2358,(R (R Z7311 u83 83) u88 88),Z2358,Z2358⟩,Z3563,(R Z4905 u76 76)⟩,⟨⟨Z1129,(R Z6115 u88 88),Z1129,Z1129⟩,⟨(R u49 Z2719 49),(R Z7630 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793,(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5353 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1813 u100 100),(R (R Z6793 u68 68) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3008,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R u65 Z440 65),(R Z5506 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2142,(R Z7034 u116 116),Z2142,Z2142⟩,Z3320,Z4796⟩,⟨⟨(R u15 Z728 15),(R (R Z5795 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7408 u88 88) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3613,(R (R (R Z4943 u38 38) u76 76) u102 102)⟩,⟨⟨Z1235,Z6347,Z1235,Z1235⟩,⟨(R Z2778 u38 38),Z7765,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3854,(R Z5086 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5129 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1470 u30 30),Z6563,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u127 Z2850 127),Z3883⟩,⟨⟨(R Z297 u102 102),(R (R Z5389 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1990,(R Z6854 u68 68),Z1990,Z1990⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R Z507 u76 76),(R (R Z5630 u91 91) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u108 Z2177 108),Z7098,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3433,(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z5852 u124 124),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7527 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3684,(R (R Z4988 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5162 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6667,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2885,Z4048⟩,⟨⟨(R u79 Z346 79),(R Z5431 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2049,Z6900,Z2049,Z2049⟩,Z3194,(R (R Z4738 u76 76) u91 91)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5685 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z2300,Z7157,Z2300,Z2300⟩,Z3501,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z1080,Z6031,Z1080,Z1080⟩,⟨(R u49 Z2598 49),(R (R Z7561 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3722,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5319,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6738 u68 68),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u113 Z2956 113),Z4141⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z5470 u100 100),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z2115,Z6970,Z2115,Z2115⟩,(R u63 Z3242 63),Z4761⟩,⟨⟨(R Z694 u30 30),(R (R Z5766 u100 100) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2371 u48 48),(R (R Z7318 u83 83) u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3570,(R (R Z4911 u76 76) u100 100)⟩,⟨⟨Z1171,Z6143,Z1171,Z1171⟩,⟨(R u113 Z2733 113),Z7737,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3811,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5360,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1821,(R (R Z6800 u68 68) u88 88),Z1821,Z1821⟩,(R (R Z3015 u90 90) u124 124),Z4340⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5589 u38 38) u91 91) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2146,(R Z7062 u83 83),Z2146,Z2146⟩,Z3351,Z4801⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128),Z7422,(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128)⟩,Z3635,(R Z4947 u76 76)⟩,⟨⟨(R (R (R Z1282 u81 81) u90 90) u91 91),(R Z6375 u88 88),(R (R (R Z1282 u81 81) u90 90) u91 91),(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨Z2794,(R Z7779 u116 116),Z2794,Z2794⟩,Z3861,(R Z5092 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5135,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1481 94),(R Z6591 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2860,Z3985⟩,⟨⟨(R u15 Z302 15),(R Z5395 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z2006,(R Z6867 u68 68),Z2006,Z2006⟩,(R u63 Z3128 63),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5642 u91 91),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z2212 u44 44),Z7128,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3439,Z4848⟩,⟨⟨Z1023,(R Z5955 u68 68),Z1023,Z1023⟩,⟨(R u49 Z2544 49),(R (R Z7536 u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3691,(R (R (R Z4993 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5170 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6707 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2909 u88 88) u128 128),(R (R Z4072 u76 76) u91 91)⟩,⟨⟨Z356,(R Z5436 u91 91),Z356,Z356⟩,⟨(R u112 Z2064 112),(R Z6931 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u94 Z3212 94),(R Z4743 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5699,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2342 u111 111),(R Z7167 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3521,(R Z4887 u124 124)⟩,⟨⟨(R u82 Z1108 82),Z6071,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2664,(R (R Z7565 u88 88) u116 116),Z2664,Z2664⟩,Z3745,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5342 u91 91) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1765,(R Z6746 u68 68),Z1765,Z1765⟩,Z2966,(R Z4184 u124 124)⟩,⟨⟨Z406,(R (R Z5474 u38 38) u102 102),Z406,Z406⟩,⟨Z2125,Z6999,Z2125,Z2125⟩,(R u127 Z3257 127),Z4784⟩,⟨⟨(R u94 Z705 94),(R Z5776 u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u112 Z2377 112),(R Z7360 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3577,(R Z4916 u76 76)⟩,⟨⟨(R (R (R Z1180 u83 83) u88 88) u95 95),Z6163,(R (R (R Z1180 u83 83) u88 88) u95 95),(R (R (R Z1180 u83 83) u88 88) u95 95)⟩,⟨(R u113 Z2744 113),Z7746,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3817,(R Z5075 u91 91)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5374 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1828,(R (R Z6805 u68 68) u88 88),Z1828,Z1828⟩,(R u63 Z3023 63),(R (R Z4432 u91 91) u100 100)⟩,⟨⟨Z459,(R (R Z5611 u91 91) u100 100),Z459,Z459⟩,⟨Z2156,Z7072,Z2156,Z2156⟩,Z3359,(R Z4811 u124 124)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 Z2518 49),(R Z7458 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3642,(R (R Z4953 u76 76) u91 91)⟩,⟨⟨(R (R Z1287 u81 81) u91 91),(R (R Z6391 u88 88) u116 116),(R (R Z1287 u81 81) u91 91),(R (R Z1287 u81 81) u91 91)⟩,⟨(R Z2803 u102 102),(R Z7794 u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3866,Z5096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5150 u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6615,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,Z2874,(R Z4000 u91 91)⟩,⟨⟨(R u15 Z318 15),(R Z5401 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z2024 u111 111),(R Z6880 u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u127 Z3162 127),Z4648⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u108 Z2219 108),Z7135,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3454,(R Z4863 u100 100)⟩,⟨⟨Z1048,(R Z5995 u68 68),Z1048,Z1048⟩,⟨(R u113 Z2572 113),(R Z7548 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3697,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5181 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6717 u68 68) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2932 49),(R Z4100 u76 76)⟩,⟨⟨Z366,(R Z5442 u91 91),Z366,Z366⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6946 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z3224 u128 128),(R Z4750 u76 76)⟩,⟨⟨Z643,(R (R (R Z5753 u38 38) u100 100) u102 102),Z643,Z643⟩,⟨(R Z2347 u111 111),(R Z7171 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3540,Z4897⟩,⟨⟨Z1112,(R Z6091 u116 116),Z1112,Z1112⟩,⟨(R u49 Z2701 49),Z7596,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3763,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5346 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1788,(R Z6783 u68 68),Z1788,Z1788⟩,(R u26 Z2981 26),(R Z4264 u91 91)⟩,⟨⟨(R u1 Z423 1),(R (R Z5480 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z2134,Z7015,Z2134,Z2134⟩,(R u63 Z3269 63),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R u94 Z717 94),(R (R Z5788 u100 100) u124 124),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u112 Z2386 112),(R (R Z7396 u83 83) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3591,(R Z4937 u76 76)⟩,⟨⟨Z1198,(R Z6291 u83 83),Z1198,Z1198⟩,⟨Z2768,(R Z7756 u116 116),Z2768,Z2768⟩,Z3830,Z5080⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5380 u100 100) u124 124),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1837,(R Z6839 u68 68),Z1837,Z1837⟩,(R u127 Z3056 127),(R Z4460 u91 91)⟩,⟨⟨Z472,(R (R Z5616 u91 91) u100 100),Z472,Z472⟩,⟨(R u108 Z2165 108),(R Z7085 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3380,(R (R (R Z4829 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R Z5815 u38 38) u102 102),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u113 Z2527 113),(R Z7491 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3651,(R Z4963 u76 76)⟩,⟨⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z6399 u88 88),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u63 Z2814 63),(R Z7837 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875,Z5101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5125 u91 91) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1447,Z6547,Z1447,Z1447⟩,⟨(R u127 Z2840 127),(R Z7852 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880⟩,⟨⟨Z294,(R (R Z5385 u38 38) u102 102),Z294,Z294⟩,⟨Z1897,(R Z6847 u68 68),Z1897,Z1897⟩,(R (R Z3094 u28 28) u44 44),Z4512⟩,⟨⟨Z492,(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124),Z492,Z492⟩,⟨(R u108 Z2174 108),(R (R Z7092 u88 88) u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3399,(R (R Z4836 u91 91) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5837 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 Z2534 113),(R Z7522 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3670,(R (R Z4983 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5158 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6647,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,Z2882,Z4032⟩,⟨⟨(R u79 Z335 79),(R Z5415 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z2036,(R Z6887 u88 88),Z2036,Z2036⟩,Z3175,(R Z4733 u76 76)⟩,⟨⟨Z576,(R (R (R Z5678 u38 38) u102 102) u124 124),Z576,Z576⟩,⟨(R Z2241 u111 111),Z7151,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3465,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R Z1075 u81 81),(R (R Z6019 u68 68) u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7554 u88 88) u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3716,(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨Z156,Z5315,Z156,Z156⟩,⟨(R Z1735 u38 38),(R Z6730 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2952 113),Z4125⟩,⟨⟨Z377,Z5453,Z377,Z377⟩,⟨Z2107,(R Z6958 u88 88),Z2107,Z2107⟩,(R u63 Z3238 63),(R Z4758 u100 100)⟩,⟨⟨Z671,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z671,Z671⟩,⟨Z2367,(R (R Z7313 u83 83) u88 88),Z2367,Z2367⟩,Z3564,(R Z4906 u76 76)⟩,⟨⟨Z1130,Z6131,Z1130,Z1130⟩,⟨(R u113 Z2727 113),(R Z7631 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3794,(R (R Z5045 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5354 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1814 u100 100),(R (R Z6796 u68 68) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3012 u124 124),Z4312⟩,⟨⟨(R u65 Z441 65),Z5507,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2143,(R Z7035 u116 116),Z2143,Z2143⟩,Z3321,(R Z4797 u124 124)⟩,⟨⟨(R u15 Z730 15),(R (R Z5796 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7409 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3620,(R Z4944 u76 76)⟩,⟨⟨(R u26 Z1236 26),(R Z6363 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2779 u38 38),(R Z7766 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3858,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1471 u30 30),Z6567,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u127 Z2852 127),Z3884⟩,⟨⟨(R Z298 u102 102),Z5390,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z2001,(R Z6855 u68 68),Z2001,Z2001⟩,Z3124,(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5631 u91 91),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u108 Z2178 108),(R Z7104 u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3434,Z4842⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5860 u124 124),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2541,(R (R Z7528 u88 88) u116 116),Z2541,Z2541⟩,Z3686,(R (R (R Z4989 u76 76) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6691 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2888,(R Z4052 u76 76)⟩,⟨⟨Z349,(R (R Z5433 u91 91) u100 100),Z349,Z349⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6917 u83 83),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R Z3199 u30 30),(R Z4739 u76 76)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5690,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2318,Z7159,Z2318,Z2318⟩,Z3505,(R Z4881 u124 124)⟩,⟨⟨Z1086,(R Z6047 u88 88),Z1086,Z1086⟩,⟨(R u49 Z2610 49),(R Z7562 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3724,(R (R (R Z5022 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z194,Z5320,Z194,Z194⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6739 u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u113 Z2958 113),Z4143⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5471 u100 100) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z2116,Z6992,Z2116,Z2116⟩,(R u63 Z3247 63),Z4765⟩,⟨⟨(R Z695 u30 30),(R Z5769 u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z7319 u83 83) u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3572,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R (R Z1176 u83 83) u88 88) u95 95),Z6147,(R (R (R Z1176 u83 83) u88 88) u95 95),(R (R (R Z1176 u83 83) u88 88) u95 95)⟩,⟨(R u113 Z2738 113),(R Z7738 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3813,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5361 u124 124),Z247,Z247⟩,⟨Z1822,(R (R Z6802 u68 68) u88 88),Z1822,Z1822⟩,(R Z3016 u90 90),Z4348⟩,⟨⟨(R u65 Z450 65),(R Z5595 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2153,(R Z7066 u83 83),Z2153,Z2153⟩,Z3352,(R Z4803 u100 100)⟩,⟨⟨(R u15 Z735 15),(R (R Z5801 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 Z2509 49),Z7444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3637,(R Z4949 u76 76)⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u91 91),(R Z6379 u88 88),(R (R (R Z1283 u81 81) u90 90) u91 91),(R (R (R Z1283 u81 81) u90 90) u91 91)⟩,⟨(R Z2800 u102 102),Z7781,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3862,(R (R Z5093 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5136 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1482 94),Z6595,(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2870,Z3987⟩,⟨⟨(R u15 Z308 15),Z5396,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z2009,(R Z6870 u68 68),Z2009,Z2009⟩,(R u63 Z3140 63),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z512,(R (R Z5650 u91 91) u124 124),Z512,Z512⟩,⟨(R Z2214 u44 44),Z7131,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3445,(R (R (R Z4859 u38 38) u100 100) u102 102)⟩,⟨⟨Z1025,(R Z5959 u68 68),Z1025,Z1025⟩,⟨(R u49 Z2546 49),(R Z7539 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3692,(R Z4994 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5175,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z4076 u76 76)⟩,⟨⟨Z359,(R Z5437 u91 91),Z359,Z359⟩,⟨(R u112 Z2065 112),Z6936,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u94 Z3221 94),(R Z4746 u76 76)⟩,⟨⟨(R u15 Z622 15),(R Z5700 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2343 u111 111),Z7168,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3524,Z4888⟩,⟨⟨(R u82 Z1109 82),Z6075,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2670 u20 20),(R Z7566 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3746,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5343 u38 38) u91 91) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1770,(R Z6747 u68 68),Z1770,Z1770⟩,(R u26 Z2972 26),Z4188⟩,⟨⟨(R u1 Z411 1),(R (R Z5476 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z2130,Z7000,Z2130,Z2130⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z4786 u91 91)⟩,⟨⟨(R u94 Z714 94),(R (R Z5777 u100 100) u124 124),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u112 Z2378 112),(R Z7361 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3578,(R Z4918 u76 76)⟩,⟨⟨Z1185,Z6165,Z1185,Z1185⟩,⟨(R u113 Z2745 113),(R Z7751 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823,Z5076⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5375 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1830,(R (R Z6815 u68 68) u116 116),Z1830,Z1830⟩,(R u63 Z3024 63),(R (R (R Z4436 u38 38) u91 91) u102 102)⟩,⟨⟨(R u26 Z462 26),(R (R Z5612 u91 91) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z2159 u44 44),(R Z7079 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3372,Z4812⟩,⟨⟨(R u79 Z747 79),(R (R Z5806 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 Z2524 49),(R Z7486 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644,(R Z4954 u76 76)⟩,⟨⟨(R u26 Z1298 26),(R Z6393 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2804 u102 102),(R Z7795 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3868,Z5097⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5154 u100 100),Z35,Z35⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6619 u116 116),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2875,Z4004⟩,⟨⟨(R u15 Z320 15),Z5402,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z2025 u111 111),(R (R Z6881 u68 68) u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u127 Z3163 127),(R Z4668 u124 124)⟩,⟨⟨(R u79 Z551 79),(R Z5669 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u108 Z2223 108),Z7136,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3456,(R Z4865 u100 100)⟩,⟨⟨(R Z1070 u81 81),(R Z5999 u68 68),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u113 Z2573 113),(R (R Z7549 u88 88) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3699,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5190 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6721 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2940 113),(R Z4104 u76 76)⟩,⟨⟨Z369,(R (R Z5445 u38 38) u102 102),Z369,Z369⟩,⟨Z2083,(R Z6949 u88 88),Z2083,Z2083⟩,(R u63 Z3232 63),Z4752⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2348,Z7172,Z2348,Z2348⟩,Z3542,(R Z4901 u124 124)⟩,⟨⟨(R u94 (R u82 Z1119 82) 94),Z6095,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u49 Z2705 49),(R Z7602 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3765,(R Z5039 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5349 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1789,(R Z6784 u68 68),Z1789,Z1789⟩,(R u26 Z2984 26),Z4268⟩,⟨⟨(R u1 Z426 1),(R Z5486 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2135,Z7020,Z2135,Z2135⟩,Z3317,Z4791⟩,⟨⟨(R Z719 u80 80),(R (R Z5789 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u112 Z2387 112),(R Z7397 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3593,(R (R Z4939 u76 76) u91 91)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z6311,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2774 u38 38),Z7758,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3831,Z5081⟩⟩,⟨⟨⟨Z275,(R Z5381 u100 100),Z275,Z275⟩,⟨Z1871,(R Z6841 u68 68),Z1871,Z1871⟩,(R u127 Z3061 127),(R (R Z4464 u91 91) u124 124)⟩,⟨⟨(R u26 Z473 26),(R (R (R Z5617 u38 38) u91 91) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u108 Z2166 108),(R Z7087 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3392,(R Z4830 u91 91)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 Z2528 113),(R Z7494 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3661,(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),Z6423,(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30)⟩,⟨(R u63 Z2815 63),Z7839,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3876,(R (R (R Z5118 u38 38) u91 91) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18565 ok18565)
