import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s16563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298113876334496874550) (lf 90117) (lf 90117)) (node (lf 16711622809) (lf 120952453726250) (lf 16711622809) (lf 16711622809)) (lf 13577312605488242360368) (lf 131951865233436)) (node (node (lf 10537345173) (lf 9298276023513268551766) (lf 10537345173) (lf 10537345173)) (lf 12027736550504854511682) (lf 974943) (lf 138552827412566)) (node (node (lf 1318945) (lf 108858027065394) (lf 1318945) (lf 1318945)) (lf 7852433477) (lf 3162407) (lf 7084306412609045069848)) (node (node (lf 91277957943850287122169870) (lf 120952453382180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 139103053766813) (lf 3342697) (lf 8264925063722461151272))) (node (node (node (lf 1122313) (lf 9298086860234290741312) (lf 1122313) (lf 1122313)) (node (lf 1548349) (lf 990902974870536240) (lf 1548349) (lf 1548349)) (lf 16980549845) (lf 105564793733166)) (node (node (lf 84626873552489231146975240) (lf 105013292859412) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 5436432453) (lf 8658067577) (lf 7895891089861657165840)) (node (node (lf 12953329817) (lf 74770012209160) (lf 12953329817) (lf 12953329817)) (lf 1108007568553951430) (lf 3359035) (lf 8043600154838469885976)) (node (node (lf 11216124835161333628944) (lf 101160438923300) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1827023) (lf 3375485) (lf 7822347321140702724136))) (node (node (node (lf 1171471) (lf 7896161339924160348238) (lf 1171471) (lf 1171471)) (node (lf 1548445) (lf 8560172059089269456956) (lf 1548445) (lf 1548445)) (lf 9445854497302812360888) (lf 105565599039546)) (node (node (lf 51131384569877) (lf 111057050353700) (lf 51131384569877) (lf 51131384569877)) (lf 1071978770998051014) (lf 17248952513) (lf 7895990169053459496976)) (node (node (lf 22542605918217) (lf 846753699786424332) (lf 22542605918217) (lf 22542605918217)) (lf 51133398278219) (lf 3211591) (lf 7896161310237346398232)) (node (node (lf 30239992635415) (lf 120952453464102) (lf 30239992635415) (lf 30239992635415)) (lf 7852564549) (lf 100065222246416) (lf 7822257252446690033710))) (node (node (node (lf 82209907429036952849055752) (lf 8043744303011894837332) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96718788228421268288241712) (lf 14020102025499227422780) (lf 138551351017536)) (node (node (lf 270351) (lf 108864469516326) (lf 270351) (lf 270351)) (lf 102158438020456222141603906) (lf 3375389) (lf 7896161305839299887120)) (node (node (lf 128105521160329) (lf 1044916484390027284) (lf 128105521160329) (lf 128105521160329)) (lf 53332555816989) (lf 3211609) (lf 7822257242551085383708)) (node (node (lf 66524279136281) (lf 1044950569250865190) (lf 66524279136281) (lf 66524279136281)) (lf 2072817) (lf 105563317338136) (lf 9150548926545760272430)))) (node (node (node (node (lf 872488965) (lf 8043645209526441345082) (lf 872488965) (lf 872488965)) (node (lf 33539064487979) (lf 5369118768) (lf 33539064487979) (lf 33539064487979)) (lf 16175194345) (lf 100066832859176)) (node (node (lf 1237015) (lf 12818571302) (lf 1237015) (lf 1237015)) (lf 14362984647) (lf 2105591) (lf 131956428636256)) (node (node (lf 6509830173) (lf 945864779774967878) (lf 6509830173) (lf 6509830173)) (lf 121510330785989) (lf 3260715) (lf 9150341748868272947224)) (node (node (lf 130854635823246) (lf 101158828195876) (lf 130854635823246) (lf 130854635823246)) (lf 1135030266232520916) (lf 3482023) (lf 7084369471799921393704))) (node (node (node (lf 10268844169) (lf 9150539929242110165056) (lf 10268844169) (lf 10268844169)) (node (lf 68723839311901) (lf 1044942872669356082) (lf 68723839311901) (lf 68723839311901)) (lf 7986667575) (lf 123156980039726)) (node (node (lf 720660063086346376) (lf 1044916484390510612) (lf 720660063086346376) (lf 720660063086346376)) (lf 6241738765) (lf 8658034785) (lf 9297843639466133225488)) (node (node (lf 15101075617) (lf 1044909887320277000) (lf 15101075617) (lf 15101075617)) (lf 9076798001593970114710) (lf 3408193) (lf 7600923333064909127704)) (node (node (lf 1378164162030886930) (lf 1044942872669356068) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 140752589668572) (lf 3506557) (lf 9298086847040151207976))) (node (node (node (lf 3154239495) (lf 9298113889528636407886) (lf 3154239495) (lf 3154239495)) (node (lf 1564735) (lf 8560280149878373056580) (lf 1564735) (lf 1564735)) (lf 1153058410180968632) (lf 119859250413626)) (node (node (lf 85837127663781805736280076) (lf 120959097602084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6510223439) (lf 3219847) (lf 8264961079325340647440)) (node (node (lf 57727649128487) (lf 76971183046668) (lf 57727649128487) (lf 57727649128487)) (lf 121510733439179) (lf 3359055) (lf 8855401009271242670104)) (node (node (lf 93696104730989123407855638) (lf 120952453480486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 116557896908816) (lf 7896071250339426730030))) (node (node (node (lf 87970662170760) (lf 8265123246295321624660) (lf 87970662170760) (lf 87970662170760)) (lf 869299194305118368) (lf 17249050869) (lf 119860592590926)) (node (node (lf 86441664369572614215221262) (lf 120959097602086) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 119861130461395) (lf 3522845) (lf 9150548910053085855760)) (node (node (lf 127555698237576) (lf 828743700665794580) (lf 127555698237576) (lf 127555698237576)) (lf 53332555767837) (lf 3473755) (lf 9298023790048298139676)) (node (node (lf 66524279021593) (lf 101158828245034) (lf 66524279021593) (lf 66524279021593)) (lf 7584210991) (lf 131951596797976) (lf 9298167915131978907694)))) (node (node (node (node (lf 2483134469) (lf 9298113878533520130106) (lf 2483134469) (lf 2483134469)) (node (lf 32439015923739) (lf 101160438923312) (lf 32439015923739) (lf 32439015923739)) (lf 7852679219) (lf 117659019165736)) (node (node (lf 12282175639) (lf 990866691188293640) (lf 12282175639) (lf 12282175639)) (lf 15637979273) (lf 2056431) (lf 138554572243056)) (node (node (lf 4362346513) (lf 1044950569250971730) (lf 4362346513) (lf 4362346513)) (lf 117112149942421) (lf 3227955) (lf 7600842268271616311320)) (node (node (lf 62125695688745) (lf 101158828245028) (lf 62125695688745) (lf 62125695688745)) (lf 1826911) (lf 3195253) (lf 7084387486198430908456))) (node (node (node (lf 2885787659) (lf 8855401031261475225664) (lf 2885787659) (lf 2885787659)) (node (lf 12685107357) (lf 909828285167910968) (lf 12685107357) (lf 12685107357)) (lf 2039929) (lf 102266795671606)) (node (node (lf 3959660571) (lf 12818186276) (lf 3959660571) (lf 3959660571)) (lf 6241689613) (lf 8657838145) (lf 6420223621556246741008)) (node (node (lf 1315106069458231300) (lf 909801896485978120) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 8120885273) (lf 3522881) (lf 8265006119719660945432)) (node (node (lf 16443220117) (lf 1099005860212703268) (lf 16443220117) (lf 16443220117)) (lf 140752589668512) (lf 3408255) (lf 9150548923247225389096))) (node (node (node (lf 13892968591) (lf 9298122896727891165262) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 1099005860212703312) (lf 516143) (lf 516143)) (lf 8255135803) (lf 138550948364346)) (node (node (lf 121506840682637) (lf 12818137126) (lf 121506840682637) (lf 121506840682637)) (lf 53331750412305) (lf 3457297) (lf 8265006115321614434320)) (node (node (lf 26940786647049) (lf 828739302619283468) (lf 26940786647049) (lf 26940786647049)) (lf 9224371956933029675210) (lf 3211601) (lf 9150666008041444212760)) (node (node (lf 1107989974287310998) (lf 891816085010481190) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 13282160193960349040680) (lf 131951059927056) (lf 9298023799943902789678))) (node (node (node (lf 5570207763) (lf 8265123247394833252438) (lf 5570207763) (lf 5570207763)) (lf 1153027620231119008) (lf 16980549821) (lf 138552290541646)) (node (node (lf 1564833) (lf 134148203995174) (lf 1564833) (lf 1564833)) (lf 5704933445) (lf 3490079) (lf 9150593946049359642640)) (node (node (lf 1540236) (lf 2818883620) (lf 1540236) (lf 1540236)) (lf 8389369941) (lf 3408225) (lf 9150512887853136592924)) (node (node (lf 12416639129) (lf 103358119952426) (lf 12416639129) (lf 12416639129)) (lf 16175194319) (lf 95667980976156) (lf 8855274924974350483510)))) (node (node (node (node (lf 2617319431) (lf 8043708263219759530048) (lf 2617319431) (lf 2617319431)) (node (lf 104466222637210) (lf 103359462211632) (lf 104466222637210) (lf 104466222637210)) (lf 13724918087124272316500) (lf 136350717116456)) (node (node (lf 31337759301653) (lf 105012756004876) (lf 31337759301653) (lf 31337759301653)) (lf 1663051) (lf 1958111) (lf 6862873421732043227152)) (node (node (lf 10805813393) (lf 5460866824533992112136) (lf 10805813393) (lf 10805813393)) (lf 134705007206549) (lf 3359031) (lf 9150368770466037219352)) (node (node (lf 35737416572945) (lf 127550328537124) (lf 35737416572945) (lf 35737416572945)) (lf 778319) (lf 3449251) (lf 8265006128515753967656))) (node (node (node (lf 1946296333) (lf 9150593972437638709312) (lf 1946296333) (lf 1946296333)) (node (lf 16980123837) (lf 1044936275599687736) (lf 16980123837) (lf 16980123837)) (lf 8121032761) (lf 123157516910646)) (node (node (lf 14698127515) (lf 105015977410596) (lf 14698127515) (lf 14698127515)) (lf 100949364644900102929432590) (lf 17249018097) (lf 8855193839290336739344)) (node (node (lf 10847144912192706764806) (lf 666609713080860684) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8120967193) (lf 3260741) (lf 7896134288639582126104)) (node (node (lf 16376103060) (lf 101158828245030) (lf 16376103060) (lf 16376103060)) (lf 13060808272824844976194) (lf 83572547584016) (lf 9298239969427482083368))) (node (node (node (lf 82209907356971112272592904) (lf 9298140911126400680014) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1564847) (lf 2072701) (lf 119859653066816)) (node (node (lf 8117414157133615939732) (lf 101161445556262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7583965201) (lf 3277077) (lf 8043708236831480463376)) (node (node (lf 57727112224777) (lf 8560172032700990390284) (lf 57727112224777) (lf 57727112224777)) (lf 9224371956382669815962) (lf 3277139) (lf 6862972507520915324956)) (node (node (lf 35737953558553) (lf 1044942872669356070) (lf 35737953558553) (lf 35737953558553)) (lf 16175145129) (lf 92369177608216) (lf 9298086850338686091310))) (node (node (node (lf 46731190542357) (lf 8855446079352376918102) (lf 46731190542357) (lf 46731190542357)) (lf 680003) (lf 1056879) (lf 138552693194836)) (node (node (lf 1237135) (lf 107758515421232) (lf 1237135) (lf 1237135)) (lf 46734814781461) (lf 3227941) (lf 7084252369413516525592)) (node (node (lf 26941189316623) (lf 103358119854116) (lf 26941189316623) (lf 26941189316623)) (lf 123709890978005) (lf 3162467) (lf 9150548916650155622428)) (node (node (lf 12953526425) (lf 103359462211626) (lf 12953526425) (lf 12953526425)) (lf 1974385) (lf 113260167282716) (lf 8265006136212335362102))))) (node (node (node (node (node (lf 155653) (lf 9150593966940080570422) (lf 155653) (lf 155653)) (node (lf 136902151184537) (lf 101158828261424) (lf 136902151184537) (lf 136902151184537)) (lf 13577380161132323012656) (lf 136349911810076)) (node (node (lf 14295441557) (lf 9150593986731289870426) (lf 14295441557) (lf 14295441557)) (lf 12027664488512300269574) (lf 909407) (lf 123159932829786)) (node (node (lf 2214830105) (lf 945863680263340100) (lf 2214830105) (lf 2214830105)) (lf 5704818709) (lf 3424553) (lf 7895963151853741735960)) (node (node (lf 91277957943850287122137102) (lf 127550328455204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 139103322218709) (lf 3285391) (lf 8855220874082240544808))) (node (node (node (lf 22541666230281) (lf 7896161332227578953792) (lf 22541666230281) (lf 22541666230281)) (node (lf 35738222026781) (lf 127550328799280) (lf 35738222026781) (lf 35738222026781)) (lf 138555110105300) (lf 113261375242286)) (node (node (lf 84122774184073) (lf 81370236092436) (lf 84122774184073) (lf 84122774184073)) (lf 6241787979) (lf 8658067569) (lf 8043465042451602014224)) (node (node (lf 15100813465) (lf 1044909887320260616) (lf 15100813465) (lf 15100813465)) (lf 999917328870719638) (lf 3506491) (lf 9150404799263056248856)) (node (node (lf 32439284424723) (lf 1044936275599491108) (lf 32439284424723) (lf 32439284424723)) (lf 6510321745) (lf 3391869) (lf 8265069178910537269288))) (node (node (node (lf 3154255887) (lf 8043735292514105196622) (lf 3154255887) (lf 3154255887)) (node (lf 2072765) (lf 8560280145480326545468) (lf 2072765) (lf 2072765)) (lf 1153058410315284664) (lf 113262180548666)) (node (node (lf 85835946946058649289785356) (lf 12818448420) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 999912930287337614) (lf 17248821441) (lf 8264925050528321617936)) (node (node (lf 57727112241189) (lf 1044912086343516172) (lf 57727112241189) (lf 57727112241189)) (lf 67626206978123) (lf 3227975) (lf 8855392002071987912728)) (node (node (lf 65424633258023) (lf 127550328537126) (lf 65424633258023) (lf 65424633258023)) (lf 7852564517) (lf 102264245534736) (lf 8264979110216524578862))) (node (node (node (lf 88520417976457) (lf 8855401042256591503444) (lf 88520417976457) (lf 88520417976457)) (lf 96718788228421268288241696) (lf 14020088513050675216444) (lf 1135012667535679552)) (node (node (lf 778273) (lf 111063492804646) (lf 778273) (lf 778273)) (lf 102157552558725185994768402) (lf 3391773) (lf 8855391997673941401616)) (node (node (lf 12349415560) (lf 81367081992212) (lf 12349415560) (lf 12349415560)) (lf 8389369947) (lf 3227993) (lf 9297996768450533867548)) (node (node (lf 35737953443865) (lf 1044956066809085990) (lf 35737953443865) (lf 35737953443865)) (lf 2064624) (lf 113259898847256) (lf 8265123225404600696878)))) (node (node (node (node (lf 1409359877) (lf 8265006138411358617658) (lf 1409359877) (lf 1409359877)) (node (lf 33539064487963) (lf 127550328553520) (lf 33539064487963) (lf 33539064487963)) (lf 17248952553) (lf 102265856147496)) (node (node (lf 3691192343) (lf 134153237332063) (lf 3691192343) (lf 3691192343)) (lf 15637995717) (lf 2105583) (lf 136354475212896)) (node (node (lf 2214797329) (lf 1044943972181205062) (lf 2214797329) (lf 2214797329)) (lf 134705007206611) (lf 3359023) (lf 6715398552731947221016)) (node (node (lf 130854635823246) (lf 103358119886884) (lf 130854635823246) (lf 130854635823246)) (lf 1135030266232520860) (lf 3506545) (lf 8264961092519480180776))) (node (node (node (lf 11342585993) (lf 9298113881832055013440) (lf 11342585993) (lf 11342585993)) (node (lf 12953559227) (lf 7453367412465659838520) (lf 12953559227) (lf 12953559227)) (lf 16712130775) (lf 131953073193006)) (node (node (lf 828750302635278484) (lf 1098959680724262932) (lf 828750302635278484) (lf 828750302635278484)) (lf 6241787973) (lf 8658034753) (lf 6862891436130552741904)) (node (node (lf 160531382312964) (lf 74770012258312) (lf 160531382312964) (lf 160531382312964)) (lf 8120885333) (lf 3440961) (lf 7822284261949826400280)) (node (node (lf 12685090965) (lf 1044946171204288548) (lf 12685090965) (lf 12685090965)) (lf 123709958095008) (lf 3539325) (lf 8043744278822639026216))) (node (node (node (lf 5301985295) (lf 8043744299713359953998) (lf 5301985295) (lf 5301985295)) (node (lf 532543) (lf 9003056050843736145988) (lf 532543) (lf 532543)) (lf 2056315) (lf 123157785346106)) (node (node (lf 85837127663780156267462668) (lf 120952655151140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7583965263) (lf 3285391) (lf 8264979093723850162192)) (node (node (lf 57728185999399) (lf 846753699786539020) (lf 57728185999399) (lf 57728185999399)) (lf 138003542139091) (lf 3408207) (lf 9150548914451132366872)) (node (node (lf 93696104730989123407757334) (lf 127550328553510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6912794663) (lf 117657408552976) (lf 8265006131814288850990))) (node (node (node (lf 87970662154376) (lf 8855446078252865290324) (lf 87970662154376) (lf 87970662154376)) (lf 1153027620231151800) (lf 141304224719069) (lf 123159127523406)) (node (node (lf 1319067) (lf 127556167467046) (lf 1319067) (lf 1319067)) (lf 14363033811) (lf 3359007) (lf 9298122862643030704144)) (node (node (lf 127555698237576) (lf 8560172037099036901396) (lf 127555698237576) (lf 127555698237576)) (lf 8389402717) (lf 3539291) (lf 7822347314543632957468)) (node (node (lf 11511308769138242289688) (lf 103358119936042) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 7449960495) (lf 136349643374616) (lf 9150666020136072118318)))) (node (node (node (node (lf 2483200005) (lf 9298167921729048674362) (lf 2483200005) (lf 2483200005)) (node (lf 67623924949035) (lf 1044936275599491120) (lf 67623924949035) (lf 67623924949035)) (lf 7718199347) (lf 119858042454056)) (node (node (lf 14429659287) (lf 1098953083654496264) (lf 14429659287) (lf 14429659287)) (lf 15570878660) (lf 2056383) (lf 138555109113976)) (node (node (lf 6509830161) (lf 1098993765584724050) (lf 6509830161) (lf 6509830161)) (lf 134704470319253) (lf 3277107) (lf 7895990173451506008088)) (node (node (lf 35737416622097) (lf 103358119936036) (lf 35737416622097) (lf 35737416622097)) (lf 794719) (lf 3277173) (lf 9150422822457658785832))) (node (node (node (lf 5033517067) (lf 9150548936441364922432) (lf 5033517067) (lf 5033517067)) (node (lf 16980091067) (lf 8560199078488010473528) (lf 16980091067) (lf 16980091067)) (lf 8121131113) (lf 105565330604086)) (node (node (lf 6107144219) (lf 6375735332) (lf 6107144219) (lf 6107144219)) (lf 1495245659191148556) (lf 17249050873) (lf 7084306408210998558736)) (node (node (lf 160535408844804) (lf 74772159791112) (lf 160535408844804) (lf 160535408844804)) (lf 8120967253) (lf 3547567) (lf 8855301930079440338968)) (node (node (lf 12617973908) (lf 3221569574) (lf 12617973908) (lf 12617973908)) (lf 843877) (lf 3506559) (lf 8855446054063609479208))) (node (node (node (lf 1187857) (lf 8265123242996786741326) (lf 1187857) (lf 1187857)) (node (lf 1581247) (lf 8560280157574954451026) (lf 1581247) (lf 1581247)) (lf 16980599003) (lf 113262583201856)) (node (node (lf 103914386137229) (lf 12818186278) (lf 103914386137229) (lf 103914386137229)) (lf 62127843434513) (lf 3490065) (lf 8855301925681393827856)) (node (node (lf 57727649128485) (lf 8117396131735627300876) (lf 57727649128485) (lf 57727649128485)) (lf 8191345281055680184474) (lf 3244369) (lf 6420223628153316507676)) (node (node (lf 135252682399894) (lf 909830483788398630) (lf 135252682399894) (lf 135252682399894)) (lf 13282196226605860028456) (lf 136349106503696) (lf 7822347324439237607470))) (node (node (node (lf 3422773267) (lf 8855419057754612645974) (lf 3422773267) (lf 3422773267)) (lf 565315) (lf 16980353213) (lf 117661971955796)) (node (node (lf 1269911) (lf 6375735338) (lf 1269911) (lf 1269911)) (lf 7852433491) (lf 3522847) (lf 9298167898639304491024)) (node (node (lf 1433647) (lf 3221536804) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3473761) (lf 7896161312436369653788)) (node (node (lf 16711622839) (lf 120952453480490) (lf 16711622839) (lf 16711622839)) (lf 16175194287) (lf 100066027552796) (lf 9150422830154240180278)))) (node (node (node (node (lf 4764803079) (lf 8265069192104676802624) (lf 4764803079) (lf 4764803079)) (node (lf 137451705696443) (lf 1044938474622779440) (lf 137451705696443) (lf 137451705696443)) (lf 13724936101522781798484) (lf 138549740404776)) (node (node (lf 31337759285257) (lf 945832893937762316) (lf 31337759285257) (lf 31337759285257)) (lf 6107553867) (lf 1958079) (lf 7084234350616960499728)) (node (node (lf 12953329821) (lf 630578717038575624) (lf 12953329821) (lf 12953329821)) (lf 5839151175) (lf 3424567) (lf 9297942723055982067736)) (node (node (lf 62126769446953) (lf 127550328553508) (lf 62126769446953) (lf 62126769446953)) (lf 1843423) (lf 3539321) (lf 8855301938875533361192))) (node (node (node (lf 1946263557) (lf 9298167925027583557696) (lf 1946263557) (lf 1946263557)) (node (lf 12953559197) (lf 1098979471933440056) (lf 12953559197) (lf 12953559197)) (lf 113643749955258445950943288) (lf 131953610063926)) (node (node (lf 14698373275) (lf 107764957872164) (lf 14698373275) (lf 14698373275)) (lf 113813078204559) (lf 17249018081) (lf 9150341744470226436112)) (node (node (lf 1384489) (lf 76968364376076) (lf 1384489) (lf 1384489)) (lf 1549304248956272724) (lf 3293509) (lf 8043708241229526974488)) (node (node (lf 31339772796967) (lf 103358119936038) (lf 31339772796967) (lf 31339772796967)) (lf 7852597349) (lf 85771570872336) (lf 9298275998224501112872))) (node (node (node (lf 82209907429028706310520840) (lf 9150666037728258162766) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1581121) (lf 68727329235005) (lf 123158187999296)) (node (node (lf 8117414155484147122316) (lf 105015977410598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 62128917192721) (lf 3293461) (lf 8265069165716397735952)) (node (node (lf 57728186064937) (lf 990868890010124300) (lf 57728186064937) (lf 57728186064937)) (lf 1810525) (lf 3293523) (lf 8264925057125391384604)) (node (node (lf 66524816023607) (lf 990902974870536230) (lf 66524816023607) (lf 66524816023607)) (lf 16712016041) (lf 95667712540696) (lf 8855392014166615818286))) (node (node (node (lf 10182728842672787832836) (lf 9298167937122211463254) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11953940565910645915652) (lf 1056863) (lf 123159664394326)) (node (node (lf 1564823) (lf 6375997488) (lf 1564823) (lf 1564823)) (lf 6241820741) (lf 3260709) (lf 7895909108658213191704)) (node (node (lf 61026184060967) (lf 107756703236132) (lf 61026184060967) (lf 61026184060967)) (lf 139103322218715) (lf 3342691) (lf 6715398561528040243240)) (node (node (lf 16711688377) (lf 990895278289027114) (lf 16711688377) (lf 16711688377)) (lf 62129454063665) (lf 117658213859356) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 155655) (lf 9298239977124063477814) (lf 155655) (lf 155655)) (node (lf 9150449853405433495704) (lf 103358119952432) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 111225898279995991730552880) (lf 138548935098396)) (node (node (lf 14295474325) (lf 9150666047623862812768) (lf 14295474325) (lf 14295474325)) (lf 12027736550504384708614) (lf 115457138689183988937637950) (lf 131956025983066)) (node (node (lf 2214830097) (lf 990899676537126980) (lf 2214830097) (lf 2214830097)) (lf 7852433429) (lf 3162411) (lf 8264898033328603856920)) (node (node (lf 12752117902) (lf 134148203528228) (lf 12752117902) (lf 12752117902)) (lf 123709890928797) (lf 3375473) (lf 9150368779262130241576))) (node (node (node (lf 9740061023700435124228) (lf 8265096213702441074752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 68723839311931) (lf 134148203872304) (lf 68723839311931) (lf 68723839311931)) (lf 2023543) (lf 116559910174766)) (node (node (lf 101715094462601) (lf 105013292875796) (lf 101715094462601) (lf 101715094462601)) (lf 5436432397) (lf 8658067553) (lf 8264825971336519286800)) (node (node (lf 12953329809) (lf 74770012225544) (lf 12953329809) (lf 12953329809)) (lf 1108007568553951382) (lf 3350935) (lf 7084387477402337886232)) (node (node (lf 1378164162030911539) (lf 1098979471933243428) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 106390194929471084095471648) (lf 3416479) (lf 8855364989270316662824))) (node (node (node (lf 5301739535) (lf 8855392031758801862734) (lf 5301739535) (lf 5301739535)) (node (lf 16980091037) (lf 1044942872669454404) (lf 16980091037) (lf 16980091037)) (lf 1121531563521933496) (lf 116560715481146)) (node (node (lf 85837127537679366701088780) (lf 115461539381284) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1071978770998050958) (lf 3162371) (lf 8855220860888101011472)) (node (node (lf 31339370061863) (lf 76969035481100) (lf 31339370061863) (lf 31339370061863)) (lf 51133398212635) (lf 3260743) (lf 8043744270026546003992)) (node (node (lf 65424633258007) (lf 134148203610150) (lf 65424633258007) (lf 65424633258007)) (lf 6778560549) (lf 105562780467216) (lf 9297996778346138517550))) (node (node (node (lf 79724123619464) (lf 9150548947436481200212) (lf 79724123619464) (lf 79724123619464)) (lf 96718788228421268288176160) (lf 14020102025498824769596) (lf 116562057658446)) (node (node (lf 221199) (lf 12818448422) (lf 221199) (lf 221199)) (lf 102158438020455122562727954) (lf 3473693) (lf 8043744265628499492880)) (node (node (lf 15570763945) (lf 1044916484390043668) (lf 15570763945) (lf 15570763945)) (lf 6241869853) (lf 3342681) (lf 7822284264148849655836)) (node (node (lf 66524816023593) (lf 1099005860212703270) (lf 66524816023593) (lf 66524816023593)) (lf 1957999) (lf 117657945423896) (lf 8855446057362144362542)))) (node (node (node (node (lf 2483101701) (lf 9150449853951027707962) (lf 2483101701) (lf 2483101701)) (node (lf 33539064422427) (lf 846777889042399280) (lf 33539064422427) (lf 33539064422427)) (lf 140753663541480) (lf 105564391079976)) (node (node (lf 5838675991) (lf 105012487569416) (lf 5838675991) (lf 5838675991)) (lf 13356277897) (lf 2105535) (lf 138553498501216)) (node (node (lf 4362346521) (lf 1098987168514957382) (lf 4362346521) (lf 4362346521)) (lf 121510330785941) (lf 3244337) (lf 6862972505321892069400)) (node (node (lf 35737416622121) (lf 127550328487972) (lf 35737416622121) (lf 35737416622121)) (lf 1135028616763703452) (lf 3539313) (lf 8855256902879259574312))) (node (node (node (lf 11342651529) (lf 8043744292016778559552) (lf 11342651529) (lf 11342651529)) (node (lf 1548475) (lf 882806687403638840) (lf 1548475) (lf 1548475)) (lf 16712130743) (lf 136351119769646)) (node (node (lf 828750302635278472) (lf 12818104356) (lf 828750302635278472) (lf 828750302635278472)) (lf 5436383245) (lf 8657969249) (lf 7084252365015470014480)) (node (node (lf 160535408869413) (lf 74770146525192) (lf 160535408869413) (lf 160535408869413)) (lf 8120967255) (lf 3473729) (lf 7896071238244798824472)) (node (node (lf 16443220153) (lf 127550328799268) (lf 16443220153) (lf 16443220153)) (lf 1153045214564941984) (lf 3359103) (lf 8265105207707556298792))) (node (node (node (lf 11745239183) (lf 8265105228598277226574) (lf 11745239183) (lf 11745239183)) (node (lf 516155) (lf 9003056054142271029322) (lf 516155) (lf 516155)) (lf 8389615707) (lf 131953878499386)) (node (node (lf 85837127663781805736230924) (lf 134153237332004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436465169) (lf 3293443) (lf 7822284257551779889168)) (node (node (lf 57727112241161) (lf 7231952416195958210572) (lf 57727112241161) (lf 57727112241161)) (lf 121510733373595) (lf 3457359) (lf 8265123213309972791320)) (node (node (lf 104465954168982) (lf 882806686598234150) (lf 104465954168982) (lf 104465954168982)) (lf 1908841) (lf 119856431841296) (lf 8855301942174068244526))) (node (node (node (lf 1543675923) (lf 9150666041026793046100) (lf 1543675923) (lf 1543675923)) (lf 9445602264933595545760) (lf 17249050845) (lf 131955220676686)) (node (node (lf 1319063) (lf 127550328922150) (lf 1319063) (lf 1319063)) (lf 14631469267) (lf 3440927) (lf 8265123208911926280208)) (node (node (lf 1342130966965346314) (lf 8117477200926966628372) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 6510321693) (lf 3318163) (lf 7896134290838605381660)) (node (node (lf 12953526455) (lf 5369102378) (lf 12953526455) (lf 12953526455)) (lf 7449927727) (lf 138548666662936) (lf 7084387493895012302902)))) (node (node (node (node (lf 4630683653) (lf 7822347334334842257472) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558541550665754) (lf 882808885621522480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2007157) (lf 123156577386536)) (node (node (lf 14429905047) (lf 666609717040283660) (lf 14429905047) (lf 14429905047)) (lf 13289160840) (lf 2023663) (lf 5756068777307456864272)) (node (node (lf 6510092321) (lf 1098999263142862940) (lf 6510092321) (lf 6510092321)) (lf 134705007206597) (lf 3309875) (lf 8264925054926368129048)) (node (node (lf 62126769446959) (lf 111055640854564) (lf 62126769446959) (lf 62126769446959)) (lf 778331) (lf 3252619) (lf 7600923341861002149928))) (node (node (node (lf 1155085) (lf 8265123235300205346880) (lf 1155085) (lf 1155085)) (node (lf 1581245) (lf 945857082321141816) (lf 1581245) (lf 1581245)) (lf 66528306077753) (lf 113261912113206)) (node (node (lf 6107389979) (lf 12818202660) (lf 6107389979) (lf 6107389979)) (lf 44535523139655) (lf 17249050849) (lf 7600815242275805528080)) (node (node (lf 30239724216359) (lf 1044909887320358920) (lf 30239724216359) (lf 30239724216359)) (lf 6510256153) (lf 3178821) (lf 9150449835259330035736)) (node (node (lf 16376103096) (lf 120952453414950) (lf 16376103096) (lf 16376103096)) (lf 876645) (lf 9664225296) (lf 9150593959243499175976))) (node (node (node (lf 44533509398537) (lf 8855419053356566134862) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564859) (lf 9003056058540317540434) (lf 1564859) (lf 1564859)) (lf 16980598971) (lf 954868679756505152)) (node (node (lf 121506572181645) (lf 12818202662) (lf 121506572181645) (lf 121506572181645)) (lf 7584096337) (lf 3522833) (lf 9150449830861283524624)) (node (node (lf 31338833158153) (lf 8560117989505461846028) (lf 31338833158153) (lf 31338833158153)) (lf 9224371956933029675162) (lf 3162451) (lf 7084306414808068325404)) (node (node (lf 1515577) (lf 103359462211622) (lf 1515577) (lf 1515577)) (lf 16712081641) (lf 138548129792016) (lf 8265069182209072152622))) (node (node (node (lf 5570453523) (lf 9150566962934502342742) (lf 5570453523) (lf 5570453523)) (lf 581699) (lf 9445872513900345000124) (lf 123159530176596)) (node (node (lf 1269903) (lf 6375751728) (lf 1269903) (lf 1269903)) (lf 5704933397) (lf 3178789) (lf 9150666003643397701648)) (node (node (lf 26941189349415) (lf 3355754532) (lf 26941189349415) (lf 26941189349415)) (lf 68725718556701) (lf 3490145) (lf 8855392004271011168284)) (node (node (lf 136901614297257) (lf 990893079265738794) (lf 136901614297257) (lf 136901614297257)) (lf 16040714415) (lf 102265050841116) (lf 7822284278442500816950)))) (node (node (node (node (lf 4764917767) (lf 8855365002464456196160) (lf 4764917767) (lf 4764917767)) (node (lf 1126004373065261210) (lf 108857020432432) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980582645) (lf 100067235512366)) (node (node (lf 1677893641) (lf 990868890211549196) (lf 1677893641) (lf 1677893641)) (lf 1687755) (lf 9445859000902036996286) (lf 7600743184681767469072)) (node (node (lf 15100813469) (lf 666607514057605128) (lf 15100813469) (lf 15100813469)) (lf 5839052823) (lf 3506487) (lf 7084369463003828371480)) (node (node (lf 62125695639569) (lf 882806686598234148) (lf 62125695639569) (lf 62125695639569)) (lf 1827035) (lf 3187075) (lf 9150449844055423057960))) (node (node (node (lf 10537279629) (lf 9150666030031676768320) (lf 10537279629) (lf 10537279629)) (node (lf 16980123837) (lf 8560235107285029503032) (lf 16980123837) (lf 16980123837)) (lf 136905641238713) (lf 136351656640566)) (node (node (lf 1286173) (lf 107758515421220) (lf 1286173) (lf 1286173)) (lf 131405532717199) (lf 17249018049) (lf 7084333429808762830864)) (node (node (lf 26940786663461) (lf 76969035464716) (lf 26940786663461) (lf 26940786663461)) (lf 1549291054145634328) (lf 3342661) (lf 8855364980474223640600)) (node (node (lf 31339772796951) (lf 111055640854566) (lf 31339772796951) (lf 31339772796951)) (lf 7047258181) (lf 92368640737296) (lf 8264961095818015064110))) (node (node (node (lf 82209907429036952849072140) (lf 9298239990318203011150) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35738222010417) (lf 14020102025499227619388) (lf 131954281152576)) (node (node (lf 8117414157133615890572) (lf 122608163455014) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12396716473473078771728) (lf 3326229) (lf 9150512881256066826256)) (node (node (lf 57727649128457) (lf 9002956940865608237068) (lf 57727649128457) (lf 57727649128457)) (lf 6510321755) (lf 3342675) (lf 7822239228152575868956)) (node (node (lf 31339772715033) (lf 1044946171204288550) (lf 31339772715033) (lf 31339772715033)) (lf 136355549880488) (lf 100065759117336) (lf 8265105211006091182126))) (node (node (node (lf 10182981044251920580612) (lf 9150666042126304673878) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1736901) (lf 1007727) (lf 131955757547606)) (node (node (lf 1564815) (lf 120952655151152) (lf 1564815) (lf 1564815)) (lf 7852499029) (lf 3309861) (lf 6420223625954293252120)) (node (node (lf 25841409253391) (lf 111055640772644) (lf 25841409253391) (lf 25841409253391)) (lf 123709890977949) (lf 3211625) (lf 7084333443002902364200)) (node (node (lf 12416524441) (lf 1098981670956531754) (lf 12416524441) (lf 12416524441)) (lf 13577380161132323209296) (lf 119857237147676) (lf 9298023804341949300790))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 7822284280641524072506) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1531963) (lf 111055640870960) (lf 1531963) (lf 1531963)) (lf 13577380161131920359472) (lf 95668786282536)) (node (node (lf 116558702772373) (lf 12818571300) (lf 116558702772373) (lf 116558702772373)) (lf 14430101703) (lf 2105595) (lf 138553095848026)) (node (node (lf 4362346525) (lf 1098986069003329604) (lf 4362346525) (lf 4362346525)) (lf 64327135043605) (lf 3244331) (lf 8855193843688383250456)) (node (node (lf 15973466287) (lf 3221569572) (lf 15973466287) (lf 15973466287)) (lf 139103322218653) (lf 3457393) (lf 9297942731852075089960))) (node (node (node (lf 92919001391241) (lf 8855392024062220468288) (lf 92919001391241) (lf 92919001391241)) (node (lf 68723570860061) (lf 103359462211634) (lf 68723570860061) (lf 68723570860061)) (lf 8121147447) (lf 119858445107246)) (node (node (lf 88520954912905) (lf 891794096455729172) (lf 88520954912905) (lf 88520954912905)) (lf 5033730061) (lf 8658067521) (lf 8855121781696298680336)) (node (node (lf 15100813457) (lf 846751500763185160) (lf 15100813457) (lf 15100813457)) (lf 1108007568553853078) (lf 3375425) (lf 9150422813661565763608)) (node (node (lf 1378164161762451474) (lf 1044938474622779428) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 141302345474209) (lf 3441021) (lf 9150512894450206359592))) (node (node (node (lf 3154239499) (lf 9150539936938691559502) (lf 3154239499) (lf 3154239499)) (node (lf 16980091037) (lf 8560235113882099269700) (lf 16980091037) (lf 16980091037)) (lf 1153058410315186360) (lf 117660227125306)) (node (node (lf 85837127663781805736280084) (lf 115455096930340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1071978770998018190) (lf 3187075) (lf 9150368766067990708240)) (node (node (lf 26940786663433) (lf 990868890009780236) (lf 26940786663433) (lf 26940786663433)) (lf 104576584825608357357895706) (lf 3457357) (lf 8265105198911463276568)) (node (node (lf 65424633159703) (lf 103358119952422) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 113259361976336) (lf 7822284274044454305838))) (node (node (node (lf 87970662170764) (lf 9298122900026426048596) (lf 87970662170764) (lf 87970662170764)) (lf 96718788228421268019740704) (lf 16980599005) (lf 117661569302606)) (node (node (lf 778267) (lf 115461539381286) (lf 778267) (lf 778267)) (lf 120410953392339) (lf 3490077) (lf 8855401004873196158992)) (node (node (lf 15570641032) (lf 81369229557780) (lf 15570641032) (lf 15570641032)) (lf 68725718605853) (lf 3391835) (lf 8265006121918684200988)) (node (node (lf 66524816023577) (lf 3355836458) (lf 66524816023577) (lf 66524816023577)) (lf 7584211023) (lf 123155503644696) (lf 9150593962542034059310)))) (node (node (node (node (lf 1409392645) (lf 9298023806540972556346) (lf 1409392645) (lf 1409392645)) (node (lf 67624059232299) (lf 882806686598234160) (lf 67624059232299) (lf 67624059232299)) (lf 7852679251) (lf 113260972589096)) (node (node (lf 5838921751) (lf 945830694914506760) (lf 5838921751) (lf 5838921751)) (lf 15637995657) (lf 2056439) (lf 136355548954736)) (node (node (lf 6509830169) (lf 1098989367538212938) (lf 6509830169) (lf 6509830169)) (lf 134704470319301) (lf 3162419) (lf 7084333434206809341976)) (node (node (lf 26941189333009) (lf 3355836452) (lf 26941189333009) (lf 26941189333009)) (lf 1135030266232471708) (lf 3178869) (lf 9150404808059149271080))) (node (node (node (lf 92369178460297) (lf 8265105220901695832128) (lf 92369178460297) (lf 92369178460297)) (node (lf 16980091067) (lf 8560172056890246201400) (lf 16980091067) (lf 16980091067)) (lf 16577650871) (lf 138550143057966)) (node (node (lf 1269787) (lf 12818137124) (lf 1269787) (lf 1269787)) (lf 6241787917) (lf 8657969217) (lf 8264843985735028801552)) (node (node (lf 1315106069458231300) (lf 846751500763267080) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 6510272537) (lf 3506497) (lf 8043645190834743672856)) (node (node (lf 16443187349) (lf 1044956066809085988) (lf 16443187349) (lf 16443187349)) (lf 1153045214564941984) (lf 3383707) (lf 8855401018067335692328))) (node (node (node (lf 13892722831) (lf 9150548944137946316878) (lf 13892722831) (lf 13892722831)) (node (lf 516151) (lf 1044956066809086032) (lf 516151) (lf 516151)) (lf 8389615675) (lf 136351925076026)) (node (node (lf 86322065875085) (lf 134148203995172) (lf 86322065875085) (lf 86322065875085)) (lf 62128917192783) (lf 3211529) (lf 7896071233846752313360)) (node (node (lf 31339370061861) (lf 7453313345080875483148) (lf 31339370061861) (lf 31339370061861)) (lf 138003407855819) (lf 3490127) (lf 8855446045267516456984)) (node (node (lf 135252682408119) (lf 1044936275599491110) (lf 135252682408119) (lf 135252682408119)) (lf 66528037642281) (lf 123154966773776) (lf 9150449847353957941294))) (node (node (node (lf 3422724115) (lf 9298239993616737894484) (lf 3422724115) (lf 3422724115)) (lf 1153027620231151776) (lf 16980549853) (lf 136353267253326)) (node (node (lf 1319055) (lf 134153237332006) (lf 1319055) (lf 1319055)) (lf 1744981) (lf 3473695) (lf 8855446040869469945872)) (node (node (lf 1548429) (lf 8560280123490093989908) (lf 1548429) (lf 1548429)) (lf 68725987057693) (lf 3375457) (lf 8043708243428550230044)) (node (node (lf 12416639145) (lf 127550328537130) (lf 12416639145) (lf 12416639145)) (lf 7449731119) (lf 92369446043676) (lf 7822257256844736544822)))) (node (node (node (node (lf 4630814725) (lf 7896134310629814681664) (lf 4630814725) (lf 4630814725)) (node (lf 94905178124558541550600218) (lf 909830483788398640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727597867093) (lf 131952670539816)) (node (node (lf 1253401) (lf 105012755988492) (lf 1253401) (lf 1253401)) (lf 15570878600) (lf 2023615) (lf 6420151563962208682000)) (node (node (lf 10805813401) (lf 1099005860212703327) (lf 10805813401) (lf 10805813401)) (lf 121510330671253) (lf 3326259) (lf 8855220865286147522584)) (node (node (lf 62125695688721) (lf 5369102372) (lf 62125695688721) (lf 62125695688721)) (lf 778327) (lf 3424633) (lf 7896071247040891846696))) (node (node (node (lf 1946263563) (lf 8855446067257749012544) (lf 1946263563) (lf 1946263563)) (node (lf 12953559197) (lf 990893079265935416) (lf 12953559197) (lf 12953559197)) (lf 8121131065) (lf 119858981978166)) (node (node (lf 12550643867) (lf 105015708942372) (lf 12550643867) (lf 12550643867)) (lf 100949364644900102929465358) (lf 17249050817) (lf 8264898028930557345808)) (node (node (lf 56628540137479) (lf 7748515291257270468616) (lf 56628540137479) (lf 56628540137479)) (lf 8120868889) (lf 3195205) (lf 9298023787849274884120)) (node (node (lf 16376070292) (lf 3355836454) (lf 16376070292) (lf 16376070292)) (lf 942181) (lf 12482797626) (lf 9150666016837537234984))) (node (node (node (lf 82208726765350394861289480) (lf 9150566958536455831630) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564855) (lf 9003056064037875679324) (lf 1564855) (lf 1564855)) (lf 16846119099) (lf 117660629778496)) (node (node (lf 8117288054694580748428) (lf 105015708942374) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6510223377) (lf 3178773) (lf 7822347307946563190800)) (node (node (lf 57728185999397) (lf 9002839847275296391180) (lf 57728185999397) (lf 57728185999397)) (lf 9224371956933029609626) (lf 3195219) (lf 8855193845887406506012)) (node (node (lf 35737953558569) (lf 990895278289027110) (lf 35737953558569) (lf 35737953558569)) (lf 136905372803241) (lf 85772107743256) (lf 9150512897748741242926))) (node (node (node (lf 1220629) (lf 9298140915524447191126) (lf 1220629) (lf 1220629)) (lf 614467) (lf 1056891) (lf 131955623329876)) (node (node (lf 1564827) (lf 103360468844592) (lf 1564827) (lf 1564827)) (lf 64327135158341) (lf 3195173) (lf 6420169582758764707864)) (node (node (lf 61026184060971) (lf 101158828163108) (lf 61026184060971) (lf 61026184060971)) (lf 8389369885) (lf 3514795) (lf 8043744272225569259548)) (node (node (lf 12953526441) (lf 882808885621522474) (lf 12953526441) (lf 12953526441)) (lf 131957436039342) (lf 105563585773596) (lf 8043645207327418089526)))) (node (node (node (node (lf 4765048839) (lf 9150512907644345892928) (lf 4765048839) (lf 4765048839)) (node (lf 137451705688218) (lf 111056043720752) (lf 137451705688218) (lf 137451705688218)) (lf 16712114389) (lf 102266258800686)) (node (node (lf 3825410069) (lf 1098955282677751820) (lf 3825410069) (lf 3825410069)) (lf 1786059) (lf 2105473) (lf 7822104113566684741648)) (node (node (lf 10805780625) (lf 74769341120520) (lf 10805780625) (lf 10805780625)) (lf 135804116164807) (lf 3277113) (lf 7822239225953552613400)) (node (node (lf 62126769446929) (lf 909828284765110308) (lf 62126769446929) (lf 62126769446929)) (lf 1827031) (lf 3219847) (lf 9298023796645367906344))) (node (node (node (lf 10470162573) (lf 9298276011418640646208) (lf 10470162573) (lf 10470162573)) (node (lf 139101174472861) (lf 8560280143281303289912) (lf 139101174472861) (lf 139101174472861)) (lf 1153058410315284712) (lf 138550679928886)) (node (node (lf 51129237020685) (lf 111063492804644) (lf 51129237020685) (lf 51129237020685)) (lf 131405532684431) (lf 17248952545) (lf 7822203192758487072784)) (node (node (lf 31338833174565) (lf 828739301008506892) (lf 31338833174565) (lf 31338833174565)) (lf 1794139) (lf 3162439) (lf 9298086838244058185752)) (node (node (lf 65424767508519) (lf 5369102374) (lf 65424767508519) (lf 65424767508519)) (lf 7047258149) (lf 95667175669776) (lf 7084387489496965791790))) (node (node (node (lf 82209907429036952849072136) (lf 9298276019115222040654) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96716463925156082222497824) (lf 114852675792889672658288700) (lf 136352327729216)) (node (node (lf 270363) (lf 107764957872166) (lf 270363) (lf 270363)) (lf 50033618231379) (lf 3424537) (lf 9298086833846011674640)) (node (node (lf 89464347826477860678582308) (lf 81366410887188) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 68725987057755) (lf 3178841) (lf 8855256896282189807644)) (node (node (lf 66524279136297) (lf 127550328799270) (lf 66524279136297) (lf 66524279136297)) (lf 7181262891) (lf 102264782405656) (lf 8855401021365870575662))) (node (node (node (lf 10182981046450943836164) (lf 9298239994716249522262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1630279) (lf 1007711) (lf 136353804124246)) (node (node (lf 8191210140627507527822) (lf 134148203995184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 6241820693) (lf 3326245) (lf 6715371531134182948888)) (node (node (lf 61026049810471) (lf 5369020452) (lf 61026049810471) (lf 61026049810471)) (lf 139103053766869) (lf 3228009) (lf 7895990182247599030312)) (node (node (lf 16711622825) (lf 1044942872669356074) (lf 16711622825) (lf 16711622825)) (lf 13577380161132323209264) (lf 123155772080156) (lf 9150539923744552026166))))))
set_option maxRecDepth 524288 in
private def p16563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ade1408919156d2b462b38570959f003c566c0c91597139c297453d8a7a09ca564c3e7008a1692563c0ef12712ace2608a7a94d712d45354a7f8162089c55944ef824a29fa268c4d109dd152e2b3854a8b0b16142014ac5894e089454c4ac385362b061f782b6957f010c1f485a4957b02c411180c8957708a4253800e9573041455a8a9d844e2a7255bc0430326017255ac36f094a0a02559c44f042d2ac625f83ae955b129c5564aaf89821032556c00f15571184554c5830a512a9e0728a988a7b13fc29e4aa588a20a6c1a34aa380560192550c04b05712a7e0b78064953b02c41b781090ae2138c01c80c89537064c0218a99801e29bc02e4a9787d20654541858d08052a562308a9389d216aa548c14100ad024604881d08b6316c41404a8f823a24e2546c0b906ad2a2e1738350950b0a1c161447980f2031a203c287058e12541934401880e11e42004a83820e29f6257800e94df134c2974a6d809a0622535c3870b1529a6258800e94cf12c40078a5b94d20a0252cc58708091636298858c8e47048c49c46c7824e24e22c5c11d075d15d614085750b15135602f84d508091af626884e48b67132c29c45b188c2160c2b8414d829a26622d7c11b04e116b607485788b4b017420184d589aa16322d1c3f1058d167e14383268a9f11342a7459d808a017a2cac3f3030d031608480c488930034224450b833a142a2c9c19b14cd0eb61258a6a87370e6c1d6458984a22a2a0efc1df0e4515de0ce86bc8adb092c53e454f872a29ba06ec4bf01b914ce0098a6084cf092c13343a582221b1a140c393074909d613a82808397093c0e5418384a2060a170c24b14b1098e125826284c3092c130425f8496097a141c275050509e613c82e085c709e41714347872a0d1a15bc399056d13b629984ec8a6314cc29844d58a661352074c57701d1139e2bb84e68a4b15dc2a744d38aee134a27fc52509fd145e2928516800f15b4003455b8ada156a2c3c5890b0d15362c4854c8b0716942d145678b4a159a279c5af09e513362d784cc8a9316bc2a445218b5e148228cc5af0a3115ee2c185928a3f160c28f45538b2a154a286c5950a1915862cf85608aa3167c2a843b98b3a0ee2262c59d098915562ce8554890b16c424245798b661212279c5ad09090ee62bc83b889e315ec1dc40e989e203a2277c4ef01d113b627980e889d713b407444cd89d603a2003c4cd000d13162628006862f0c5c13e4215849a085210bc24d042d0ae61cc82b885cb09e4172445584aa11521cec39d14b50ec61cd83b0873f0e7c542453f83f214fa532c4b114c9298e1ef8a8294bf0474531428584ea0a120c3c259030d0d461ce835085870e8416142c187420b02163c3a1058d073e12b81ce83a7095c0e9421f84aa087a10dc2550435086612a821886530e7c1944327873e0c9a192c39f0649073612b81cc83a3095c0e84321873e0c82191c39f064509ae129826a84db094c136426984a609a21acc39d06b10d561ce835486a70e741a94357873a0d5a1d5c39b07550ea61cd83a8875f0e6c1d7423f823608fa2ccc39f14bd029e12b80a689bf166426f47fb830a013401745038b32140a28dc5990a3509ee08f806884e709cc13d43ad87060eb20c5c259009a062a274c53309d1115622a821a8f1f0ccc195882e8e8f0ccc19587ac8dff0cdc199832b0e8d165e12b8091039907a62cc859683bf077c0f4870103b61bfa0f4c1e703c21e220efc1e903be079438e40db807a036a26ec273002a01f426e827a8e471c8c3fd81e303b21e3a3fdc79d03ba1fea391c7230e12075c39a47cf832e1f3a29fc253024208e4136450b8086093c1f484ad05b629b4202853f0a152a2e0218182843b095410e4a8984aa115410e4119823200f40334a8784a6046c13443b1897e0ec2542c09306492a0e019816c8a7715b429d44db8ada136a26ec53d0a4a1372162c39b009e0b12540c4c3025209ba0c0c3e904a2065c0218180847f08fc53fc4b704dd29f6253826294f704941374a7980fa069c03584d694e7049c539450f898629e2035c59d0a1d019603580ef00c91af60c8819b0d7929e61cd81290761072612781c894cb092c5324a67849612b45338a6d0a4e29de2d7850a818b0e4c1d280c514eb15c4271c5a509c502b604980ac94e701340344a71932e26fc0a0893284e3094c138443d887a0f72537c0b3068d29b61f48135030529ae1c9811514ca0e94534c52f0aeb15dc2ba4a67849e075c532c11504cd298e1cd838507590376094827081b7036c07580dc82630efc09842858796007c14244cf823e02b2224c141004b04bc01284f70b3e133a222c44909121112053c42f012a0742051c0a7014603fa205c40b08121272530c3c30265297e21780950649297627d84d98b0613620c5c3f30315296e229835492730e6c1d8491d84b20fd40c5418984b206222bec3a1058914fe2d78584898f131c29f4559800624722a3c5890a8d14162ce85048997132c2ac44c9899215f248ec209082206a2289c4cb0a2515062648540830b09640c245018b3a140248dc5110a0f165428349198ae613462c484d084df094c13746c78086064c02f42658a4216bc2d0400f84960992005c195033e1b1a004c00b001e00240068938801f002c48e80111231002e005800f0026246a52cc11504c5) (q (ReplayFast.packedGroup 6 0x10dc3ff465584aa095c12986548ebb104438fc1a700d6163c590470f82222b12331c25504ae094c18986558fea1c7c3f781b1010222e4111875c8a7b225c03b81d502de06ca023c2f5008d04c629e813087a30fec1e84581841200021e3c3c707a115ee0cb819f0e1d106600b841889d7146c275451f84860f8a06bc01701ad14360cf81970f8d13ee237842289f30c0c450444186260baa20cc53d025d05561dd81548637132c2a24315801a04c2187c58109fe04b2183c399009603a20d0c06f16390556208844081f7156c27e4007800e13f2024c3d5087d000e24980f70092229400188e901f6237c47282a311c609f414f831106a903ee00188e905562392001c8ad01f6237c1e28017026613d42aa88e50092229400182ad05422264471829f02de0cfc1a488db11a6239c12e88d7035e23bc46a8b2305ee01d417240fb80920c5c45240d78a7a04ca05fc3c704e9026e1a4829e80932cac58f809b09ea01ac27d857b115a004c27e84db00fe01f405f80d7009223ba06bc003020e2c8c20d84190452129c0f382630a56146c46a8af9034d01264568013163e0124474809b09fa136c03e807f09ea01ac001825508de027c46b81ad11b62354111822903522044209830b11cd02fe4568013163e026c27e84db00fa0f141df88df11d60a4448d409b915a004c09983c5077e237c475829101f50126456809b11de14cc4568b1f0026012427e409b963e22b400980bf111a03ec27e84db00fe01f4060809b01ad03ee44688ad16322c4a06bc8db035a235a05fc8ad002602fc46f83c501ae13f409940d7915a2c7c009804989b6012403f40bf86b603ec24680f1092e09f4210830f075e239c1928049163e22b4009807f09ae155414688e111ca0c6c1d182e306c621ea023c09f00f9000e00188db02de068446f8047017e0c5418388ee817f068459440479132000c46d88ad008e23ac1df8155002604cc27e84db163e01dc07880f704a623a406b80bf00fe090c1b88768888310cc1828418860f2c8c456804711d60efc0aa8013026613ec2bd82ef086610620d0c8990006236c1208307008e23ac45688d302a6090c1df8155002604cc27c850d0072068421ac3f907c50c1e02388eb115a234c0a9800311b60efc0aa8013026613f426d8b1f04a601fc3aa830702ca06b44774003800623520f5c0771605055602388eb114a05540d788ef086607ac452815503fe23540d588db04aa094c21a880c83d722940aa88d50356236c12a825303d610d43c841eb808e23ac58d88ac82ab0554456804711d6235c0ab825504a607ac3c8415582aa23540d888db086b082446841eb808e05920aac8ad008e23ac46b8157091a125c12988ef088210d40b2879c808f07ac58f88ad002601dc1298047076e0f141e188df11de2cb428f807f09ae13642aa84fb16262c9c0aa8765084219520aac8ad01e203dc06c81ad02aa235a32ac8e9091a03c412987650ed20c3c1d788e70ece0d7c172451f915a011c1e188ef078a237c0f58049164e23a2024c0bf018222640b788da808f22b40f58013026613f428f88ef164a2cb426d8b1f115a004c44482550492095c12c825300fa01fc08180491056201c3e387f50caa1074058808b1052011c57c404989b622b40098b1f00fe01f4081888904aa092412b825904a6107c210883f0cc6203c3fe87d115f202c404580478a3a03a40248047000d2c965928b2d83d62cae1778303165309f446f415582aa0a444464b258a3e23bc45681eb002604cc27e84db163e01fc59288ad026613f429d8b2704e6237a593c31504f92c961bb88e89647104446a4b1f80de235228fc8ad03d6004c09984fb0af613f426d851f11aa01bc2088305115a004c12b8253083201f42188097040a058448dc09d1119147e20a81eb00ee06da0f5c8a5163e246c46a81b111de104445683c30356235c09984fb0af6147c591841905de0904469814f03d6025c0434b23923606c447781ab086e235a48dc91b11a92c8621b8418963f22b40068017163e223248dc8db0007095412988d104121902000c001000605b448d81a8963f0a4446f4b1d80fa29740984b1b82a6234a58cc15111a52c5e126844f09e52a662578111033e2a6258ac44f08c12c4e009812a962300e408280c8961f03bc2be4ac180962b02586c12104d12c2e25d8442961329bc1334a898162113c10a423384662a22137c23b04dd2c1e1b780c8960b0ddc5714b03882a06e2580c36f15c52bfe0fd84bd04e12b8e1138ae295fb08d45594afb884e078421d42178212085a57cc1e10116109c0e54af785ce0c8257ac23504dd2bce0fb848b04e108e611c84ee95e304741c283aa95df02dc10e4aed805601a2534c11514d12a8e1f08a6b15da00f45514aed95da1bc416a86f495db0b5c16c8884830304440c084af14ee149c1334217816211441b082170a46032248cc105094600e455f458589e6161202ec91900b92b26256811315912bae173832494bf061407c81d28987130c52f4ae9889a1182573c54d0ae5023604680e88b6312942d84ae595260322291c4e70a452b8e058844f152a0322570ca9308bd024e049859e83a30934266808903a12b7e07a835695bb014448e4ab1823a2ac256dc11d07612b6607a806895af049c1d84a67822a299a56ac127096a24e2569c2870525) (ReplayFast.packedGroup 6 0x1a6e36a86f48af71f142bd869b032a1a5a3eec1970f951f1639986a703261c5a3a8c6c3032a1b4236ac00b0da91d3e250883a84f700ac13d4067824e013c033471383a2149a24dc68f0cbe065431644998956098a13dc48b04f62a7c53d427b8936124424c849504f6102c0b3427b87ee2264093806904f612542cf871288eb108423a47138e261d443ee874f065a1d223a8c713110a1f143a847138fc21f743a7832d0e5a065438947dd86720cc43ee47e1910a1d4419787e0916b013c161482f822a042408786f88ea31d4439a81950e311d3e3a78731032a1c52034c0ed00d11f863f0819510651f7641787dc84f707f413d47918f220b54165881a9163012c2884885910a20e40ca87e6905f21e40ca882e8f1f0b5c16486b4899f1e3c412427b84f603e426748af81d62b62456c0f5043d223619c888c914b073c31947ff879a1ffa43dc0ed10f509961328b14914302240e94899809e2bb244bc1f704d5223619b882491130cb43cb488786d6144243ec0ed06490aa606380c3055e0aa4560406981f201a243dc0f900cd21b60ff841f1615110e0ff841d088521ae1438320907f00ac539482b816e08ca414cacd04c509c60fb8270903b048c1d8481383fa2046016816a901f00a4032458f85da0c822a5c5790a96163a406ca93018d200e16485109003054c09e892882bb05744d6813d13bd05760a9814912fd051e0ae814702a2260a1c0c381151903760fb80dc825304a41d84095812a074a3ffc02102cd1ec619787b08ffb07bc0b247f581e6074a0e4c08b03911fce2588a5b05c11fbe1bd83568fdb07dc09247d1809e09ea3e3c10701bf08a42b640cd81662b9457440cb8196037c06647c5865e21f23e0c02903bd1efe0ad814513051ede3d282c90f651e4e38387b706621eba3a1c7430ea221b419a88848f2320dc164881c8ed31cd441c833510511d9648f814912451d0e3b2874f06661d0a3b2c339066e21aa3b1c48b092a111a3b0c4a10ae7109c04585ac824b0494138404d809a06121fec5730b0e0ff228bc2210a2d0ef60cb8abe82630ef409841a1802606823aec2d315911d660848b068e4f0b6448c4663895e2a5a32ac11115350c1e12883068303067c0c0458f80962b0a2bcc0b5154915761138a888ab7041c55d439b82122ad2056c1230159094e25a839a81bb094c06e42e189620b8229fc31305d914f602785a28a6f12dc29f4517956600f4137c26f0a2e194411186048a2f089411485f484df190433082270bed01661668045022215b453780588237046c13741c9884e072228ac37d156114461408ae70571141e08e83aa89f3041c088810d0d2913c633f832f0d150eb625883ac89b3011416983e7057112ce259843e84ab12f412a44d7824e019a24bc109018d124e0838abc891b10440d3444985961e8a023c071008d04c600b813087a30efc0a983d0868b00642244343868a0d0c2d6445b9552117220dc5610a6d0f061338a590a590d062528464862b0ddc16c8039020a128c114819f154e2b3a172c4570176087212cc229044e1c9212ac121040609c20d4c433067505b60ac83148267004c104806f02da1424282851309ea06a41db813284930bbc06041a5820e2b3a07bc07508260b92069c3070af103061e280d6812f099c03fc5310b3501ce45d889701a603dc45a807f114222bc45b81af119a0c0420883c11172124c12a848d041203040398075118a0d0420d858f00d6069404b80d5010a11d440840979172082445b81af110e124c12a848d01e2025c18688c908ea0ebc3b1836d1025025e001825504b2094c3e08807010e1d840ba817d020e025c100824886830954129845b1192035418687610452201a060c209082206a428a851100d6156c283858f0836116c4648a63117e0a7c19f834905ca231203fc8b9116a01dc0dc80c1017a0054037830300fe135c26c806b0a7222bc10481a9076e09ca12bc1a90a2e13c2060c3030181092600182550492094c0e0813501d214bc1a081fd0e4a095c393434184aa094c3c8879304af12ac13340c19172000c12a8259115e082412b8413118a22c40ba87c10eb20c2c06088c884af22e403788af041200540d485150a22145c26d850704ae01fc53188c5018222fc04d88c884af22e42ae82e504ae0cfc237829f11920d0445f42578006095412c8253115e22c410481750f8a1d6411487be81ef05bc44b40d381a6125c45a80030376095412b8253117203dc4574497892e06c427c44978602233207bc8b1041209743f640d3916a000c0dd8897092603dc06983b70782233424b853d0e3e22843318655118a0c6403a88c906aa069c14f8515117e156c1a082e48e3f01bc00a8a788a7b22bc00181bb04aa095c12981e70a7a1fb224bc8af092e14f6104816f1171125e12a82570fe6107c3f740d3916a000c0dd889704aa095c129853d11421d7404b84970fea1fbc0f387ff01a606c420e88b9044a2002069c1d5036a034c0434497916a14f4450800303761d94466871f118a125c461471f8822000c0dd80750e3d1d963b488c28ebb228400181bb0eba01d446288c30cc61d9424bc8cd03aa12340788257092e0c3446483af088610dc1d188028ebb228400181bb11861d7446687690ca91d7600181bb0eb91da618c82ab11911d960ea848d04ae125c32a88cd0886))) (q (q (ReplayFast.packedGroup 6 0x1ad622482cb0d6a1bbc3d347018ea61d5c0ca87548d47056c0a489cc8aeb15d435146f98f0a06543ce46f7832e1c9a355c0d50d551ab608586ac8deb114c3f741c983c20722379c3ef15411bbe25d86c68703114c1c04343872a0d0a357c9c3027e26622f2c14313710ac615882ab12a113c62f284f10bd517962f285e7066219ea2f2c339065a179207fc15d0d5d029605280fe8dc71ed43d683310e091b6e1508a148dab0cd42f446d18922125419480f306a91b3e3528a1a88931edc16a84488d5f265c5118143137d1a964c9814313750ffe1ff86988aeb1a940c6819b0fc9100e256857508051aa635786a88d471a8c3cc46cd8e0e1c040ca86fc8d971e243bd81950f191b263648709065a1c0a364c3390f610fde1fb869887fb12b41fe82808b1b08244cd43ff8b1a0ffa361c3f714f91b0608a81090ea90fde2c683f68d5f051c40087648c2306440cd8620823f1764308832f0c2902a608f80a88d570c3404346a9829a24d43548920829b1aac0a689728d5705640a089c28d5305640a189248d4b20dc0c887ca8d471ecc0ca87808d3f107425944cf899e20e227cc769111a13e234ec115021a179a34cc4af04cd13e627c873084f7013413d43f7895e100a13dc3e104f6009c3e883f684f709ec122c245088700f40b8427b89161254221848b0fda09ec1fb8899024e196c286c65f0672178213dc27b005622bc1fb823311320404093850d02c60f341f281d50d322994296858707fe1a3c19c85e88d3317fc325868904461022286c02b02cd13e6199872a88eb079c0ed85dc87ff12bc1ff4409895e0ffc2c68a7c854f113c058824c84b300d40b8424d901a11820e8c1ef0056058a09ccaeb071503361538a3080b301640fe87e080b31b3402c83e108e90166066805908ea0fc4360848b092a1f3c35186d5049a0e64022850d020a1b3c09c8259089e02c427c81ef03a2102227cc6a3089e143425083e509f1143637c81930ded13e62048b17084e1c2c38e44098d461284286424d8e22064c39441398e4a064c38640cd80b209ec2dc405989161f3c02c80cd0bee064c2f840cd84f616ec02cc24d0dde04e423a86c109f2016420483f10ca605c411684a10206033434ac039160903362508103066e00e41bb82cd100e256c0668379101114361bb85a108c11026110817080b30fc40f381930452188c2048167004200e402c44f98cc2064c317424d84f6171413d84750dde13e4286810303ce15b42938695045a093234ac6c102e1143611485c489f309ec2ea424d8b7e170c204850d0ffa170209cc48b0f9e093200fc01f0271093627c86990e3213e434c869508ea0fc43fc86ef0e9e1b0436783e5092a042c34e880b0ece206c12682270162113c1cc85730dea07bc0e884e1107a2c4234ec10b0ff2092c0f381930eb61f0c3ea822901620e642b6852f0a4e03a404587bd03de074234cc6c108ea1bbc27c86cf07e212a441786990d461a740c987290df21c941688ab88d3b1bdc386871106de2a7416882808d330ce4377469786ee033234ac83b03261fa227cc6ef08ea0fc413d83e5092a1b8c34a86d10d4a1b0c37986af0d961b6c27c81e70d561b240588399009615b40f787128d2b1b8c377847507e209ec1f28495105e0ce434a86970d521a741b7804b065a0ccc350869f05921a643e2827f15ed1b8e36086cf845a05c2366c6c10d7f09040b8447986ea11e228cc37709ce02c41138b108a1b14642908af902ea29fa23ac51f08e909961328a7e88eb09ec3678a810af6002c35f850d15020cdc1f184750fb5143654083370a1a11d41f146bf8d7e09ec3678a810af6002c19b83e308ea1b8a35fc27b0d9e2a042bd800b066e0f8c23a86bf0d991b3e13d848b0f9e1f22360c6cf0d82204a367c48b10222a3c36746a38e36064c39b46998d521a5c34e86a30d320d8c2a546cf8916204408d87e704f61b3c39887150d491bc644285ce8d9f1b043fe827b0fce122c408811b0de21b3c1f886c109220f940b783e115de05940ea86c9110b196c0c986288d931d3c36886db0de61b24365810d0732109c1128b170a4e12623a7c4ab0e9d1fe602280430fa91bd63fc81930f791bc637a86f0907b0ddc41d46ab844a08a435546cf8fce09ec245881102361b3a418c50d0fb71f6c41344758922122c1c184748d5b043408186ac8fb7064c3ed47eb8fd61b32408c27b007d1fae37186bf832a1afa3f3c48b0f9e1b043f588110fcd1fae0fe87e78fd61f9c19c85db032617823f5c6c102ca07f43f3827b067216e23f3c48b0f9e1bbe377827b0ba51b0624586c10f9f08d444b46c18d821f3c3f0c02d02c51f7e56584988f9f09ec3e783d907c629ac01f47dd848206d23e7c27b07b21f26005857b06721a6a385c1930e151f1625285108ea30e14558473581d60eba377c65f032618b2373c5d1032a1712367ca8f0d351b061ec81f70d8209ec245849500160fdc49c83a901da048c2cf857b07c60e0c36783310ddd1b3e19b83310dc11b060fb840907ee09ec24a800b0d360cb419c857b01261bbc36786c08d371a6c37346ef8dde065c0c988308d371a6c0cf87dc8ddf1f240cf87de8dcf1d4437746cf8d9e065437347198e621c560c987148deb1f9c0c988388dab1cd40c987188d3720dc0c987e480171a6c005883d03261faa005c00b0f9d) (ReplayFast.packedGroup 6 0xe5c0b6809d10ee0a0c43a84bb04e90a0e1cb839502da027443b8005082e2184126c397072a21dc13a84bf10e6143c41682d90dca2bc4093874f05060eaa0d4c709085621f204ec16d0a1e0564002847f07320e54071847b03520c941cf832101da0eac384835b013a0e1412688190ede1cec42b885903ce08a45558262849b06a40ac886a813b0a1c04e41a982b2122449c80ed0646048c1d4835b151e1b1c215816d0a1e0a1c1cc839501ce038c23d88190ede1b6439d885710b2079c1148b111596098a0b6c159000a094c25a86c7127203b4091824d02da0c94215828707320e540d4424d872a0e5c37282d907c221ca0acc395072e056412682a310ee094c17442a382b2143c1cb8395049a20b400a80050906038c13a84bb097e21d4439841710c22bc43bb822905460d6c1d58409024e067c37242a3872e09341ca800502b209d425d8875082e218425f88730a1e20b414183ab024e1b940cf88fc85070e5c1ca8af10eee08a425f88730732212c23f80e3074e0b643728aad033622643d542758a1e0e5c1ca882d08fe11ec1d486c7151e0d6c372877704522a540738b1084a712d4395424d873200140ac824d050e0e54334424d8a1e0e641ca816d15e209341d583b10e1224e412983090912122c1498295064e0f7407c802b058e20643b786d910aa0c5442c424d95e2143c1cc839501ce038c07680ef024e048c19386b3091212541d4872b058e0d6c42c881910ae1cec3b786d90452079c3ef8b1082db0e641ca816d01da03bc09183270d66125416381a99086215c19b873a82db1c2449c8489091612d41938725013b0e641ca809d108505661c983950d05055616082c309222b7a067c399072e033a07dc4b501f5046637082d910c502761cc8395013903ee1bd87350de9035e1f8857c81ab0b6443c40cf9082213c20b8850817f1bac20b86e88147013c08c409d90ae105c42c4015802a09f400282ef017e0d6c18480d503520a34051809c817f001417780d7051a06a42af8561098e033c2c880bf0622229c0aa890081af0bbc00284330352157c07d80cf02b205b414380d682db05b414e835106a6123c079832481f7001421983cd01f60a5a0b6c399072e0e4c42786b1109905661cc8395053e09e41d4848b09761d5442b40fb87320e5406b828705ce19a206bc397072619ec358867e81ab0564067c4c70aaa02fc02a890881470bbc2af85650aaa13fc02a80a3061205b446540a382da231a04ec2ef112206a4184855f019e223a038c0790499018e1e68296802b03ec00282ad055601c41dd82a101460054180806301ae232a031c09b01ae231a00ac3bb07320e4c17b806300aa005c00a8557119622cc451855101aa0fec13a803e80e30a84051889d00e2226c17b80550aae15840d4407187760f341a48301013a01c400a830d1129028e1dd80a3118103ee00283bb117a23e41fd80fa84f30e641ca8397072621c4143885284eb014c16e424989721ca20d4c397072606a20acc3970726157c0d440fb82a604b427b84c908660f4a067c55500a9028e00b809d872e0e4c180843304e6106c19d407187320e541cb884315a62182031c2f704e616cc02ac395072e103c13c401b80c600fa002c00511560e541cb801b120e005415582a1122a243c04d891300e20be417184cb0a7209cc1e288ce8037001445580550522224c1cc8397072609f414582ef013a243419e801b0abe131c1414055819e224c00288ab00aa244c1cb8393013a0bd419e80a30aaa157a02ac0cf1126245c00288ab072e0e4c02a8159113e09f41778309122a0274151833d121e158c14f855305ce03ea0acc2a5055e243c04d8914819f245c00288ab04fa0a34067890d122602fc1848543122a154c15782a3113e243c14f82e700aa03ee1cc839707260b74029803f0a0e19ea067c28d121a0bd405f831b014502fe1cc8397017d028e1ca839700e20b8a02ac3fb11fd003625f83a8800b00344878005119d003602a89070546033a002c249113e015448383970726028c13e829d05de0c44146828b050e244c4498917000a2bc433d4005877e05641ca8397001a00140b680fb05c5092602a8907055e033e18b89148147243402a8907072e0e4c12480a301aa033c13e829f06220d54578848f064219ea124c399072a0e5c1db83b304ea09f42a282ef0622132c13c891281470154483803f00a60e641c980a311260a4448b88ff07f6054c16e83c70aa615fa051c01b001a054447f4055919e028c449805511e1028e05182ad113d028e467888b07220aac1508915121e035414f829d069a00fc02780a30492021a02ac8ff078a01541a24025896e09aa006c00d007e014c012475b895a0a023abc1150fe51d5658783aa8ea7048c1d54523816229fc2918b108e9f0ddc1b187768e6f0f6455745af897a07ec2d7471b82221c6a398c111008a12bc1f382d309a91cae1c183a88e5310ac21f4727850e167c392c0f9058d1c76088802303321c6e584805e8d6710ac19346b189760ea2357c6b10f061ae40c9879a8bcb20c43f541578bca1abc0ab814b12e51ac6359819f032a1ac2359c77d032e1aca38cc13d029e273a38ac1110d851c4e088800e80f7297403d471185a62a622f2ca130bca2642386c13513751c2e0918709897624e2381c3d709721032003c0070255)) (q (ReplayFast.packedGroup 6 0x16643b7839f00e2015205fc46f0009025e08e876f024e1b641ad82290072025a055c399002a0e5404e850f1032001420a847f01c611ec1d587530a0e0ea4093873b0ede12ec25f84b50db2215c42a8859033e079c114845b04cd014604e80cf0a1e0054002841508fe0e6407380e308f60e5c0558123023a02fc33386710bf2178c32982e700a21992067c4b506f60ea205fc0ab023a048c075850f082a02fc0678379084606a4420881710a21ce4028876c819f0d5424383a8817f0dec1ce40ab92720eac384846b06f2108a04ec0150545025e572845e802b005405f839705860a1400a40938846001202ac22900a901c603881e703b61c82038c72f03c21fda02ac45f1552126200ac09700aa01c400a83930cea0b9c0494055813a025c0388015000a0e541c9805510d102761ca807107261a0c04b809d050e055204ec09700e200541c980ab01ea0af404e848f052e0d52055c09700e200541c98287058e0a5c368409785c601c61d48071012e0de4129824c812f0e5c00a867300e324e407680ef080d01561858092802b015400a8071012e0e541cb833712720ea4091837b0e89025e00282ef00aa10c4211407f840604841364071872600541cb867a80ab00541718015000a105423f839501ce038c23d83970e46143c1d48a8f0d8e01c402a8275083a21da02ac35b0e460054002841508fe039c23d839706f601fc02a86fb0e5a1a841148ae11621015600a800508fe039c071847b072e01542fd407f872e1a0202ac41500aa08a432b407190ea1d2c419877906f62204028c22900a9005600a80ef01f201c40288939072a0e4c441842b0b3d0146038801500a2013c07c80ef05de001420a8481072a038c23d8393086201fc37687e3050e0cdc0b6874d019e14fc21183cd015614dc0ea88350876064c04b40cf84fa0a4a03fcac7002901c600a80ef12720054038809d019e10ac2178051009e0bbc00284150902038c23d83930d16108c31c80d504fa14dc149865b0de20f340ed826700fe10ea06ac68b066e179a067c48f063e056204ec0fd01f20e4424e828706520d3c1604071802a03e424a82bf064d01561ba8ae108f1005600a807100a9024e143816c80e3125417782870b1d005600a8055850e0b1a00ac3f1092a0bbc04a827d019e0fd41f88495000a0e4c34486290c720b6414380930526173c14a85e7005610f430a81dd026a2362002c005013a01540388015127203bc06a80f105ea2a12078c055002a02741d483790d8e172406a8055002a24e4077809d07520de41bd835b151e01c428782d9049209e407881e510dd09e60f2882684931dd40f2c2870b4503c623f80e708f603c206ac055013a00541d4837906f60d6c54786c70a1e11fc1cc80e708f6035440a88490ed61b5c078c229152a2c4206ac0d5000a027402a801507520dec1cc80f10cde105c33840f180aa005449c80f1013a0ea40388391085606a4124834b0815035602a8015013a033e1d480ad86f60f8a00ac07100aa027400a80050732122424384bf019e035405687530a0e0eac07580ed024e0d5c19381e505060a2c04382e883cb211416c86d6815b027402a80710912035406784b5097e12ec287801509060e64071837d015a20544248847108a1dac0f282d904521e8436b8409107e06543e940ad8732001402a84bb096a033c04e84bf05ee0b64162837d0a1e005416e882110be07943d4802b0159079624180e303ca09e216ec399000a015425d84b5019e027425f82f705b20b141be850f002a120c071841705ba207c3b8883f04521ad40cd840885ef217420b885a815b033c02a84b5097601c42878015000a120c1cc80e305b20b1441f82dd1042217c3ec80ad032a0ffa056c1d503ce02b439f42dd89060e640718417103e1f5c3b8819504521022162c6df082e1b7206ac37915d603b41d540cf80e202fe24584890e4d01c602a828500aa143c04e847f0732039c071847b072e0ea4547893906b60dec1bc8123017e210440b88510eda1ce41148070817f015404e83a906f21b1c05f8397019e219437082d910c60fc41ea840c819f015449c80ef013a0ea41bd800505ba0a0c2be83f107c502fe02a809d000a0e641cb80cf01aa105c05f83a912720dec077885105ea15f205fc00501aa105c0678055013a0e641cb84bf096a214405f82c505eb0b7414140d580aa027406a837904a60ea4179c4bf07c5035604e805501aa0a1625f8119896a0f8a06ac3970a1e208c07380e308f60ea43638a8f12720d6c1bd86e10ee6048c43380390e8208a40f38828819f10c402a809d000a0e5c24583a90d8e0dec1bc80cf07e2046405fc431082e02fc16c887e80ab0e5c1c982a3050a0a8c002809d00aa0bcc14180d485e70a8c1cb8393050a0bd417982a285eb0bd404e4055813a0b7402a82f5872e0e4c33d829785ce19d202ac2a3002a0b740028055052e0a2c179c16d05c70e5c161c3930cf50a5e1cb8393052e0a16143867a80ab0e5c14682911216244402a85570a820a1447640d5858222d4161849505c603e42cf82a307e20e5c1c980d485d30c1445442e38726173a16ec2ef04f90a8e1cc83930cd50a0e18082fd05e624141a4890284f3066c1ff415981ea0aec1ac409d87320e541cb839302b20274438885304f205b6191832101f21254163409d872a) (ReplayFast.packedGroup 6 0xa3c09780d7155e04c40c9888882630cb43bf412f8952044c1f0827f050e1e3c30786070c3601141f788868233207430a40f78f6a165435d82d702261e140c9804307c21e743dd8aaf094a0dac1f283f10a221e9a068c60d0b7a064c30340a583f22c3200dc01b0a1e005c30a80170c320294014801701830ce42ec40a5803601ac017401b8036005c053401b809a0fe400b86af0df200a436680a507f2005c35780290df2081400d40a78c1a067c2de40a5812a0cc404d40a383e200ba005c00b0af60cdc2f2409f8dde0cbc2ba409b8f5e1dfc0ca8796812f1b24371407388560a2200bc28d051e005c0608303060201cc04b815b02a602444af81af1309025e039898312ca27940d7805880e705140a4813d012225840d789b080d707e40534017851e0a34060815d05560a8404b806b078a005c0a9813d04e6278c29a809b053e15544f0833f01ee272a035c28f02ba0a3406082a1012e027c15d82ab055a04ec0358073053e02944c1898102b60fec1a6809102de25d44b882e512f20824322864d01460dfc28b803e814b0a3c0ae828d01820a8404b806b053e027c15d891d029226340ba816f05ca269c2c6861e81470e8405180d1014a00ba060c0c112f605244d440c182a604f44ec409f82ba0a8414e8097812e054c09e89dc812f26ac0a4897c80d70574156893b0292250a023c57700d6011a03ac65d033a171200dc28f00ea024400d406b831e063436940478d8a06643e6401b808e01ac03a801b005200b404b86b9013e1abc053c2351619027e0c3848b07ea1e9404f87230f65027e19982d10492268204bc06b00ea006c014802d051a0a3c04b8a3913460924155811905e228fc04d8a3c812f0f8440e80a7013e0ab404b893e813f268409882fb013e02aa053c16f007e02040d9409782620ccc3a386b7050e0b343d1401b814e006c03a806b008e0a3c218874305de030404b842107c5046651c82a11465029e1478165051e006c03a806b005e062c04880a712ee26240ba86fd06721e02053c017078a04bc27e853b04e60cdc1998704813f0bbc51b82f107120d2451a409180b225dc0a489a280b3054c38c401b851e10c400d8ad7097e103402c802e803701d403580470122006c19b832b05e20c0c17d8749050e1cf404f850f0e660b34353802b0d8e1c1c245818d14da1c5a04fca37146a1aac4b4401b80d601d4048809f0a0e006c1d5409f808e01ac03a867706f203044d082a1053e267a04bc9a308662692048c28f056202441568a37147210cc0f28a3a812325544a9843303ca255a03ac06b008e0a3c03a814f049a024404b833702ca1c1a04bc02d0c2d024603a806b049a0a3c0b2809080b30fcc02c4091851e027c0a78097014e035c2068489097e024437f409f846a035204bc43103be2074199879903b61e2a03ac439051e266c035828f00ea025c4b0806f0606027c26e83b70e3e06ec4c14097886e26c40d889a680eb011c147843104ba05944c18145037601d405381cf0b2e1e4c03ec489092a103203ac22102321e22035c28d051e025c4d4828f012e0a345178437149601ac52081b1145225ac037809f0026053c21b8a4b08622c4c27e84db00fa0bbc17f84fb149101ae146828f012e28bc0a784371496011c2188221145206cc0358a470626059421183e10c2d01ae0a7841300ea080c27a806b034e06ec4ec4203825604b41da858113fd025e1468439145a0a3c4e686a30792267404b830f07a10466012826b04d22a1c24384c101d61d7c10e87f1044e2012023c28d051e011c08c8a45087228b208cc047086204641e78433087228ec4d0813105de0bec211846f146d0466023828f086228e421b8a51135a093417782fb09f6293a023c28d051e0fec02389a3145e046451f82a11466026c51e82f10181046617d80c0808f0a3c1fd828d040610dc52583f90862011c1778333084611a42378471075209ac520825d0f220a1c2674047851a0a3c1fd82031352053c21b8a4b0862011c52483a3051a0a3c1fd8a49086e292c1fc8119055e25640b783e3004a2904210825d104904661fc81190751011e237842306160c64523896b0026011c52e8b12840710dc1fd83f9051e10c4101824d13620aac1f1846f135d09360a78249878a1062101c2ef05e20c0c17d820314aa295c150809b1499080e211846f08e225bc211802508d211bc1d48a4314a6097422082870f21079623783e281af0fc4144404f809e035a092c2d502490256217809483c3022c27581c883bb088c54141a98162089c064407f897a01fa09bc06b082201bc1dc84c5026e12320b6c1030ec1056601a875882ab128c2d240e7833e0b4c36140e18536114405a857901ce15a4070854d056d04961b684028243089458a406193d2280c1048a0c80b7016c070806081fb093c04584ec81e3011438840e785022b441a340e383f609aa06ac4c104d5033e1138b14819b130409240bf83f610742224055831a0152055c0ab129a2544150894e815702ac51682a5145502ae15680cc813b108c0da4097878a0efc517409385e20c044ae407195ae0f8a02ac1d7026a26e2028c2d50eb5005605c811d06fa0362002c09d0a1e0054002841508fe0e641ca80e701c611ec1cb80511096206405580bf10b2025c49c87090912215c049835b0a1e206420a8af10616)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec38d80d68203009c026813b00d62b7433586890b9e06740708a71132e26fc07f80210ff6050c1ee82550e62196a07bc65b0bc20cbc32b40d780d6009c56e85c50ca6196c25681130402035c32f407b80d6009c56e85cf0b8e01ec2e240e180d6009c56e80f701c2173a07bc06b004e2b7416d82d30cd503c62ff82230c95039e2e285c3044616ea070c2cf0b8d037e10c821b01ea12440c440db81b617e42fb811101cd036e01c810501b60f9c02280f102aa198206dc671062a194a06cc2250e25031e16582d90b8d02b60f1871c80d7009c0c2818701de122c2ca83af00d60e0c1f1406b804e16540c3848b030a03bc1d780ad004e01342ca818709160614077806b075e00fc1c6847302e101ae245858b070e0f8a013c06b0c42031c2f88107004e036c31784a7045205c402c80350c4e02ec582861e80cf2074017405982e200d434b4027844201ac31080c70be2041c12580d901be009c31482430c5e129c116861f016205bc06784d700ce21ec2d085ab0082188c29085310732157413184cd03aa06f40e6861c804f009c121862e804f037c06c8221018e17c40358621045a187c2278027006a124c27184e90a5203840ea82e0804f009c0358621018e17c40838aad00b20b2403286230056005c29e40df81b201ac31080c70be2041c2df803901b618bc253822d15c6187a06dc3e1004d036606385f1004e0ddc06c40c7804e036c31480c706b62ac206dc0c7004e0dac06cc3e10c5d031e120805b0c3e009c0358621088616fc0888adb0c5212c416b82810ae2160c1f081210c5d030e2278aac804f031c06185f1023a030c2f88027018e091c0dc80810bb6021419a86248187031c0ae861f004e01ac310862b095e041c0588223048606e40da807703aa098c29784e70185031e317806b0c42036c2f88229020e009c06380df0a5e139c06c81b900ee040430f80bb0c4e0d9c07b410180d6188411481070162030e12c80c281b318bc06d85f1018e18ac116861f00d6188408380df089e14a42c18229095e0ddc23040c781b617c4317802700d618840ea81b5036e031c2ed81e703b2036431640c7845a187c058807703aa01ac3108229020e020c2cb86250c3a0dd40ed80c70c5a13a4070870b0c51036e01380db03aa1f7206dc62f00b6187c227806b0c420894013862b095e09040dc8081010a176c312810d0ada14a42c1837108c10366071861c804f009c1f1405b84620362013c24300b617c431580db020201ac31080270c0e18442378469024e0ebc314412785aa048e1b68a66804f016c2f884550c3e02c431580db00d6188425781230b7e05c401a8127004e176a093c06b0c42041c0c580c309c614a413181e7083a18b2013c02703fa058a091c13b0be2115430f80b100d6188408380db095e014c0cf87130a5e14b42738587007e00e416c8b111282252c061837303160684200405b8c56036c0358621095e091c12285bf033e1c4c297852d09a6161c091806b0c42067c0b8803505b210043ff805a824701ac310862b0b7e067c25787130a5a161c30386a505b2100206dc41500d61884257822108aa187c11185f1083a10843168625066e176c04081b303aa07c40fe861d0c0e109c30883cf0876166c298869914ca044431485bf070e036a08eca6b0c5104060808629083a108431683330c49040607582330c3e040403586210c56048c08e81270bb617c42df80b10446067c0ee852f09ce062c01c80c2831701e40c5406b835217c403585db0b5e18b419b83390c4a130c31441a9846a02f40d3c1570291062e210862482d70214211415784722acc1f140e186de12942d58229019e187c05d862701c2105411681b4817702ec0ab415d845e11520adc4b103321c6a06dc24701b50516232847708c501ee08a82cf07ce0512009c533002601ea0abc457043d054e08381050b89053e1b78460829300fc0b84047808e1aba0a2c4af078104e6015816a82630b6c1de40498972012207ec10b01f9034e1f780d281cf0f9c073412f83d22bea08fc08303f206ca04dc3e9032a026a08cc29b0a9d045e0a0813d125903de08380b3018d038622684a708bd036605b8218803f0f2c00f401b8036055a06bc04505a60f9c0ce83cf09a9030621284f2817f00e40d440a786ba038204fc1170102036204dc2d5080502462368467093901ce09c838e80b30dbc08485b0803701643df8090802f09fc1478017003601cc25c840d092a0fcc1f88763087e0f8404d86ef03f606b4303861b0c1e05c430a84a506d603dc01e86c0813701cc00b801b051e12e420683f301a2095401740738036005c147809b00e6027c35780290dde1a7c215811e813f026c00d828f017d01ce00d809b051e2b7403984b308e2027c12a84ef005d027e00b809e8137005c060809b013f013405386168137005c06086af013600f435f409b8182006c00b86af0dde15d406b84a500521b34087827f0e020dbc04d879b0efa0fa404f8797050e1e5416788b08137005c35780290d9a006c04d81d503b21b2c071c42d039d026e11486af0dde15d41b78757065e026c143844881af1e1c3dc81950f3d030600d84bd046a038a00dc0170036185c06b8ad70052005c30c80c10c2903de02583ef1005035e00d80170c2e00bc00b828f04fe207407b85bd005e005c08c8595002e) (ReplayFast.packedGroup 6 0x2dc072809f0d1a0894325409f816e03bc052835b096200bc137802708860d741b586870baa02e402182d7015a027c2f640a5816e00bc137844302e201762588115004e00d402e8225014a2adc2e1405d804e1754021805c81df186c112860a816f00bc137860d0cc2196c252836b02e2009c01e80b7031e171203ac09d005e009c03a860d0cc217dc32d836b01de063c0b8803d0b8903be0178661094a05c405bc027006a00f42e280430226017616b805d050101d604e80750c0a1a340b880350962009c01e85d505ae195203ac02f013a039401384a700ea14bc29484d30b0602dc0778171006a03e401e836b0b9e010c0888057137605044c940f986d617fa077c36b0c2903960138173031a03440b8803d0bdd01d6007826114d204340ea861500ea179a05bc4a7013a00cc05b846081ab02942fa40b7804e113c305864b0bea06345338171014b00f416b85c2813b00cc0178027017a09bc05280d5016e039405886410c16192c077818d06de149c53b809d08fa060c09a80ed808218c204ec09d004d02de0178033017a09bc05280d5016e14bc2d480ed01df009c25381070ab606340b8860b0c2a00d458040ed8c82196c22784a5029d02de273802f006602f413780a501aa02dc32d82590eb102de27380ed0ab614a42c180b70c960dbc24b807716060d0205bc4e7016e03b6013818d02e2056430a40b786ee02da046c397011903561f180bd15ae052205bc55b0a52160c053c4a7024102960178033017a09bc32880a5016200bc330861b004e063405b80a70d1902de03883e30baa186c013802f0cc2063425f8067125e008c39185ec814f12c412c81a4814b0d6c052863f014e0db434640a7875603b40e984890751029601786610c36009c0c6870c806700bc01380bb04360864031844b015e03ac05b80a50cc2186c31f86870c0a06340eb81070066029c1b28346814f15ac2988a650d321a341d886908067029430d80630c7e081c0138135005e19840c68055006626ea052c219016e018c103802f004e029405380d5026a03bc2fb818d02020154019c973136626dc53183df006604cc284850512c6144c27a81af01f22712080c027031a02ec09a80ff853e26f207cc55914c103d61f183b1071503be013802f043202dc05280a700c6035409a80bb045219641b3817101761964013829f01c2276c4e0818f0322171432e804f0536194a070c3e307162b5c01f40d58c6608a42f940a78c1a08a42f740a5805e009c06a80a5026a029a06ac219016e086c22580630176009c31986370c1217cc0c6810706ce2ab2052c02f014a029e10c80b70176183430985ef094e041c02c40a5805e02ec10d844b043202dc0758487004e02942fb85fd031a129c0eb82610a52160c230835b06be0ebc2ff40a5843203d410d8491089602ec017802706ee027432c829f13a60a6c2be8652813b06340838aac805f055c01740638436086424787f4805f00bc06a83e2805f07dc031802f013a1aa402683dc80c702745408063004e16f430b861b032e044c1f482db06d6100a017c0a5005d018e2e78615009a018c2f38023013a013434586150d12029401785e707ba009c1e78331125219ec09a80950c710276260811b029101fe04481cc80eb075c2cb863880d70a741ae836d06d61a1430083810d2101362d7804c80c707e429b811f013901360fd807f036606d420f8086808b17b419c86928083025402081f103e613c2020c0950b2e038c2784027804e01ac020804d01c2040416885950ba101060358075004e011456e804d030e16540c285bd092a0f9424584910ba2010407a80ef14be087c13884ad0b8a04542e185c10726018c05382430baa035c12085ba81af113c08a824f072602c41cd836f0ade1d5c29084cd037a0852053c24f144e27e406b89d480c717142e185c701ce08942ea829d0702029c2e64045808a01d40138187030a122c077806315ea1832031c02700d6011403180df02c6059401685e106720f6c32f40df83fa07fc2864063830e06140778af2808b01ac089839300ea009c56e84b101be01140cf80f914d2018c0c38185092a0f940208a5f01fe18d207cc02700ea01ac06f8045033e023e504820913d901162588add0202165430b8045044a088c3488601030e0a741f28381014e1a12022c0450226061c0c2849507ca124407a80f914be18ec04781d503b2058c01685e8811f12c412582e10eae14bc1ad852505720adc13f8299064e0d5c33e86850852023c1a140df804e01ac06f81870b2a061424888ad0c99040656e85950cd9037e258811315ba067c06f8a6714d2018c32180bb0cd20d841af85f9105619c2031c52d0b0e14bc29284d3033e0f9c2ce84d9080a008413f806281bf2b7411080df0c8605c401a875c80d701ac0138add0cd601d430a85950d120f9c1cc804d030e06142e780e1092a122c248804101ea03bc52f821f0c72192c07f82710cb503fe127819f095e044450489ed137e035e108807b842607040e185ac80eb009c2ca802715ba0134080807501c21744168866c80eb009c0c280ef027603fc1ee8aff0202009c0c3849514be0614020804d00ea174432e863b033212c40eb8a7100421c6a03ac101004e0134256807b033601d203dc0ff079a009c0c28041009a04ec5388997137e00843fd813f1422)) (q (ReplayFast.packedGroup 6 0x26ec0be807a80ef190405885f680c70db42fb4061804e17dc32e810907d20644092405d87c20002012c0250001016e1c9802704a212c4534852f0a4e03a404f84f280b3000402c84ef0291016602c8001004e016c32d85ff044627ac1f081950d11016e02c800102e200d41f0805b0bee197405884ad06da0b540628077140211bc0dc405b806a009c02d82230c02065416a808e80b7000401389eb032a180410b836d0d0a27ec237837f13fa19dc13e830113ed016600084550bea192c00084550c82013e084800108aa009c1f0864d06da026a022c5ff05ae16ea01ec04506de00f2022c5fd06be17fa01ec3670d0500ce2938a770a5e094402181110b12071c074402f894e1c4c2ad85ba802b07640ed85ea80030004019801500c6059200ac1d502e200bc013825103de07f40ff8015008a129c114803d00b209bc2eb86030be602ec10d82190116109c14f85fd089602bc1ca80d3009e17e202cc171008a08a4112805b07c6177c327805d0372108c19c87510c95011631f85ed0d26043404584ab084e016402283370d1a2bc433c4059805e009c128826f0176086c10c829f0d0e112c057839501a619c4027c03f009e0f8a00ac171002a17b43498045066e1a3433c805905e61b1c01f40598ea20f8a00ac171094e016401e856d0a5200542c1845d00c2118200ac44b089a113c10d85f50bbe193c02e8649002a0ce4325406186c605c402c803d00c202ec02d85fc807b044408685b9007a175a030c4150372016402e80830be618f420b8060810710540dc80830c060bf403040838ada14ac26f8415037201dc20b80610bae022c050802102ce018e1ec83e280c305c401a8027007a021413e85c906d6010c0c9870f0cea285415080a480bb17d42ef864f010a0cdc322405982e200d43e3852f0a52139c2c18377019607ac0a24001806600bc330800100ba190405d805b0cb217dc03081fd03fe178432f810309420162030c02f0cc205c402e8641017619641b1805b0bee086c2258035036606d403b841501962a4c231405d805e198402e84a100c6197a02ec02f0cc205c402e865906c6020c31980b5072a00d457485a90b56139c03085f700b2032c08180770bc202b60fe81b280c305c40178027007a0f8c2e28061008607f407e85e0810700bc04a8657015a197c0f785970662178202ec05d010502b60fa80e2810700bc319809503de22940e680e3036606d424780f30846110418c835480bb0174031c1ff00c501d601389f1140a05d44e3406382ca0f5c1f1405d805e1984227865f094201740b281b3036a0f3420a842308ba020c2d3812f0bc10176017817103fa178402e810b0206171401e85f680bb00bc33084a102e200d402e85c5007a2c142fb405d82e200bc029803f00ea0f8a000c02f02e21984019802700ba0004320826f089e00f41f185c500c2010c0ea81fd03fe07bc2f0865f0c66042c25080630cb201d619c85150cb5018e213808b04a20e5405a80e90ae614740bd81ca800300bc33080330276009c12882070176086c10c806300b60a7c32c844b015e18cc2fb839506ce0384000817b02ea05e44f981bb13ea07f40ff85e102da197a000c9db130226d41ef8a630a0a13d4096812b076e00044e4405d805e1984019805d013a190405d821900b6196407585f706ce03d44e0405d82e200bc330802704a201742e2803d07c609bc2fb80bb0436018c1bb829f0cb2123c2258633009e0e5432983ef053604645038a210ace070c1c5838d090a21b4250865e80bb00bc01382510086017403a864104de082410683e311ea01840fe81ff03de178432f86330216078203ac05300ea05c202ec05302e2017403ac05b007d017601789e711e605c401a864104de082c1f1806100ba0084038c3d902cd01860b281b3036a0f5c0b5405d804e010c12881fd03de1784319810b0382134402b4033805e009c019807100ba1834320817100ea09bc01e85c5031e027409a8633015a08244c38141027e018449540ad931e04fc08b80618146018204ec9b3041226da03ac02f0c1a0a6401380750322063c32e85c5009e194c04e897902a2249c00b89d1056a275204ec02702ea04f44c54075805e0394306405d80e200cc017802701aa063402e8171007a09bc072405d81aa01c40198027031a00bc0b880e504de0f8c02e86510baa01d416b8adb0d1901d6013818d011d0176017826f004e06342538229044a170c021807500ba027405680150102177a03ac0750a2a02da072c9bb13261b3c0a0892f05221b6c50c40d5806600bc013825102e6186c30580ef094e035406885bd137623dc4f58a050086044406c817f042214bc29380e9162e02240e2842503a6182206ac171006a129c01e85ef020e2c1205cc69d0cb6043c2f040b785420a6432485c305360b5c321864b07e20b0440e8af100ce0a1c2ef827d05da1914323802305be24da04ec027094e089432485c306c6010c05685df010206cc0ea83ad103a192a03ac0d50c95017601a807506d6017203ac0270c96173c021870e80bb00fc02e8a6680e300cc017809d00ea01c42fb802f0c1a009c22185c5031e02da038c02f01ca01c413780ef088602de1f180670a2a0a7c07f8995028224c2038c071005e0394052c171142e0a7c01f851507c5027e21288a080eb0274019802f00ea) (ReplayFast.packedGroup 6 0x18e4010861507b207bc0b44031800e00040188601006e08ec00a4037800200dc11b865c806f1a24000822100cd00c600386890002088401880370d2200ec32e806780d6299a01dc23d000100de000822106de299c01d4031806e0002003c0010006001c336801d006200de11a801480631a44300800100621a1405d864d089e02c401b803b846a197201bc5d10c02041401383ef073200041108251094e00bc2978527060e13cc04484250066074c31d40318ba218040828001044211341b3801f155a197200fc235000100761218000800f0f84003401980ea03440c685c4800f006400380670b7a29c4008c5bd004e06340304007803217542e380030b76000406e85c502a6004411685c30b7602c4253813b0b6a0004110802706ee029c571803504ca16a401d803702ea1494183897f0de6007403680068033000c040813b0252000401380190326194c116864100ee0e6401381930bee0414330804300020884128803f06ee00e4588854b0a462b8c27084e509ce19640ba84a10a9213342a385a9128e24ec32f86f301120acc0a2837904fe092420a86b305d6024a00cc00301020046001829d007e002409d8001129226fc4f68a09132e287c0188011025609dc1ef84f50a020064508816503760a3c00f8a1c803305840d581ad1446259c51283bf026d002609d800102c606ac4a489bf13da28244cb8933143e00244b38019006209dc0378006810304a40008067045a01d403dca71004e010c305861b0bde183401c870e80eb009c0b9818f01a1018e000815d048e17d2030c001046a171202ec0010442009c1288243048208d431f86510c0a17543568661012a02c4021825f0d020234297405b8002090c31f80530bd901660f980e280a707c42cb405180de104412b404d894e0362023c3630231010600288fa806b089c1534025828e0532005c1ad0001000e120800180ba00940018001047e002c00ac027002a064c0cb865c802b1b9c013400b800605c40058001004e27ac4dd817f002a17442e280410d860b5401a40418006000408a803594d6173a00ac003000200d40898111002900d600589bb13d601d447b8035000600040208047095a12bc00a40478006000432e84b100990106013817d0082084c0bf82110016000c000825100f6011c32e863b00b601365358688808f0b642d240418002115400180250b86002c01383e10c9a08fc1f4819705b21c54320400b801600962218002801700041f08003000208fc005401594d6196a005c0030002009c0b98a6b00161a6c0238015004a15ec19c849a804b000420e81ff0369002e026802500060004535800b08aa009c020865b0c820274027860d026a006c35480a30c65013e06f81648083000c0008a6b08aa009c020816502ce00540ea81ff03de008405c86990a5614bc28d84d3009e0144029864b0b9e179c0c082090391014e01383390b720b6c1d24051800600040138aa3074a174a027c5dd0c7a0ce431c404180060004535845500a2010402740518002115401380510c96170c30580430b2501462578027013a04d430a85bd022a05c401a8130809f009c31c86310b82182404e804305b6052c0a6815a809b000c0008a6b08aa009c326804d0c2e027409a80410c7501363448001002a01340da8421009d013600a85e903fe0ce4347402580060004535800b08aa009c02680250c9a19742e88193141608244f7404d8016000c0008455004e05cc04080150366011c0f88a0b13de0824026402580060004535800b004e01440ca802480a3196c2f0833901ee197c215869e804b000c0008a6b0172115450589ef0412010432086310bbe0764012400b800600040138173079a002c20e81b9036a021404081d503fe07cc0238a6b0172013c012865b0b8a18342858632809f1a2436a8676804b0094013404d804e192c2e1860b0c9a142c318400b879a000c00083dd14d6005402681b9036a02140f7800b09f101361ee80150002000c535842109f2000421083dd002a00040018a6b079a0104005401580060204056400b804e05cc05c800b0e860054012c3e907fd005623a80150c79000e0a4800115aa069c02e80270006196c32e808f07d20184306806305aa0ff406f83cd02c9000e0008455000603c40128223009d00960008455000603c4258808f072601740128059004e09442fa860105aa082410783e9032a26dc2c281bf07ed0096000802507c20142012c04d0c72196c0f6802480a30134001800108aa069c319805101ce0744030860c80a3014c0a4404d809a01042f9404d80021154001822301d9000e00080410106000c2f981a707c218cc013804d0c75000e041800108aa000c2fa8051034e1902028c00108aa009c02e864d009b0654093400380b2009c026800302ee26ea001c04d138e016410880830006023c00083e1029205c40ab80350bee018c32e80c914ea0142001c04d138e01641098211010626ec25888dd0006023c1c98001004e09440ca818d029205c402e80350c2e180413d836d0192275c27080c10121013602c8083011e01d4013817d02fe0e4c0008251042201ec1f0804c811f045408981090bee055c2dd404d896212a4256865d009a1a3a041c04100b2000422a802704a2192c2ff8639016201d40a4815700ba196c3448663020e12bc1f48195000a))) (q (q (ReplayFast.packedGroup 5 0x16ec2e18377020e030a00fc00507e21cda007c019000a003c1f8802700860f64557840d02ce059424f84bf004200b40ea80b9003e1c6c027865a803f000416b8241045a011434a864a801f000400f82d9048208d411686010cba003c326401f8062000c00f4031800208840138241046a180432e8039094e195200fc02707d2000411086f70e2a01d200cc5bd000209041218235045a17bc30d80190c1a003c3054019804e05cc00c4007895e0004110802705b200e432a40058002090c0008241000a001c00f82cd0bf1007e0028007003e0b34338401f803e001400382cd000a009c00082210ca6064c017852f045a139c0068642801f013428c852e801b04141bb80be80130f640b2400580ce000412085bb02a6171400685bb001e175425380270b8e012c00485d1000e0014000822104a20b242e7881d0b7200c42e483790b9a011c05985690ad61534274853109da0aa404c826280630d6c2dd85d505de01e41c680bb006a170a006c5c70012174400382c9001a173a007c5c7000e003c2e482530592173a007c5c700121744003800105de0a7416485cf14d603ec40e85bb010e17342dc807906e60a6c239896c8013031c003c009086a001a004c001047a009c0078007032e00241f48001044200ec38a85f6801f002400185ba8013009c00383f907d200c400485c70b8600742ea84a300ce0054058802700960e64000822102a61714007852f0a4e0c1c53b8b170112060c21281c703a61702004c0010486007c0138007032e02f4000822101b5001e0008007000600240198037045a192a01bc001006e00f411a8001045a190201ec0010442009c0c98122806f000411080270bea018c05d822b0c0a17dc01e819314cd00ce00485c3006308b400040098006001c0008221004e094403580090b76171c2e781090162019c1cc804b0b8a29a4533852f06b60dbc1b083690a4a03a42ea85cd0b922b04379831d08a60a6454585ca8013000411a80330226009c021806b040e000c0008221006200dc534852f02de134c14e805f0042002403d403780da17da018c3e1006100ce00380010066090c3464033800e00c4035866b000617fc00f865b0162009c1f78399000208840178037094e149c0198b1680d7000c0038027000201ac0c9807700de08d432d4077800201d611a85f680df000411a802700d6064c01883e100db2ae4330406b800600c400380270b8e173c1cc804b00ce17140c685bd00d60f842ea406b8b8a16ec05881090002088401382510736035c2b785c103de01fc266406784b6018201dc247000100de0008221004e196c25387130a5e134c1d2802114e2) (ReplayFast.packedGroup 4 0xfb41f580508013025402980590c8e177c198864e800f00140138011031e010c00e8001044208d41208007001218142fb844f005e14ac297850309a6003402b805f055e2ab2006c027031e00040128023079a175c02985f300aa04d40eb800b0356057c4db89c512c6068c00940098002090401f8015001e004400082350482001c0028027031e010c01c800d0d7a002200ac011000208d41208007000a009c0c78221002a113c1bb8aac802b001400a8207004e00440c78039127a251409a813f00ba016a00ac001048200fa008c01d000a04ec0008221002217540108060801324f45488944800b0004004800504861752003c111020a17da002c009002a009c0218019000a00041108251048208b4121800f0ca2181408880b1000e1a441f880410e061a4c25587130a5614bc28d80e9003e00c40ed808b005a280a018c1bd03822be44dc802d83fa17b200fc00f000208b402d81e700b900560138193001f000411a82430cc1002600c800f004e00240c98003000a000411a822d002a19041f887030cbe12842fb81050d290026000824108b200042dd837700c208b41f184a70b86033c2d585310f8e0754004400f80320004110800f003e17442518061048208b42dd802f0b8614a42c18377019d007e00f85c500020884010c241045a)) (q (ReplayFast.packedGroup 3 0x2b5c0058003000e12e4004400b87aa001e000816f101e000c04a84f08007000c1ec8003001604e2001c3e1000e01940018291001603341ea828f0f8214f414e80aa8007000c003c16f0001000e0328003000e002c00d80cd101e1f0403e887b012e01cc193800f051a005c5074007800e002e00580710056002e000800b005201a4006400b80162bf4102400b87aa01f40058048800f0f54003400f856228dc1568952801b06ac0544009885a07cc223400789721d8c2064005800a009c008818f003a00040038235045a090432885b70c8217d42ad852714ee00243188055026a002c0d589b712e616244e289630786) (ReplayFast.packedGroup 0 0x6147c0004003800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16563 : (runProg 6 (evenMask 217) (s16563,get4 s16563 0) p16563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h81 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u15 := Z724
  have u79 := Z725
  have u17 := (R u81 Z811 81)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u81 Z2529 81) 113)
  have u115 := (R u113 (R u81 Z2533 81) 113)
  have u117 := (R u113 (R u81 Z2536 81) 113)
  have u121 := (R u113 (R u81 Z2538 81) 113)
  have u97 := (R u113 (R u81 Z2539 81) 113)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z857 65) 81) 113)
  have good : Claims4 f s16563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1436 90),(R (R Z7470 u85 85) u104 104),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R Z2882 u54 54),(R u81 Z4178 81)⟩,⟨⟨(R u90 Z497 90),Z5862,(R u90 Z497 90),(R u90 Z497 90)⟩,(R Z1786 u36 36),(R u63 Z3242 63),(R u81 Z4690 81)⟩,⟨⟨Z758,(R Z6415 u89 89),Z758,Z758⟩,(R u44 Z2150 44),Z3498,Z4926⟩,⟨⟨Z1153,(R (R Z7184 u82 82) u83 83),Z1153,Z1153⟩,Z2384,Z3800,Z5218⟩⟩,⟨⟨⟨Z141,Z5731,Z141,Z141⟩,⟨Z1500,(R Z7542 u88 88),Z1500,Z1500⟩,(R u90 Z3010 90),(R u81 Z4326 81)⟩,⟨⟨Z586,(R Z6102 u82 82),Z586,Z586⟩,(R u38 Z1925 38),(R u63 Z3265 63),Z4745⟩,⟨⟨(R u79 Z790 79),(R (R Z6750 u82 82) u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,(R Z2236 u108 108),Z3589,Z4986⟩,⟨⟨(R Z1208 u22 22),(R (R Z7231 u82 82) u104 104),(R Z1208 u22 22),(R Z1208 u22 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3873,Z5285⟩⟩,⟨⟨⟨Z300,Z5817,Z300,Z300⟩,⟨(R u90 (R u86 Z1543 86) 90),Z7694,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,Z3119,(R u81 Z4470 81)⟩,⟨⟨Z690,(R Z6203 u82 82),Z690,Z690⟩,(R Z2024 u104 104),(R u127 Z3299 127),Z4807⟩,⟨⟨Z973,(R Z6906 u82 82),Z973,Z973⟩,Z2300,Z3644,Z5036⟩,⟨⟨Z1355,(R (R Z7316 u83 83) u88 88),Z1355,Z1355⟩,(R u49 Z2549 49),(R u81 Z3998 81),Z5447⟩⟩,⟨⟨⟨Z379,Z5838,Z379,Z379⟩,Z1628,(R Z3201 u54 54),(R u81 Z4550 81)⟩,⟨⟨(R u15 Z728 15),(R Z6258 u83 83),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2104,Z3451,Z4883⟩,⟨⟨Z1016,(R Z7050 u82 82),Z1016,Z1016⟩,Z2352,Z3726,Z5131⟩,⟨⟨Z1404,(R Z7385 u83 83),Z1404,Z1404⟩,(R u118 (R u86 Z2794 86) 118),(R u81 Z4078 81),Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1452,(R (R (R Z7494 u88 88) u89 89) u104 104),Z1452,Z1452⟩,(R u118 Z2886 118),(R u81 Z4202 81)⟩,⟨⟨Z512,(R Z5891 u83 83),Z512,Z512⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u127 Z3249 127),(R u81 Z4710 81)⟩,⟨⟨(R u15 Z762 15),Z6579,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2167,Z3522,Z4935⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R (R Z7190 u82 82) u85 85),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,(R Z2395 u102 102),Z3830,Z5236⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5736,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1516,(R Z7594 u89 89),Z1516,Z1516⟩,(R u63 Z3037 63),(R u81 Z4354 81)⟩,⟨⟨(R Z613 u108 108),Z6159,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u38 Z1933 38),(R u63 Z3270 63),Z4750⟩,⟨⟨(R u79 Z794 79),(R Z6776 u83 83),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2241,Z3615,Z5004⟩,⟨⟨(R (R Z1260 u17 17) u26 26),(R Z7254 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R (R Z2501 u104 104) u108 108),Z3878,Z5291⟩⟩,⟨⟨⟨(R u15 Z317 15),Z5822,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1553,Z7763,Z1553,Z1553⟩,(R Z3123 u108 108),(R u81 Z4494 81)⟩,⟨⟨Z695,(R Z6218 u82 82),Z695,Z695⟩,(R u38 Z2032 38),Z3320,Z4834⟩,⟨⟨Z977,(R (R Z6952 u88 88) u104 104),Z977,Z977⟩,Z2326,Z3680,Z5044⟩,⟨⟨Z1364,(R (R Z7328 u83 83) u89 89),Z1364,Z1364⟩,(R u49 Z2598 49),(R u81 Z4022 81),Z5458⟩⟩,⟨⟨⟨(R (R Z404 u88 88) u104 104),Z5843,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R Z1653 u88 88),(R u118 Z3214 118),(R u81 Z4630 81)⟩,⟨⟨(R u15 Z741 15),(R Z6278 u83 83),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2131 u73 73) u97 97),Z3458,Z4892⟩,⟨⟨(R (R Z1020 u82 82) u83 83),(R Z7111 u104 104),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,Z2361,Z3738,Z5147⟩,⟨⟨Z1414,(R (R Z7399 u85 85) u88 88),Z1414,Z1414⟩,(R u63 Z2815 63),(R u81 Z4110 81),Z5505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1464,(R (R Z7505 u88 88) u104 104),Z1464,Z1464⟩,(R u49 Z2921 49),(R u81 Z4230 81)⟩,⟨⟨(R u79 Z544 79),Z6015,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u100 Z1860 100),(R u127 Z3254 127),(R u81 Z4726 81)⟩,⟨⟨(R u15 Z766 15),Z6663,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2171,Z3557,Z4958⟩,⟨⟨Z1189,(R (R Z7203 u82 82) u88 88),Z1189,Z1189⟩,Z2401,Z3843,Z5247⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5740,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1534 86),(R Z7660 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z3071,(R u81 Z4422 81)⟩,⟨⟨(R u15 Z621 15),(R (R Z6178 u82 82) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1942 38),(R u63 Z3274 63),Z4769⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6798 u88 88),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R u44 Z2252 44),Z3619,Z5008⟩,⟨⟨(R u90 Z1333 90),(R Z7291 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R (R Z2505 u104 104) u108 108),Z3882,Z5301⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5827,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7831 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3140 63),(R u81 Z4510 81)⟩,⟨⟨Z712,(R (R Z6234 u83 83) u85 85),Z712,Z712⟩,Z2039,Z3395,Z4855⟩,⟨⟨Z982,(R Z6975 u104 104),Z982,Z982⟩,Z2342,Z3690,Z5054⟩,⟨⟨(R Z1390 u89 89),(R Z7344 u83 83),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R Z2670 u36 36),(R u81 Z4038 81),Z5463⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5853,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1657 u88 88),(R u118 Z3221 118),(R u81 Z4646 81)⟩,⟨⟨(R u79 Z745 79),(R Z6291 u83 83),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u44 Z2138 44),Z3465,Z4899⟩,⟨⟨(R (R u86 (R (R Z1123 u82 82) u85 85) 86) u88 88),(R (R (R Z7173 u82 82) u83 83) u85 85),(R (R u86 (R (R Z1123 u82 82) u85 85) 86) u88 88),(R (R u86 (R (R Z1123 u82 82) u85 85) 86) u88 88)⟩,(R u38 Z2365 38),Z3759,Z5170⟩,⟨⟨(R u90 Z1423 90),(R (R Z7412 u85 85) u89 89),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u127 Z2840 127),(R u81 Z4130 81),Z5595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5727,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7515 u88 88) u104 104),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R Z2989 u26 26),(R u81 Z4246 81)⟩,⟨⟨Z568,(R Z6038 u83 83),Z568,Z568⟩,Z1871,(R u127 Z3260 127),Z4739⟩,⟨⟨(R u79 Z786 79),Z6713,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2181,Z3572,Z4964⟩,⟨⟨Z1199,(R (R Z7212 u82 82) u88 88),Z1199,Z1199⟩,(R u63 (R u15 Z2421 15) 63),Z3861,Z5264⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5748,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1539 90),(R Z7670 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u44 Z3091 44),(R u81 Z4454 81)⟩,⟨⟨(R u79 Z648 79),(R Z6190 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2002,(R u127 Z3295 127),Z4781⟩,⟨⟨(R Z941 u17 17),(R Z6884 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u44 Z2261 44),Z3637,Z5030⟩,⟨⟨(R u90 (R (R Z1339 u82 82) u89 89) 90),(R (R Z7308 u83 83) u88 88),(R u90 (R (R Z1339 u82 82) u89 89) 90),(R u90 (R (R Z1339 u82 82) u89 89) 90)⟩,(R u49 (R Z2524 u17 17) 49),(R u81 Z3974 81),Z5311⟩⟩,⟨⟨⟨Z375,Z5831,Z375,Z375⟩,(R u127 (R u79 Z1599 79) 127),Z3177,(R u81 Z4534 81)⟩,⟨⟨Z720,(R Z6247 u83 83),Z720,Z720⟩,(R u38 Z2046 38),Z3417,Z4878⟩,⟨⟨Z986,Z6998,Z986,Z986⟩,Z2347,Z3703,Z5090⟩,⟨⟨Z1400,(R Z7359 u83 83),Z1400,Z1400⟩,(R u100 Z2692 100),(R u81 Z4054 81),Z5487⟩⟩,⟨⟨⟨Z472,Z5857,Z472,Z472⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3234 63),(R u81 Z4670 81)⟩,⟨⟨(R u79 Z751 79),(R Z6363 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2145,Z3491,Z4910⟩,⟨⟨Z1135,(R (R Z7177 u82 82) u83 83),Z1135,Z1135⟩,Z2375,Z3765,Z5181⟩,⟨⟨(R u90 Z1432 90),(R (R Z7437 u85 85) u104 104),(R u90 Z1432 90),(R u90 Z1432 90)⟩,Z2859,(R u81 Z4158 81),Z5604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1439,(R (R Z7489 u88 88) u89 89),Z1439,Z1439⟩,(R Z2883 u54 54),(R u81 Z4182 81)⟩,⟨⟨(R u90 Z501 90),Z5864,(R u90 Z501 90),(R u90 Z501 90)⟩,(R Z1787 u36 36),(R u63 Z3244 63),(R u81 Z4694 81)⟩,⟨⟨(R u15 Z759 15),Z6547,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u44 Z2151 44),Z3510,Z4931⟩,⟨⟨Z1154,(R (R Z7185 u82 82) u83 83),Z1154,Z1154⟩,Z2386,Z3823,Z5219⟩⟩,⟨⟨⟨Z158,Z5732,Z158,Z158⟩,⟨Z1503,(R (R Z7549 u88 88) u104 104),Z1503,Z1503⟩,(R (R Z3012 u114 114) u121 121),(R u81 Z4338 81)⟩,⟨⟨Z593,(R Z6103 u82 82),Z593,Z593⟩,(R u38 Z1926 38),(R u63 Z3266 63),Z4746⟩,⟨⟨(R u79 Z791 79),(R Z6761 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,(R Z2237 u108 108),Z3595,Z4989⟩,⟨⟨Z1247,(R Z7235 u82 82),Z1247,Z1247⟩,(R u44 Z2465 44),Z3874,Z5288⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5818,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z7727,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R Z3120 u108 108),(R u81 Z4482 81)⟩,⟨⟨Z692,(R (R Z6206 u82 82) u104 104),Z692,Z692⟩,(R Z2025 u104 104),(R u127 Z3300 127),Z4809⟩,⟨⟨Z974,(R Z6914 u82 82),Z974,Z974⟩,Z2303,Z3645,Z5039⟩,⟨⟨Z1356,(R (R Z7317 u83 83) u88 88),Z1356,Z1356⟩,(R u49 Z2550 49),(R u81 Z4002 81),Z5450⟩⟩,⟨⟨⟨Z390,Z5840,Z390,Z390⟩,Z1629,(R Z3202 u54 54),Z4551⟩,⟨⟨(R u15 Z730 15),(R Z6262 u83 83),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2105,Z3452,Z4886⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z7054 u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,(R u38 Z2356 38),Z3727,Z5137⟩,⟨⟨Z1411,(R Z7392 u83 83),Z1411,Z1411⟩,(R u118 (R (R (R Z2800 u102 102) u114 114) u117 117) 118),(R u81 Z4090 81),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5659,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1453,(R (R Z7498 u88 88) u89 89),Z1453,Z1453⟩,(R u118 Z2896 118),(R u81 Z4206 81)⟩,⟨⟨(R u15 Z518 15),Z5951,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u100 Z1847 100),(R u127 Z3250 127),(R u81 Z4714 81)⟩,⟨⟨(R u15 Z763 15),Z6591,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2168,Z3536,Z4953⟩,⟨⟨(R (R Z1180 u83 83) u88 88),(R (R Z7191 u82 82) u85 85),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,(R Z2398 u102 102),Z3831,Z5243⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5737,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1528 86),Z7644,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u127 Z3050 127),(R u81 Z4358 81)⟩,⟨⟨(R Z614 u108 108),Z6167,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u38 Z1935 38),(R u63 Z3271 63),Z4756⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z6779 u85 85) u88 88),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,(R u44 Z2245 44),Z3616,Z5005⟩,⟨⟨(R u90 Z1326 90),(R Z7269 u82 82),(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R (R Z2502 u104 104) u108 108),Z3879,Z5298⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5823,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7767,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3124,(R u81 Z4498 81)⟩,⟨⟨Z696,(R Z6219 u82 82),Z696,Z696⟩,(R u38 Z2033 38),Z3324,Z4845⟩,⟨⟨Z979,(R Z6960 u89 89),Z979,Z979⟩,Z2327,Z3682,Z5045⟩,⟨⟨Z1366,(R (R Z7329 u83 83) u89 89),Z1366,Z1366⟩,(R u49 Z2610 49),(R u81 Z4026 81),Z5460⟩⟩,⟨⟨⟨(R (R Z405 u88 88) u104 104),Z5847,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R Z1654 u88 88),Z3215,(R u81 Z4634 81)⟩,⟨⟨(R u79 Z742 79),(R Z6282 u83 83),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3460,Z4893⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z7134,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u38 Z2362 38),Z3741,Z5165⟩,⟨⟨(R Z1420 u26 26),(R (R Z7400 u85 85) u88 88),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u63 Z2821 63),(R u81 Z4114 81),Z5506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1465,(R Z7509 u88 88),Z1465,Z1465⟩,(R u49 Z2932 49),(R u81 Z4234 81)⟩,⟨⟨(R u79 Z545 79),Z6027,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R u100 Z1865 100) u104 104) u108 108),(R u127 Z3256 127),(R u81 Z4730 81)⟩,⟨⟨(R u15 Z767 15),Z6671,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2172,Z3559,Z4960⟩,⟨⟨Z1190,(R (R Z7204 u82 82) u88 88),Z1190,Z1190⟩,(R u63 (R u15 Z2411 15) 63),Z3847,Z5256⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5741,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1535 86),Z7664,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u44 Z3085 44),(R u81 Z4426 81)⟩,⟨⟨(R u15 Z622 15),(R (R Z6179 u82 82) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R u38 Z1950 38) u54 54),(R u127 Z3291 127),Z4773⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z6799 u88 88) u104 104),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,(R u44 Z2254 44),Z3620,Z5009⟩,⟨⟨(R u90 (R (R Z1335 u82 82) u89 89) 90),(R (R (R Z7293 u83 83) u85 85) u88 88),(R u90 (R (R Z1335 u82 82) u89 89) 90),(R u90 (R (R Z1335 u82 82) u89 89) 90)⟩,(R u49 Z2509 49),Z3885,Z5307⟩⟩,⟨⟨⟨Z353,Z5828,Z353,Z353⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7837,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3153 127),(R u81 Z4522 81)⟩,⟨⟨Z714,(R (R Z6238 u83 83) u88 88),Z714,Z714⟩,Z2040,Z3397,Z4856⟩,⟨⟨Z983,Z6978,Z983,Z983⟩,Z2343,Z3691,Z5058⟩,⟨⟨(R (R Z1393 u83 83) u89 89),(R Z7345 u83 83),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,(R Z2673 u36 36),(R u81 Z4042 81),Z5481⟩⟩,⟨⟨⟨(R u1 Z423 1),Z5854,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u118 Z3223 118),(R u81 Z4650 81)⟩,⟨⟨(R u79 Z747 79),(R (R Z6295 u85 85) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u44 Z2139 44),Z3467,Z4900⟩,⟨⟨Z1129,(R (R (R Z7174 u82 82) u83 83) u88 88),Z1129,Z1129⟩,(R u38 Z2366 38),Z3761,Z5172⟩,⟨⟨(R u90 Z1424 90),(R (R Z7419 u85 85) u89 89),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u127 Z2841 127),(R u81 Z4138 81),Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5728,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z7519 u88 88),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2990 u26 26),(R u81 Z4250 81)⟩,⟨⟨Z579,Z6079,Z579,Z579⟩,(R u38 Z1873 38),(R u127 Z3261 127),Z4740⟩,⟨⟨(R u79 Z787 79),(R Z6714 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u44 Z2191 44),Z3575,Z4965⟩,⟨⟨Z1200,(R (R Z7224 u82 82) u89 89),Z1200,Z1200⟩,(R u127 (R u79 Z2437 79) 127),Z3864,Z5265⟩⟩,⟨⟨⟨(R u38 Z265 38),Z5749,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u86 Z1540 86),(R Z7672 u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z3093,(R u81 Z4458 81)⟩,⟨⟨(R u79 Z660 79),(R Z6194 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2016,(R u127 Z3296 127),Z4782⟩,⟨⟨Z970,(R (R Z6901 u82 82) u83 83),Z970,Z970⟩,(R u44 (R Z2263 u36 36) 44),Z3639,Z5031⟩,⟨⟨Z1343,(R (R Z7309 u83 83) u88 88),Z1343,Z1343⟩,(R u49 Z2543 49),(R u81 Z3978 81),Z5312⟩⟩,⟨⟨⟨Z376,Z5835,Z376,Z376⟩,Z1606,Z3196,(R u81 Z4538 81)⟩,⟨⟨Z722,(R Z6250 u83 83),Z722,Z722⟩,Z2050,Z3418,Z4879⟩,⟨⟨Z988,(R Z7018 u104 104),Z988,Z988⟩,Z2348,Z3704,Z5098⟩,⟨⟨Z1401,(R Z7373 u83 83),Z1401,Z1401⟩,(R u100 Z2693 100),(R u81 Z4062 81),Z5491⟩⟩,⟨⟨⟨(R Z480 u26 26),Z5859,(R Z480 u26 26),(R Z480 u26 26)⟩,(R Z1736 u36 36),(R u63 Z3235 63),(R u81 Z4678 81)⟩,⟨⟨(R u79 Z752 79),(R (R Z6375 u88 88) u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u44 Z2147 44),Z3493,Z4915⟩,⟨⟨Z1136,(R (R Z7178 u82 82) u83 83),Z1136,Z1136⟩,Z2377,Z3774,Z5209⟩,⟨⟨(R u90 Z1433 90),(R Z7440 u85 85),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2878,(R u81 Z4166 81),Z5606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1445,(R (R Z7490 u88 88) u89 89),Z1445,Z1445⟩,Z2884,(R u81 Z4186 81)⟩,⟨⟨(R u90 Z504 90),Z5869,(R u90 Z504 90),(R u90 Z504 90)⟩,(R Z1789 u36 36),(R u63 Z3247 63),(R u81 Z4698 81)⟩,⟨⟨(R u15 Z760 15),Z6555,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u44 Z2152 44),Z3517,Z4933⟩,⟨⟨(R (R (R Z1176 u83 83) u85 85) u88 88),(R (R Z7187 u82 82) u83 83),(R (R (R Z1176 u83 83) u85 85) u88 88),(R (R (R Z1176 u83 83) u85 85) u88 88)⟩,Z2387,Z3826,Z5220⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5734,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1504,(R (R Z7551 u88 88) u104 104),Z1504,Z1504⟩,Z3018,(R u81 Z4342 81)⟩,⟨⟨Z599,(R Z6106 u83 83),Z599,Z599⟩,(R u38 Z1928 38),(R u63 Z3267 63),Z4747⟩,⟨⟨(R u79 Z792 79),(R (R Z6765 u83 83) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2238 u108 108),Z3613,Z4991⟩,⟨⟨(R (R Z1257 u17 17) u26 26),(R Z7237 u82 82),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,Z2478,Z3875,Z5289⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5820,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1545 90),(R Z7751 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R Z3121 u108 108),(R u81 Z4486 81)⟩,⟨⟨Z693,(R Z6210 u82 82),Z693,Z693⟩,(R Z2027 u104 104),Z3317,Z4810⟩,⟨⟨Z975,(R (R Z6918 u83 83) u88 88),Z975,Z975⟩,Z2304,Z3647,Z5042⟩,⟨⟨Z1357,(R (R Z7319 u83 83) u88 88),Z1357,Z1357⟩,(R u49 Z2551 49),(R u81 Z4006 81),Z5453⟩⟩,⟨⟨⟨(R (R Z402 u88 88) u104 104),Z5841,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1630,(R Z3203 u54 54),(R u81 Z4622 81)⟩,⟨⟨(R u15 Z732 15),(R (R Z6266 u83 83) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2108,Z3455,Z4889⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z7065 u83 83),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,(R u38 Z2357 38),Z3732,Z5141⟩,⟨⟨Z1412,(R Z7396 u83 83),Z1412,Z1412⟩,Z2806,(R u81 Z4098 81),Z5503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1455,(R Z7501 u88 88),Z1455,Z1455⟩,(R (R Z2910 u88 88) u104 104),(R u81 Z4210 81)⟩,⟨⟨(R u15 Z519 15),(R Z5966 u83 83),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u100 Z1848 100),(R u127 Z3252 127),(R u81 Z4718 81)⟩,⟨⟨(R u15 Z764 15),Z6599,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2169,Z3547,Z4954⟩,⟨⟨Z1187,(R (R Z7199 u82 82) u85 85),Z1187,Z1187⟩,(R Z2399 u102 102),Z3832,Z5244⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5738,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z7645 u104 104),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R u127 Z3051 127),(R u81 Z4362 81)⟩,⟨⟨(R Z616 u108 108),(R (R Z6170 u82 82) u83 83),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u38 Z1937 38),(R u63 Z3272 63),Z4757⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z6793 u88 88) u89 89),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,(R u44 Z2248 44),Z3617,Z5006⟩,⟨⟨(R u90 Z1327 90),(R (R Z7275 u82 82) u104 104),(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R Z2503 u108 108),Z3880,Z5299⟩⟩,⟨⟨⟨(R u79 Z334 79),Z5824,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7816,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3127 63),(R u81 Z4502 81)⟩,⟨⟨Z697,(R Z6230 u82 82),Z697,Z697⟩,(R u38 Z2034 38),Z3325,Z4852⟩,⟨⟨Z980,Z6972,Z980,Z980⟩,Z2330,Z3684,Z5047⟩,⟨⟨(R (R Z1388 u83 83) u89 89),(R Z7333 u83 83),(R (R Z1388 u83 83) u89 89),(R (R Z1388 u83 83) u89 89)⟩,Z2647,(R u81 Z4030 81),Z5461⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5850,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1655,(R u118 Z3217 118),(R u81 Z4638 81)⟩,⟨⟨(R u79 Z743 79),(R Z6283 u83 83),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3463,Z4894⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z7148,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u38 Z2363 38),Z3756,Z5166⟩,⟨⟨(R u90 Z1421 90),(R (R (R Z7404 u85 85) u88 88) u104 104),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u63 Z2824 63),(R u81 Z4118 81),Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1470,(R Z7512 u88 88),Z1470,Z1470⟩,Z2965,(R u81 Z4238 81)⟩,⟨⟨(R u79 Z557 79),Z6031,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R (R u100 Z1866 100) u104 104) u108 108),(R u127 Z3257 127),Z4733⟩,⟨⟨(R u15 Z768 15),Z6699,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2179,Z3560,Z4962⟩,⟨⟨Z1191,(R (R Z7207 u82 82) u88 88),Z1191,Z1191⟩,(R u63 (R u15 Z2417 15) 63),Z3854,Z5260⟩⟩,⟨⟨⟨Z247,Z5743,Z247,Z247⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z7667 u104 104),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,Z3086,(R u81 Z4438 81)⟩,⟨⟨(R u15 Z634 15),(R (R Z6182 u82 82) u89 89),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1978,(R u127 Z3293 127),Z4776⟩,⟨⟨Z922,(R Z6803 u88 88),Z922,Z922⟩,(R u44 Z2255 44),Z3632,Z5010⟩,⟨⟨(R u90 (R (R Z1336 u82 82) u89 89) 90),(R (R Z7303 u83 83) u85 85),(R u90 (R (R Z1336 u82 82) u89 89) 90),(R u90 (R (R Z1336 u82 82) u89 89) 90)⟩,(R u49 Z2510 49),(R u81 Z3895 81),Z5308⟩⟩,⟨⟨⟨Z372,Z5829,Z372,Z372⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7841,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3154 127),Z4527⟩,⟨⟨Z715,(R (R Z6242 u83 83) u89 89),Z715,Z715⟩,(R u38 Z2044 38),Z3399,Z4857⟩,⟨⟨Z984,Z6979,Z984,Z984⟩,Z2344,Z3697,Z5062⟩,⟨⟨Z1394,(R (R Z7346 u83 83) u104 104),Z1394,Z1394⟩,(R u100 Z2690 100),(R u81 Z4046 81),Z5484⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5855,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u49 (R u1 Z1675 1) 49),Z3226,(R u81 Z4658 81)⟩,⟨⟨(R u79 Z748 79),(R (R Z6351 u88 88) u89 89),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 Z2140 44),Z3488,Z4901⟩,⟨⟨Z1130,(R (R (R Z7175 u82 82) u83 83) u89 89),Z1130,Z1130⟩,Z2367,Z3762,Z5175⟩,⟨⟨Z1429,(R Z7430 u85 85),Z1429,Z1429⟩,(R u127 Z2852 127),(R u81 Z4142 81),Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1497 u85 85),(R (R Z7532 u88 88) u104 104),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u90 Z3004 90),(R u81 Z4318 81)⟩,⟨⟨(R u44 Z580 44),Z6087,(R u44 Z580 44),(R u44 Z580 44)⟩,(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),(R u127 Z3263 127),Z4743⟩,⟨⟨(R u79 Z788 79),(R Z6731 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u44 Z2198 44),Z3578,Z4980⟩,⟨⟨Z1201,(R Z7228 u82 82),Z1201,Z1201⟩,(R u127 (R u79 Z2443 79) 127),Z3866,Z5266⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5750,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1541 86),Z7675,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z3112,(R u81 Z4462 81)⟩,⟨⟨Z671,(R Z6195 u82 82),Z671,Z671⟩,Z2019,(R u127 Z3297 127),Z4802⟩,⟨⟨Z971,(R (R Z6903 u82 82) u88 88),Z971,Z971⟩,(R u44 (R Z2264 u36 36) 44),Z3641,Z5033⟩,⟨⟨Z1344,(R (R Z7312 u83 83) u88 88),Z1344,Z1344⟩,(R u49 Z2544 49),(R u81 Z3982 81),Z5439⟩⟩,⟨⟨⟨Z377,Z5836,Z377,Z377⟩,Z1617,(R Z3199 u54 54),(R u81 Z4542 81)⟩,⟨⟨Z723,(R Z6252 u83 83),Z723,Z723⟩,(R Z2055 u36 36),Z3420,Z4881⟩,⟨⟨Z989,Z7026,Z989,Z989⟩,(R u38 Z2350 38),Z3706,Z5120⟩,⟨⟨Z1402,(R Z7374 u83 83),Z1402,Z1402⟩,(R (R Z2695 u114 114) u115 115),(R u81 Z4070 81),Z5495⟩⟩,⟨⟨⟨(R Z483 u26 26),Z5860,(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R (R (R Z1763 u66 66) u97 97) u102 102) u114 114),(R u63 Z3238 63),(R u81 Z4682 81)⟩,⟨⟨(R u79 Z754 79),(R Z6387 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u44 Z2148 44),Z3495,Z4922⟩,⟨⟨Z1141,(R (R Z7180 u82 82) u83 83),Z1141,Z1141⟩,Z2378,Z3794,Z5211⟩,⟨⟨(R u90 Z1434 90),(R Z7443 u85 85),(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R Z2880 u54 54),(R u81 Z4170 81),Z5607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5656,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1447,(R (R Z7493 u88 88) u89 89),Z1447,Z1447⟩,(R Z2885 u54 54),(R u81 Z4194 81)⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z5887 u82 82),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u100 Z1796 100),(R u127 Z3248 127),(R u81 Z4706 81)⟩,⟨⟨(R u15 Z761 15),Z6567,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2156,Z3521,Z4934⟩,⟨⟨(R (R (R Z1177 u83 83) u85 85) u88 88),(R (R (R Z7188 u82 82) u85 85) u88 88),(R (R (R Z1177 u83 83) u85 85) u88 88),(R (R (R Z1177 u83 83) u85 85) u88 88)⟩,Z2390,Z3829,Z5221⟩⟩,⟨⟨⟨Z184,Z5735,Z184,Z184⟩,⟨Z1510,(R (R Z7581 u89 89) u104 104),Z1510,Z1510⟩,(R u63 Z3025 63),(R u81 Z4350 81)⟩,⟨⟨Z602,Z6135,Z602,Z602⟩,(R u38 Z1931 38),(R u63 Z3268 63),Z4748⟩,⟨⟨(R u79 Z793 79),(R Z6768 u83 83),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2240 u108 108),Z3614,Z5000⟩,⟨⟨(R (R Z1259 u17 17) u26 26),(R Z7245 u82 82),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2496,Z3876,Z5290⟩⟩,⟨⟨⟨(R u15 Z314 15),Z5821,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u86 Z1546 86),Z7756,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R Z3122 u108 108),(R u81 Z4490 81)⟩,⟨⟨Z694,(R Z6211 u82 82),Z694,Z694⟩,(R Z2028 u104 104),Z3318,Z4811⟩,⟨⟨Z976,(R Z6928 u83 83),Z976,Z976⟩,Z2319,Z3675,Z5043⟩,⟨⟨Z1361,(R (R Z7321 u83 83) u89 89),Z1361,Z1361⟩,(R u49 Z2597 49),(R u81 Z4018 81),Z5457⟩⟩,⟨⟨⟨(R (R Z403 u88 88) u104 104),Z5842,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1631,(R u118 Z3211 118),(R u81 Z4626 81)⟩,⟨⟨(R u15 Z734 15),(R Z6270 u83 83),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2110,Z3456,Z4891⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R Z7088 u88 88) u104 104),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,Z2358,Z3735,Z5144⟩,⟨⟨Z1413,(R (R (R Z7398 u85 85) u88 88) u89 89),Z1413,Z1413⟩,(R u63 Z2814 63),(R u81 Z4106 81),Z5504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5662,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1456,(R Z7502 u88 88),Z1456,Z1456⟩,(R u49 Z2920 49),(R u81 Z4222 81)⟩,⟨⟨(R u15 Z531 15),Z6007,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u100 Z1854 100),(R u127 Z3253 127),(R u81 Z4722 81)⟩,⟨⟨(R u15 Z765 15),Z6627,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2170,Z3553,Z4955⟩,⟨⟨Z1188,(R (R (R Z7202 u82 82) u88 88) u89 89),Z1188,Z1188⟩,(R Z2400 u102 102),Z3842,Z5245⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5739,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u90 Z1533 90),Z7649,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u127 Z3063 127),(R u81 Z4366 81)⟩,⟨⟨Z618,(R (R Z6174 u82 82) u85 85),Z618,Z618⟩,(R u38 Z1939 38),(R u63 Z3273 63),Z4764⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z6795 u88 88),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,(R u44 Z2249 44),Z3618,Z5007⟩,⟨⟨(R u90 Z1330 90),(R Z7287 u82 82),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R Z2504 u104 104),Z3881,Z5300⟩⟩,⟨⟨⟨(R u79 Z335 79),Z5826,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7827 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3128 63),(R u81 Z4506 81)⟩,⟨⟨Z702,(R Z6231 u82 82),Z702,Z702⟩,Z2038,Z3352,Z4853⟩,⟨⟨Z981,Z6974,Z981,Z981⟩,Z2338,Z3686,Z5051⟩,⟨⟨(R (R Z1389 u83 83) u89 89),(R Z7340 u83 83),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,Z2665,(R u81 Z4034 81),Z5462⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5851,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1656 u88 88),(R u118 Z3220 118),(R u81 Z4642 81)⟩,⟨⟨(R u79 Z744 79),(R Z6290 u83 83),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2136,Z3464,Z4898⟩,⟨⟨(R u118 (R u86 Z1122 86) 118),Z7167,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,Z2364,Z3758,Z5167⟩,⟨⟨(R u90 Z1422 90),(R (R Z7408 u85 85) u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u63 Z2826 63),(R u81 Z4122 81),Z5591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1471,(R Z7514 u88 88),Z1471,Z1471⟩,Z2977,(R u81 Z4242 81)⟩,⟨⟨Z565,(R Z6034 u82 82),Z565,Z565⟩,(R (R (R u100 Z1869 100) u104 104) u108 108),(R u127 Z3259 127),Z4736⟩,⟨⟨(R u79 Z785 79),Z6707,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2180,Z3561,Z4963⟩,⟨⟨Z1192,(R (R (R Z7208 u82 82) u88 88) u104 104),Z1192,Z1192⟩,(R u63 (R u15 Z2420 15) 63),Z3860,Z5262⟩⟩,⟨⟨⟨(R u38 Z256 38),Z5747,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1538 90),(R Z7669 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u44 Z3087 44),(R u81 Z4450 81)⟩,⟨⟨(R u79 Z647 79),(R Z6186 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2001,(R u127 Z3294 127),Z4780⟩,⟨⟨Z937,Z6842,Z937,Z937⟩,(R u44 Z2258 44),Z3633,Z5011⟩,⟨⟨(R u90 (R (R Z1338 u82 82) u89 89) 90),(R (R (R Z7307 u83 83) u88 88) u89 89),(R u90 (R (R Z1338 u82 82) u89 89) 90),(R u90 (R (R Z1338 u82 82) u89 89) 90)⟩,(R u49 Z2511 49),(R u81 Z3927 81),Z5310⟩⟩,⟨⟨⟨Z374,Z5830,Z374,Z374⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7850,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3166 127),(R u81 Z4530 81)⟩,⟨⟨Z719,(R Z6246 u83 83),Z719,Z719⟩,(R u38 Z2045 38),Z3412,Z4876⟩,⟨⟨Z985,Z6981,Z985,Z985⟩,Z2345,Z3699,Z5070⟩,⟨⟨Z1399,(R Z7349 u83 83),Z1399,Z1399⟩,Z2691,(R u81 Z4050 81),Z5486⟩⟩,⟨⟨⟨Z459,Z5856,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3232 63),(R u81 Z4662 81)⟩,⟨⟨(R u79 Z749 79),(R Z6359 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2144,Z3489,Z4906⟩,⟨⟨Z1133,(R (R Z7176 u82 82) u83 83),Z1133,Z1133⟩,(R u38 Z2368 38),Z3763,Z5178⟩,⟨⟨(R u90 Z1431 90),(R Z7434 u85 85),(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R (R Z2855 u115 115) u117 117),(R u81 Z4146 81),Z5603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7539 u88 88) u104 104),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u90 Z3007 90),(R u81 Z4322 81)⟩,⟨⟨(R u44 Z581 44),Z6099,(R u44 Z581 44),(R u44 Z581 44)⟩,(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),Z3264,Z4744⟩,⟨⟨(R u79 Z789 79),(R (R Z6748 u82 82) u83 83),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2229,Z3585,Z4984⟩,⟨⟨Z1202,(R Z7230 u82 82),Z1202,Z1202⟩,(R u127 (R u79 Z2446 79) 127),Z3868,Z5267⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z5752,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1542,Z7682,Z1542,Z1542⟩,(R Z3118 u108 108),(R u81 Z4466 81)⟩,⟨⟨Z689,(R Z6202 u82 82),Z689,Z689⟩,Z2022,(R u127 Z3298 127),Z4806⟩,⟨⟨Z972,(R Z6905 u82 82),Z972,Z972⟩,Z2295,Z3642,Z5035⟩,⟨⟨Z1350,(R (R (R Z7313 u83 83) u88 88) u104 104),Z1350,Z1350⟩,(R u49 Z2545 49),(R u81 Z3990 81),Z5443⟩⟩,⟨⟨⟨Z378,Z5837,Z378,Z378⟩,Z1627,Z3200,(R u81 Z4546 81)⟩,⟨⟨(R u15 Z726 15),(R Z6254 u83 83),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2084,Z3434,Z4882⟩,⟨⟨Z992,(R (R Z7037 u82 82) u83 83),Z992,Z992⟩,Z2351,Z3725,Z5124⟩,⟨⟨Z1403,(R (R Z7380 u83 83) u104 104),Z1403,Z1403⟩,(R u49 Z2719 49),(R u81 Z4074 81),Z5496⟩⟩,⟨⟨⟨(R Z484 u26 26),Z5861,(R Z484 u26 26),(R Z484 u26 26)⟩,Z1765,(R u63 Z3239 63),(R u81 Z4686 81)⟩,⟨⟨(R u79 Z757 79),(R Z6399 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 Z2149 44),Z3496,Z4924⟩,⟨⟨Z1142,(R (R (R Z7181 u82 82) u83 83) u104 104),Z1142,Z1142⟩,Z2380,Z3795,Z5216⟩,⟨⟨(R u90 Z1435 90),(R Z7450 u85 85),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R Z2881 u54 54),(R u81 Z4174 81),Z5636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16563 ok16563)
