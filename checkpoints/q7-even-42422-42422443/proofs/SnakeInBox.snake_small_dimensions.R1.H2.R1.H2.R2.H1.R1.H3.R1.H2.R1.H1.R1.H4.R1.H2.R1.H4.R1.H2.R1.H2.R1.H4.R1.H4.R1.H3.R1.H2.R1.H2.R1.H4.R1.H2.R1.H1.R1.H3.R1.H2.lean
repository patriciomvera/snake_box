import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s36870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067553) (lf 7969759128750899150860) (lf 57349)) (node (lf 270359) (lf 116561320149032) (lf 270359) (lf 270359)) (node (lf 516151) (lf 9150593950447406153752) (lf 516151) (lf 516151)) (node (lf 876579) (lf 122608834625599) (lf 876579) (lf 876579))) (node (node (lf 1122313) (lf 3506479) (lf 765702101170208804) (lf 1122313)) (node (lf 127005338443943) (lf 1008913531800387648) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722061) (lf 7084369471799921393704) (lf 14832722061) (lf 14832722061)) (node (lf 15906726091) (lf 1004396186398179364) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3440993) (lf 1098969576328691750) (lf 44531361882121)) (node (lf 855780147877691534) (lf 9297843639466133225488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 1117009267498352686) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 103360469008444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 837748700024881168) (lf 1098981670956892220) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 9150666003643397701648) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733439179) (lf 9298122889031309770816) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 129757338239080) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1138823) (lf 17248821441) (lf 1062926485121695756) (lf 1138823)) (node (lf 1826971) (lf 864786796906020910) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 6715398554930970476572) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1004418174752014344) (lf 1597603) (lf 1597603))) (node (node (lf 11342651529) (lf 3440961) (lf 7748479277853414228004) (lf 11342651529)) (node (lf 7046766629) (lf 1008919577168183374) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8855301938875533361192) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 105014367158308) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570453523) (lf 3244397) (lf 846770193803214890) (lf 5570453523)) (node (lf 925737) (lf 7895963147455695224848) (lf 925737) (lf 925737)) (node (lf 48934106587159) (lf 7084387493895012302902) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 122610042732612) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780617) (lf 1135014318145765392) (lf 129749620686928) (lf 10805780617)) (node (lf 1581209) (lf 8264898033328603856920) (lf 1581209) (lf 1581209)) (node (lf 123709890978005) (lf 8043744299713359953998) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419804) (lf 738665111048454152) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 10805813401) (lf 878304194132918326) (lf 10805813401) (lf 10805813401)) (node (lf 14430101703) (lf 7600923335263932383260) (lf 14430101703) (lf 14430101703)) (node (lf 134156258156708) (lf 122604942295052) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 11476885643) (lf 3195211) (lf 990882084149657636) (lf 11476885643)) (node (lf 1053937981793255562) (lf 138552693776508) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 9150548923247225389096) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 1004418176765280294) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 9003074050948594499626) (lf 1243006692703223812)) (node (lf 12282388627) (lf 6863008529720864587792) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 954868686601584698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1062958370959122502) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1116976278524944408) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 954865385784950808) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 1117010369560117334) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 8117414143935113560072) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 8707709960891962720276) (lf 4764803079)) (node (lf 1368227) (lf 116561320296506) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 8855401011470265925660) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 1004400583371014164) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301739535) (lf 3277139) (lf 8117333095634495160358) (lf 5301739535)) (node (lf 892989) (lf 1080987066810892384) (lf 892989) (lf 892989)) (node (lf 133605092925651) (lf 954865387261345838) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541484) (lf 1004418177033715754) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295474325) (lf 14228676643) (lf 1062952873400762428) (lf 14295474325)) (node (lf 16443138213) (lf 8855364976076177129488) (lf 16443138213) (lf 16443138213)) (node (lf 16711885013) (lf 954876383585747008) (lf 16711885013) (lf 16711885013)) (node (lf 17249018101) (lf 122610042732624) (lf 17249018101) (lf 17249018101))) (node (node (lf 86322065875085) (lf 116561320050716) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389140541) (lf 9298086838244058185752) (lf 8389140541) (lf 8389140541)) (node (lf 53332287299617) (lf 9150593984532266614870) (lf 53332287299617) (lf 53332287299617)) (node (lf 2105595) (lf 738667310071709708) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 548869) (lf 8658034753) (lf 9002776796880513089548) (lf 548869)) (node (lf 221199) (lf 1008913530189774888) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 9298275989428408090648) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1004384089891045384) (lf 1990885) (lf 1990885))) (node (node (lf 9740061028098481635332) (lf 3326259) (lf 7969759141945038684196) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 1080971125838446656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14765605004) (lf 9297978760649094119464) (lf 14765605004) (lf 14765605004)) (node (lf 16846250155) (lf 846766896274964516) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3539297) (lf 1062940778772955174) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 7600761199080276983824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 8855401021365870575662) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936103172250681444) (lf 1062952873400721468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143619751945) (lf 864770297789153296) (lf 118753162035268) (lf 18143619751945)) (node (lf 16577388711) (lf 7084252369413516525592) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956933029675210) (lf 9298140903429819285568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 5460866824533992112136) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3195139) (lf 1062926485121794060) (lf 1204363)) (node (lf 1826959) (lf 116561320198190) (lf 1826959) (lf 1826959)) (node (lf 178127595151426) (lf 7895990175650529263644) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852597349) (lf 122604674154504) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3178821) (lf 8707709969688055742500) (lf 5033271307)) (node (lf 92919941079177) (lf 1080977173353726030) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 8265069178910537269288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 1062972118612672548) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3482023) (lf 9002857878166480322602) (lf 14161191059)) (node (lf 4362412049) (lf 9150341744470226436112) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 8043645207327418089526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549845) (lf 14966128708) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 878297595049787416) (lf 1062968266563846232) (lf 1269787)) (node (lf 2039961) (lf 6715398552731947221016) (lf 2039961) (lf 2039961)) (node (lf 14832853205) (lf 9298122896727891165262) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792886373586534460) (lf 8707601867903835865096) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 6936741465019331723284) (lf 4630814725)) (node (lf 10805780625) (lf 116561320263734) (lf 10805780625) (lf 10805780625)) (node (lf 14430036103) (lf 8265006121918684200988) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 972854491702034444) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946296333) (lf 3359055) (lf 8707809048879858073636) (lf 1946296333)) (node (lf 352269) (lf 1008923977362178134) (lf 352269) (lf 352269)) (node (lf 12396716473473078771728) (lf 9150593959243499175976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946257) (lf 1062954526560845862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 3375485) (lf 846774593460338738) (lf 10268876947)) (node (lf 16308920467) (lf 7600896307069098344464) (lf 16308920467) (lf 16308920467)) (node (lf 66526426882073) (lf 9298023806540972556346) (lf 66526426882073) (lf 66526426882073)) (node (lf 9150697582724241866934) (lf 122609103142986) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 7600923333064909127704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1117012568583372890) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 990866690986868744) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 6272640672762163413028) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 1080966176089964602) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 9298239962830412316700) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 122605479165972) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956875) (lf 3539287) (lf 8707664934791293583398) (lf 9731956875)) (node (lf 7315169293) (lf 1135030264486920288) (lf 7315169293) (lf 7315169293)) (node (lf 133604958691475) (lf 954868685796278318) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679251) (lf 1099000916034355242) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910023) (lf 878285499884830736) (lf 8117477222917199183932) (lf 1677910023)) (node (lf 2007229) (lf 1008922874427998224) (lf 2007229) (lf 2007229)) (node (lf 136904298930329) (lf 8855365002464456196160) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056315) (lf 115455701016658) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1080953531236483100) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 1080980469002928152) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095471648) (lf 9298276023513268551766) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105535) (lf 738667311682322444) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 7305757406889440149516) (lf 155659)) (node (lf 516111) (lf 1080971124227833896) (lf 516111) (lf 516111)) (node (lf 12953559201) (lf 7084306414808068325404) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 1004400582565707784) (lf 1990887) (lf 1990887))) (node (node (lf 11342520455) (lf 3522871) (lf 9002776810074652622884) (lf 11342520455)) (node (lf 1384489) (lf 1135012670153392192) (lf 1384489) (lf 1384489)) (node (lf 15839494284) (lf 8264979106917989695528) (lf 15839494284) (lf 15839494284)) (node (lf 8389533805) (lf 1004411579561197604) (lf 8389533805) (lf 8389533805))) (node (node (lf 79724123619464) (lf 3309923) (lf 990883184466690086) (lf 79724123619464)) (node (lf 925743) (lf 8855139796094808195088) (lf 925743) (lf 925743)) (node (lf 1098999269854716114) (lf 9150566940944269787182) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641320661) (lf 108858027065412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573011789929414664) (lf 116561319952400) (lf 129749620686916) (lf 10330573011789929414664)) (node (lf 1499289) (lf 8264843990133075312664) (lf 1499289) (lf 1499289)) (node (lf 9224371956382669815962) (lf 9150666030031676768320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 8707493781512778776584) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597587) (lf 3326211) (lf 9003074034455920082956) (lf 1597587)) (node (lf 2214830097) (lf 1008901984982138926) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 9150368772665060474908) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 1004384090159480844) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033385995) (lf 3293509) (lf 990882084149559332) (lf 5033385995)) (node (lf 1400875) (lf 117661972848726) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 963886879764824104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 1004396186532397094) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3277173) (lf 972870983906623530) (lf 14161240211)) (node (lf 11216124835161132302352) (lf 7600842263873569800208) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 135804250415303) (lf 9298023804341949300790) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 134155384815684) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 878307490654584856) (lf 3959644171) (lf 3959644171)) (node (lf 16711491737) (lf 7895990173451506008088) (lf 16711491737) (lf 16711491737)) (node (lf 14832853149) (lf 8855446074954330406990) (lf 14832853149) (lf 14832853149)) (node (lf 139105067049149) (lf 6567806576947399835656) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 8707628896098669903892) (lf 10000375941)) (node (lf 15100813457) (lf 1080963977066709046) (lf 15100813457) (lf 15100813457)) (node (lf 14564253833) (lf 954876381169827868) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1062926485121654796) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 3211601) (lf 8707854084876131860516) (lf 10537246859)) (node (lf 7315218469) (lf 1135024766928781398) (lf 7315218469) (lf 7315218469)) (node (lf 50033618214931) (lf 9298275998224501112872) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194665) (lf 846770192662364202) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408787) (lf 3539325) (lf 1062947375842918450) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 7896071233846752313360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564384981) (lf 8043744288718243676218) (lf 14564384981) (lf 14564384981)) (node (lf 70926621122649) (lf 1004421477716131914) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 51129505521685) (lf 878297595318222876) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 8265006119719660945432) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1135030265627770976) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 6936642381429482881036) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 747687703466000420) (lf 11208302727)) (node (lf 1368103) (lf 927848738507571264) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 7600842277067709333544) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 1004418175557320724) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 3391835) (lf 7748479278952925855782) (lf 11745222795)) (node (lf 3154436111) (lf 6198790635077291409424) (lf 3154436111) (lf 3154436111)) (node (lf 133605361344659) (lf 8855301942174068244526) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332435) (lf 1004418177570586674) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268893331) (lf 756694357259911184) (lf 103361072988220) (lf 10268893331)) (node (lf 12684927125) (lf 8043744265628499492880) (lf 12684927125) (lf 12684927125)) (node (lf 51133398278171) (lf 981901279884951616) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 1098993765584724050) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 783718705078321192) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 8855401009271242670104) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005191840) (lf 9298239996915272777818) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 6936723446222775697420) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 17249018081) (lf 846753702739410956) (lf 1138821)) (node (lf 1319055) (lf 819750800632234030) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 8264898035527627112476) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004411577682149384) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 3522875) (lf 846766894463025188) (lf 10268778629)) (node (lf 2751782921) (lf 116562058567758) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139599) (lf 954868685393625128) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484331) (lf 1004418176631062564) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3260777) (lf 8707664936990316838954) (lf 1204243)) (node (lf 7583834159) (lf 6862945479326081286160) (lf 7583834159) (lf 7583834159)) (node (lf 1098999269854716052) (lf 9298167915131978907694) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16443662549) (lf 14965932100) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280507017) (lf 1008913528579162128) (lf 972888577166475338) (lf 119307280507017)) (node (lf 16711688375) (lf 6862945483724127797272) (lf 16711688375) (lf 16711688375)) (node (lf 68725718605853) (lf 981901280824475726) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 6125057697579801018376) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 4362346521) (lf 1116988376039227438) (lf 4362346521) (lf 4362346521)) (node (lf 56630687883271) (lf 7084387479601361141788) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 1004396184787566604) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3227975) (lf 8707755005684329529380) (lf 10403029131)) (node (lf 129205167055019) (lf 123159530725472) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1117009267095699496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 122606687125542) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 3375481) (lf 972870984980430890) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 8264925050528321617936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 8855446061760190873654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 1008889885857439768) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949019) (lf 9297942723055982067736) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101304989) (lf 9298239990318203011150) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653501) (lf 8707628889501600137224) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3391773) (lf 846758099175309332) (lf 1105927)) (node (lf 319523) (lf 864793393975787578) (lf 319523) (lf 319523)) (node (lf 14497136776) (lf 1080980469271363612) (lf 14497136776) (lf 14497136776)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246853) (lf 3342673) (lf 6567806593440074252326) (lf 10537246853)) (node (lf 499749) (lf 1080983770423492698) (lf 499749) (lf 499749)) (node (lf 12470512451469747699730) (lf 8855256906177794457646) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 111225898279995991999184976) (lf 122606955561002) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108257235077) (lf 3441023) (lf 945859281344299068) (lf 117108257235077)) (node (lf 2007219) (lf 9150449830861283524624) (lf 2007219) (lf 2007219)) (node (lf 16711885015) (lf 9150566947541339553850) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259515480) (lf 1062972121162809418) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85835946946058649289785356) (lf 864780749122306076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 954876380901392408) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 8855419057754612645974) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 6936714439023520940044) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 8707610890496253411364) (lf 11208417415)) (node (lf 56628540203047) (lf 963877535526600768) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 8855220874082240544808) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1098959680724262932) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3277149) (lf 8707709970787567370278) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 8265069182209072152622) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 1099000916571226162) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 878297594512916496) (lf 972880880585080892) (lf 14429642899)) (node (lf 1098981675118133396) (lf 8265123208911926280208) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 67626072694811) (lf 1135023667215827008) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255266875) (lf 1062972122102333528) (lf 8255266875) (lf 8255266875))) (node (node (lf 8117414157133615939724) (lf 878304193193394216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 8855419023669752184856) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 122604673818632) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 6567806579146423091212) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 90117) (lf 8658067521) (lf 8117333081340843999244) (lf 90117)) (node (lf 516129) (lf 963877533915988008) (lf 516129) (lf 516129)) (node (lf 516143) (lf 9298167903037351002136) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 14965932095) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 22541666230281) (lf 3326257) (lf 7305676355290286866468) (lf 22541666230281)) (node (lf 100617059360903) (lf 1080969471201902627) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463885) (lf 8264961092519480180776) (lf 15906463885) (lf 15906463885)) (node (lf 15906726059) (lf 1004400584444756004) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 3473761) (lf 909818391173873702) (lf 5435957261)) (node (lf 1071961176664260774) (lf 6198808649475800924176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 1135023666007867438) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 122608163618876) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 878304191582781456) (lf 9003074060844199149628) (lf 1253401)) (node (lf 12282388647) (lf 9298239956233342550032) (lf 12282388647) (lf 12282388647)) (node (lf 121510733439131) (lf 8265123235300205346880) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 134148204068959) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 8707754992490189996044) (lf 1204359)) (node (lf 1237135) (lf 878307492130979886) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 6862972507520915324956) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004421473286946824) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 7969840206738331500580) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 1008919579315667022) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 9150449844055423057960) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 90166933577764) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10134659219) (lf 3285391) (lf 8117414162626811232298) (lf 10134659219)) (node (lf 532497) (lf 8043537100045640073232) (lf 532497) (lf 532497)) (node (lf 65426781003847) (lf 7600923349557583544374) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114389) (lf 120952655151172) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307817394313) (lf 878287699444989976) (lf 1099008059235991632) (lf 119307817394313)) (node (lf 2040001) (lf 8855193843688383250456) (lf 2040001) (lf 2040001)) (node (lf 15101305051) (lf 8265105228598277226574) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419772) (lf 7748371176069194350600) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 6272640663966070390804) (lf 4630618117)) (node (lf 10805813393) (lf 864791194952532022) (lf 10805813393) (lf 10805813393)) (node (lf 15503843527) (lf 954868684588318748) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1004411577950584844) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3244363) (lf 90166933454884) (lf 13624500363)) (node (lf 1053944578863022218) (lf 981902377450422358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 8855419032465845207080) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040714415) (lf 1004421475300212774) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243008891726479364) (lf 3187075) (lf 846774591044419634) (lf 1243008891726479364)) (node (lf 16308953267) (lf 7084369458605781860368) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 8265006138411358617658) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1062972120894373958) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1116999920173121560) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 7896044216647034552344) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1135024768069632086) (lf 16980353181) (lf 16980353181)) (node (lf 139104127525053) (lf 846751503716155400) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 81370840432660) (lf 2617368583)) (node (lf 1400995) (lf 963877535123947578) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 8265123215508996046876) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 846758098034458644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723147) (lf 3359063) (lf 8707628905994274553894) (lf 5301723147)) (node (lf 892941) (lf 1080987068958376032) (lf 892941) (lf 892941)) (node (lf 118211795902611) (lf 8264979110216524578862) (lf 118211795902611) (lf 118211795902611)) (node (lf 17181843694) (lf 1004421475568648234) (lf 17181843694) (lf 17181843694))) (node (node (lf 7822122132367603810436) (lf 119859854393379) (lf 1098981670956597308) (lf 7822122132367603810436)) (node (lf 16443138197) (lf 9150512881256066826256) (lf 16443138197) (lf 16443138197)) (node (lf 14564368537) (lf 7896134310629814681664) (lf 14564368537) (lf 14564368537)) (node (lf 16712114393) (lf 122610311200848) (lf 16712114393) (lf 16712114393))) (node (node (lf 103914386186381) (lf 963877533110681628) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 963886878691082264) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537232) (lf 9298167937122211463254) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105591) (lf 7748371178268217606156) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 90119) (lf 8657969249) (lf 6936777489418304241676) (lf 90119)) (node (lf 778267) (lf 1080956277062172707) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 6420223628153316507676) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1004392885984198664) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098951421956) (lf 3359031) (lf 8117333094534983532580) (lf 9740061028098951421956)) (node (lf 8486285992611741450374) (lf 1116998271643877440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15839346828) (lf 7084387486198430908456) (lf 15839346828) (lf 15839346828)) (node (lf 15772246187) (lf 1004406082002976804) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 3162467) (lf 8117540261217354580006) (lf 88520417976457)) (node (lf 385065) (lf 954848892573417488) (lf 385065) (lf 385065)) (node (lf 121510599237781) (lf 9150548926545760272430) (lf 121510599237781) (lf 121510599237781)) (node (lf 1675405039932162148) (lf 1062952873400983612) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 48929945329673) (lf 878307490117713936) (lf 6979977284) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 954848893110288408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 8855446067257749012544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 6051162634893771505672) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3219847) (lf 972854492306014220) (lf 1335435)) (node (lf 8191210140627507527822) (lf 963877534318641198) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 178125514752004) (lf 8043564128240474112028) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047258181) (lf 1062972116733624328) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3195205) (lf 90165322743844) (lf 2885804043)) (node (lf 11342766217) (lf 1117005970372755534) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 8855364989270316662824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 1098968476817285156) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 3506545) (lf 93465468239914) (lf 12013723795)) (node (lf 7583834153) (lf 9297915697060171284496) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215052822) (lf 8265006136212335362102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040563618513108) (lf 129749620613188) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378259) (lf 878301993096364056) (lf 1099008059235991656) (lf 1946378259)) (node (lf 12953395353) (lf 6862972505321892069400) (lf 12953395353) (lf 12953395353)) (node (lf 139103053766869) (lf 8265123242996786741326) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 6272640657369000624136) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 765693305077186580) (lf 9463472261)) (node (lf 12953329817) (lf 963877534855512118) (lf 12953329817) (lf 12953329817)) (node (lf 15503777927) (lf 8855301932278463594524) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1004421473555382284) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 972867686445547556) (lf 9887580933094851559428)) (node (lf 892971) (lf 1080981569252753494) (lf 892971) (lf 892971)) (node (lf 1513271053890756624) (lf 9298167911833444024360) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129856913489) (lf 1062972118746890278) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 3391869) (lf 8707709977384637136946) (lf 117108257235091)) (node (lf 102816619585683) (lf 8855274904083629555728) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 981901279482298426) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 756694358065217564) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 954868684319883288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1135026967092887642) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 1062924286098538504) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 6936723459416915230756) (lf 4765048839)) (node (lf 11342749829) (lf 1080971125435793466) (lf 11342749829) (lf 11342749829)) (node (lf 12175328513094792527882) (lf 6715398561528040243240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044840) (lf 1004411578487455764) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9731956871) (lf 3211609) (lf 846767993974652966) (lf 9731956871)) (node (lf 7315365901) (lf 1117024662070427760) (lf 7315365901) (lf 7315365901)) (node (lf 133605361377491) (lf 7896071250339426730030) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 122607492431922) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 734172510832263184) (lf 909830485801779260) (lf 3691192343)) (node (lf 1351829) (lf 1080980468466057232) (lf 1351829) (lf 1351829)) (node (lf 9150593986187843240088) (lf 9150512907644345892928) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389615731) (lf 122609640210514) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719763613) (lf 1080971123422527516) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 1117009266021957656) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471083827036192) (lf 8855446081551400173658) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056439) (lf 8707601870102859120652) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 286731) (lf 17249050849) (lf 7453331359479384997900) (lf 286731)) (node (lf 86441664369572614215221262) (lf 1116999921246863400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248559293) (lf 7600815248872875294748) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1004406080123928584) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3359035) (lf 6936777502612443775012) (lf 84122371432581)) (node (lf 2751782949) (lf 1135012667535679552) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 8855274917277769089064) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 909817291058266148) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87970662170764) (lf 3342691) (lf 1062940778773151782) (lf 87970662170764)) (node (lf 4362461225) (lf 9297861653864642740240) (lf 4362461225) (lf 4362461225)) (node (lf 990910679573217428) (lf 9298140893534214635566) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114419) (lf 122608834625604) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573015638421454856) (lf 963877532305375248) (lf 134148204068932) (lf 10330573015638421454856)) (node (lf 2039991) (lf 8855139800492854706200) (lf 2039991) (lf 2039991)) (node (lf 1810525) (lf 9298239982621621616704) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 6051198663690790535176) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1008913530592428078) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 9297942725255005323292) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1004392886252634124) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3342661) (lf 90166933356580) (lf 5033517067)) (node (lf 3959808043) (lf 119860995842138) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 981901278274338856) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 1004400584578973734) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3309941) (lf 93465468338218) (lf 14161436819)) (node (lf 1466419) (lf 954858788178214928) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1080980471016194102) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 909835982755938374) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 927848735823216664) (lf 6107389979) (lf 6107389979)) (node (lf 1116998272919339160) (lf 8264925054926368129048) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 15101305045) (lf 9150593980134220103758) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 6936741458422261956616) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 846758098370002964) (lf 11074117765)) (node (lf 15101075617) (lf 1080971125167358006) (lf 15101075617) (lf 15101075617)) (node (lf 1769670) (lf 7896134290838605381660) (lf 1769670) (lf 1769670)) (node (lf 16040911015) (lf 1062926485121916940) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 3244369) (lf 1062939679261524004) (lf 86321394720901)) (node (lf 4093992973) (lf 1008926174237950042) (lf 4093992973) (lf 4093992973)) (node (lf 63228026183699) (lf 7084369475098456277038) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926084186193) (lf 846770194809847850) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 86321931657349) (lf 3359103) (lf 891816085010546748) (lf 86321931657349)) (node (lf 1548467) (lf 8043645186436697161744) (lf 1548467) (lf 1548467)) (node (lf 136903762043093) (lf 8265105217603160948794) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306077785) (lf 990902975072010314) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 878301993364799516) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 8855301930079440338968) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 1117024663211278448) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8707529812508821061644) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 7969741127546529169444) (lf 13355786375)) (node (lf 30239724216359) (lf 116561118781504) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 954858789788827688) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1004423673115541524) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3440987) (lf 7969840207837843128358) (lf 13892706443)) (node (lf 61026049810471) (lf 6420151563962208682000) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 9150449847353957941294) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332403) (lf 122607492726834) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893319) (lf 756683906732064784) (lf 1062952873400860732) (lf 10268893319)) (node (lf 16443220133) (lf 8265105194513416765456) (lf 16443220133) (lf 16443220133)) (node (lf 67626206978123) (lf 1008922877649223744) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 1099000918718709842) (lf 8255332443) (lf 8255332443))) (node (node (lf 6936696433977169445004) (lf 878297596123529256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 9150548914451132366872) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 9150666047623862812768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 7969741114352389636108) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 8707709956493916209164) (lf 1204357)) (node (lf 1826977) (lf 878301994572759086) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 8855193845887406506012) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 909801897895477256) (lf 1925283) (lf 1925283))) (node (node (lf 11342520453) (lf 3350935) (lf 7305757420083579682852) (lf 11342520453)) (node (lf 7046766631) (lf 963883580894396494) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806791) (lf 7896071247040891846696) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 1004421475165995044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812111379) (lf 3309929) (lf 846770192997908522) (lf 1812111379)) (node (lf 7583686673) (lf 7084306408210998558736) (lf 7583686673) (lf 7583686673)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 115455096930372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876937) (lf 1080953530431176720) (lf 118754235842640) (lf 10268876937)) (node (lf 12282306713) (lf 7084306412609045069848) (lf 12282306713) (lf 12282306713)) (node (lf 68725987057693) (lf 1008922878588747854) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 6272631650169745866760) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3522827) (lf 738671708118220820) (lf 2483101701)) (node (lf 6509830169) (lf 1116999921649516590) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 8264979100320919928860) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443613413) (lf 1004400582834143244) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3260743) (lf 909817291662245924) (lf 11476770955)) (node (lf 129204361715851) (lf 123159530987616) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 1135023665605214248) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 1004411579695415334) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 3424633) (lf 8707854088174666743850) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 8855220860888101011472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 9150666024534118629430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 1004421477447696454) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 1008889885857701912) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 7084369463003828371480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 981902380738756694) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 6936777487219280986120) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 7748479269057321205780) (lf 1006706695)) (node (lf 352291) (lf 878307492936286266) (lf 352291) (lf 352291)) (node (lf 14497136776) (lf 1135023664799907868) (lf 14497136776) (lf 14497136776)) (node (lf 1108016365720617126) (lf 1004392886789505044) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 702640716170477700) (lf 3162451) (lf 6936741474914936373286) (lf 702640716170477700)) (node (lf 303117) (lf 1117012567442522202) (lf 303117) (lf 303117)) (node (lf 12470512453668770955282) (lf 9150404811357684154414) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140753663541484) (lf 1004411579963850794) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295441557) (lf 3506559) (lf 972880879511175228) (lf 14295441557)) (node (lf 12685041829) (lf 9298023783451228373008) (lf 12685041829) (lf 12685041829)) (node (lf 14564384921) (lf 9298140900131284402234) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710259417176) (lf 1098989367538212938) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 85837127537679366701088780) (lf 864776894858919964) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 7896134288639582126104) (lf 8389107771) (lf 8389107771)) (node (lf 53332555800657) (lf 9150566962934502342742) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007711) (lf 738667309266403340) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 9002758795676143108132) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 981890282822516800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 9150368779262130241576) (lf 120410416439435) (lf 120410416439435)) (node (lf 109412288176133265261412394) (lf 1099000914557960212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 3318163) (lf 9002857875967457067046) (lf 1187857)) (node (lf 131403384971431) (lf 8264825971336519286800) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 981901278676992046) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 122608163520572) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 8707836083671761879100) (lf 12282159239)) (node (lf 1499191) (lf 8855419019271705673744) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 8043744292016778559552) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 122610311299164) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414155484147122316) (lf 864783498371137576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135012671898730652) (lf 9150566928849641881624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 122606552866852) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 6936741460621285212172) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 8658034801) (lf 765688909446594572) (lf 155653)) (node (lf 778273) (lf 981891932425502760) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 9150666008041444212760) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 14966128703) (lf 1892581) (lf 1892581))) (node (node (lf 9739988966106397196292) (lf 3162419) (lf 7453250307880231714852) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1080969474624847936) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611341) (lf 8855256902879259574312) (lf 15906611341) (lf 15906611341)) (node (lf 16040943819) (lf 846766894127480868) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 3490145) (lf 972868784883367974) (lf 5435957257)) (node (lf 1071961176664260750) (lf 6420169578360718196752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 8043744282121173909550) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867123) (lf 1004418178241675324) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 864770297587589136) (lf 108857020432452) (lf 13745439023113)) (node (lf 12282388631) (lf 6198808653873847435288) (lf 12282388631) (lf 12282388631)) (node (lf 138003542139083) (lf 8855419045659984740416) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 134155384815720) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335431) (lf 3162371) (lf 972854491232206860) (lf 1335431)) (node (lf 1826967) (lf 927848737299611694) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 7084333436405832597532) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1004423672310235144) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3522881) (lf 8117414159328276348964) (lf 1138699)) (node (lf 7046766601) (lf 1080977167783411747) (lf 7046766601) (lf 7046766601)) (node (lf 61028197523471) (lf 9298023796645367906344) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 122606553202724) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3441009) (lf 846770195413827626) (lf 10403094675)) (node (lf 925761) (lf 8264898028930557345808) (lf 925761) (lf 925761)) (node (lf 47834326425623) (lf 954868686333149238) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 122610311200836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563877001) (lf 878294296514854936) (lf 972892975212986450) (lf 14563877001)) (node (lf 1384601) (lf 9150341748868272947224) (lf 1384601) (lf 1384601)) (node (lf 139103322218715) (lf 8855401038958056620110) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 8117306057544056471560) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 6936723450620822208532) (lf 2483200005)) (node (lf 12953329821) (lf 878307492667850806) (lf 12953329821) (lf 12953329821)) (node (lf 13893165191) (lf 7896071240443822080028) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 122604942393356) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 1062939679261327396) (lf 7453250302387237781643)) (node (lf 352293) (lf 981902379597906006) (lf 352293) (lf 352293)) (node (lf 1513262256791076880) (lf 9298140890235679752232) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8855513644349823500462) (lf 1004423674323501094) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243008891927830532) (lf 3219847) (lf 846774591849726002) (lf 1243008891927830532)) (node (lf 12550824083) (lf 8855256889685120040976) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 8855301948771138011194) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 1098987168514957382) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 1134990677302861848) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 8264979098121896673304) (lf 102816351084699) (lf 102816351084699)) (node (lf 9298167940976811344028) (lf 1008926177526284378) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 8707709954294892953608) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 1062930883168305172) (lf 4764852231)) (node (lf 1466531) (lf 981891933633462330) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 9298167905236374257692) (lf 58829979607051) (lf 58829979607051)) (node (lf 13282196226605860044900) (lf 1004406080929234964) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301723143) (lf 3424599) (lf 9002776811174164250662) (lf 5301723143)) (node (lf 4093943821) (lf 1117015860944044099) (lf 4093943821) (lf 4093943821)) (node (lf 133605361361107) (lf 9150422825756193669166) (lf 133605361361107) (lf 133605361361107)) (node (lf 17181843692) (lf 122606955855914) (lf 17181843692) (lf 17181843692))) (node (node (lf 1237015) (lf 123158389325859) (lf 891816087292264508) (lf 1237015)) (node (lf 1548453) (lf 963886878154211344) (lf 1548453) (lf 1548453)) (node (lf 16711950553) (lf 8043708263219759530048) (lf 16711950553) (lf 16711950553)) (node (lf 17249018073) (lf 14966128720) (lf 17249018073) (lf 17249018073))) (node (node (lf 121506572230797) (lf 981891931620196380) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 981901277200597016) (lf 8389107741) (lf 8389107741)) (node (lf 106389051217826615441096736) (lf 9150666042126304673878) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105583) (lf 7969732107153134878732) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155655) (lf 8657838145) (lf 8707664920497642422284) (lf 155655)) (node (lf 188431) (lf 1080956280485314600) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 6715371533333206204444) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3424567) (lf 765702103586127908) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 1116999922857476160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682572) (lf 954865386858692648) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941613) (lf 90166329376804) (lf 1941613) (lf 1941613))) (node (node (lf 720655664502898824) (lf 3195235) (lf 972868785957175334) (lf 720655664502898824)) (node (lf 532527) (lf 8043483056850111528976) (lf 532527) (lf 532527)) (node (lf 134704738771093) (lf 8265123225404600696878) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407238955417700) (lf 1062972120223285308) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10330320810210796666888) (lf 927831143100301328) (lf 129749620490308) (lf 10330320810210796666888)) (node (lf 1581239) (lf 7895909108658213191704) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 6272523563778688778248) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8707836057283482812428) (lf 1597579)) (node (lf 1318945) (lf 981880387217866798) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 8264925057125391384604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 1098953083654496264) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3227973) (lf 945846087204765732) (lf 5033287691)) (node (lf 11342749833) (lf 1135020368882270286) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717255) (lf 9150512894450206359592) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960495) (lf 1099000915631702052) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 3178869) (lf 1062942977796112426) (lf 14161207443)) (node (lf 7583637521) (lf 6715398548333900709904) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748167) (lf 8855301946572114755638) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 129757338239044) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 878304192119652376) (lf 3959660571) (lf 3959660571)) (node (lf 16711688361) (lf 7084333434206809341976) (lf 16711688361) (lf 16711688361)) (node (lf 121510733455517) (lf 8855419053356566134862) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 6936723444023752441864) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 8117333085738890510356) (lf 10000343173)) (node (lf 15100813465) (lf 981891933365026870) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 9150449837458353291292) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927751) (lf 76972794044428) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 3490127) (lf 8707836070477622345764) (lf 86321394720907)) (node (lf 4093992997) (lf 1080981571400237142) (lf 4093992997) (lf 4093992997)) (node (lf 1728595) (lf 9150666016837537234984) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 1099000915765919782) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312403) (lf 3416479) (lf 97863514849330) (lf 10537312403)) (node (lf 133603213631667) (lf 7600923328666862616592) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297302) (lf 1008922877246570554) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440393833) (lf 1004418179181199434) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237069845) (lf 878294296783290396) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 7896071238244798824472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 1080987070099226720) (lf 778327) (lf 778327)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 747687702660694052) (lf 9597689991)) (node (lf 15369314469) (lf 1116999922454822970) (lf 15369314469) (lf 15369314469)) (node (lf 12175328519691862294538) (lf 6862972514117985091624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860028456) (lf 1004413777510744084) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11745239183) (lf 3227993) (lf 7453331373773036159014) (lf 11745239183)) (node (lf 1433647) (lf 1135039060579942512) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 8043645202929371578414) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896979) (lf 1004411580500721714) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838675991) (lf 878287698908119056) (lf 8707773033276978577468) (lf 5838675991)) (node (lf 2007205) (lf 1117009265485086736) (lf 2007205) (lf 2007205)) (node (lf 51133398278219) (lf 9298086860234290741312) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 1062964968028889170) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386137229) (lf 1116999920441557020) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 1135023664531472408) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 9150593986731289870426) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056431) (lf 9002749775282748817420) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050817) (lf 846753701128798220) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 1134999476013858856) (lf 1319067) (lf 1319067)) (node (lf 141300197728417) (lf 954855490448588828) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892515) (lf 74773166587912) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3391803) (lf 801730898189238308) (lf 92918464454789)) (node (lf 22542605918217) (lf 1135014321366990912) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 9150422822457658785832) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 1004413778584485924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 87970662170760) (lf 3178857) (lf 9003074048749571244070) (lf 87970662170760)) (node (lf 7583686697) (lf 6420223621556246741008) (lf 7583686697) (lf 7583686697)) (node (lf 1098997070630109332) (lf 8855446057362144362542) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664576213) (lf 111057050353732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573015638421438472) (lf 981891930814890000) (lf 1098987168514834502) (lf 10330573015638421438472)) (node (lf 12953510057) (lf 9297861658262689251352) (lf 12953510057) (lf 12953510057)) (node (lf 68725987057755) (lf 9298276011418640646208) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 6272559592575707807752) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1089541) (lf 3211529) (lf 6936714443421567451156) (lf 1089541)) (node (lf 6509830173) (lf 1080959579020197934) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 7084369465202851627036) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 860278797688422412) (lf 7852564549) (lf 7852564549))) (node (node (lf 80396297311661228071944203) (lf 3162439) (lf 1062939679261229092) (lf 80396297311661228071944203)) (node (lf 7181033515) (lf 119860996104282) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998050958) (lf 1008922876038610984) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 860290894061338662) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 1062942977796210730) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 7895990169053459496976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415255) (lf 8855401025763917086774) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 116561320017944) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 8855220865286147522584) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 9298167932724164952142) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 765686708007419912) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 7305757411287486660628) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 1116999922186387510) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14497136776) (lf 981901277469032476) (lf 14497136776) (lf 14497136776)) (node (lf 16577781959) (lf 1062972117002059788) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940485) (lf 3260753) (lf 1098968476817358884) (lf 9731940485)) (node (lf 7315365931) (lf 1008926176385433690) (lf 7315365931) (lf 7315365931)) (node (lf 12470512453668972421186) (lf 954863188238057518) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7584194641) (lf 1004406082405629994) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537345173) (lf 3383707) (lf 909830483788464188) (lf 10537345173)) (node (lf 1466533) (lf 8265006115321614434320) (lf 1466533) (lf 1466533)) (node (lf 15101272279) (lf 9150548933142830039098) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943320) (lf 111057654505546) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 9150449835259330035736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1135039061720793200) (lf 1827031) (lf 1827031)) (node (lf 1056831) (lf 6125057699778824273932) (lf 1056831) (lf 1056831)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8117315080136474017828) (lf 11208351879)) (node (lf 30239321546759) (lf 116561320345664) (lf 30239321546759) (lf 30239321546759)) (node (lf 15772377291) (lf 7895990182247599030312) (lf 15772377291) (lf 15772377291)) (node (lf 7449960523) (lf 122605479460884) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 3490139) (lf 8117414160427787976742) (lf 11745222791)) (node (lf 61026049777679) (lf 7084234350616960499728) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 9298023799943902789678) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 1062972119552196658) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 878294295977984016) (lf 1098981670956695612) (lf 14429659287)) (node (lf 16443220117) (lf 8855401004873196158992) (lf 16443220117) (lf 16443220117)) (node (lf 51133398212635) (lf 1080980471687282752) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 122610042863704) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117288054694580748428) (lf 878301994170105896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 9298122867041077215256) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909216) (lf 9298240000213807661152) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958111) (lf 747674510937079820) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 9002857861673805905932) (lf 1335429)) (node (lf 1269911) (lf 837765199141748782) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1004413776705437704) (lf 1990851) (lf 1990851))) (node (node (lf 10268844169) (lf 3375425) (lf 7453331372673524531236) (lf 10268844169)) (node (lf 57727112241161) (lf 963883583041880142) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523106831) (lf 8043645199630836695080) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 1004423674189283364) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3342697) (lf 7305757423382114566186) (lf 3422724115)) (node (lf 532521) (lf 7600815242275805528080) (lf 532521) (lf 532521)) (node (lf 48934106587207) (lf 9298239972726016966702) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 122609640030276) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307280490633) (lf 1080971122617221136) (lf 1062968266563715152) (lf 119307280490633)) (node (lf 16711606441) (lf 954855490180153368) (lf 16711606441) (lf 16711606441)) (node (lf 1567320846489067610) (lf 1080980472626806862) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329235005) (lf 6936714436824497684488) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 8117306064141126238228) (lf 4630585349)) (node (lf 6509830161) (lf 1135002774548742190) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 8855274910680699322396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676901) (lf 1004406080392364044) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3293511) (lf 8707773020082839044132) (lf 13624254603)) (node (lf 837765199679471754) (lf 131955624009840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 8265105207707556298792) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 1004413778718703654) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 1062942977796407338) (lf 10182728842672787832836)) (node (lf 92487031319406406267060242) (lf 9150368766067990708240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 9298239977124063477814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 1004423676470984774) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 1008913529116033048) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 954863186761662488) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1008923978503028822) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 846751501300236296) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 8117414150532183326740) (lf 1543577607)) (node (lf 417827) (lf 927848738104918074) (lf 417827) (lf 417827)) (node (lf 1769608) (lf 8043744272225569259548) (lf 1769608) (lf 1769608)) (node (lf 66528037642343) (lf 1004393986301149204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3195219) (lf 765703200681836582) (lf 1171471)) (node (lf 892965) (lf 1135026965952036954) (lf 892965) (lf 892965)) (node (lf 102158438020456222074355730) (lf 9297978763947629002798) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 1004413778987139114) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312389) (lf 3539327) (lf 990895278289092668) (lf 10537312389)) (node (lf 16443220147) (lf 7896134284241535614992) (lf 16443220147) (lf 16443220147)) (node (lf 15101272277) (lf 9150593969139103825978) (lf 15101272277) (lf 15101272277)) (node (lf 16712130777) (lf 1099000918181838922) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280084) (lf 878307490923020316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 8265069170114444247064) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 9298140915524447191126) (lf 70925010313297) (lf 70925010313297)) (node (lf 974943) (lf 7305649320498383061004) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 6567806592340562624548) (lf 13356032135)) (node (lf 100617059377319) (lf 981891934036115520) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 9297942731852075089960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 860278799299035172) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3375457) (lf 91266444984358) (lf 44531361898505)) (node (lf 131403384971407) (lf 8855121781696298680336) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237843) (lf 1008922876441264174) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315731) (lf 1004411581171810364) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 837748699420712976) (lf 8707854098070271393852) (lf 14429642887)) (node (lf 65424633258023) (lf 8855446040869469945872) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 8265105220901695832128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114248065300118170422165562) (lf 1099000919389798492) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 8117414157133615890572) (lf 878307491728326696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 9298140881439586730008) (lf 532543) (lf 532543)) (node (lf 942183) (lf 122606687084582) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 765688907030675468) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 286725) (lf 8658034785) (lf 8707628891700623392780) (lf 286725)) (node (lf 221207) (lf 1008898686447255592) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 9298239960631389061144) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004379691844468744) (lf 1925349) (lf 1925349))) (node (node (lf 9740061023700435124228) (lf 3309875) (lf 765702101975515172) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 1080969471201927232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15839494346) (lf 9150404808059149271080) (lf 15839494346) (lf 15839494346)) (node (lf 16040943787) (lf 860290893927120932) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 91266445082662) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 7084252365015470014480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 8265105211006091182126) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867109) (lf 122608163815484) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48929945346069) (lf 864780748316999696) (lf 111056043720772) (lf 48929945346069)) (node (lf 12282290327) (lf 6420169582758764707864) (lf 12282290327) (lf 12282290327)) (node (lf 120410684874907) (lf 9150566950839874437184) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1099008066416705644) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597575) (lf 3187075) (lf 76972793921548) (lf 1597575)) (node (lf 1564815) (lf 116559910821934) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 954858788983521308) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 74773770788872) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3547567) (lf 846766896878944292) (lf 2885787659)) (node (lf 11342766245) (lf 1080977171206242382) (lf 11342766245) (lf 11342766245)) (node (lf 100948774286038799349235726) (lf 954876381975134248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 1062939679261450276) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3457393) (lf 8707709972986590625834) (lf 12013707411)) (node (lf 925713) (lf 8855193839290336739344) (lf 925713) (lf 925713)) (node (lf 103366625961301253300994070) (lf 7896071254737473241142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 6980100164) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969714099905612644488) (lf 783715955561054232) (lf 990910672257384536) (lf 7969714099905612644488)) (node (lf 2039977) (lf 9297915701458217795608) (lf 2039977) (lf 2039977)) (node (lf 123709890977949) (lf 9150548944137946316878) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 738665112659066888) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 8707610881700160389140) (lf 4630683653)) (node (lf 15100813469) (lf 927848737836482614) (lf 15100813469) (lf 15100813469)) (node (lf 15503909063) (lf 8043645193033766928412) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1004418175020449804) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3293515) (lf 945846088681275428) (lf 1155085)) (node (lf 499755) (lf 1008923975214694486) (lf 499755) (lf 499755)) (node (lf 1513271052884099088) (lf 8855446054063609479208) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1974385) (lf 122606687420454) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 3244411) (lf 8117414167024857743410) (lf 86321931657363)) (node (lf 16308986035) (lf 7084387473004291375120) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348761) (lf 9150449853951027707962) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 1134990677303123992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 9150422813661565763608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1080983771564343386) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 9002857859474782650376) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 1062930883168501780) (lf 2617434119)) (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 9150666010240467468316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282160193960349040680) (lf 81370236354580) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5301985295) (lf 3490135) (lf 6936777503711955402790) (lf 5301985295)) (node (lf 7315365925) (lf 1117015865977405536) (lf 7315365925) (lf 7315365925)) (node (lf 120410819158163) (lf 7600923345159537033262) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 1062972119015325738) (lf 1990771) (lf 1990771))) (node (node (lf 1677910035) (lf 138551552344099) (lf 8707755018878469062716) (lf 1677910035)) (node (lf 1548437) (lf 981901276663726096) (lf 1548437) (lf 1548437)) (node (lf 15101272217) (lf 8265069192104676802624) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315284696) (lf 134155384815696) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 1008922874964869144) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095537184) (lf 9298239994716249522262) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 8117306059743079727116) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 286727) (lf 17249050873) (lf 846753700323491852) (lf 286727)) (node (lf 778263) (lf 1080956277062393896) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 6862945485923151052828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 1004396184519131144) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 3506487) (lf 8707628904894762926116) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 1135012667535654947) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682572) (lf 8043618178033072422952) (lf 129757137682572) (lf 129757137682572)) (node (lf 8389501035) (lf 122606552907812) (lf 8389501035) (lf 8389501035))) (node (node (lf 720655664502898824) (lf 3260771) (lf 8707836071577133973542) (lf 720655664502898824)) (node (lf 385041) (lf 8264843985735028801552) (lf 385041) (lf 385041)) (node (lf 134705007206549) (lf 8855419035764380090414) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 1099000917242314812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573015638421454868) (lf 927848735286345744) (lf 118754235842628) (lf 10330573015638421454868)) (node (lf 1499305) (lf 8043483061248158040088) (lf 1499305) (lf 1499305)) (node (lf 9224371956933029609626) (lf 9298167925027583557696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 6936606350433440595976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1062926485121990668) (lf 1335443)) (node (lf 2214830105) (lf 981891932828155950) (lf 2214830105) (lf 2214830105)) (node (lf 1459221259480481796) (lf 8855220867485170778140) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 1099000913752653832) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885902347) (lf 3260741) (lf 972867685371641892) (lf 2885902347)) (node (lf 92919873962120) (lf 117661971955747) (lf 92919873962120) (lf 92919873962120)) (node (lf 113813078204559) (lf 9298086847040151207976) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 860280998456541222) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 3195253) (lf 1098971775351947306) (lf 12013756563)) (node (lf 7583834129) (lf 7084333429808762830864) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415315) (lf 9150449851752004452406) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 134148203995204) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 864780748853870616) (lf 6107144219) (lf 6107144219)) (node (lf 16711688345) (lf 954858788715085848) (lf 16711688345) (lf 16711688345)) (node (lf 16980353243) (lf 9150566958536455831630) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180221) (lf 747672311913824264) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 765693307493105684) (lf 11074084997)) (node (lf 12953329809) (lf 1008913531129298998) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 9298023790048298139676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 122604942589964) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940491) (lf 3178833) (lf 990882084955062308) (lf 9731940491)) (node (lf 2885984269) (lf 1117010368419266646) (lf 2885984269) (lf 2885984269)) (node (lf 63228026216531) (lf 9298239969427482083368) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 1004400584847409194) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 3506557) (lf 1062947375842721842) (lf 117108525670547)) (node (lf 133603213598867) (lf 954868683783012368) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297240) (lf 1135023666813173818) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 70926621122665) (lf 972888576562495562) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129237069837) (lf 783715955829489692) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 8043645190834743672856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1117015867118256224) (lf 778319) (lf 778319)) (node (lf 9445872510601273245884) (lf 6272559594774731063308) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 7453232293481722200100) (lf 10134560903)) (node (lf 1026913085091496068) (lf 1135014320964337722) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233317385788735498) (lf 7084333443002902364200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 122605479264276) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3359067) (lf 846767994779959334) (lf 13892722831)) (node (lf 3154468903) (lf 1135043458626453624) (lf 3154468903) (lf 3154468903)) (node (lf 133605092909203) (lf 8265006131814288850990) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896947) (lf 122607492530226) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 756683904920084496) (lf 972880879511273532) (lf 5838921751)) (node (lf 2007189) (lf 1135023663994601488) (lf 2007189) (lf 2007189)) (node (lf 67626206978131) (lf 963886881375436864) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 1062972121699680338) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 1135014318951071772) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091067) (lf 8265105198911463276568) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 9150666044325327929434) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056415) (lf 6272640659568023879692) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1106053) (lf 17249018097) (lf 7969840193544191967244) (lf 1106053)) (node (lf 1319063) (lf 1135014319756378152) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 7895963154052764991516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 122604673859592) (lf 1990891) (lf 1990891))) (node (node (lf 9731907717) (lf 3506491) (lf 801730900605157412) (lf 9731907717)) (node (lf 57727112241189) (lf 116562058305614) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806795) (lf 7600923341861002149928) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177963) (lf 122606553006116) (lf 16175177963) (lf 16175177963))) (node (node (lf 87970662154376) (lf 3211625) (lf 6936777505910978658346) (lf 87970662154376)) (node (lf 4362461201) (lf 6715371526736136437776) (lf 4362461201) (lf 4362461201)) (node (lf 1098999269653364884) (lf 9150593962542034059310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549875) (lf 122609103093828) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893321) (lf 1008895936393117712) (lf 1098989367538090058) (lf 10268893321)) (node (lf 12953510041) (lf 6420223625954293252120) (lf 12953510041) (lf 12953510041)) (node (lf 53332555816989) (lf 963886882314960974) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 6936642379230459625480) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 872488965) (lf 3293449) (lf 738671707312914452) (lf 872488965)) (node (lf 2214797329) (lf 1080971124630487086) (lf 2214797329) (lf 2214797329)) (node (lf 47834057990151) (lf 8855256896282189807644) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1004393985764278284) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3211591) (lf 1098968476817063972) (lf 9597722763)) (node (lf 102816082649227) (lf 123159530176547) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 1080980470076669992) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 1004406082137194534) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3252619) (lf 8117540263416377835562) (lf 1220629)) (node (lf 11289920815357227327522) (lf 8043564121643404345360) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 8855419040162426601526) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 122608834707526) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 981891931351760920) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 9150368770466037219352) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 9150666037728258162766) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 8117333079141820743688) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 738671712145571973) (lf 3375389) (lf 7453331363877431509012) (lf 738671712145571973)) (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 1622152) (lf 1008922875233304604) (lf 1622152) (lf 1622152)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 3293521) (lf 9003074047650059616292) (lf 10537279629)) (node (lf 7315218445) (lf 1080983768276009050) (lf 7315218445) (lf 7315218445)) (node (lf 12470404365078690807826) (lf 8264961095818015064110) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584161873) (lf 93464864260138) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268876933) (lf 3408255) (lf 103359462277180) (lf 10268876933)) (node (lf 1466517) (lf 8855301925681393827856) (lf 1466517) (lf 1466517)) (node (lf 123709622509721) (lf 8265123232001670463546) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710259515496) (lf 122609103339594) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569877) (lf 864776894657355804) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9298023787849274884120) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 8265123247394833252438) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 6272631652368769122316) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 747687705076613156) (lf 13355835527)) (node (lf 56628540153895) (lf 963875879145463872) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504331) (lf 8264925063722461151272) (lf 14698504331) (lf 14698504331)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 3539291) (lf 846767996390572070) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 954846693550129168) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 954876382377787438) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1098976173398679602) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 783715955024183312) (lf 8117513251714218213436) (lf 12282159251)) (node (lf 16443023509) (lf 9150548910053085855760) (lf 16443023509) (lf 16443023509)) (node (lf 50033349713947) (lf 1117009268706312256) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 1062968266563772504) (lf 8255266907) (lf 8255266907))) (node (node (lf 8117414157133615939732) (lf 837761900606865448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 8265123213309972791320) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 9298276029010826690656) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 8707610877302113878028) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 972854491232108556) (lf 1597573)) (node (lf 1269903) (lf 878304193596047406) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 9297915703657241051164) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 122604673957896) (lf 1990819) (lf 1990819))) (node (node (lf 11342585993) (lf 3408193) (lf 846766895268331556) (lf 11342585993)) (node (lf 2751766537) (lf 981897981551394894) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 8265006128515753967656) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 90166933315620) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3441003) (lf 7453331375972059414570) (lf 5570207763)) (node (lf 335889) (lf 954855489643282448) (lf 335889) (lf 335889)) (node (lf 65426915254355) (lf 9298276001523035996206) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641205973) (lf 118753631862852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14563877013) (lf 1116999919636250640) (lf 1062970465587003472) (lf 14563877013)) (node (lf 1581225) (lf 7895963151853741735960) (lf 1581225) (lf 1581225)) (node (lf 1567305453124927516) (lf 1135023668155351118) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68726792364093) (lf 7453223270889304653832) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 738671709728833556) (lf 1409392645)) (node (lf 6510092321) (lf 1135014320159031342) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 9297996768450533867548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 76972189843468) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3162443) (lf 972867685371740196) (lf 11476787339)) (node (lf 1053944579064422562) (lf 136353670520952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 8855401018067335692328) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 122606687223846) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 1098971775352242218) (lf 10182728842672787832836)) (node (lf 12550856883) (lf 9297942718657935556624) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 7600923351756606799930) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 122608834904134) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 1080971123154092056) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 7084387477402337886232) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832803997) (lf 1080981572541087830) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 846751502105542664) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 846758100785922068) (lf 2617319431)) (node (lf 1351843) (lf 116560716128314) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1004396185324437524) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154255887) (lf 3227987) (lf 7969759143044550311974) (lf 3154255887)) (node (lf 499725) (lf 1080987063388209187) (lf 499725) (lf 499725)) (node (lf 120410953392339) (lf 7084387489496965791790) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175186156) (lf 122606955659306) (lf 16175186156) (lf 16175186156))) (node (node (lf 117108525670533) (lf 107212852977692) (lf 103361072889916) (lf 117108525670533)) (node (lf 12013838485) (lf 8043708236831480463376) (lf 12013838485) (lf 12013838485)) (node (lf 123709622493337) (lf 9298167921729048674362) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303956283609) (lf 122609640030288) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 927848736091652124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 9150512885654113337368) (lf 4362575901) (lf 4362575901)) (node (lf 70925010280529) (lf 8855446079352376918102) (lf 70925010280529) (lf 70925010280529)) (node (lf 115457138689183988937637950) (lf 7453223273088327909388) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 6936741473815424745508) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 1008911880586788928) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 6863008542915004121128) (lf 15906611403) (lf 15906611403)) (node (lf 16846266603) (lf 1004393987374891044) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 3408225) (lf 1062940778772856870) (lf 1140957193)) (node (lf 131403384938639) (lf 9150269686876188377104) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 1080980470479323182) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 1004413780195098684) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 1062952873401057340) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 9150593946049359642640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 129749620686943) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 927848736896958504) (lf 270363) (lf 270363)) (node (lf 516155) (lf 8855446045267516456984) (lf 516155) (lf 516155)) (node (lf 942187) (lf 122608163479612) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 765688907835981836) (lf 8658067569) (lf 8658067569)))))))
set_option maxRecDepth 524288 in
private def p36870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c234446d883e11b2233c41f08cd136e21084da8bcf17242f345e38b92178a2f2c5c90bc94a3611f928ca5070aa4941527d880e49f28e5c5d3239517d62e885f4a4d70aa4935526184c24982937c26324dd495e2039256a43f196490f52bd849e48e2914c6ff245110c620d8430a3f710748fd52078ba6481a8e7c40b239d0c0e20583028613102c18444b98bae12e215ec26305790b0613182c0857f098c15f45898ba6162223ec42508f912ce2eb84b28963175c25844b78bae12da1c5c409071513ce21384f2879f101c1e743c9880e0f221e3c407078d0a36130828c85130984144428f84c20a3a161c263058513ee21384fa89eb109c27a428784c20a1a2a0c5d50a8114fe2ea853e8a7b175429e51b5880e46d21a8c26506a1113e211844e89f3109c27c45398baa14e229dc5d50a7517c62e885f0a36f1adc8db45918ba616422c6c5d30b19162e2e9858a8b1f174c2c745ef8ba217ba2f6c5d10bd917ce2e885f2a527108c94952858ab64a12936c63d2435497e213925ea49f098c92746218c4249b291bc245246d477e2ea91dea5771ae437152b980ea0a2a42cc5c90bce23fc4a6885907fe06b48ee81df01ba031c08652b78096028a95ac18f25672404428c93d10a10c16143828d0ca60c12958c30101ea03b405145838b0608aa431c86304254abe023842ea55b047c93a52ab911e239e48388e6911b24f444651bfa37e0ce2954d29f0e154a9e07692a584920452951c70b254310bc94fc8b112654a7608e9274a537091420b52998496105a94bc84912654a563fc82ff04554a4e03e8659089d4a4607a80f1006510be20d842ea51f007c305826ea51b172440685e6a51715742da85f0a5130c7c1908b5689ef109c27b5287881603b48e7528582ea49c2941c25f009e4984302826ea50306b40ee485f914e217a93fc323064a2c9a93ec783079117ae2e485eaa4f71ad43598622a4f3240449dc93d127549de038804d014549d620d8047028248fc21744f78dfe13da939c4270a2949c62ea8743088e14fa27bc13309ed49be212868b0c4549b6309802705190f2e20383caa4d7013c03880a2a4d3007c01380a2a4cf497493052658baa17442b5526386a200cc15b81c107994986038828ca4bf174c2ea84f2a4bb195c32987f88673097419c525b863633ca92cc427025213da92bc7830795495632480610cd20224929c91b106f23ec41b43cd880e0f32928c4070f060f32927c68b01860b0a183c40b060d49369268ffb0596406a926c2e1058e401a5b6c2df16d9492e3158668a4931b0435e86228beb20742fa52478c5610ba922c7ff0f4910b6021842c916323ec458484991f62122921c41b03aa10c4920d1ff247f22cc425c89b10951e3630386090f1946e632c91b8a47b20842f9523b9042094c20b523981da044a91bc3f7246b205420b52339006103a918c24f082d48be20d842d8c6210b2916c4230bae1754227520f84a2483a442c8212455045e4a188848223045c10c8110a457174412985f4a45304cc27d437f88020dfa913c03d085a0214912c8351155488e01e842ca443108c03b80f7089d482621185d724123afa90fc383237148762a38beca437014c137417b8baa05ec90cc033036a08aa43fc95510fd485e2e485e903b6485647f9213929a2162908c24f241f03b408a426f84be09ba145c261051546e613091b8a41b108c127811500ee03bc227520b835e15fa8e3c5d701ee471a25ac423060e12d4904c07d089d481e3c284e50b1948164518905920e2412901c051024600ca900c5610ecd07f6076824f021907ee0fd821503f947fe08e8142a3fb18b413451fb8c9e01ac21f51f990de20d64a28834a3ef1ae437051f584ae21b413451f38f061fe28f8c257054609a28f7c8e312aa21328f6c0db03c2079c11551eb80de01b400b91e7078208aa8f4c8ad124324dc49051e783d2042c06d51e58f361c328f1c6d10ccd20b641689310e1922fe45f8943115110c631a80470861478608f8142a3bf1d1c0bf853ca3bb08d410985e710c2255447e51db8286476643888479246211a8ebc16d0e5e064c3ad91d590a6241c49f51d38d6e1b828e8c6830c4600b416151cf8d720c1a8e6c40102d61cc41c0875b1116255449c51cb8f0216328e4d1c905ba0b6c7c851c99f160b8c7d446e58176036a36fc5d10be9049636f87e50dc9048e0928123045546fe4428943125921de8df8876a38f1b0c25a51c588161b0c18348c788160c123e7c2d521151f363e687e10f9d00260048003118d470e2eb84b4917b23ec45e48b5928622fa413c8271169470600380010c9609ea8dfc943122946f645b88c091c320b447051bb8012000448bc649087920ae4158916916f20ac45b48c78ce211aa43cc94510f10c062058300905f20bc4634841928621da0bec903125221020bdc17902fa00ca0b9c17b02ee00ca0b8c17302e200ca20bc405082d46e603e828ca36f174c23884b4a36b0fa41228416812b224c4aa8948811b023404a8032a3670b7416d82c5200d433686682e31fc9435e86b82e31fd92db617182c9224d2d965b68b690a8a2d928d8c7e90fc206e41e551af8daa1b5c8bf4f938daa1b5c8a84f8986320cbc59e442b883610aa020d1af008200dc01d8fcc808346bc7c980411f1146be01c803f008a3e2a8d6c23f081d) (ReplayFast.packedGroup 6 0x4ace11d92b2a79f16545ca53cd8ede4b0a9e5c23b03254f263978758a78f05ac9de53c5836a07ca096c131025a08aa9e1cc090a8a2fd29e0c16d27794efe6498ccf2672306a9dec8070476152c95953bb918e0c049dcc6c1073e0e3493053b787ea48d2931c5bf02be07e40fb80d124c54ed620381b904554ece0dc83cca76311d42c753af8fc21b8a6dbc5bf02be053c0194b6396c637cc5c084bd1b6d2d8e5b184c1097e36ca5b1cb7f09762d8a9d6c6c301ee12da9c4c16f27114eae05d937aa753027c08a537b8d060b02981c2c1017e02ec08952f191260ef296fc1ad0ef6165c1de937b03bd1a662de878108e24bc496f8589090e087c2728699260612ca9d3c0f505060c1a9d2c14b02b200ca9d1c04b01b54e8626f853ca4cf17242a3816d24ce17aa9c6c6c327194e7e180822307154e7634482c2a7371dbc3d3539989524e5e4658902829f06d40a781f4a72b179c96087a4912322443ef539384fe4c8a961c80125854e469488306a71f109c212858aa71b03dc183538b837207da9c4c73506fd4e1e8e3924f259111de23b81c30b1d4e162d9855d0bdd4e0e238937ea70306fc115537f8fc21f942c7937d843e470a6acc7710ede3562985d30b03bd4dee42e8896a57f208495f530d835a1dc498681dea6f3214441d53778c5610ba028c05101b54dd60ba9222a6e706bc2be5371843e163a9b7c4df23bd4b2607b92c8a6db20ac455536b809a4da60378032a6cf066c026936580de028a9b1d2c10bcd4d8610f8114a5e31e04978535f81ba20c29aec44108a54d6e9278486a6b312142f948f191e223fa9abc08108ad4d5647188fd0bd54d4e141834b006548c640f923081a70334069817aa66f06b499b5351836a06dc019534f837a08aa99bc3dd266d48d61279234a69b1cfc3fc534b848a4d2640f8416a68f19a49a2c82b10dd4d0e3f28306a683228c99fc9050bd54cf60d683d503bd4cee2cd88010bd14a6640a9298a67306b499bc77107794cd634182be9fff0b6c7ff5333903a4a52998c81f0dc54cbe491889ea65b054c0a38032a657243c472852aa653035c98452fd90264bf2993c1bb25e14ace2f592b30325057e06c815f03e94c9640985b7259d4c8e18083070d7a0b0a990c69f02494bbe2db881325dd4c7e31c931d80924c6e214931984d24c5e43a88b2a59b103c9668192a62b1e2c2c85313813e4842988c16f0a554c3e23e848aa61b1e9c985c85f12a14c2604f8110a60f03bc08a5305813a4a92981c4430c454c06038828aa5ff1a9437052c3a58617a297ec2470b7617ca97dc5b70be54be635384a8a5ef087c08752f5835e16642bfc76f0afd4bce2288114a5e311c42c752ef84a617ca976c0d702254a561239294a5d711c4974c1c50f16163a973c441096e1fc429f52e590aa23da971c0ef02254b8607688c6a5bf1a8439287c4a5bb48540ef52db8d3e474a96cc1af03bd4b5e07692caa5ab48142f452d3835a077a47ac80d11e94b4642e81dea59f09442f952cd90a6228a41fc8c9107d4b2e35c88c6a5931b0c46352c791c222ba962c76f0af94b0e3d392c1924623fa95fc55d0dbd4a562dc85f2a51722c44335289921a23f2933c83111f901be036806f0455498e0a78032a48f084c48852438d6e12da91ec0db0042028a919c6352545489e48f8602a447110429f52178d6e1b8a905c59b0bcd48260b691d6a3ff011c95151fd8d720c0a8f6c9230f51216611a8858a3d7099493144b5881612d28f3c40b2529477602891eca3af17248ee51d1804247aa182c261060946b6130926692bb08d490b495b8836489a4acc54923ad255e13191d092ab17449454953863a4a224a6c03d248d252e2e8923c928f0ff491949458baa48224a1c41b244524f60239242926f172c9054917883a245a498c25723f924a602591e6920f011c8ff48fb8e72480219ac25d066911be20f846e8bd317242f4443b883a10ea21fc41d087d0e06200838084f7096413d446b883e11aa17bc40305ed09a612b8268867b097419e433b84ba0cea19bc25d066d23d61fe91ac881f0ff420748a7808e10aa214c41b0851136621084d8887b107421e44d58842135226ec42109b9135e21084d68aff172c2bf44a98b9e12a2430c8a710c102d645380b4914b229c4524899914e2262448c8a71121215645388548427241c109485d920e2172466c9071199226e48388f490a7241c429401591360052441c89b110521d644d8874907b226c41e4839913620e2444c89b1111235e47d88d6924f24a449348cb9252232a472c93d11c9248e4a6894a91e325344784895929a2252486c955121920c64aa883091df255447748e392aa238a464c9551191224e4aa889291172554445491f924624c247cc92311f11df649b877c91a724dc46948c3926e230a475c94511d523464a288d090d7250c43548259286209246dc94311b51f7e4ae87de9227255c3ef491192b61f7a487c9590fbd24364a987de8efb251c3be467b923e19ea301c90f0c05242e486860290d7242c30148699226180a433c9110c05084e434821290cb219c109486190d6084a41dc865042520c64308212816b20ec05a401590620052414c82900292096412801487770ffc1dd43bd87fe0ef22bec5cb0af914a62e685288a4f1734293452b8b9a14aa253c5cf094d12ae2e784aa88d3)) (q (ReplayFast.packedGroup 6 0xda409e532fa65e1e8a09ec13d1cea3e147bd85d10ba653345c7816106ce3c1c3ce8bec827b3e147bd85d10ba653345c781c90436088409b81f706a60d941f98ef31d4a047437580450c6e04f442188471092045c4388933067209a4385837b05225132a68c5d50ba652c2a67c54517f54ff614a93fca99b3dec3f787e704360884a6794d10f920dbc0fb94cca9a31e3c1a987bf06ce0d947798f851cea3a9408e86eb0c6e011494bc141252e1c32a67c7ef0fce1f2c1b487c4971f2e3ca678bf70b362ff2a67c5970b32300aa66c5d10ba61ca45f28be70b2e2e2aa65c51d1e7d53267b58f85023e531e31a9274a98b143c2818e751ed6011ca61c11f2983229ca41d483116552fe08e8ef2a97b0ddc75254bb82aa1712a5cc5d50ba616546dd54b78baa370aa5ac8eb1155256ea5a895a97b752bc7b5495b97b617442ea895b1bbe0c841928cbd075635f24adcbdb296e3d942eb85d51b4a08a410d84bd12b6044c5ba54b797b63d944ad82290baa086c2eb84bb09822d7404e810e92b73d942ea85d7296e3dec24284811f023ca47ab8631297212ec2608b5d013a256c22b54b98baa175c6d284bd092a2dd479f809d12b74a4c7148ec700be256aa5bc5d50bb63dd4a5b85631b7d52de2ea85d70976158c6cb54b58fea1f9c3714bdb8fea1f9c37185d70baa2f6c2e88bef17e212ec7b254a9825213eaa11c6c70d454c6ea11891a9c7b17542e994b49c77393ca548e3d0c564c6c0248e3b1c654c6e98d8e4ea95f1bec92f531ba95e52a471e862b1c764c6c71954afa95238f43158e3b295d52d609484f4a967212c0a14e3b86d60db41aa8e311cb238eca3ec0470dd6047421788a9116622bc08b884b28f952c62139228a95352a41b294af854238caa56c37b067152a6a54862b085e22cc43a8365295951be333946f010d52b61348e32a95722ac41588b3107219240308667064e021a721ce43252638daa54c049008e38cc1b88e308f5320043d454a78b2a3152a52c78b038a0f32a51c6f30ee20cea9e7c3ef24ad2e3e5c793cf172147ce40891f2a9434db433352f7854a478a5bbc21525ed2dce5b98b76a93f18a473e549d876a0b0aa4dc06b04f552661c183caa92f1d4c2a6549583a64782a49c7810b1152463a98664a91f0b04307828aa91b060c2b5548b83761642a43c0a9290d522632480610879521e338846aa90b47940e989331092478243cc383051920a643c8828a907212c0a054818e4e1f1a9e8c74727a151fe227807308b951f648f833b120e51ee1ee870ca8f3103ca35d46b0eb151de31b86eb04d20ce408b886ca8eb048437a84daa8e750ac4885471916251b2a37c31b04f551b631c8049085d51ae45289409ab7356c6af8597187d51a648d9467916210a2444c33b111221a2950d2a10e19018e12c80ab00c60052a32c1170671518e30394618c2e1caaa2fc847115e10c2a00c05f052a5002a2ec8b10861479637491e4a5cb4b940c9545b8d9e199aa27c649237950d604392530ccd46f636b866692630a8c4984e359c6a513a004c495001246f48dd4e35a86a38d2a2cc30f064633c2a2bc6490ccd515624a8b60a8a71b8c08986d702062d82a28c31b065e2eb2a27ce35284e115aa26c74b0765512e08f8140a89321d41345447807a10bc9128086a88b060c93a5443917a219aa20c82d117550fe00b826ea87b075c0a1543b82da4f24a1cd1d5031d50de0308088a86b0aaca0b5433807624c2a18c67310d550be33c846aa67f4cfc447542d8a96375aa14c62928514d1e316934712612dfe2a38dec96e715242a58b7296ef2ddc57f854716fd4956314875324a950ae2e780e70425476608e91d8a8531bac73e54278812102ca12c65900fa0a3aa10c021051d4cd60f687c89d6b192421d4eaf816619e42364e7d8ea61c2a71aceb51cfa3abc75a8e7d1d924cd471a4eaf858a3aba764c4070816508275ac3651d6a3b2499a82c71d5d4cd6203840b26693b2675a82e11d91508e458842ea84302ec15e541f83aa050a8ecc14123b224c2a0ec0450282476413452598a5a4962a0dc6f50242136271acec905d238d2a0cc73502de4fbc955d2ab0a55505e204840b00e20a1a9f4c54927d150561ff87711219504e445889ca823098c1308302a81f205c36e540d8ee21e9aa05c81d259d1c9638a87252491502612885f4a80f08648e154058d1a122a9ccc23d01c24e642f5540381ae090c0fc540181124ffe8fc8268a7fb017c01e8089244a10aa9fdc72f02da08ec0c7884d11c614ac2198456a7f307143c5858ca72b20049ca53f781d203ac01952fb90264bea1ddc1ad0ee20eea9fac25312954fce40085950bd14fc612886dea7df1cd40b78380a7db0c1c99187e523694f7e1f282b326714eee07693df277648429f5c59b03bd4fa60b6872f0a514f9e854829f1f894f9644a8912a7c718e4217530d87ba4c329efc38d26264af405d826301da093c9ef84170fc21f9418386212422012c03892610066183c16181bd27c30d141e553dfa6264af405d80ed07ce4c8c161860f24c24842901c0bb04c6480a9eec5991ba14f6e11a81af0b2e4b7696e85e6a5bf08d496f53d982d61cc41c053d785c60b747f453d5a1a60b6c81753738a9236f2978c1ad07ba1dc497850cd8ede4dca816d0cd05ba0b6c81653d38d221ea29e8c17f0a81) (ReplayFast.packedGroup 6 0x134633888df11c2230c457846d000648ba072c1451e5217542e9842724523bcc0728e75008e0474a41922e81cb4a5c072401398aa004c7b58505138e39d2009c13d1eae13440098d9d115231540a28f290c6219c420f895b278639d4285850f1f0a1ba44358643180d4f0e26880110006520c6ce44d19b3a22a445a8145027a3d5c338846d278639d44e384d11ed5271e79480471b3a22cc42585d50ba6109c91489c71de513462688f64a7874f0c62a544d80e648b26cec1451e5218c42144c55828a3ca4318868d0fea1f9c2ea85d31eca1b6c62a8d9d09a23dac71e84f51cea046493a44d1828a3ca4318895b09a2133ca268e2928be22a4214545f828a3ca4318813d1eae19c420f85d50bae22d423584951e7e4a4c0398ec7245a0964321886aa89b05147948631027a3d5c338841f0baa175c01e8943115222d423584951e7e4a4c763825925e7017c4124d9d828a04f47ab85d708c61b546ce4c558bae174c6cc85d11b8a1fd43f38f650db62712465c36f034d051679488cb01ca05142b18f74828b232c0a28e4f1f0217542e98c551cea011c62d842724523bcc08e94c098b7150c242851298ab4f0c465482d905a22ba4e3c11d0281232e2ea85d311963dac71e84f5295e39d408c8f85298e3ca24e2c4bb1b8d232e0a28e4f1f0204f47ab85d10ba612147bd856d11963dd46e285db1ec9232e09e8f570ada04f47ab82290ba2086c2e985d71b8a36647b28495097a3cfc9798b66828b3e0409e8f57119605147bd8f290086271ca578f6b0ada271473a94af1ed610ac45488db06c651d477949c79e52010c0a28f7b0baa174c62a8f6b084e48a42838ef31cea04744e34c5581ca05140ad84cd01ca158c28949c5818e086c11085d3026e07540fa856d18a905167948c5b1cea00fc3de81450a06530c7b54145807e17442e985c5039227140a24c5b8f7a03942e885d30a1e52ea465cf8518b63dec465944d1c7a3dac37480e50ba2174c79480430c6a10bc457891f0e1a1e3ca5d544d91964f0e0ad80e491973e142ea85d31cea00fc9e1842724523bcc794811d11954f0e7c28e75007e3dac08f814128be3ca294bc15b1c79316e09e859317fb031c24447cb85b63a9209ec5d50ba6175c09e8f6b0f9639d471e81290a0213ec308861708fa008491684528f971f2c72785d50ba6109409e8f6b24523bcc2eb8bfd1f021a0423f847d1e523dec014893d09f61bec7c24bfd9e52106c3e58e4f007e17542e98425027a3dac9148ef3023a520c21647cb8baa174c212813d1ed648a4779811d09063e04794863124e904f609e8e4f09063e0479486310f964ab473a47cb92b6175c2e9813d1c9e02f423e860f180e12047bd84830fce03943f7856317fa1f2c1ba87c4980f17542eb8f7528fe532a5fecf8102aa2f843cf87991e0e0dd47c24be18ba2174c62d8dcb0b2e374209ec13d1cea2e565ca8f8117b60b5c7724bdb8ba6175c061868b08f91f063e085c4972b174c2eb868108fa030c7728b0185a60b3c78383711d4904f608f803f027a3e0423f8f291ef6271e0ea813f138b211c290c8af085504f609e803f023e108409f8847115e10b4794413d83a63c1c09e83691f0904f60ea8f7b0392133409e94cd1e5104f6381813701ca17442e9878f0b8a158c28a40e5827a03947ba85210a1613f42848e7529923ca2465d48308611f4629285230942127c923452181ca3dd4114821b1602393c2908f570fa23cfc2288f65021e38a40808af68a4304f43fa87e708fe14823e8c7d1092a3d923e8c5d717b103963e888cb17b603944ad87d1138a1dbc46587030ba2174c09e878f0b8a164c70287f50452175410d82210b8e175c28e851f1e7e4a4c5f38bd91002271c58081f307a21e944a4890d0d620c1c5d74b01827a1fd43f384850a41271e1b788ca938b174c5f248cb8fa2150ca6a47d18a86256c3f387f31e521f447c294cf0ece18d44658545138610a4457891f0e1617542e984cf0dd63dac9148ef291973ca43e88f850c6a150c09e85bf01ca17442ea85d3137a2e444328e750a2a49d491494be90cb0d9c1f28f068fa33ca4a62813c81cb2c043fa87e701ca14867b286db0ba2175c5f38bd909762fa2072d44d1cea2c047c0813d0b26256c70285d10b8e174c2eb85bd0b7e2ff44e289c717c2300c5ca81af046a4a5c28185091e523dac7ba8047245e047c28e85211152038c418886511fa232c07284ab0fa217a2072c5d11806175c5f087f50fce12ec36d8c0681c7038c0728824a52f04f42de944d1cea1f9c3f98f8527864a5c3b353c38ba2300c09e85d527864a5c7ba54d392761d6aa26c13d0fce17442ea87f3289a16f4285850f18063dd43b393c2a89b2c045f694d30e3a5132a69c95b0ba217542b594d31ee951363f787e706ce1f1a580c13d289a12145808f291c9e16f43de80431c7a3e147b586350dd24a82a26d44d1ce953564ad87e70ba21fcc7ba876729a72fac2a28be6a52f13f47948f6b008e18d408f86e9252d533e2e885d317ee256c3f387f31eea1d9ca6754cd8baa174c0238635086222cc457884b123e05043868119023e1b9c27d8f6aa89b04f42428e4f160216f42e187c31e0e074c5c54b01827a3d9424282290ba2086c2eb8be1180612f40898b00827b04f47bd85d10ba653345c7821b044251341b781f6a89b))) (q (q (ReplayFast.packedGroup 6 0x2ac73a8063172a393a055c0631c9e3ca402181d523c1018e7b28f29015a04f40c38f750a1a39d402385091ef610ac45488db116a13fc7b5811f00c602ac7ab856d092a136c2ff846681573ca4056813d030e3dd42868e75008e14247bd842b00c622ac46888a911b622cc00988a702da13fc7b5811f083638142e38bdb1dca096c05780b10bfa10e421a84db002a15c40558861047608dc26240b1815e3ca42e984831f0218c45ed8ee50ce6096c3fa87e70db604f405681871eea13fc7b588a70a1a39d402385091ef610ac0318523115e23e4454801302da047c20d87031c0a17442e385d711c221ac37880b108da167c6d5822f039a038c430446d8b8e174c2eb85dd121a24e43aa846d097615846d7446d8ac237ba058c5d30bae126c23640af9e52174c2418f810c622f6c772867304b61fd43f386db027a02b40c38f7509fe3dac453850d1cea011c2848f7b0856018c29188ab11a222bc47c88a911b6047c20d8e050b8e175c05788e110d61bc405885dd126e1f7c236c6c91b5902c62e885c70ba616746f587970d921f7a057c5230bfa193421a84db0ade1f7c2ee86d30985018e45988a90026229c0b6813d015a061c7ba85091ef613fc7b585d50bae3cfc9498ec704b202bc2b688e11eae1ccc03188e90a5502be2eb85d51e7e4a4c7638259115e23e445488db116a22cc00988a702da3ca4056813d030e3dd42868e75008e14247bd84ff1ed6047c20d8e050b8e136c2ff86f10dda14ac47488e700c63d5c233846d01c6125c058891110c21774117859e80c7175c2ea92931d8e096400988a702da3ca4056813d030e3dd42868e75008e13fc7b5811f083638142e38bdb1dca11440318e290312017c43080af00292386453813d015a061c7ba85091ef613fc7b58f29083615b42678f5717b6120c7728f810ce618c443548a79e5202b409e81871eea143473a804709fe3dac08f88a71eae120c7c0922f1152236c26c86f506b23bca453cf29015a04f40c38f750a1a39d402385091ef613fc7b5811f0ada135c290c8e10a41061e05681871ef6229c45488db06b202b409e81871ef6143c73a85031ed6047c7798ab711ed229e79480ad027a143c4538e74956f04f405681871ef6140c7b58ef30dea09742878221044a04d40098e75031638a40258f29008e106c28e8c5b1e7e3e0421180730c6248b421786150c8622a4019886b017619cc7724187830e2adc459884b0b26150c794813d0baa174c73a8513008e109c9148ef3023a3154a1e8f0698ab0da40564ab79e5202b421588a7156d301e58085d10baa37042a38dce960317442ea8aaf8a964dca09ecf29015a2abc09e8047156f0124a5e8e74955f02b4251c63906da3a9209ec4a3027924de24d85dd0fbd23ce035864f0879128e05685d10baa004c0c187630ad50ad61bb8e74827b10bc45480ad295e3dac21087f5045217442ea85d30bae3dd409e8dc51b7a366c55b84cf0a3a3cfc9498c070c8621ac2308f5717b63b9418482b519f9061e1b780ac827b3dd445480ad295e3dac0098e050baa171c2e985d70a8e365c5578dbb11e6370c2ca8f7b027a128c7ab818706de39d247bc6f509b1061e3b788010a8e08ec46d8421023e061c26c80e30dda218448487df092e4fca479c0130a8e17542a58dc10e3a02b246fc54b1b4d02b60568f2890cb13d492f80230c2248b2056c0ad008e012473a836b1d4902b67c28635085e22bc48f88df0dd202b4385413d8aee128c7ab40ad80263e1446f86e90c6a10bc45488db10ca047c26c8137099a04f40c1874b0a923dd493280ad0a2d19d693c875a89472f6c23f84811dca3e0416b8e4e815b164c00986e90c6a10bc45488db023e13642a4872f02da22bc48f88b3109622d470285c723c21c34117876f0ffa1d6c0d7893f1272226c109890d126e02b4251867508d521967c288df0dd204f431a842f115e247c00981830ba2175473a88f70e961c344798f7b028a3dd42a4854b26e616fc4328c5e91ef3e1446f86e9246523ce2b687991eae3e045ed84831dca2c0472748df827a3e1431a842f115e247c45481171166004c70285d50b8e174c7b5842724523bcc37583631cea38f44ad85051eea1c2c7bd8f850dd6004c2a4854b0ba21754386859902c2317a1b1c6eb109618d420d8907023a1c34385822f035e528c19d83390b3215f41ee816b11e623dc446889910c24f640319338827b3e1431a842f115e247c459884b1152045c20d80131c0a17542e9813d1ed6109c9148ef304ba1bac1b18f7b11be256c73a8907023a1c2c11781cd06722dfc2cd870c96ff17442ea85c70ba6175c6eb8dab02de4fa407189c791ca20ea4adc5011c79237e00987e70ba217543f985d31eea1d9c4618b7f1bb5230e2e885d50ba6237a1b1cf850baa174c21392291de61bac457891f1166212c31a80130ba20d8c3c788c309fa3dd438588df8a9250b2461c5d50ba6109c9148ef30ba238f42e28e750392241a1b1cf850baa174c21392291de61bac386413d9f0a18d421788a911b61ba4a3a84db1de6047c09e41458a16499209ec3571ce903960b6823b0a8e200495a85e6802704f47ab81450ce23ca40098f7b01ca3dac2b684d106c63e1437484db0022001423688bf245d0d8e0728f6b00263dec09e8f570ada3ca40a284d128ea3bcc9e183631ce9) (ReplayFast.packedGroup 6 0x10bc32f93188a431fbc3f385d10ba60d9c0b087c9171d02be324864b015e061c2368521180e135c2ee4e199d760aac0388878980f1d4c2fb85fd121514863a985f70bfa47fa057c6490c9617dc2fe86430baa174c0578e5d084e48a428386fb0a4211b427d80470232008c2179275245a22a40c58ebb1c323bb408b94ad1c9d02be324864b0bee17f42e885d50bae11b40578c070a1e148408f804724ea10bc45488b311b6212c26c81430a8e15241b487230e5237dc1f28efd25263ada603c0af099a150c1b78512815f11b42fb8e71015e36bc2fb85fd0ba2047c0239275085e301c45488b311b6212c26c84db0286151c38e93dc9ce317442e98daf023e011c93a842f180e22cc4258143039239b638e85c49cd73bb49498eb29cbb17542eb8ec125263ce2706c5d50bae38649498e0c9217012495148a784ae2224435800523e921a62418e5d1c5236bc26b80130fea08a42ea85d7030e18a4434868301760b044539293060d229e7488f371e260124217936d172921a600981870c52135c2ea85d710d24a4c7488f351dda3b6c12b841f0dd619e4485882b172a3cda434c01309ae061c434862918b639fc75e8ebb1d663ac412b841f245a19e4308813d1d82229c1db83671d6d3986151943290d318a42ea85d71cc24a4c0388e911e6a3bb476d8e1904ae107c3758679054621a2730c6291cfe3af475d8eb31d62095c20f80730dd619e47188e0d10d321a443a94329cbb38a462d84d703de004c32185f70c9619242ee8e431cba3aec91680731c62383401d943310e622c4217846c9cbb004c3f785d50442175c9498e5d0d0602ec1618367079539763248edb06ce0b3477e4e438baa175c7214e4f8556498271dc841106538c614b82a31c191b263c786c89c530d5c62d45dd8baa175c2ee4e0581760b026f8c1ef11ed36763b18d9c9b870a846314d9d833e36726d7c36f18b53676286926498c718b498e45078a0e38f262dc4d70026148472d862d1cd2012421788ab105639bc5cac62d054246f249bc6cf0d251f2e2e985d7017a11f226bc36d06d639ec1b58b95002618a429089370f961fd43f38481090a39b47348e770db639bc20f86710d9e31542ea85d704b22a9472e849509ad3156a338866972b17542e986e90dd62ade73894b11cc1255ea3f8452926f07bc1b58e30833b06740a248f79c763902479c25b0c4e50c2470cf871efa1e7c78747cb86d639cc3e58e7706da39ec3cc87ef0fce1f140f78e3111c223cc2cb88f701ae39dc00987f504521f9c36e86d117060c3c18f8d1d199e0a9c18348f79cee004c3fa87e70dba1b4463448f39cee004c3fa87e70ba61b743688df091c339dc00987f50fce174436e86d11be91f2e0f7836b1c621f2c1b683551cf6397c73987ef044239841e788e106ca3992470c7ef0fce174410d82210ba60f443ce83b703ee1f246ad48a782421bd444447cb8c7a1fbc110868301760b0c45383cb06c21f2a453c68301760b0c3fa87e707de1b223e5c0bb26f61a0c3f787e70f924aec35146c98dc61a8a0f7c1ef17b60b6c36482c91d020dc445346c98592397a2b7c503295d0dde42f87de83df0b6c0f7835f818e122a0f7c3770e062ff42b78505018e004c3fa87e70ba21fcc2e9835f0d920b7c74581ef0f86171428587670dc608a42e8821b0bae044c5b18e9686bf1fbc11087f300aa0dc431e826f06be0f2c38087cb114f0b7c1648ed48f971fd41148683057e255c14083068da7029432686d28f83048419d4797892a23ca369c0a9014e3b721bbcbfd0ade0b7c3cb86d306ee3a2a3cbcead06e23c3a3aac1c90f1e1712399c64b00be0a7413d46d383de17442e9850f0f811b263a587530ae63a6a326c683058514162828e3c8bbb192c32485759cfe4a4c7484573833e05122b7ce6d0ade39bc24a8e6f018e004c3fa82290fce086c2eb94528adf15bc73444d3904a134c435456f8086004c315842f1cd6175c2ea92931cba22ac41585211cde0a6c8de45218baa175c32586491cba135e9498e6a894721340c9446d8baa175c325864908733ae49498f12886b15d42b99246856b17542eb8ec325263cea0c3c5d50bae3b349498f46827b17542e994a8815f17542eb864b0c9202b676292931e7902ae34186a280c715b4a3a4013815a018c72780131cea0ddc3e54013830e02bc79480631c9e010c09e80ad002617442ea821b0442174c09b82b51ef607d462e8c630a8e3dd427f8f6b086a02ac2174435827a02b405785d5030e174c031821b026e088415a81f518ba004c2e88c630a8e3dd427f8f6b023e3ca472780430bf2148426d42b5830e3ca405684a30569061e0318e4f030e1f2a15ac0af1e52018c7278043027a02b400985d10ba6140c2848f6b1eea047c21788a911b6135c2a385bf18c502ae459884b0155061e05682b500c6393c05681d306e63c1a057c0631c9e04f405680af1ef6143c73a818703a60da47834187827a02b40578f7b0a1e39d42818f6b023e3ca40318e4f008602c621594b3116502be79480631c9e010c09e80af085622cc42580ad0baa174c2b68f6b084e48a42838ef31cea0474a0f40af80c6393c05685d50ba6175c7ab8bdb1dca02bc7b586fb09f600a423e8681016102be0318e4f1eae2f6c77280af1ef611fc058c2d71f0102be0318e4f1e52010c21588b31096)) (q (ReplayFast.packedGroup 6 0x3ac41b08307057d0d8630a83b5077e0cec759400f839a3b0407e8eb906ea18ac21788a90a0e3b0c3658ec50a123b3437487951d7a209c20e80af0ce221ac0078361122d1e5607e841d015e2f6c23f8eb111e63b2a365c1cd026e164c28b865f81fa3ae41ba862b085e22a446d88b5039a3b0430a865f1d7a15b426d85ff06c2119a32fc1cd1d823ae41ba80fd0c5610bc45488b31096197c4568921083a02bc5ed84830f963ac475f8ecb0cde23cc36786930dea1e7c759835d1d6d197e30a941f1c6d073675c85d50c2a141c76180fd083a17443158375039a52bc92f8ecd0dce4a8c93a874b2919073621788af123e22cc42588a9022e17542e9842724523acc12e84cd0c2a37f42e384fd09fe3b1476686eb039918562ea85d3023e047476094b11d65141e07e846d8a860e06219845286eb011c02484d71cfd0d8624a8ebe83a3047437591bf285104fe2e885d50ec606942b5413d83e61f1c2e240fd81fa18ac21c40fd827e04f470685070aea135c21c80fd1cba074427f82b5031611b20e8c0fd1cba175c2ea8865252610e420d813f027a38344a688af123e22cc45485070aea135c01c818703a221c476240fd8872106c09e8e0d129a22bc48f85070aea135c1ba80fd0f2a0d840c3942916fd0d8621c813f027a3834283857509ae0dd41b08509056a062c93a43618a0e15d421c841b027e04f4706894d115203f43ca84cd11b6045c26b8375026e144c2a1865f08d903f6283857506c213342eb85d510ca4a4c2118439083604fc09e8e0d129a22ac46888af123e22cc42588a911b6141c2ba84d706ea00e409b8e010b8e061c0e885150c2a150c26c84db1c8606240c292a323c21d3c3a681af070214ac47488e31d7e218447e86cb01fa179c2654e438872141c2ba846d09ad219621c841b027e04f4706894d115e247c45988a90a0e15d426b8375007204dc432818703a23cf44388e5d0a2a150c5bf87950a0e0d542ba4b7f8836253445488db022e49d432fc1850cbd21c62ea85d3084e48a427e879528520ad20e8c1871096045c21c841b06ea04dc70085d50b8e174c2c98517084e133491486150f2a09740e6c907254649d43868339039a07441b1859b16fd2196283836d0ae911b61ba9274827f04fc09e843908b2106c09e8e0d129a22ac41580af0ba21754236856b0e960a94925446d8a0e15d426b8375288904fe2838575027e0db40c3413f88da397409e8e0d054a04fa236c5d50ba6219209fc4230c2a141c2ba84d706ea04f470680391c02171c21088710e961d4c3a682b524ca060c21c894d115222cc46d884b1072136426d813f035e11b2438c0af0cd204f47068871123515d62ea85d70ae921ce3a592648a0f04f4706803b0c5a47c42838e5d084204f4706887310e322c44a684388a0f04f4706803b054617542e9842724521e544388187295e141c27f8c5b23b2062c15a48718baa174c21392290f2a390c09e8e0d054650cc438891f00760dd4a3b886f105621b408b86eb0c5a380405785c70e161c348ec874f0e9a4f64a51888d121e1b343334e43827a383415185d50ba6109c9148795286621c448f86eb0c5a316c4ad870b0ea60ad270cc66f0ce21f2c75e44398baa175c21c49c789fe52ba32fc6f5067213649f7873525550dd608f811d138e397437f8794827b197c79b865f027a0dd41b68e9086eb197c1ba82d91df90dd632f813d06e63a44057837518b6011460349c78baa174c08c811f09f6397232fc5d70baa4a4c32f8e7f06da04f232fc5d70baa4a4c75c865f18b618ac023842f115620ac75f890b815e2e5232fc13d026e36ba09ec65f0c2617542eb81870c52185409e929308a20ad475c8753138e04dc26b890b1cfd271e0c3861523fe316a30ac5d50ba61ba43758e5d24521e5209ec9c71d22095c75d8071030e18a432f86150c26184430780af1ce238640f78c5b1c86013409e87cb1cba3cd4210886b0cf23b6c05d80330232049c73587949c33271c70c8e909ce321b431482a104d2012478949c79d76197c30282a9009e09ba32fc65f138e1e52735cbdb1e6a107c05d8869822e0974435833b0cde527232fd44d1d76393c4348e6b1d220db40c386291d761bac32f888711624abc7894e6b90d2386602280af1e6e301e31682a1172a4d14134486983de135c7218e9110d20b747a149c7a89a38623cac5d50bae39aa236c08b011208c402e805b138e14aa057c0af08d9177616188c68703047c26c814109b61c2c386816d0e9e1dbc99540af9ce2192432580af056a191c2fb85fd0baa175c2ee81870ec61e5494984511c1a0e041ac8eb28f2b39c402385f70c92192c05782b50bba061c3b1842f1152045c32385fd0c863aec32f8e4f1c1a0e041ac8eec8703011c21788a911b6045c15a85d10baa047493a8339030606141c0856b111e13fc4738e5d0a56136232fc37b07063bb408e83388bbb39c40238c070bba192432580af056a191c32285f70bfa190c951874f0cbe1e5475d922d08a2251402c8e0d020a511a3cac047085e22bc48f870d254638042ea85c70bae4a4c3ca890f111a39cc1aa8eec9ce7011c21788a9022e047419c93d924e91e562eb85d525261e541b28efc9c0317542eb8e01252637f2603c5f70bfa301a738c6490c9602bc15a85f70bfa135c62d85dd1b3a01240c38c07a546) (q (ReplayFast.packedGroup 6 0x3d94894904922363b447698351008e10c488b88a9115e1bac08e8117123e48cc19d83390e1a1d3c3988e730ee2224243cc6d70fda1f9443c90a9058e47648478f7520f20a6c7a38c1b07ca520466748798dae181c3f687e50c7e0dac3e38879058e0d548f9922911d2492e927848aa4531fb43f283cb042a06e420b91ffa3ea0c746c983e5189547d666783e1194147ce8289141225a446421886eb023a22a4459811710960cec1ec89069ecb181c7b2487986d618fc36b86250c0a45848c19061086222a44558117105621e465b944f0cce19b48b3864b0ea643e48bd807d0aa20a2c361929290f30dac83087ed0fea1f9414d82a510f243e28f8c04323c7528421751db8c96199a8ecd1d905c20b7c7f551d99fb20b8c8544f758c0e18147ba51bf999e46b61f28c1aa34f0c941939199082e093c8d2cb2b07ca2c0a8cccca507ca30427e5c1b91f030d541e54f7b848604327b2c3551ec921e67e280711db621e41bd914b0af304742bc48698c0e21a47c082e11eae3dec7e582fb1c093f2e14886252212431432582ad231a3f2c8bac03d226739b4890c05f115222cc4558841107220aca374f858636199a7c0c625213e45cc15382ad22ae43bc7df864b12864db4783486990d23dee7bd82e105be40a27bdd01505c645ca7bac2fb051600841604f658fda0f241e582fb01820b02434cf751eca3dec1da8f5710d20b84877829b1f0121a605d862522124314325863f231a468c1b58355083641948a7811d08621bac43488a89f031894877909f22e60964325863f0da245d41b58355141e333c82c91450d1e3df608e86eb11113dee30388e91ead3dd63f687e529013d963028f6505164c047b5c07d08ad3d9617d8f5686a31824302838310f2008c1a84f579eae0b8416391349eaf45cc16591209e8f035c93f929b19423d0e1938b1a896b488425a4f3f8a9250ea79ec7ed275d3cee11d92669e7309949a94f358c4e516a794c62f29093c1e31392f69dfb16549e64ef3897a4e62776d3d727a93b963ff93d29dbb08d49f54edba82e46b2738c30f1ce12dfe11a8b7e8f3f165c3cf45238a8a148a76ac62b255d3b3620391f29d9700fca4a4ec7808610ba762d4b9296d3b0e201942a82bf16fc0af43bb87ba0eea760c50124b13afe12992be9d7b08d499d4ebb8b624c9a216c41b0859252e127894a9d7303bc921400f801e3b1a759c39f07f53ac689982ef220d3a9610a821f022539fe16c82c5224139d6186830b13f539c618589709cdb18ac4a14e6b8c6a10ba721c73106fd38de05d80b7118d38a62f49397095538668cc91a70ada4692706c1bb0b19380612385ee9bfb1fc43f6870124f51a16342847c80ef01dc11544a781c212f42534d9d848603ac1154ca78c9609ea609c35706a607da5e0c5d701de08aa5dec239031d2dfe2cb85e68cbf151432f49c7938e165c62584bb1881271e6b284bb1b09256e37182af0d6a0a3a35dc6bb0c4525362d18471270617cc10a82190b1e1fb48e145f184a620842f848e981760b0a439c80f0ecd21c62e9938090cb0944089479f835e1b2a3cac23503b91b2e11a81de8cf708cc99e465f900e4f2230acf5d17b63ba22bcc6eb0671148e403823b26aa4fa2290c51d2835141e08f811d1de10e06658854519690dd637d84fa80c7018c1c080fc80c7018c6d74361808a476c134406380c60db47478045015e301c78c41cd994e32d425d8cb680c70da40e68d9d18b6047c1b08063008e18ac21788b310960a841b68e3306ea3a2a1b0cc6300c60d841b68e3286eb074c0a1436181fa02bc31581ef007e10bc455882b0cd2199c40288b3107222a446d8827039a047c03185430e06003c2e3836d1bf60d847058061291250dc21f94470d4e06140c485232792038449c894110c224342bc86f109b50d8609b85d1043608842eb82ab027e142474b8e9d03ea075460984bb18310d76471893880c7018c0e6c361008e18ac21788ab1056271c057836d1d322e547af406386c20dd40e6862b008e047c21788a91166236c42588750286141c24184850a4209a474a8e9d028a018c1ae8e828a430a841b481448a0f3aa4150826886eb18fc90d80fd001e10cc1548456839b0db46ce8c5b023e0da40e64257900e4f6a0e6cd9d18b6011c315842f115620ac459884b0ec617442ea81410286060c2b58509039a0a840a241cd815e478a0a2ce9d03ae3a2a007c5071d86003c62d81ef1c6e135c73f895b1d8218b412b80fd083a02bc2908ecd039a1ba40c18eb906ea4a8c217874b1152051446d886b1d8a19bc3e58ebd1c52018c75945218a0e3b0c00783619b3a316a0e6c5071d86003c62d81ef1c6e135c73f862d04ae03f420e80af12b63b0476686e90fde175411085d30bae067c0e68be324ca2f945ec874b06ce0d5c1c9870b1d6e3acc1e58bbd125a2f049f7886b0ef60edc44684611c321aac33d41cd833e142c2908ec4801f0734766800f1d720dd4315842f1166212c30a85071d8617442e992750286060c0e4836124ca39b47624361839a197c76641cd801e3ae41ba862b085e22bc48f81cd1d8218542838ec30dd249d4385818310e5003e0078ecb01fa3ae41ba862b085e22a43658ec5039a3b042838ec30a123b3437487951d7a22cc42588b5022e1fd411484851c6e3afca4a80a9092a3adc235866f0cf2) (ReplayFast.packedGroup 6 0xb1416e86072776381489a86d7227953362a58c7aa9870d4416282dd05b2099ca6182932786449c7ba90f8a9873944a61835105ba0b643f294cd1942094406380d7259e4bec60d85930b46333c1198cc31006533e0d7930b2735533672894c30fca0c94a65d2cf0b663262a61c3512986099c9e154c98076017c9ffd3ff010d530ea0b86c305da0b1416e82d9224e3dd487c829329861894a62d16110f245faa61d17329130c94a4443778b920ddc76e54c18ede243a9b4d369235e45c29b4c6d10dae45ca728c35126d239440cac29305ba46cc16d8f751fed06460ca8201032152ee13382dd05b63bb4a5bc6d72051394e1f9929a9ca352dca5d8b3b0d86254c35283a3071a0f9c1fa83531ca232ac60d8ccf199a321464982c50b9e1ff499b84010e6252fa728c6a529660b7416291b305b60c9ca508e531ca23dd48068b2b16322c5c4028ff706fa4cdca5fc77127c952f60d6877127a552eea5b83f312a552de16c82dd05b6406a9b4d36906a13b962cd8ebd25823b929b4cb3b12a618143f687e5071a4da400b8019051a52dc1b48359082e085410c94b987964c8aa5bc2670c8152ce190832716054da6303860529660fcca3f80db004203c49b454b38fee1f9420b929b04321b9406d830100420c12a57c45708ba156c99cd29324420c026f2cdf3180a151c6f252398c0e181491c9338a95b030c2455481864a0c9c5a75341864a0c9c5ac406f8fee1fd49b6804b268201bc361860b0c0e1fb418080bb0dca520401981f108fa04b42c654a9818611f2a51c809259952865948327199952761938321163d525658e84bb164952361f388e8a83f507c192832706222cbaa44cc970976327aa42c2571b0951be03c828ca8a732846638c1b28de333a94bd297063a0c846c85437a86e514aa41c6070c0a4af499cd33902254b3611c92cca8eb51d485a51fb817247eaa40d3a303e2121aa3fc8e907d21b928dfcb81064636427a1d0b505c63f6a59dcb3b064e0c441908b1492a746fc4a983251e8551de86282e31fc151d61659080a8df166c9025417a82e519e1928311064231baa2fd42b1ba551760e283cea82f505c650830d18f1489603e828a9f333e6414d8fa681174894045539980f24e62a2dc799199d51662a58afca8a7423c1648feaa68b03c49a2543d996e0c7c5b5543b8c961ccc43b8666a86f0b8c1658fd6a6e7202411c9372a8670c8c6b484bd1b1550c686282cb210d50b65e9920517fd34d60b6816b1a6950ae5f4854b1b994e5e1918d8b1ad2364411e80e1097a201c25593970bd54db610f936d06012ceea158b2706162ceaa15c30f063e31e2a0fd45916ae0c3459d5417863a0c2c67851bfa37e254c59354138b52137c2884e3b807238ea9f7c833010d4f5e368918ca0cb4f5c83253eb8a96095a9eed19b0da246729ebc6d70daa419a832d0650da2418a9eac1031fc94f4e398816b248d4f36865829b20e54f0e1b48640a22f201c11d854b0bd50d461a88369222e19028fdc1e301b501b603693ec917b21f445e91faa7034e047a35399870e0a32995c23f26554e061e09322a6e74f64a09840ea60f09443038605241e4c1a955c0e3125949fe93f92ab21a54db61e080c126454da61468300a4ff1b4493f535581de4a929a9c22302e24d1605d8300a68308640f486e506014cf695a85eaa677088c086533981de1b12902d28d240a23d2995c80d268223d2929d253010d4c9e3bd9288a633181c3029211260f4c1c362511786ca0d42493c5bd0f890d461a89117124d19d633a85eaa22f445c31f92f785c2429a88bc2e1222d4afe398875aa55f240439894d2a5571b548615117a22e429a93cc105213d48a69458430a37f0c8c18f8ca0a34f49e42f551178c0e0dac17182e1059640648c0915f20be44944748355076a4524375811d25553d960dc83ca924f0d44493863f21a5249e1a8892704da434a492c6d90eb624ec4924f4781da0c02493c7ed0fca1f1c1a8917f0c16181c163892723b2423c05d88e91eea0b0483c8f4724520f141a2911723ea0c747b25117858e423c8ec80bb25364eec9d18fa9053246fa7b2c7f70fea32844a982991f52012c08593689e8f47643f283211e8e469a493c2c705be181c7b2902f227a0c8488b88e89207240c49386d8a5570ceca2e8886a5470c941888cf2a52f33341928ca2a4ff1b5c862526781da49661218114a3e700f471dc05f0e6638ec0434fcb848607ca7b2c7e51eca3f2c88bc35524513f2e3f687e51f96469a7b2cf65199e0f6c6494f65864a469c94d8ca507b6322a768c0470dd648ca434c16d25650d46303862510d21b5c1a882911da209b48ec82e1059641fc05d82c105da0bec835887921313b4614886d70c0e189413690a9058e476484780bb05820bb417d9079216a21e63258ed086a321a443c835105c21b5c303862523b20b2c83f8f75017641ac160864b05360bb484c8ed18cce245448d8841116222468e0842e86a30b843f687e50c7e1f1c1b5860705c60b2c1a88ed105363fc41aa88909da30b2c17186d70c4a283c5058ccf0d1e3b447f8900f1da7192c7394ed186d618fc303862506aa22443258e7322c6446c829914311d21bac08e83b5111139cea3486669123411487590fb21b6439c21888e90dd6047445483b5022e0cea1a8c36b0c7e189435282711eea))))) (q (q (q (ReplayFast.packedGroup 6 0x183430586250fee34dc1d991df099a034c6258d7526de138c6c2803316fe06bc2cb80a5120223f4428893b11de064c0c8857d02ce05a409d87d70ee61dbc4128759125a1c3269bc5511ae916ee1068209013e02842dd892595fa0c8c5e945bb874e082404f820d010201bc31d87e5237e24941918d370b7643041a88b6aa183150c2aa94a302da2dd269bc323013e020469b816b071e2d1269bc32316fa152c69b94a2924b0834104809f01021f948609295189624942a183511ae9249604f8b57283e1b0c6b480810fca4acc492823701c2173c200816b0326213441881af1b0a4c1e2d185eca56715746ba51d5842a1632860cb57283e1b0c8df8d8b28664f1c492c38f1a5916ee1f085bb1705240e16c82df1fc921a68f7819285ff166c1f19204841b0c9417f8953282e03b43618209010201bc31d87e50fe20c8404e8b9b0762327ca44820d10161d9c2ac854310d2326a106c321193e02745cd8ca30a960c84651809d1736325c64f94890476539447e88c91206114c04086a5086612ac10693bc92070204651809d1736327c48193c11935240e2a88c9881a7090c0698112914f12ec11d890285ff0c9417f43518b6617b217fc2ff00de18ec3f287f106a215943b3435186a2507c36182ff04120204037863d0d1a18943f286a501420c9c9a08b4d15ea20142e786a1252a2c1c1178925114e1b5c1c78b4302d6475495f48a7960e08bc5ad8291071e229c5a149258a8617b42d99480914f1cc40b58401100a262449281930cba2134429888b282a243449f8e430ede1db43b5875916a6229c3c985a321814a9616d902486a30bfc03786070c0a1f941a886c501da0ec2728c8e710a614a40c884cd026e145a492c80512490ec64328485259d0d4612887e501de4d6408942ff84120204037863b0fca1fc4192832706a2507c5aa86c310162d3425d8e5126820e743b383b11686150c17f8af49ca30c9c1928b55283e1b0c5a680811ca2028457a4e5189760c9c19293c71ca10d4604f820885ff05ac959420985fe254c98392a504120d4417f895301da01bc18e811508ba090c2a1942d98360f7c3509452a7870cfc9e752a585fe254c983820900de18ec3f287f1254a4b4e3b385611ae94a961048d8b06a20bfc4a980ed00de1fb494b8111254a045435080d7090a120c0638bd3042a364c625858f0a960f94a425239867e47349e74209864a08228e6c21d071534f60b58e4284130bfc4a9930706420d4417f89530d8601bca448209193d34ee1998e4284131b0c64b80ed0d4a044408a845708ba031c11682430866150ca728c1111fa23fc4649213095608243508ca523323b7261fc23507b24b4a17fc3a705fd16ee3f687e507a20f7c3e485bb16210bfe1a891cd05fe30fc19191bf00de18f4157827d186e09c469d83a515f934ee19193731a6f0f843508b82987f473417f835100de18f415786c3187e115c22e8555252530fe5ab863d055e09f461b827128660e94a744c37968a0c8c69642ff86a201bc31e82af0d8618ec3f287f127864c1c8e6835100de18f415782ff04fa0bec13886c30fda1a8491c8111254a045422b845d018e121424182152526150c2a8858f186e35d469b83d107c20f4c1ef83cd187d34de69b93731ba534de5c7942c986f34b469d8d391a7a30dc69b83e104ad4b5640692d511e953a66c88bd31b16537640394e6a95f1cbc29551cd874e01bc1a886c30c7a0abca6e8325064e09f45a182fb0c0a4d04402827108ae52bc22e929315ea150c2aa91cd16aa1b5ca73c23b267d53761a8806f0c7a0abc361863b0fca1fc49e194dca9cb202c2f554dd80de0d44361863d055e09f417f832529b9489e913870ca9bb09c498392a5022a08b422e84570a864a4c2a88d251aee2f2c40291cd0dae4cfc6b954d7a526115a069c60d0c16034a9e1c76708ae1564949533fa7b2152c99f4351a82e181c30286c500de18f41578457088a53720cac19506220c945d6419597a60c345da406f8c1a0d4416e8267032a01bc04f82af058a535c306835104ce0654037809f058a0b7416c8607022238149e14dbf8a8e36faa71d25328ad538609181809207202c48185eaa9bf110436254dd871e0a3a9bcd379031d48e612180d72471536e097822aa3db47b444f51d5a3aa064a758ceb10daa444c177913ca9ab12ec9e35421838a06f427c406f832a0d4403782dd05b60a44a5d82671dda46cca1090290c4a0aac7fb864b0cce245442094d505da53661cf941ea9ab192c8e08c06a843181c30282af05f6507c16083952841530e0c991d50eb152de44793d8a89352dc817406f832a0e7ca6c819529aa507c1a882c505ba0b64148944905da1894a6182fd00de5316a6290f8a987438c89e887922595126148862505f6530c89688b300925122a6cd41f06a20b741628267032a0abca6bc2fb05b24f0e9e19126a9ab0d440ca82dd0522189498e918d0dae4642a61d46d2259526e3ad87311ca30e3c5a1417d82fa041a327c64f2935065672894c3032a093ca4154d384663dd61f18946832b530c1a8819506a2505c16e94c31ca20d44133862505da46cc16d8f751fee534c81088791dd9534e16d80ed0d86044c81482512911530ea618e5106a20b1416e94d301f6181c30293bb0d8a38142499135098e44b446888ab28d9534e72894c306a2) (ReplayFast.packedGroup 6 0x13942388588910f152c11d85c90e6205ac20088050b36179c48088fd10a22234a0a890d031e390c9ec876b027200e419d805f010e20dc443553f8cfa1a8aa9ec1b907da0cfc1e5553b8fda1f942de87c8aa171104a8546bb8d7e1aeaa9cc6c729b3536459d52018fca1fc49005537aa522402a9ac7e506a154ce1a383caaa6305a425552cf8b724b3aa97c7f70fea048c0b14e0d89ca383290cc171243154b62d9894aaa57027c9075529927614a438193c886a315741a8552786da1f1aa92c7ed0fe2138438c8700aa4713943805521813e11727c0c09f01da045410a811108ae32a499c88e906ca3e021a6c27d07163d1c1a688e8aa3f1c0c380551d884e108c29c550d8aa21c64270950caa3705ac0b38e3ba9ce38ec95f5519890a0442a8bc343067e49240169322aa2b099421386ff0c4514a639a816f0fda1fc4472888d0a51544e1a683caaa23085c08a55098aba4fc29e6c26304c23d1a886d10d27994e262a89508a21b0a8488645298a524e24266950f86661c02886c293221954362c98510aa1715442708538aa1313848ef55018e521f22a7cc24d2a0153c6a7c830b061a3262a18d4f128615216a42830f19dd541e07c822aaa0b16bc2c75503aa060c7c1858b3caa0731ec1878b28aa03159c2fa54ff817e0b02652d4ff061a0c2c65254ff99ea0c7463e54fd8b2208742a054f185ba53c29aac23b02d64d52a7dc16d0e5e51ca8f6c7fd07c208e48f68946a9f333a418e8c72a9ef3afc68054f1a26a0b148624bb397420c2c5d94ca9813e11741578ca908ad52f6a5e830b29e152f6677831d18ed32a62a89292928f0f844a34c83880632a466485cf0ffa1ea41c683e71832320ca5e8c90a9eb2ecc1868bd0a9e753cc18e830b175953ce5cb830d173553c61868c9ea9cb539418e830b19e5539663d830d19453ebe15082931f5d441e3b682791111430ea7290c30526441aa77c77129db15ec48754bd81ce08bca5e54eb835a4f4aa72c2a1053641c2a50c1ad02d6475aa1bc2a505320a7c83b51b3a36650daa42cb5529070c3459c543995e60c3457a542da8721d629e0c3bf057d4d8e3989414907f152c40385ea820f20fc0835355a56a1792976c69d024948ae91592ed063a0c2c59752eda4562c541868b1aa4570c7c191830f18dd3df60bf838a80df01bc092869d00dd1ea61f9934a8efb08bc3fe859b0a964d8c3d440d3813a4d52037c0d307421df403780d31efa4eec1cf90c1976a0c2c5d14f7d95fa0c7c1cf8ba28efb034c1d0806f01a61df49dd839f16970c84507c311172d1df603780d3073e0a26190832715e1067e9a293228337066c0cf845c80df01bc3f280d324561574144877d073e50f2505d0c1183521ee667831f17051df603780d304a60a241cf9385293901be14480d326324bb4069828900de19de70c83b9873e331a037c0d3073e4bb403780d307460a241c6820d0a96201c11d85c90d860bb431287e50d4a0ee49698b27168a100439886a1170615ec480890f0bce1dc42cd8b4b236a2c422bdc16b10a224ec5078192877308ec2e488070a9617ac48088fd111a24ec7be8c8519562c9c505840102d64f1ca7392bf0e620384779878f1c861ccc3ac890d106219dc375887b0af60ee43be4f7d8476201c2a585eb120224ec18f8b45278e283e15292be941708ec403854b0bd623f44648901127622342e48c851956283c5058b27199e10040b594e7257e1cc407084a9267a390c3258759282a243433b8f7ca6b3020c9e352ed81a60a249769319873e2cea976c0d307460a24976839f06423302976c6c30512034c97684c109760c841cf8b1ca5db4bb436182ed0512034c037868d0d4a0e7c453c23b101622f4190854b1a6e229c1938b1702d65354a738e3b9c764cf2976c38d01a54b4e18f92b3897a32aa90ac081055d463e84882c91fd9430618f8b109c330c7c5be4d37864e2c72660c32716492a0e11d8237164922f619094a08513034c037824f05124fd4242948285131f94069824f082e03ec037863d0c76181c3028a83073e0e8c1c693bb07ce0d9c3628289057e124c07793192906120c24284b308a2110428c88bd199a0c2c68d48bd955e22f426388d1115632dc9e682a128da463a543d2150bcd2a0e069824f1506027c98c4a8381a60e8c3f280d3049e105c037863d0c76183430586070c0a1fdc3f687f5071a4eec1f383670d8a0a2415f80ef2632520c04780970906033c24284b300661144220812d0a3216245418aaf064232e2541c8bd0dae3864865910d052632ca45ed131058a42fa2ddc54719810836666831f170108261648fda82d322f4327416782d620149e393cb0dae214c49f92be81a7082410685bb12a6034c04e8ba3063a2f4a069c5bb282e254c076806f0fca0ec40b385bb041a0824040806f0c761f943f880d30ece15642a1831d198e32fc406816d02d24b320c8c24325d9034e0b385bb12a60824047941701da0834040806f0fee0c7494b8cc70a9606440b68cbf01a650b20c8c54b294605a635091f482cf08242dd8953282e1b0c076820d00de1f941d8863b0fca1fc49698d8b0476023c0c180810c76181494b854b100e059c2278d7f02da1cbc9e5884d10a2238c48084530d4214a42f3856b1b2613342c9859b0a2e05846254167900e152c11d8a871506025c04781830102)) (q (ReplayFast.packedGroup 6 0x1ae430f861d0d821b0c3f687f1019e03540198b8306d21c0427784e91a474ce4ac44b8380de486c5c18c378e2e2eea5c1c06f2a7e2e0c17082d9058e423a5c1d45327ce0b745b6c2cb20fd282e5b6924c8cbb05a419083250cba282c5d2931317a9282e32e880b064a05a40768f810c3e187435c86c313124a5c6b5809f0976282c4ed8c4d0e2e04445dd83d107de351c0d68b831aed2eee3f687e50f8e12143e44b838b7a04540888215018e481c6c3859727b625740c58fc894170c944c4865d0fe21af47c081690d724a5c3618d6b141634bc25d809f01da1fb46ca9259189a1a440b5823b07ca3af4772859b1dfa240438192c31aee361c44687d709ca543c1bf49d78b5216324e3c3ed1a5119760b483210cba0c944c48b9b013e1b0c5e484bb186e2eec40580ed1f02187c30e89c70e2e276c5c489d70a8a2f2c5e6953b06a654924ebc2350e6210042e487ed0d4a17ac48088fd2a5224345e68115042a2e0c5e7877b13ae2efa5c1c4eb0b5e16324e3c7ed0fe22f5c4e392591711271e348823507ca3b942cd8efd25861c0c5e78771179646fc5df465d986e202c192832102d203b47c085d90d721b0c11d854b1312197436b84bb2912348c04f92bf022a24fc10a8243120a179c2c989c7240e35824ebc347279d19760b482ed0d8603ec1908325186e262471d880b1f0219744eb883f847620fc480893b0a96202ca8d49db87f2558a4ebcd250e2e54ec1a98b832a4a349a32ec09f047620fc480880b064a03b437386b90d7a01bc3f686a52a7e275c1e882e105b20b1c4ed865d048604340668d2911d24c8c153908e9a530d1c7b249db8a960f641f28d491a620d1ca9492691b01275e19280ed01f61b9c3528d2924b219723b6c5ad1c19197611d883f120224ec44688fd0a96202c2e48c3513b6275c62784010e6205ac95f8e43121a505499e865d0cc204743b688889a5308ec41f8901111a152c40583251a5234c40b595291c8636041999269aa4a35e2694c23b107e23fc491854b10160c9419086a50d223b942cd8efd0e0650346908887910e059a690c7ed0fe234946948d21237f13941a387009c7708ec41f89011276152c4058c97190253540b58e3a986f0c9419081691f021af43f88c372776282c5cd4c379f0226242ec83210d860e3ca44834310160c945c18c9b271232625c1c23b107e240449d854b0fda1fc4291951f2791282e04f834d81da04540888217069926269dd8168914f16ac0e342898bb2150c2a2942b2a9e2fc20b4c6b9051205a4453839f237d229e0b488a705120a447c086b9100e282c61b898915fa2d5c11d854b02d62dac38c92691142251c47a9575170549a6398888d2a520dfcaa88b749313201c2ec86b90d860bb43528323047a50cc5e994e9107e152c4809553272d26162a884e10a22144c38181372acd05a61448169073e4d020b4c80b064e0c94453828905223e0436182ed0d4a282c57a8b43130a2d344c4823b0a9605aca6a84bb107e4cfc99e805f120223f401c888d2a5223240438e4302d212ac419811d01c5282e1cf8288914f0e3c144cf810d72083450582892a221b0c35c9269100e254c35e86c100de08ec2a592af1a6a229c5938b4516ea15ec39889012af2179c38c859325a602044ac8e51053652da969c7190a964fec22b81372672113c28b801700421bfc13782c307ce0de2453c54b100e1ae436182ed0d4a0c7cab688a72a6e3212957c54b04761b0c35c9269100e0bb4352851b114e2c9c5a2857b120255e4a8685e6914f152c40392d3063e55b40708c8511fa539c464953085131ae410688070d860bb43528321064e34dc1448b17097608ec2a588a7107e1b44957551195fa0c7c5d1526999560c7c5b04f81a4d2561c04f806f279a492407686bd0d821b0c3f687f12a223e0421185d92b1315ac22a55118846109ca888540ab0f1ae4037958724920e7cac05587873e5616ac2899b06462a12ac2c325064e261aac0d5811512560e191899cab030c94abfc327131549a635c806f24d24f3492493bb2afb55f4544831d142155f6190832513f949a603792690d72254c03787e5003a098c130802b04be0c0410c841707e60fd406d953f236549a6924842324d2115aa59c975064e28429cfc26304c209949cf4a0b8d720e344a948bda966282a106c8bd041955ee3f8817f2af64f44211924904c209941c5557b8d7a1b043f884272a2a4924130838a90f721ec1908327165555e6a4e943caaef0e8c915557587a254eaab9c1150222088c06a853d09c64fdaab8c0cf022555be0ad81a6aadb08f425e85eaaad7184430b86c4aad3168c2c6555d879e087c1d88124a20f1acc3f683472ab917d62ae85f483571cc40b584030ffa08bc4458831121a4f6472181ab220d559e0b587312859559610b853caac7035c2e19403036e06d40468b76924f1ca44935561a43609bc0278110aabf090c0a7554983720fb4aa4555daa920f24aadc1c105811c5638a89278fda1f9449355598b3615ec48085e6829f035c2df811102263a940a781f5009a4fdaaabc2230225249e34f8926aaab1a34092551f899a547aa60c5292981554ea948168aaa30ccca92554f89c214f2aa6c7e507ce5524aa5c215082d552635987ed07960f341328347058200b493d554784460452aa2c6190d89550e2b293f0aa83) (q (ReplayFast.packedGroup 6 0x1dc42668cfd121e549447293e91a0d15ee11788070a96197466e8a3f147a340c63e927b1bfa15ec272890116fe344a32ec54b100e08bc352859b0bce240447e88e511de197441f872513e215ec50c483f900e172450f936314351c9693d8dfd2a4a133427293e9219a341232ecc730af633521a6c22f1a2a3474403854b0b36179c1c6839f120233642bd8c788513059c0b487e5069a19743d4839f051119767298c2e869b0e3403786a5045e4c6435b954d069a2ce468c8cf919ae338c3fe87710b9e038420094ea869b0e7c1a645f18b362a1c76e434d8a96201c117834d162a2cfcaac8b2c869b0c7c63e8c7118d631b42cd80e108025282144cb05063e302a0b3c1692a720a249928169069a0c4419282892a72059c61283250622288c51086c713b6505a0b3c169069a0c4419282892a7233a42f88cd30e5254ec1e88325062233cc4028cef19d2152c0b380811446288419383210fca20fc25d811119ce031c34c93db19d917c60b4834d0d8e0e3ca0b434d851205a49db9538851305a41888321051231ec1cf92a285130a241888169064a1f94a9c834d2a1233a21bfc687057d0a261a681692a7254b4144434d80de1b1ca9f81692a720c44192834d19de33d43639417013e0c4419286910a9608ec4028111018e035c61283e50b36095c9868ce919da337c2d492eb233e12ec673434daa720c4419087f1049e0d342a1854b0a9233f45188c771466341c04f9572869b0c44190834d073e31da1a6d539073e0a24127832706220c8435289f313e231f41a6814f18150d361c6888718d50a261888321073e31ca0b4c6b902d217c4144834d17a62ffc191831d15fa54ac5d1434d851217c40b48321064a0c9c5cd8bd12a562bd2144c289130a4c944c282890cba17c40b486b900de37cc6c5831d198e4f3435c8ae324922fe4392953b07a2202411c840f1142223435c809f01da1af43f88115069a044410a8d39019e1cc40b5937306fe09c419993cf26452fe635c8dcc930b19742f881690d7219dc3f283510d7226141918b6a930b1ae46ba46779b160c8c5be42898be21ae433b898517f21ae43f285f10cba19dc4c28c05063a4fc4a9585430aaa483c8fa8cbf01020a22602c6b90fca54246ba49858cee1ae432e87e5130a0c8c1a88b6a930b19dca9a86b90cba17c46ba46778cba17c40b486b900de37cc5718ae11bea362c3fe924907c20ff4191831d04722df4663840f113a373407686b90d8636c42e787fd0d7a1a943f8809f022a0d3410a8d390e6224343b7879f1bd5197632e8677264a01bc33b93cd064a17c40b48a81249236344028321193e197460285bd279a2a0439280ed0d7a1fc404f834d0222045469580cf01aa08b410a89850a86152428884e11af926169038d830e6210043618d670b9e1a944c28d7d2a522e0c9e7890f0ef6350a602c3250be205a46b94677864e0c942f881690fca2d541a885f12901197619283210be205a43f286770cba4b3c64f824301da4ea232ec5f1064a0c9c33b81690cba2d525c9c3db138e2d1a33bc325064217c40b4806f0fca19dc9e68b932a121b0c3f687f11b1a31245408c9f1ace363c40283e52492173c3488719071e34ac0b58c050ee21dbc6a191bf1b05301639884010fda1a943f8890d121e252444687a71c86166419995231b052fe6a959296972705a42f88321064a19dc6b987e52a56532a4c4d1af22e519de03786b92a7e0c9c19285f102d21b0c3f686a50fe24d044a995812b0a2d345aa8b5b160e201492485cf0d220f94a408719071e2d0c200873102d616cc33b83fb068e1c04a9284e516a22d4c2a494c08cef460c8be873108021fb435287f10b321e4c5a9890f09ca223469d87008be31ae42f893bb073e08322f8d3bb0be205a435c867704a64e141cf95788cef1ae433b487185ba0b6c7e945f1a77617c23cfc5a9240d17c61cf85f08cbb1f9494a45f1900a0c9c19081690d721b0c3528d371982173c91d83d1071a2c5c1fa83e70e6221ec58c94150d222524a0685930be21574abc428982da528a141c0530dc905a635c87f11f0205a4076865d05063014403898917a60c745d1809f022a044410a82170486031c1448b9307be4f6c9028bf90b26481c5f442838cba05a40768f810d721fb44c482831b224a5c04f81150222085412180c718ce0f7c47a8dd3114621743cf8def09ca481c24085908507262432e81691f020a0c04f83b3068601bc35c809f012e09bc047808101da187c30e85d90d861fdc3f687f50fe2348c08580d7019e00cc0b9812d10e21c0434287170e3254fc2e284869a470d0c2a5880701da172435c86bd00de1fb435287f11d4a044c10b824307160bec8d983cf0d461c5c3808d23063a35141ff8d75271216f42728d7f1b0a1cbc0b68e510ef62442691c54b1942306c1ef9205196e165c2728cc2850705a47c0828301da044406780d51706045410a87ed1a460d9415394b89a4703b408880cf01aa2e0c08a87f10bb21fb469383690e020abc08880d5019e187c30e86c10d860bec13f8033195213bc6914d279706085430f861d0fda0f2c991827f0066349c37d812906f1349e10b82150fda1fc4380836f02692e0e30f861d06920d1c9c98032850726241d989890cba152c0b480ed1f0217643f88343022a085c1c582fb050603b408a82430222) (ReplayFast.packedGroup 6 0x1adc186806f0fda1a943f888070a9635845398a751af2039c93d897d0b3635042f3890111fa23fc428887f124626141a38d71038a0f3c1588e05150e0bdc088821704e202041c593cb02d63492046c57b069a05a40b3808d185e346c3f292cf05124ca4a0b408d8cba0d340b381690c3e34741178a37146a346c2bd87ed264a16f41448d1519e2505c403854b07be103c90288a10b2e23946878477107e472c10a821f037e023408a483f899a137c9f48d088cbb059c0b4834d19fd187e30f834d02ce15ec0b487e52a1233fa30fc16702d20d3468d82891a2a33c42a582fe869b0d3430f93b70af5187e30f857b069a05a40378d1f12e628ec51c927b24621fb43f88d0129ee345c400871906a6197438084e51a21197651d8a3924f61a94aa6838d06a6339466d952507fe342c2a387350ee9187e1a6877925de15ec1a6877902d254b49998c270af60d343bc952d2812150c0b4822f0d6e01bc352954d073e0e3467083ff1a0633dc6398cd50ffa1dc42e7873129d90d36990857b02d20d34a72861f265230c230fcd1f19e61f9430f8d172a12340230fc2ff0a8654821ddc2172aad0d361dd857b02d21f941a693332a12309a1a6c57b077605a430f834d107e329230fc57b02d230b499494bc869b0eec2bd816900de1fb411d854b0cba220418e83e1128e481444e85930b2a0d344c0927b0c3e1e7caaf8c2a9303273c493d32913e1187e3f692050b2a164c1a6861f2abe187c3f692050b2a164c1a685c90ffa1a943f88c0b184630aca0a92070e5e08544e68c2891032884511955f184919761dd857b02d233a418e865d18e50eee2bd81690fca22041dd940b0b2654242d18d03045e1ff41f28ce919f6251c0d788a3113e2174491892703bd1c963f687e5068e55721ddc22f19de346440489471142228c44e88e5113633f40378893146228cc93d86b719f2173c352872519c650541dd872f066654946834725946228cc93d8719068e1e7c39285991a1922062bd816900de1fb42a58881194a28fc67a8a3d24f60f7c9028d030b26165c04f8d13024a044427284830b1122062a58807045e072403783e50b36179c47f89092426248c4528985128e33b45108a2324f622043cf85a907f60dfc66f9123187e0b5ca064881845e201c2a5859b0bce2424452894719d115ee0b4857b0eda2204187830b073e2bc24bec59b27be17d444b82e310ba30fa440c1690af62bcc18f8b97073e1db6a1c830f06462eb22fac3e527be025604a940c8af705a42fa876d0af622024b9c7a918611db64b78973061e0c343b68b552a6a2d3a3b6c06f061e0c344c3941f131649ec5ad84030476152c4be8b07169e1fb40378987283e262c93d8b930ffa1adc5a685cf24561a943b68b530ede16549ca85e7120223f449d890d0e9a526a4bec54b04761ff4186830f07ca166c2f388fd11fe224c49193df130a2d1c5a9879f169d25cea0f896f00de1fb44b98979165e25dc59f927b07c225f459c9535166525f62a582ff240a2c1459985950eda2cda4b9c7e5064625cc677835119d125ce4b786a5283e1adc1918ce719ea1ff42a5956d11fa23fc9098ef308be01bc2e7922b0fda25cc612954919be5054398838f19a525ce1f280c91dba4f6c0d48ced0b1e16a467445f582d217d4990941e92df25bc59e832319e525be187830d16b117d60b485f511030e7ca8145f5a5de1de22bdc77902d215ec185830f2632094c2fa839f163d15ee1cf81690ef24c6412985f50af51de61dc93b705120c3c18589810ef20ee41448169246e0c3c18589f7071a152c403823b0b921adc3c7830f061601bc352954d073e2c744b78973162e2c6415981ad04f305ac13c4779877205a49db93188eeb17249938b7e84f31cc420180e71d86220449f891105ee4afc3ac87750ef209e4314922687730a2418586a512fa0ee435b89cb24620e7c6418cca939b027c2a8957293970c3c1858981873e2c921dcc97d05120c2c0b383b892fb0a24187830b0806059c0b4806f0fca1a942e488070a9625f472989812a9a2854918838d073e0d4c6068c1f13962734607873124f61dc44878c152a4a54a460b4a158fca394c4fbc39f16052606729839f183525f62a5880704760a24185840302ce05a403787e50d4a25f41278417071a0e7c1b4835307a20f9c4c086b713ee285c50a8caf191232ec93d8dfd01ce05ac2728b2d198927de403830b0b36179c47e88ff1126248c9ef8985191a27dc4fc8c8f24f62d062728dfc9303201c2e48403199e32146498731297e4f7a4bed31900de553435b830f06161a941c6897d073e2caa4bec54b100e08ec2e484030b36179c48088fd111a24ec44993df12fa26045a08b490e6234f4073890d0eb21bcc38381aa8f3f07143cf4b2d8b2e06bc8eb4a878fee1fd416080bb01d208ac08681650102064a4edc5a927f126162cd880704ae249e171939a910f109c9fc8adc851305a414493b7073e2cec493857b96660c7c639434d884e10942c48a2e8513059c0b4806f0d4a0a241a6857b0f5255341c6839f184230cc6168c0b1846100439887fd0b9208ec2a594ee907f4ca4619465da652309a2bdc7e5049e105c1f98c2e869b1f94144824f082e059c0b4806f0d4a0d3435b838d2a9a0e7c1b483530af628c45198d1919f2335c671927b1bfa1ff42e784010e62)))) (q (q (ReplayFast.packedGroup 6 0x194428b86c50c4613a425684450066033c2444b939b82151c5f54aaf88ae11745c9856a86932abc1a48be69767071c1154bb1a4fa556c92b4bad8b1e13ea5d5c42308a92ea63cf823904662e425d3cba707ae0f8c61d4ba79abe0f546324b938ca2537a5c7c8070a8a469c32f4b878ffa152c9054b738b9a1cbc9234b53826e063a04ac095266d2d262b58452968315542f64b3f8fda1f942da9500967b08e41178b06966f08fc2f54b3592461e82599c9f7006505f60be85e88ceb201c39785450ce92cbe2ad937489f304cc27c4b05965e2c1459a4b2f965e0c6c18b8d7e965f33ac1978d08960b2d4418c8b74951f2a3c5828d91062e346a582cf8924b52a3e5478b8095272a4ca288af506322bca549cbd315fa0c5c5da4a8f9f122d62543c7f12a161aea53bc18316e5285e1a18700942b1fb43f894fc85ef039c17b49f78fee1fd409594da93b7094497149cda5e222724e5c809081d06562118194930b31246a183dd1b1d25ce6f2898112e62ffa4c0c54b0a92377a4b9c54517e1256e328844e832b10940ca888181de12ca41fc8071012362a3d4d3dd0dae1b548d4479f847e08d411d8b888ef344dc177910a8e2b085c99d465d842e551a30fcbd1045e31222fac653055d0bc63189446832b184caa241678fee1fb43fa87e50329034e3fb87f5016f02e405b822a811b034c0b3808d05e215ee35c834d8742254a178c0d302ce02341d0922a81a702340b3809d01a64a9c1d0941685131a1c16040d3811a092404e80d30d6a0454075845708ba156c22741ab818208aa0cad25d051d05a616e912682cf0e94046c169011a059c0ca8b4b218106560b4808d02ce0e7c0ca41678af606ac046816902ce53cc91887e52816164c17887a907ce4edca848baf2aaa0c2c5c28b99174e1ff42fa41ab82d202340b38bb305e215ec14481aa869315145f141ab900e53cc91887a907ce4edc0d58bae851315ec046816902ce0bc4a79923107ce4edc1c6835329e61ea403788070356269c4d4927b2a4a0a242a28bb085e32edc1858ba48513172403786a5100e06ac4d389a917722ec45d58ba924f61cbc1ff87712a52243a0d5c30b170a2e644be8ba682cf05a4046839f02ce1ad435b857b00de06aca7a8807013e4ca409281110d1a1a7c22e8457018e121406a80cf0a86108c144856b089e32a401280eb06da0dac93d81150a2e08b42728b8f05e20c3490283df170d0bc65eb8b89179e0f94a67428988461f9429684490512097c93d803306920db46fe4289871e256a0d5c57b2816027ca8c812482cf2edc1868bd4811b15ec0b487e502ce023418581ab0512505c66687792a1232da144c57b069a06ac046830d02ce0e7c178830d05110d3604687e50af60e7c0d5830d02ce3644625834d0c3e364c6c58d750e5254ec1f78d4505660f443f685bd0f8a027c08880c709064b7c6c287250b1d187e1868d8b1aea152c403822f07ca166c4be85e71a8a240447f88e5124626146c289db099a137c9f48d7e869b1f94a84830d05e30e7c6ba428995122a14aaf41ab82d206ac14482f10f525392178c289265215ea144c1ab0d6e02342bd81690512187c0d5808d061a01bc1cf8a8d151649ec38a806f0356023418687e50af60e7c5458a8d24f63134117861f0d6605a43f68d95069a542404f8d8d02220494400897d0b36031c702868d1a8e533c1788d868c3f06ac35b808d061a15ec0b48289073e35da144c30b29ca30746569231276e0f9c117838d19a2325464393df035a05ac761889684f339fc84f82c7210d06ae990808d061a15ec0d582790512187c54a8a912abe313a30fc65d00de15ec046840306160c340d582790512187c0b080d704863a940fa465d8af609e4037808d08060c2c18681ab051216fc30fc7fd0fca30444ec89dd24f65424624823b0a96187c32e88fd0bce164c2ca8c47240e027c392c21526c119764ee89d924f61c6435b8c410b9e1a94a0a890d18721dbc1a38b41188d187e3978731188a30d41a19524851309e42bd952d0ef109e60d5808d061609e43bc933305110ee610f83ce85130e7c60a427982d20234186857b035653c49948c42835715ec3f281ab2a1215ec0d5808d051209e4185839f197509e6a05923107a2164c117830b0ffa09e41f3839f19190a26046830d051235e2178c34728b90a26046830d00de05a41a6822f0af606aca0585930ffa09e412886b326060a2453a808d061a01bc539927a85131c946a04279a7be06b42fa889705c64b420d5c06f02d2023418683b9069a1adc14481ab1ace29fc54094bd24f6039c2e78d8f045e100c13c8d4327be06b444b838f042605ac69542798b9e1ff411784030d4a1e7c1a38d832a4a06bc3b794fb1af906ae0378169011a0c341a686b703562a545488ca51ada49ec0738a8f1526152c40385c9045e100c35282f11a920acc0d6838f04f234c2178c79f068e3624a928b2d02da36020d5c54b100e1724117830d061601bc3f6897d0b36179c48088fd11fe248c4c2861f05e206ac93d42f184c6099453d945d14b106ae38c81ab1a420e3c645879f193906ae373893b111a1a9439892bf1a7a4f64a9487590c52097419982f10356549453b461f884e109453e85a90b110d3635986b507a20f641f28a95152235248838622851315ec1dc808d061a05a46b9822f0d66) (ReplayFast.packedGroup 6 0x22b2637c6f90dee1fe2118c23107ca03240ef4c6d8f0a55020aec14d02ba4a42635c3cb026a1e2c3c384f28e730f8c36247378e721cdc3114c678e5e15243ad4c658e76154c3b34c638e76311e2209223188b088c25b4c41903a1b8a61ec16d0a9252ba61dc80b047a13042f54c378e1e21ca618c3ed2765054e0a98c79164e0c5c65043198d0211f20dbc6550ff1054e0a9832f06322c520a9cc6f06362c6a0a3c153028e102c948822b036e4cb2617d41100664a4403883068613098418443758a320dd42894c2b8c7651843514c21884a186430586a3090d30366108323181930866108b4e97030c8c5c04c21864a2daa606d4811ae930169a08d90848f16e412385670bdd2ee6302860f0d452eb611883e50192533a5d3c67f0d452e8603180128ad309342b48b9f90321b7a5c9c8170dc52d2603086d10c4e0a94a7145e58846179259ecc411a7e0f746b64aaf997616546594985974e26120b1c2fb02c527de31791e4938f00fc79449558c723012453c237167920fe402883e911300f473547f79032550a3e8c787138d1c9e32c9224886b172c21a44d38842134a38bc5cf0fa11a1e12e88888beb15149fd45e58ca2188a2b2c8070bcd14a634991e90851142e027817e878b2e4c6e740c5878a049406244f985d22aba1e2c69f01890ba61e282e8818b1fb43f280c5011a1c743e383ef04da30843fa83931db60e8c28585f509f1142e3f687e50fea3b6c285924b0fda1f943fa8edb09f1142e076819e89f33d1ca0b43c585d60b541738fd685d30ba47ec82d11ff50ba61748686870b45e414d90f28517456c145931f2145065e0cb822a86ff332465e854917410d0e5cf8dcc818b03143f88bb901190b4e14b8c62851745e48798297214507966b98c430b2e35c20cad24f0911058e038828a818b4edc99280c4825f3f541699068802307540a180110195031661081a504da1fc40f280c50e3a1792062c0c504da505a062c0c5072615842ac81e5184204bc7528097034a150c13680ed279a044c12186c30fda1f940b183530f92164c350957d24920d1c0ca8321063a35d20cac1cd0a51058e0bf92b1279e4c8c927802902c60de43e18488818b0794610812f07763a9404b808f034a09b43f687e50fe20ecc91c838b04ca0d4c1a087c9068606549fb803306fe11fc062434381da0994350951683cb308413687ed0fea1f9476d81e1872602320bfc63d04dd04be61093b704da49b40858109009606943f2812f12aa15942f992fd0b4a0ecc3e187bd2a5e27dc1bc838501a504be1368c210212042c9db808f08a2142c0d2812f0ab20e4c0bf821d030204ac9e7819f282d05fe610810b021204bc38e826d276e023c228850b24da0694a0b8c210216034c3fb81090fea08ac025826d2562067c9c083c503c104be1368c210212042c9db808f08a2142c0d287f10766179491c812f043a05dc0bf8b49184204243f6819f09062204ab58c2b0f860d9c5d68516825f1fc41d992390bca1fdc3f687f50fca08ac069838b025e0d4c1a187c909f20794453450ba4da012c0d287f70fda1fd43f282611db6194c9cc828b07060e4c11580d30a1625542f992fd0b4a1f0c3de89f68a170e4c9368717181a07863f687e506f21f240f0850b2a5d1c5e39387170e5255ec2b54c0d8f861efc1b386a1095a109c28b8c30976f0fd49184ba58a8e35fa5cfcdbf17d1160e5db8d8c89f30ecc3f88c2f186215ac2c184f88bcb1ca41ac8c2e8a53187c65a85e512022e7c640852919352e7e9958b9f0a5232c25cfcc7f07aa30322ddc5bb174a15145cf45bb8a9616ea61ac547197d30ce5ce8cb90a9632d2618c3b327a215aa617c3b31efa15aa172c2e5200d2ec63f687e506ca549a2fac7ed0fca17d2343c2d705d641fa2fac68706fe0fbc2fa8bb0985b14b409a4c2b8e5254ea614c0b3285d309e17282cd1fdd308608893211841308ea1b8faf1f31308613693b7011a505c38e80ed17760fbc0cf8393182f46e422b4c0f87060de2256c7f70fda1fd43f88033095a4922602c6310c56434a319c62d0c6618e48c8428b8ca60a2a5ffc297268d2fe601e923297e30a748f94be3852a53225d9c6e90e1927ce4f98fc31f3a0a5c7d649f393e6429c14e906a93e70a5415190f6917f22fc235432b861a31c218acc9307aa306a189c9f306262a2418a8a2286270cac1898a3693e728444f9831913f92ea61518ba893ef1fdc3fa952f06f227dc1d9833f070a2eca5eac3b306a63df25dcc71d10e52ea601d93fe8117250c01e808a96670994599426d813e044404f8bb904d91116023923284db0354067844517524f34076826c8beb0d643e3426d8d7a09b42fa4ba9855e0e3c7b58166926300f4736931712612e0ea3b82dd20520b6ca3b426d84da1c9c320461f9752187a3cfc25f04d600ca30fc79f0c3d2abe80d9127059e42a22c1c7f70fea05fc2c193d08f2b0f7c1e98c3c8d8b06bc2cb8794888b111407693cd0d4219f404f8111019e03542fac6c30d821fb43f8845708ba108c9248717186e2e0c1f7870111d214b499c44ad825a1c02222c3a50d421a7c992867d013e044424280d5088a1b142fa83a7095a2aba222c09f02222ee404f838f0222120c07784b3088a059c1574bcf8e5214425dcc36506da2eea5dbcd7d0a922f42256c25f032a1ca4a9d845706e2)) (q (ReplayFast.packedGroup 6 0x2d7c4428d6506a2207445dc32f1b5922e645c9385042e14fc3f183509173173c2e588b9042e086429f87f1096e366245cc6df0fc61f9429f8c45116d1afe2e785cb0b9a085c10c92711b42110c35f84b6916f173c2e58d988f1317242e58ad30b9e36ac2e68dd7084e000c26a88dd1b8a2a1c25b82231952488c3f8873f096211ce23986228f0b12c425987f10d33088c2a04477843e1642237c4b109661fb49b84005838a4c52001c78508de173c2e685c9000611dc0028da31b3636d426f85ab2925001623b80030f0a11bc2e685c9000a2b245638dbd1bc616ac9bf86988bf716bc2c4400589aa11bc3c2800488ef1e1423784d50b9617342e480051bad000e3c2846f09aa000c002c5cf0b9617242a88d9b1572371455d8441089a285427586ba80071e14237800309aa00142e785cb0b9a17245648dd71b462b1c6de85611bc21c1c2fd87ed0d76139423b8591043e12ca2fdc5cd0b921e146de8ac70b9e368c2e58dd7159211bc00184d5000a470c258821f088611dc2fd8d1309ca163c33f86228f0b1554233855d0aaa25342e785cd1b2d17ee001800508a211dc7938d011c4d113625891c30a5a113410f859d0b21167e50a84b08b3b1e143c486228a9b1adc8e1446f88de11c42e6854d0b9e341a2a6c46f08e215542e785c9099315446cd446f88de119a262c0ef096d11de2288e271e4e3da401e863519ed11be2e585c90aa215546e2400388ee0014001846f098a38fc66286cf0bf51316171800288ef0014001846f1e46001466e800288df18a46644003800a000c3148f2b1a0a3ddc2e685c9085222a441388db19b233cc7a08f6d0a5a119c68985a309fa36f2233c5cb0b9a17246848dba8007131426480030906121426a84671e463c542e785cb0b92335c76b846f118a230447c88d10b3a130c3c7942288cf120c78a85cf0b96172433788eb08cd000e2418485000a18a426a85cf0b9617242148cf1115222cc45788ab01f6209c46d887511f2234466c8cf309861b1c0018f531e663d2c2cf859d0a5a07243c786a3174e185c2288d0b1c3611dc73080db00a63a4a001c003000913162a684c9117238fc78a8cd1118222dc46884c51c2a114468748b9800a18a4686454d800a18a42e785c919aa0014264847f0b9e172c2e685c91c7e3c8c45c8f1108a2385426288cf11aa236c47c8cf30b3e3c6c0ea852d1cce140468184711b2d132600284c9090622ec78f80031e9d1326002862909923c7c724810319e1132600286291a0a153471f84c911d913162e785c90989335e2e785cb0b9a17244748e0525d2471c6d085551b5522ee2e785c911761532669c5cf0b9a17246d38da3103217b2340c6810c45131608084c4800718a42e785c919ae173c2e585c9000611a4475ccd31181234e475892e9173336445c84c991a6173c2e486d702061322237c5cf0b9602cc33c846e91bb173c2e585cd0b92375c2208daa8bf7173c2e48cdb0986234446044dd902e1cec3b344d589aa137446e85fb08fe3c522fdc63d1d1a17ec79348dd89aa13742e785c91e56237467488cf19f133a645a8cdb198b120478a48dd89ba38fc1718f2a8a9b17342e4949689ab137479384dd000a173c2e685c909aa3c7c3a9854d117723b44698cc489ab173c2e585cd0b9222ec78d86e909aa334c46e48bb9e46345c30485cf0b9a22ec66c8f110a5a344468548bb99ba3cac2418e3f0b96172445d88f90b3e07546748e669a2f3c8c66e8f2b0c7a3a342fd8f149a1f336478845fb8b9e172c2e486d70986233c46b88b51236119c2fd8b9499d318247608f110c9218f47468cd9104e24545ca4cdd8b9e172436784c311aa23e466e44dd9a1e1372664cce91991344e2e785cd090e34462388d079a0e365a664c5cf0b923322687c6251a1b173c2e48cd599aa10a2685c5cb0b9a17242798d098aba375a683c5cf0b9a17242ae8da29a0b17342e48753085252d42a640558dae0152668c5cf0b963342680c5cf0b9616047aa8943115222d466d84691efe02a42428e4c89bb189426e85cf0b9234042144d038b9e172c2e685c91b3236ec6e284410aaa114a680c8ab11a233e636a84c289bb137467c4cfd85224c7a67ccf7f0c7a3a8a67bc42f258e33ce2e585cd0dd21352678c5cf0b921314674cc71085133960858bc099bb172c2e48cdc99c702f40194ce1817600ca66ec7990b3900160028f2e99b7173c2e5867108cd2366043883911b133662e785cd1d6900160028e79008e173c2e48f830c56335e2178cd59156334e4688cc499a302a42344cc98d9e130a002c0051e5d331636b84c298ff04a40194005800a3aac26ec5cf0b9251b402a88ab11a20c9c26240558b9e172463f40058b9e172c2e685c904be01546648e571f0618ac6628e2d0dae130c46788d1104e22d446d88ab085e000c00291bb08d23d147ad842300e602f40198129024e3dc477b86f509b9332602185cf0b92040c26288d111564ddc7c14cc58b9e172408284c511a222ac7368f8286731bd419c4cc1901617a265ec23f25a91cf6204873d0ff12e4e35c8b929963501c2f7424d849a17ba657d18f05b60b148044cad903e4aea654c7430a7d323e21384e3252132361e1939c99031ae48e78c81060532260968514990f08dc041895899070c0c46380f50519320607882c298ff51b42618c7191a6) (q (ReplayFast.packedGroup 6 0x11d62338e9d015a389402782ad02fd02b62338e9d09ae00e405680131ec60a940828087107222cc7368f24814f096c0538824815b17542eb805f00c202b2239c8bf28d9119e233801288e33b1c94f8bb288cf02bc7928f630092301a226c6e909b50d4640f86dc841f166c11a9394840b1c7c38886228387102c36087f881e749ec3714055846a4b72001c00300aa03cc2e785cd038615546cb41c38006157402a400380aa03cc2e785cb000622e42e780f30b9601544428d650bde17b4128881d11762d7a001c0550006070c305860d0c76083c2268215042e11c42f683510fc61f842c7820509da14fc248845d0892119a238c5a300a911362268054841f0154107844d8b4617ba107c0f30b9e015423a8215041e0d442d08c50841f173402a847501e6173c62984ed0b46000c0e1805508a61174039863b0c1a182c2f687e10b1e119c24841c380aa11d407980030b9e173410786110386085c226927118a51136938820580aa11cc44280f300061c0c3ed85cf040a1f4c2e68d631b520f8c6cb85a10bda334c40e844d1b49083e02a80f30006173c2e6820f0df21bec2388d970b4247542f744758b4e3802238c0030dee1bec37c80550a7a0874ab4420f80aa03cc00185cf0b9a083c2388a9b09be2a5a238c5cd0b9e000c0798055041e109c0e1821508e6167431184710b424ec2239c8130b4a17b2238c00300aa1cac40c9306841f070c10a820f06a2168439588b71b2d0d462c687e10bd9083e2d291ca83871b7c2f78b9f0f6a168439540558b9e172407980551b3506fe0e188c480ab17342e485cf01e6368c2a885cb1b56137c1a8844915462a8422e8055038606fc019804d041d01562e685c90b9e03cc6d185cb1b56137c02a8aa315420d44223859d13ad119e0258ce286a3172407985cf0b9a368c2648452841f16a4289420b92a222942074055800618fc31d820b1efe3cac02a8ea684171b5407980030c76173c2e481251b6103ce10783510416000c07993830f6a16a43b0872a8887205c408872a81e7110c107820b000618ec22e87e50fc211c475d91c3091603bc07993a28887119c107820b0fca1f8400185cd0b924e0c23885090962110c2968dbc88cf2534107444d8daa4cbc4e5420f88ea082c3f287e300061c0c3ee85cb040a083c3e985cd0b9211346eb84410b0e2cbc25b854317ee03bca61810516f1113623a820b08ce2084409874b00061c0c239854306b21132239c5cd041620742e584671bb21b5400184730c7611ea239c5cd0b962b0c562820b102611d43a583510fca000c39593850b661afc2398cb088eb082c23a85cb0b9a17246eb88191bb511d6233820b0fca000c2e585c91bda1d7c6314467841615542c3444d8fba172c10287d30b9a37746bd8ddb08ea51e21a8c44d06a2119a23ac5cb0b9a0f441f183d718ba46c46a844678b9a172c00187191b750d4610580030df61f943f1844106a1113600186fb04161f943f08471088712c425791c286a31a6425b420b8006110c10586fb06a211043c243518006082c23385cb0b9211c438c8dc4841711e42218467000617241a884d509ca142455c820b0d7611c4226420b8b92119c001847909ca14241a8863b23a6373423880030c76164c38187db041608142e485b10b5e122c62b8dd1018e0f9423a44e5a6ba110a26ac427084a108c2cf435188f2110c23380030b9617241a88dc488f3110c2208467088611e42e585c91b8a15442294479888611c4220846e8887135423385c90b9a36f45638ac90b96375c001844318da11c4243863b0d764df423c44438b9617242e68dd708e2172c2e485cd1bae110c23744798b3a188c23c858e89ab119c2e685c91b7a172c2d48dd688cf119c2d984d50b9617344a68dba89ab155436f821704324b9a1a8c5030a120d42233cb410bda2534233447b8dae3dfa23ad30b24890d462208538844f109431d86808007000c1a88227260e13941138351000613542e787e30fc2547423d87430f1217bc10a82170b1e163493884eb152e11d23c4c3510b46089a3a1c5a12742085c2f745878fca1f8c62344e58006089c44283510b9e173423d8d971ac616842f685ef103a09446d2832f16b911ee113894d06a1089e3c48351000617342e4822708f611044608dbc88f7089c3c480030b9a172429c8dbd06a2000c46042278f120d4400184d50b8e17342e4842711aa11543a18ac71b7a139c27286bb096212dc23d85870b020864113936b0a312356213878906a213542e685c90882110c5638dbd0b3a139435d862308f2470c10f85a90b1d1d0e27584df15721d0a462c1bf006511d623a86228f13173c2e485cd1b460d4400194130f1123062d485108f13173c2e48d9a8e871aec25884b708f2088c6548622895f087c257859086a3000c2e785cb0b9a17243c483511bae36ac46e85398a7614e411187f1096d0d462e685cb0e860d4245bcb9f0e7655923a1c74300061e2429e82170bde14e42d98441116d1d0e00185cf0b961f8c3f885ed0dbe08643a191c3117316cc6cc474380061e243f186df042e14ec21185ed0e861cfc26a85b30b9622dc55984728f13173445c85cb0f120d4600183511b7620746ec88851af616cc2f78251065e2dc21a8c5cb0b9a0d446dd48b980061e2445c8441116e173c0018789117211042e5938504a2) (ReplayFast.packedGroup 6 0x6c1268af709be011c8618067070a2554228910d08ce12b414984291156234445982590daa106c0018125052201cc05180fb0996131c2ec85db0926433c2bd834328be05e424b813309da1c7c6e38d3304e609d467f801501da118c183868515a515ee08c8af7008e04dc4aa8429115e247c45488db022e22cc74f910d24ea151c2bd84cd0266140c27184e7212e43541b18dd88af7431c28a941b06b2425a26fc24d00ce0e1423384ad052640fc1708367214d12b6233824d20ee019c16e838488cf09348618067070a2bdc4aa8451221a0a6c1508467093341ec1b482e120d5119e36a875308cd0e161c2829b054241e21c2d0d30526444a126c067093209341c2919106d60db41b2835520ce46ac8bf947d22a10e1624c838506ca0db41709180870b11440338499095a0934039804f06d60d941aa84df0daa10a445588d105220b841c2905f2292011c375929d2466060c2a580a301f6132a26fd17120c645343cd80470dd64a82256c36505c2457a126c4ad0c6218bc12644ada3220db426f449980ce0a6c24c86270c5643fa24cc067053612b41b28451093214f42bd85df85c243ea2bdc04f052218fa29ec36d222912b636b86d122111266381829b095a1d4c24c82e1221d12b614d84ad21fe0dac1aa90471da243a2256c29b08ce0b8487544678852119c9544499853643ec3a98384892f1cec29e424d849a0a6c1b69192849b0db488040678522142c03340f3902e03ca033c29108a201cc88690c3165e2d0414d80670096125c84682ef09320c8418f84ad049a028c08584850846433c2f785db146252f468a8413019e4bb434b86e300661fc447587b4849b027424290cf049a176c59c44ad9e8e4ac42bd830289332d04597829b0522019c24b908d058e429a24bc04b1d42004c039842304c64eac05d8761006606f424b8b5d037a1bcc183925700de0d3c9244497884601cc025826301761d849d58929077e125c37983070f7e01bc25644978ec24eac076833d87da1b92033cb4105362cbc57b90c308a244347f48043020610ac45588d100ce433c2ed83210995019e5a0829b165e2bdc7f48043085622a416f90a705924234131811700ce0064026864d207e0ed41df9097023a0da447890d480cf2d0414d8b2f21862bdc7f48043085622a4459883d05be429c3e188ab11a2040c20d800308a24434039842316a200cc05280cb06420b2426384cb211a177c2f08683018602fc5698499092e1bcc0338367207d019e9e09097022e3a7c12c81cb023a2094033827504260cf2379c307239e11d6037953e867b3a7c9e082bf212e0ed419e86f308e92d465a0829b165e2bdc7f48043085622a445982df214e045c20d811900520a6c12c82c9211a19341da83bf212e0cd413a801501522d7a5a0cb2f15ee41dc3158429115623445a0906b218641dc36b8451221a0c7c16f8b5096bf11fc5694b5d843203b49b388290dc92d061b48b4096a3132c7ea85db090a41d25a0cb2f15ee41dc315907b085222bc48f8451221a1d4c455882b21861b5c33285fd0e152cbe57b90c308a24434150829328da22ac4688321063e0b6c2658ff50bb6121488848b78d0622da57bcaf720da0a6c8594af785420a4c87e4ad395a60a84149910295a742ec14d906e958f18d494e4ac397a6152c6c54ab985363fa2559c423088e4e243114a9b96aa15145a84a9784320c1a543ccc706160c7468a93bb1b1528565d1830b063a2ed49dd8bd293af51645be48f98d2e23ae211844702f223aa478c6eb067523b6315887891d714f4277862291bb146c26c48d5808618ac32591e2918b2c942a58af09183054464442278df6089a45fd19b23b6441245dc885198d22e6081902a8b3f167c5e548b78c9a0afc05f8306905312140fb481986424c7a3eece37185d1f6e85f86d721951f4e2a4816d10d230f23dac6b712b51e2607683068a9b03bc2a647618d0623a237bc77b0ded1d7e1028c648abf157c126474388021cc4488471f8e8e3df2264c4c9252518fe31f826e8e3301d4463471185de11e20acc223043202640ac81a68df31664a6746f7846a165c66088f10af91bbe2ea934c8dbf204434f91f68dbb03b40c846bf811a4cc235dc0ed10ca2074a0584850dc11a66449859b035a4cdc1ee940d05ae3b722f6ceb3082d168e0268c7e8b4310040b588608b3f168457b859f063e2e722cfc59f075a2faa2cfc5a115ee167c1938be88b3f207c3a5859e8a73168457b869917da1ff42f68be9103e14e45f384bd242e2f6229cd3f50a72168c5f24539a7ea164c29c8b8b0ffa168457b9555175917b62d08af70a722e2c34884c1097e2f9c5ec894d0bda2eb45f246998b422bdc35d8be909821a6235dc8150d764b6c5ec46bb8b422bdc25e8699a5de2f9a340c7872a6517b62c993f48b4f0fac20b45a18b422fa418893bb175d169631594468b4332b440f8baf06162e741d6859f811a1b8a2c3c0ed1e8e231c11586c128dd14e61f9934b073e2e741908be883570af405f81aa8673048419c4529a9c208aa272c4890632124226fc6310c5618d48d544d580e64d4429b822a8613098c18444c9a3be46e2257c40b103a1ae43fc447ba6a207ca23cc82904f511d6377891088cf17fc2fe94690cca1c1429440ad815a38942338e9d055a11d424884671d3a486c30387cb090d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c1d18ccc8f2717245d18c8502d610042a588070e62064ca6193b7109a2144667890d12021e4c2b2417b873e246207cc423088203e40bd4919824a027ca0f48698e6a05b4434931091af08e411d823716fa22145ab48c19122019c09284510866020445d88c1013e0e541ce8b05151e2a4c3e98239046e2d5a460c4511122019c45d8015024a10cc0408ba3197e22e41c987d3199922ee38f813323bd0d065d18ccd0fa60d0438f8cbe917308e411d88bb19412246155872689ab0d349d18e0109a9206604692e08ebf49fc40c85da82f3138c0bc402f84c200bc033417982f2125a319c63312aa42d431390b28e371c3c38d86228bbf086446345db8bb61b5c9eb45dba3161b548c8453d9c6e4e8a26ac9d706462b0a1a6cc0526822e020b1c04f024a01cc156816303a30d3405141638a7a0db415684510bbe46e41c481630bb64b820b1c53d055a177c32c939909aa46e41c681d1243e0274027825f08a201cc040816306ca0dac13783930c0e0c84076811304a2090c1168ea50cb248b48dc80fb024a10cc2118a15150e160494984b512e6124c9c380c3279e00cc09a84cd0a4e1c246308de707c635fa2c0c44123be1244245858129511c2680b916f22b645e4263862b18e23b1a293c16d0a8e064c8f7852689ab01cc32c922d01da102c027825f08a2108c08580b7045600cc098824d837a4e1c26441d180e6177c32c922d055a487c8dc809d0a7a11441c987090f520744949837f238e276c12884810bdd07461b682ad0bbe487c8dc837b0a7a01cc32c922d0e1211443d4836b20ca07441b2936907264e64076809d0816013c12f842323be1354126812d0456044c05c8032849b042c128824d03a6306460e854b17091c261c9836506d603b4205836d055a049422884330102328466684df04721f4c65f91df09aa306c3428ccf17621f3497085930da2085412893cf198e0c542a592048da304b4133811289ab013c12f842304861352342d1df099a08e47ba8cb7114614649b7889b0b26433466141d18dae1b448d181d1229d177e29e80ed06da114418387f10bb71f943b3808c8a7b0ab4027853d04dd16ee271851486ff16ec1bf415381460e840a9453d855a049459d82ad024a505c0398605245a181c156872700ce00a400a836d08a21014442824f06d60d541d1853d043e088c0778109026a113c276930e8a7b027409288c1196e30cc3d444df813e02745d14499802a137c24c853d05c642d229ec42905c622ac83c882b23b5137e8558ed320e112660338029024a00542288499085242d4857906d1fb6096432586671236235c165908109be42c42ed84cb0a7a1a2c243453d81f60b8419193a311d2426470083e91b15137e3338919123e245422890af005214f426f81290a1e42b485b84210dd21d4c435868f0e11137e014853d08a242bc26f90b70a2a50a409990948a7b32dc04f82e1274607c484c44df85c20da484c4499915620ac333866d0c9641cc83c87530931019e00a806709be18ac29e85df0dae1a1416e82e3085222ac41582cb0cce192c7ea826720d11a1603385df0dae14f426f862b002a1a1483c864b0cce246c4588ec71fd6099c84782ef10f11a1603385df0dae137c315801528da22ac41582db058a199c3258ff704ce438a2efc53d00ce137c31580150bbe4314884864b0d0a199c16d875f28911a1648d88b10d0a1d7e13394308bbf18ac00a86d105ba41c43258667123622c4165908704ce3b1c7f0453d8bbe14f4211807304be013c01984df00ce005422887b50c5610a436888ab10560b2c333864b21bd177e29e84df00ce1b4431580150bbe1d7a32ac6550e76113a2efc0670a7a137c368862b002a3b4c1b6875306ca177a3dac267295914f6211807304be013c019806709be18ac00a84510a7a44248ce864b0f6a19a448a891b108222c434280bb226a0bbc44847b58ea60db48d146858c563b1c814453d80ce137c315801508a21b5c342910f0a7a1d7ea34866c8a7b1d4c29e468580ce1b5c26f80150bc318ac76944df80e6108c2f08685225a098c133902105b6137c85a46858bc21a1416290b48d0b178487f82ef00ce463436b80150d0a0b248104685884601cc12f804f006604949a282ad18f1178616e82e305960b842f0947506ca446a2f0c0730846098c1338fdb09bf013ca56803284cf098c039842300963382033c06704ce3bb403380730846012c2f0803304c6137a2f0c0bb09bf0b74256c2c52279093681786d5204d019e039842300ce097c02784df049a4a4418391c50fca1af4328895b0ebe0232126c42300e6097c02780330bc2114412687a9024a005475884ad013a027c5cb9417110a31dc1d194cc895b049425644df89be09322f0c0c30176122a26fc01506220c9426f809f18e64eec64c44df855a5272126c42300e6097c0278033049a137c2f0842300e6097c02780330d0a040c81782cb295a4012342c125002a0ab459345e1a3420b8c81344df824a4d14256c2ad1675119e45c919a849b108c027825f27ee027c0398033024a09bc0378307282e093cab84067a1a601cc21182cb1dda423402584de802b01cc2118067049a119c2568293002a17840258eec8bc30e141658eed211a137e05d8263006500561268af709be019c4aa8119288a00522bdc44f0c1e11f200ac0290232) (ReplayFast.packedGroup 6 0x57a25ac31d240a2c920bcc6c702f112be39381d1094f4e1c9494499a7aa42fa221caf10fa62c821dec06712a50dfe6678ca10d0a306a0e8d1b900ce0e344a991b9071a0e4c1c48659273201cc033833f06fe028c025927724d648b4393801b08a21b1c35c8f3d095e54f412a815303a20ee446341d18cb2509c130868305f208ac0e883c1096a303c31d8ab286ff0e448dc42bb80e646e403380190722028a113d2490c461a0c46341d183a2089c23f851282f31c9c0bc8cad2879093618f8323194505e615d8163969e0c7458f415380e6019c051801924ee1c9c32c922d003611440a98163270e1c9c228801b00e61964916806724ee028c00c815302c64b2407b8441092632b412a942702f209341e0939904550c565ac831d1651093612682bb863e099e1918c98849b240c384417986fe0c7c5b241638e4e1ae437184c902c64a4c29b91b90fc232b412a8811284e303c126826709d60c640bc426787f6508411582f9079d093619f83fa82c718ec37d844282a7019c098c953071a46e207cc7e10e0103369a882430456044c066817280cf006c04f872702f603b48dc809d00e61964916942704c2114421984230102487c9cc838900ce00a40a992e10c9a06f4115822d049e09440989293096a03e409a84cd044e4f0c0e88c6b07a232343fc8393104646dc0b1824d063a32d2126cd7d17a21f4c6c6416382c6167c2938d6e83a311fc28c40f980521c9c21182610cb246e41c4817b02a64b843268393037a487c9e7815106ce0f2c79e878b01f2074464c83211ae9074618e832523ea058a098c0730cb248b404f93990e4e03b4a138067003600a4211845104c246e41c4817b02a64b8432681bd0456090c0858251026105ee33e868325c104c601484412372477c27683190262138c1c487270cb20984211815325c219349e181798b8a12220b1c31d155e48145ce854b1971019e04f91b907121c9c04b80730cb248b4130801b08a2108c019817b02a64b8471b80c3096a4af403341538fca1ae4046806f2a7e1c6c3b3406788a2027c8dc91df0e4e108c039809704c200cc0bd83890cb24e6400d850b01da0274916942725c238dc15882b701861b4411682510486019c07c8153063a0c9418a88f51926306c44e81ad112632dc1de93a10ef6330a0a9d1df099a11040a98321192e304464584bb035a32649d086f71939054e6258d451aea1a341ec81531b261a8455941539002166c04a40f981a6362c1908c9e81a70c741928cc680cf4aec5c987fb10220fec033831d01f2261460c8ccb01a6324207cc31d01f2307c5c28c1d07c2152c85182db202d03e61ef840f11462274482889301f232ec9768ab281f34cdc5cc8b871929019e34680f900ce2f5c5c48bbf0b360f9404a40f9930a363c6248d43012a164c244406780ce30446278c39189a0f6c2a591790542428a033c0f900ce35e207cc68d0b360f9404a80671a81034e4e6840e80cf1a74559402f991a104c3fc401b82c6049403980f9005e2e0c02581d102c600bca188b8304ce03e400d840b08a203b4085806704e219649cc8945045604b4126402f81f2006c205802f02c6049422880730846054c04e809701da019c32c939901a61104361938723864b240618033037a339495e89db205a3bb436b8179063a2f4c5d28d8a82f3137c61a8cc681a7006c0a980ed00ce196407c9399012e00bc0b18073084605e401987b525c246cc08580d282f70aec35e92e082f303e4228801b02a603b403384c9252601cc32c922d1c9e102c0b1812d021646cc2c0868b0915019e00d802f08a201cc033938d060e1fc44ad86bd00de23aa0a9c0f900360494228807312a622140bc804b01460e5c8dc8015271a054c193949482f3114409280f912a622140b1902d1dda1b5c0a986591c9e0e5c1cc820d12e6275c220831f195612f466341538036049400a938d020f331c9598b2681f3006c0b1809f0556019c083817902a600a415593a303e203e4243417980360aac08383ad011a0c1c10c821f08a222140b1809f00ce1d7c01480a105220bb40178633024a01cc211817b23b212649d190cb24c6517a083c45102c6006c04f82ab00ce1d7c9c680a105220bb43198125086605e4083817b013e0aac03381790866114409280a100364e340b1875f020e18cc24c92f721a505ee16c82dd298905e60b1815380360aac3af829105da18cc776849905b60b7481088791fed041e1e880290102031c9d1892903e217bc243845f020e2df457e8b57101a054c966816d02d62dd445d8b4482a700a40a984d4820f0c8c5e98d691b16235c07084bd020e129a0a9cb7d15fa151c5ba817916d503e61d683e9011a493c181401b805e058c092845100e6224400a8067003600a40a9927f0f520c4419394bb05b24da4494891902f6027ca0f8af32746101444283ad01f229da0bdc12502f6230248cc0a1013a2cea460c311282e221463b417b8f52049459d809d02f60c445a58c7b0a8e31d40bc8c7282f7152c50741539122019c00d8015024a01cc0bd80a1013a054a0bdc89100ce006c00a812508a201cc460817b0146246466388850fee0eca48cc451024a224400a817b174622e44608c850866020448c8cbf0a8e21a248cc891002a04940bd88c100e6019c63c8451088232ac3589417174622e400d80a30102)) (q (ReplayFast.packedGroup 6 0x4f4453c40738bde262c2938a71084a1a1454084bd0d7a121c11e84270d1a1a7c54a88010b0223fc491807313ba06ec53e85950ede1e843818a750da3058428b40738b3601ca2c0cebd27e6160235ec52714e2262c2f78685150212f42c986bd0d1a1a7c54a80730b231b444ee4073847a20042f488ff2426109421383e504622eb403981a914fa1da42c846bd8d7a1b462df8a748d7b00b400f842501b6122a342c6550b6629d232ad3330bf700b400f842501b612222f7d57f1511156e211842702ea156c29d45e587ba50322ddc425084e1e042fd45278d86149a2d3ca5b0ede001453e458194fa06ec4ee45278846109407b84b88a07087410b81f689e7035c0fd44eb89d61f3c86844eb859a0b9c89d44df8d6e12c20ddc1bb271d13764c5830f144512d6191830d12f112be22189e08933108c21286a50d4e12e454c44438812126453a8323088512669a580d713220c9c55e447ba6663082233c423084e05ac0b681b48887035c4c84441a3624a6a120c24102aa07da204c425091106d652493d1156105360da814d03ed0ef637e84f286ff156426e4341848a0fcc0fb42bb895e2c92145c241276909362de8516840f1edc3d687f8829718ec113414798e2131a066d0a7053641aa039c59b046a4b0a033d0690536423200dc01b05262ae200dcff505423f5200ac01b019a114403988170dc61fc43b3863b0cfa108c03380150d6a1ae40a387130c45051e4f883a31ce901ce0a580cd028e203c033801b08a201cc211938d0caa21cc61b863b0f561efc10383af246a105c0518219043600740e18226840f006c22880cd00ce254c9e680ed049a0c1a0a3c067028e052c1038952849b1fc43f2867d0ece18ec38985e4840f006c07686f28297505c0a3c3a3019b019c00a801b08a201cc21182bb028e052c04b8ea50776081c506824d019a1014127811317824fdc14588bb08f50a2e0338015040e0aec0a580cd080a051c1dd8ea5049e2f0465592bd18f21ac42288885198e02745d188b9199a02043c940cd849a114403380150296027415d8207174622e46668a0d012e01cc040843308461f4c65f85d5076610241a0871f27ee0d5c1ac80cd06fd0936033814b040e4edc1de9416840f006c34f814b00ce4a1c046933129ca019c0a5928708a2502400d808d266252f404e94f30a9608ec37187e30a16051c481824d1cea081a126c14b013a019c00a8451010210cc3e9828b17aa31d2103c067002a052c04e92870036023499894f3194a1144a0494bd0dc61f8c2858423061a081c2cd94f12abe3042103c30d08a2152c0a389030476052c04e8067002a10cc2b2890111ca0a2c61e8bd51935058e2a5816b2795052e0a382bb00ce005400d8451010210cc0a580190132013c126808d0dc64cc43f1881d102248ac10386f305da4e34111844115e22c6c46289031506058c22184b52742164c272444188ce12bc2a5844088cf0c8c5cd444188ce126431685030206407c43c8ff2849b2e8c6668b2712a62cec442938d198e32ac2a584bd0499052e15d8067002a1144220814b198e22144a9414b80ce005415d844100e6028c0a3801b08a2137c5938ccd141a108c2818545197e32dc0468b3b060e4e441818c8f01e2052c27586830a2618ec3de86a28a07119c81291890c56010c98d88be89bf019c00a82bb08822c9c25e8cab271a2cea220c01b00ce005403980a329f2081c0a3845108464bb434f86970a16023437193310fc648ac9c6941127223204475844116362c945958b2107c2151414583ed05fe2c0a220c441095f0c8c64f44418646325c64d84bd0a8a09369528498840f2ca404693310499074605b9506828f1104039804b040e028c033801b0846023437193310fce204491586f3268a0c0ca08821f0432088c9d18761028e0fb40e8444180e6012c10380a30576019c00a801b084628344a9808d1676092c183934526a60c0c10f822927461a0c242814728fe07da103c0670212137c04e801508a20234220941728121b8c4088ca5297a5394a79854b0322081c18682ff1815081e0338015182246641034441811a027415d8067002a114444293311746333466382bb00ce0054046933108a2006c04e810909be221422083d1276e019c00a8ccf040e035c60d42078a9608ec40380c701022e1c2f88901040e21449e54441a75648d49188ccf1746333463c8cc701ae12142a58c1b0b361de215dc06708820aec25744df811a0c1a257c441013a1b1c0338015003611442858b4b0622230463d854b0fb60b1416d84af0dae40949d59130895f40ac9d5913888831b1c59d844100ce006c2578815011a0c1c18182190b4e22da257c6c7041a11041c684af00ce4e342288441110a1b1c00a801b00e60204211808d0de60c0ca0880f10d061a8c31d84df01324e44abc84eba74a16ea26fc327163a2c5c59294d515e1135654b84168993085c1119343082d12be033938d0d8e006c039847b9772113a220c0670d8e519c1dec953057702343c441d1905211ea0afc5c509c9054e17c934f0c99019e8dc839123720e3422891b9095e477c29b8441077a1c9c35c86e3103a1f8c40b88110d8e01cc03380a3009649dc93581d10576057c0a993a107f6303c28184e482f30f7c589415f877a1c9c03980670146074415d801b02f21934965821f0432) (q (ReplayFast.packedGroup 6 0x144a33dc9e70cf6299a36ec7a10d971dc43b78a648d0b0ff420180731465188635386a90bdf2a8c2938a328bd30cbc18d85a68b5f16fc2de89ee8b4f01cc51545918a4e28a22c0c8a529a515f616282db200115de0398a288abf06e41e3455390022cb229dc8010be1147e9e88ace89bf295c9e88ad089bb170c243448f8b26166c2ca87b6880310042018a1a83ff123c0ff8a95084a17bc2bb44c988461094440448f80e61372116c69f084a13220ffc07309ba07fc3468425091608b406b89dc83ff123c5408801045a27742d380731446100c2d784df0a7606ec53e859514ea157c2c08a8d0aa629e42c887a1129e241444d85e90bc607fc28f857c8b2329d429d822d13ba109c38186d08abf20042e484271222243448289490bc61e842a187030a2114ee116859089bf137c544848f150208b44ee80731446080c53884bd13164ca418589fc89bf182c30c86c70f1e109411689dd2afe035c310448f845a27743c7847b8b7211ea116c5a700e6288c201848f151a16043fe85af09be2a04116853b122622549ef453b8b96173c53e894d14e108b629d822d09be2a049c28a748a77169c213842514b6001453e81af091e2a343fe858100e6288c20185af0b961f7c26f8a810d0a218429d8a7902da26c453a85b30abd14ee0b28423084e4f4429d8a4502d626c22d3c425084e1dc42d344df8b5e123c54687fd0b0201cc5118403084a109c2e482350b36137c2f388fd120a2444a0a85a68b5f01cc5118423084a1a9435884b114e1137e2a2854b14f2156c4d8448f8d0a123c540880114ea16bc53e84df0d7b150c35dc42308a5137e2a98a7900e6288c2018b2d02da137a342c0731446108c21280df01ce262c4408a708b5f29d42a98a79091e2a042cd880100e6288c2018423084a109c00285a914b616249c781ad0fda087c25c8a7101ce1c8c1d485111362150c90444df875226c2247c48f15120c9c3fb898a891f1fdc34242038846109426f40738b5e01cc24793bb152a080c35e86bb1512149c538860b0c32108c21283fb0d461a442b4d16722da12548b942038d7a16bc039848f27762a5435d8a890ffe149c53886a70b9e27743058619084a109c0028a7d035e1dbc2cc86a30d224e6c4a7894910ba122c06386cb299e2a04101822f121a26c42c0856915191af6039848f0b5e4eec54a83e513b91aee2d78073091e4eec54a89dd07ca1aea1afc68d06bd1aee24780730b5e4eec4ee8613150208d496b82b1152a03b4212842717262a3498289b1170e23f444986bb266e29f40028a5a8d7708d45c388ff1246166c400842527d6031c35e46138d721aea2fdc6fd0f5227ba2d7c48f00e616bc2dd923507d600b430c82c325c21fd40769323049e102c0188613038e08ac9cc82ab022916be2d780730bdf108c34f957d0bbb027c22b45af884a15de53a84c98b7a121a247c6dd00e511de21280d70b86123a039c0730bf611dc26485dc88830fa422044c9995a16bc3a1873b0b5e164c1f983a302d608dc0c1840106f6149c013861308461094213923b25361e4c1cf87e30fc21f94146948b09920c1c2a080dd0bde17243da85e911fa2324418857714224d645754577865a27fc5018a0514264be42bb85228e8716bc1d089bf073e0cb44d2473b864e27aa2eec47700e617ec2d7838d13a609141f9839f13ea0cb49a48a528aaf0e24146447780e611dc2ee41758846109c2e485cd0b9e2a8c4d98a9d0aae05d229dc423084e155c29d46218d46122a2eeccad039200b400f80db0c1618643518425091511de03985fb0b5e072423b839f0ef111de1cf8815005a186421284270bba105c1f587b105861cec23b92ca8bbb1ae42058219043617748e787f90712188234cc423084e05ac0b68687949e17b69e88ac88b5f16bc4cc8cad0bda16e44b645eda47617b41fa89a08bdb00b400f81c901b648ec30586190f1e1a8c1f3882104a600b430c85ed05864a3c8d945af8b5e32b44ce466185c61e9a2d7c5af0746267a2d7c66113060ffc40585930f9e25b411a8527131e12ec2f488ff1246484c48288fd0d4e173c1908975072a25ec34c8731134224442d7877b1329198640585930f9e25b411a8527131e12ec2f489050d4e173c330832112ea0e543a1897a8cc3109c2128005132a0ed42c987770ee60e344bd880b046a17a4480893b111a10641d089690a964d54a7392bf1a7a04e432586610d0d1f3e293898f0b9e164c2128427071a25ec20083a3133e201c39887cf133a1a9c25d880511fa24343b4948b132a1dbc2e189a0900b201c88b85e312d215142ad89928f9f207c8da8619073e188464047b792da06ec4ca45fb80e61edc2fd47938f262b9c4058aea8f2720144038ae28bdf28245738ae3137a1e4c56445538aa617ba3dfc42702c2144a3dbc39f004e184c3db87bd871a0a323dbc02d27da087c12286191ca60fcc60987e523620b0c18147a98f522ba23dac4bd09822aa23d6c9d327a2278a3d5c7e1082d1ea62cb8adc8f27198c6434779863e52ca2eec02d0c321fb43c185dc8e7700c4013802d0c32184c64082c3038e0a3496582190452088c1c491e68e3f109421394928e1320541f5954b24ad1bf637e85990b362b5237ec9e70b2a279237bc9e10b362aea35ed405273505d60ba853a8bdf1ceca8e45818846109c398872f148a) (ReplayFast.packedGroup 6 0x16a49c78589035208743f587690a822dcc564420f8ffa08bc34c86850846109c2e5876f035e084c9e98911149e1cbc2f641d981c2037c2f741b18aba1aea08dc40d00e6287c1c6839f148227e413993d881cb06c40ec811b041e0dcc36581ff01ca102456d440f81be2652204c6bd0b36200411a85e7120224ec4468851071a29349ec8163257e0a741cf8a0483bb0f7494040e58d7a166c40082350bce23fc9098423084a109c00285a90a2e4e3c2c48137035208743f581dd0a820f740728a6286e706bc3b786bd0b36200411a85e711fe248c1f286610be10bd62118427148e4f4454e42d58d7a08d42f389090b92108c21391d70b4205b428f8a5483631af40ec811b0b36200411a85e711fe484c482820f0b92270c17a89b70ede06bc0d8896905aa1ce4362807303fe0f444d49231080626fc354850d12210b561f286bd100208d416a85f085eb109421380050b5226b428b83dd035a04dc0ee42d5818e1af42cd8801046a179c47f8923084a074ca0287a68363166c35e8801046a179c47f9213035e08c208dc20f084e046c16a89a28237083c213811b05aa27b208dc23b03b2200410785d90b921af42118425084e046c426885111c6240488b85e70b26145c0b084d10dfa00149c7858908de275410e87eb13be50542a0849b187a278a08dc1d9041e108c213811b27a20b5435e842313c605b49ab93ca823708ec40086bd084e06c428b85930bce240449d811b02c616fc4e941b18d7a04dc0b0818f02d6274a08dc23b1002172435e8419084e223408d81b105ea05ac3988d3d257e4f640c7875904ba0474314829d0c96017c09b803923c2145c42185931082045c43585e7194e0dcc47e86ad28290bd621389d305ab05842df851683631bb438287588237223447286bd01022eac11d93e90236063c0b584f282371af40408bab047620042e48427026e00e428b85930bce23f448482f50236050c421811703620b540d984f306e71cc469e88f10eb106c620c8425084e00142d689d512be274c0d892f327b10bd6477859300721af42128427258a0b5400285ad13aa13444e994150eb634f42d093d905ea191408e805b053a09ec0a1884910f90b560408bab0aa22b120ecc1d90b5e109421382d5035e06b456e800514dd0b5635e89c904762bbc40381d90b26179c480893b11ca214447e820f05aa04dc09c813b24e615444e4837315de201c11d89670b921af420c8ad1187a102451f852700e62ab41fe843710624f2c63380e101c60a949f74409880620c406f80e70e750b5635e823b100e164c2f3890110a20dcc0c741d993922bbc10784270a2e04dc0b089ef05aa23fc90981d908110dce211842702da05ac26f41d993de0dcc11d80c703b2076a1b9c1a9035e4e3c56e41d9818e27bc2ec85970bf6221c9c78a6f03520f640ec42d5900e08ec2e486bd084610942138b7f222e2b74443938f0b1229bc23781a9043a1fac3b483ff155a121c24485412ada12ec3b08ad113422bb40b6872f25ae123c51f420f8d7a1094381820f15de201c16a85bf06e6122406b8c211342080cab68aac86e7240449d837285ab083c57789c90e0627bc3b982d500e628fc207893f06e5103e403823b0d7a108c2128427120a2dfc56e938f0b1211bc0d4821d0fd62ab4761854102da2b421b9c8070d7a108c213837285ab201c11d86bd0846109c16a83738eb2197c39884de85ab1af449f8941120a22945bf840f110e0f54537420f85aa0dcc3b9820e8d971af417f450d8e620e344d544f38aa2292a275c423084e286c9e88a2a89a3108c213872f0e621eb2107c70309a20db410744d1900217642e486bd08461094213859b0dfa268c4f68005271e162411d89d50352087410f87eb0ed21fb41ff84b90a82277c4f1816d0e5e123c4e8807328d6251a247c6b128e5083e40086bd005a18642128427091e01cc0ff82c1041e0f94275874313461a34002823b13ca179c3b78778841f1094213820f0ed21dc43b7876b0b12299456d89e5136e0f9c3be813922ba45a48bb84d109b5123e35e823f251a2424452894686e70b5438185bf026e200435e842503760dcc2ca8adb136e08ec24783e1128e228444f893b1246121c3ac868d0fae1e8a247c1bb0b2a01cc0ff8a2f07e607ec06b830f091d0dce09b88010d7a0dcc94685e703fe08f411d83f309e625a21b9c1bb100223fc4848923114a0dcc11d894703fe0fcc1a081b90dba1a4436587a507b64d2c5354373837626dc3b787a507b60f844d681ff03720d0216ac7730a1a058416a81bb10021c0c1b9859515b626dc11d86bd0846109c79f9567158a4f445264373805a186482e83ed06e60b0c81e82c520990b560dd88010e061af4016861907b60f8403981ff05820d040dc8a65135a1dbc2ca823b209a179c16a8779966a23fa3b9c5090d75143635d850d06d21dca107c6bd041e4e5411d89a28ee720042ec8423084a109c3b9905720aa398c82d905d0b361bf44d1938f0b1208ec0d4821d043e1fac3b487ed0a8212e44f1871713bd1dce40087030bb21af43b985fb07ca268c4f2823b0ede179c47f892305c21e823b9c8010d7a108c2128427000a4e3c2c4821d0fd615043bc83dd134627b43b989e28ef3200435e8a6d135a298c3b9c72f02da08eca16474387ca0f6c4ea473b93421324556415b82b6)))) (q (q (ReplayFast.packedGroup 6 0x76c3538a9883b71e4c09c81d901ca001c211842703b612ec10881b58e5e1cc40da42118ef6172c1ff86bd121a1dd447e89e1166e170c22183f703fd083e21185dc83b713240038a9883b3001c4c8413983661dec2e583ff01ca001c35e8c3b11fa04e439781d8827304e407241d9921a1a9c3548591153104e62e585e90d7a30ec48488fd047a108c213813903b62434396854102ca218406f80e103b1076e35386a903b30bd429384ea82731af461d88fd0e62243435386a902720cbc03941398846109421387851449046e40083e1251a4b049cd40e5800e2afa018c02d003e4bf499280da800f001c0188073147604e4187899e8063076400380e5023600c4573411b8272001c08d8aab133e076c260820e8237001c09c899f02362b9c25e81db8d7a4caa09cc0070d7a084457381db027228ec039932b000e08445738139147607640394211a64a039209cc139061a07fa0edc00701ca108c2128881155612ec1168aea8273001c09c89c30bb2100c072846f15b6132455580e706822edc4f68793035e165c16a41d9800e03941ef834113d9071e46d941a836318a4a1d415b84764cf2003c00701ca15442de8427179e0392003c00702b62b3419283110b4d056e11680e4827718ac76a86492515001e00381398ac6039421385bd02b5001e072846f086e001c4db89a30e5206bc08d89bd100e165c09c813b01ca109421385bd0a2e04dc5fe895c8277108c2128881136608b425d89be82731af423789b71346009c47f9213046a165c0d78729084e25a4064824d03b5046e01880e4804f201c5bf4007886e039423786bd084e05b4394800713ca08bc013884d11fa15c423786bd0b2616d42b28ad4804f03942378437000e2794117816d0b9a222c471811b004e2a7c2938a2f080620c40d481ad14ca4f0c9e78d3b1499009e9f4872908de109c09c802715a904e63c786bd027211bc25d822d15b104e6403822f02da4cf45c786750272113431488db125a2eca08dcc3d27d20394237800712c610dc4f2816d0e5e17343c7821100622b54403811b222e2404482885103622a7c25289110de2137c2fa8137027204ea0d8c5270992103c517411b81ba108c212849d09662a7a018c729084e009e2da855d0a21001e072872902da10dc39785cd0d7a108c2128313000e06c411b802707fa2024a5181930fa60f4442688511116071c40985b5167e1f243b48783121e00c441880dd094a12e452e83d513bd00c60d78332804f08dc0b686bd094607fc1fa8815080a01cc11b872902da173428d846f0062009c01684271116046c0e3c9e70d0a26640d781d9106106c6003831301ca13440b6872f0b9a1e3c35e88090472064ca6187d312b2213442888530c52192447193e9099e2ecc496892f123e20ac129864907fa103420c9457052206c435d81c710d61ddc48786ab0aba2a8a129c80907fa1cbc2e684190d9a244435d87770c06071e2ae8964800f0c4c21b872f0b9a03943c786bd083213cc426885311c624fc9f48c3d099e01840e380fb09a20ff440487590eb60a94314864909361c344968933125e20dc415808728ae001c353886b0eee24420e3c8e327d2133c61e86bd01022eac397878f038e20243ac875b054a18a4386892f1056515c197855d1331071e11b888b0e5205b42e6851b08de00c4013802d084e01cc0ff8405102a0fd428f811b8ba216d412985170f920e343c18401038e046c29481b326bd13ce18980e50e5205b421b86bd084e143411b84f303fe147c2da857196a6145a28fc99901060e7c50444f38e521af421384f28a1b1af4072872902da109c26884f3977a093609b824c89a303949db81fe862705b421b842309a21324189845709bf1af404093ca862708ec403816d0b9a1af4426885111c624049f48c3d0aca445c5bf85710626277c24e883a89a310dc072823b100e05b435e84d1026e4cf426f896d098208b44f544df8476201c0b686bd256a2dfa268c729084e0932199c1a9036627549e793c3066634f44e9431387fa100c03989d08277019411d816d0e5e10641898b8f0cea04ec314849b25561c3224dc6292882245a237c5ab0e3d10de07283418b82109c39486d086271af42138807047650b40c7870310a2145c48085930ac908de117823712d9083e1018aea8363108c2938eb90625039635d856301ca083c0d889e706822b542d681ba868303940d889bd15ce083c4f385cb0812058457487fd0d321a1435e8425084e16fc3df85170e0612241a080d71332076411b855115921d6449f88e7042615c49f443418ede172c3fe86990d0a1094244848701ae1a344cc87a103b208dc8f6895110c207fc0d483408813108c213872f0e621a1a1f1c3ed27150dce2e685cb1589083e072820f15d216cc1b9865518410dcea058c20841f03940d889bd15ce0dcc4cc83e31466132455180e70d62083a1f1c37313321ff411786990d7a108c21284270a4e01cc55183e329a6173ca5188a3113a227c040885d1126248c2048ae30c4210dc56a80050b521624533938f0fd6505410e85410e5e2b2221bc5990d224e6a204c07307c60724212842725ae0ac40889337018e299c00285fb25b22b521b9c6990d7a108c0ec820f0c422b8c1018aa30d6228cc139c07307c64d5ca51420f8ffa08bc34c868508461094213820f15aa) (ReplayFast.packedGroup 6 0x20e0c7826303fe020c10082c502d1080612f826316da42a20ffc25f04c607740efcfd9059241fa0eec2c505b63fea041c18f004a288404181db864a28d20c7c02514420f4c1f08a1d03b628f2041c083139e06360128a2102c7035c19189768107097c0158263003a072406d84850d3e502c51e8a310b3642941629122804b06341d182910742269c0ee802504be00740b181df031e48c4041897683bf058c0ee826104c60b1414990da82c70da41d089a703ba0fd41f98a3d139e058c51341dd83fe28741ed83d9147a48dc4e740838146020c7ce418f93e228e412f8a350cc6429a0b1c1630b363afc518416382c606361cf89f082c7058c1c68a1882c707fc50e8a390ffa08bc0c681dd02d6063c0b141dd8ee206b4426884f1126484c491933703be0b5c3d341638822058c9c28a30831f28e4040808312ee093c0ff8a1d08265424518854b10b1063611781ff143a099412f8379071a04dc0c78a1903ba28c40b5885b104221440c680832a1225da0ffc26504c60f9c1e382150f560f22039c1c500e5063e2cd8235026e098c1b3818f121207fc5108f75114621740ee8739143a529451641ff846a0e8c1d08a39170e269a0c7c235114a2154a698a21071a0e8c1d08a191472269c0b5854b031d076e132826307de49f20ecc34b079d05d65948b210a8a2c9209cc63917c504be1e583c70d12381208dcc6706ba30f2073c007092e205c1bf86e30df6049431d927a81cb192c31682970cd101ce13282630f160f3a02ac59b0f4d00b665a8c1519320bfc65d4007805a001c072832500a900b6039802d0236039410784b480e7039c4ce958300e60c3c51b40e7841e03960728007063a039a08dc00701cf0e8c0ff40e5800e108c22985611401037e40b876680ab0eb40ff4031916a30a2016cb93000d007e40085e6800f00c400389e1003e00c4016800707e2170c257401f803e001c5304031803e001c5308427084a001402a8031000e1af455a859707be481202ac427084a00140728031100e015400386bd00e605d455a846714522cb406f80e7027100c601880071575015600389b500aa108c04e845680ab015400389b480ab01542ad8993074207fc19483a51405015628d8031000e1aec2b58423034a115a018c031005b007c0728007084a109c02a8a61158200143fe8ab50b961dbc0ba802d1532076c0978aba805b001c5608427084a007c5308005156a172c0978425023607648c381d902361af407280071582109c212801f14c2001455a8abb0b2a00b447e876f0b961ff402a8175121a1abc355896108320804003811b0c3a182c3958425232d07660038abb0d7a039408d8ac1084e109400f8a61000a2ad42ca802d0b961ff447e876f00aa05d448686af0d561874305872b0846127c0ec919501ca001c4b0841904031c1c3828c5483b3108c8c241bb8e0e1c14914417587fa100c2bb411b803e039400386bd084a109c001805514c22b0400287fd156a1dbc0ba8abb03762a6408d89e10b8a122406383e527b506ee29381db080628a208dc427084a001455a85950d7a12f425d8991157a035c245868d023607fc1f4923082eb001c5608003025f11ec4f08007084e109400f8a61000a2ad40d785990ede03943fe80550d7a108c09789b508ce08bc0ba8a99037609cc51441bb8806123a0bac22f08ce108c2128527096628a406e840303b100b640385e2803f007c0ba847b005905d60ba802d805a001c4f04175800e2aec10081bb02ea00b400386bd095e2ad42ca820307e607fa100c59301ca05d43fe877107fe001c35e85b10402015455d85c90406076c03981ff153228a43588911120a179c2f1823b0ab614e2101c3d7240908061b980e502ea1ff43b883ff000e1af402a8abb156a2ac40d981db1532080445189110d6228a403983d711e9080648288e71136179c2f1857f0402125429541db8d7a149c26482031452264455e8c3b0d524a220bac01f000e2b02016c007003e00b4560412f8ace1aea016c1c9000e1094213802d0b261bdc2cc8ab5271e162410a87e10be500b6003802d136a05d4119812e82eb00b40ed8175000e2a6402a80e50ffa08445148073045a1a9c1188007157a01cc07287fd0d7a24242f38abb0c260c8c4c8423187ba06b442f889903be0b2499b422d8ffa1dc41ff85810fbd08461ee8771035a0ffc21286b10fbe244c42f892303be0d7c2f241db800e149c26482031452264418d8abc83b31af42118425084e475c55d894d0f0a12c41b986a5248d06d62e7848e805b015407287fd0ee20ed41ff8007005a186416181b51452149c0398a9929a60c8c2e7889d13222434076849925ae2af20dac467045e06b49ef889710ba3b0c1188139953213244c8412f874207fa00fc5bb003d015607280070846109c0da401f803e00c621285b70062122200fc0e50272007c56a88070d7a109434f812f132a122c23b8487018e27942c981ad07b20152097c32300e60c3c5174027984e04ba00fc13901ca009c204869f0ef6172c40883b507fe1094243848b0b26170c063801f101219ec0ec8856803f109434f84870b86122c016801f03fe2edc06d40278d3e039400386bd084a076c4f080270b2e23fc909848b018e30fa0edc69f084a13720ecd2ff121904e60038abd000e2ad40038abb0f26001c09c81d90992)) (q (ReplayFast.packedGroup 6 0x12f46cc43fd8b26086c11083fd03ed10262e985d7138a3662200c7ef0fce54021fec7ef0fce04dc0f78daf266a23da0adc16d02b50fde02f806101f90fc677182c51d350f76314862d1d590f5637486eb07a73c74a688eea859f4dcc0b58271242a528a013c02721b63fc4167906a83431a5c34e8246832f006401080c1014606840cb43c5897a12fc6e643b980964d921bfc7210e26091a1bec54711bd0de60f486e486ef047c26c43738c72012495042038c6a1e64416922e82c7058c1cf820280f70d241e2407780f601da1b1c0c30d160b021afc34500650d761e7822b05f24ae21a0c2a10c5a00ec199c061020a494ca274001800200340a0432fa88610f2194c11f09b50bde35882f6800b4fe42408004836f19b42fb866a81e719440db4007800e03ca113c007044d052e003814a8637001c38d4317800e4e42189c0070b45081600382048613001c2ce41bf800e06fa180c007185d0bd6003935085e7001c39b415d800e0572174c00716650b96003879e829f001c0a742d5800e4fda159c007265909ce0038db684db001c9014265800e4922131c0071e71094e003927a849b001c8f54173800e05ca0b8c00702e100ce0038032848f001c311423f847e0b147ff423fa10e0b247f0422d845a435a11cc007081638dc90c93a2846f001c04b87dd022508c616d82dd204108b616d82dd2061084646884c6841f08d429d4201808610aa0ecc1bd03b107fe3c0950482b3158c0ac41db817632320c7c00705da0094948417d8b960d8a008c03f002105be11e817c82d320044be40f79d924742039c22f170d00ae9649338803b098c12f80f7004a00ac159907f003a01cc16e8168803b03dc0c781db003900ae132826300e649f401540f7803a03dc06b80f7003a01cc2e18ea5280503be07791c281ef07fc07b816f031e0074039869f0b861f343948a7283ff05bc0ff83d3130d07fe132826300e649f44bf81ff01ee29620ffc18f269600720c7c01d00e648dcac240f7862e009200ec01d058e0b14107401d84ca098c039927d003a00ae015823114b100ae132826300e649f401280f7061e25fa00ec073003a48d4131825f00560f6483f8073004a0c3418882dd150a05a634f912681ef48d4039402b803a0094015831113d100ae0129231061a276200ec26300e6009412f802b003a036c17480f712d60c6c4f481690d3e097c13182e5211d05a6039825f04c61a7c27c40f787b207fa039c02b003a063c11680f70402164c03980250422502c128816905664e1452f41698c1a186c351818f04be098c0b44211845a0804108816f046227642cd8a7e84630c34012422d831e076c0b78203804a0c341878986840301cc0b7802504020c3452c4201831e009413182b32246080c10091268407098c12f818f004a0acc16e907e840312140ff4073804a0c34131818f04be098411680730402063c12f8263040605a60b4907e84070bbc012407384ca098c1e381b9018e05bc4ec821100e629ec2cc8203148608540d483c90fc21da40c780250806098424285f3228e448c87a8a7f06fa0bcc4008376845b07fc0c7c21102de099413183e107ca063c2af89d8842300940b7830d1521083e012825f04c2098c83f82ef20d5082e0018f00831b39d4012416f831a0e7c0b79231004a0c2c506420384ca098413183c9078e1fac8e64201a1b641ac16890f883b7035c0ff418d862200920b7c39f02c739c401240f781b607fa012c02502c605bc9e681db01ee12f4101899a82df0804012816f04c2098c9e691fd12e2266c1cf8325130d05be0b780fb040200941308263282247f418087e5043206344fd841704be1834015861b04c6007472983f501b61a8c8d9418d804a05bca0887f1273e06341cf8a42831b058c0b7839f04be09841d283a7135e2a2c90a93c682df058c012820b065e0ed420680f704060634070823d04c2098ca0883010fe21a943f6821f04464e7c528880d07fa23d465e932b1146164c2a188cd095612a4219845f0a7e163c5658ad70e6a05bc21a420b804a0cbc132826104c650448fe83010fda0ee453440f781ee098413191fd154d058e0b180250402281c1018ae1279a265c197839f14fd080e130826323f90806012826104c647f401280f7279a080410181db133612f4553420384c2097c8614201804a4f340b18ae1065a265a0edc163004a03dc10081db132d08060b1802501ee130425f8aa083b712ec4c6418f95220f6c52c418d950a0f4c53440f781ee1b0c1844163804a50443f29295004a4f34130826323fa0c0410c802b003a4bec06d860d0c361a8c0c640558c1a186c351402580aa058c0128a2104be098c19291b30d3e28d202ac02514420154191831d124e25da041c5bf02c2146202ac025144201545188083103a076a041c02514420c8c4bb9509144d01560128a21139e063c51e880301060fec0398a2d0ede080c100868d04160152100c163031b097c13191b282c7080c0418025031a08040b1807307f5080600e802b031a036c100802514420c9418e8a3513e2204413686e0840700945108239047e08cc4d38a31048e273a0b1ca3d145a08040b18691024a28d20b1c0251442200c063818f0df2058c4e74201818e020c0c7802514421a341008a3d100606344e783fb046601cc37c8a2c84030094510869f03b5) (q (ReplayFast.packedGroup 6 0xa54044408580be02140808e96859b2bec57c854515fd0a4e74c851d0ae9098614f931e82a30544023803d1c11054673480391c2d051674c944b1cb502f60eb80b0809b01342ea85d7017a4a4c229410d8e020682070c0af2921013605e804d0baa175ca6b404d817a09c45d080e10b26043428b82ab0ac649dc026807104c208a410d8113019e0542086c0bd04e2004c07e8ba100e20aac07085630b261fd411485d30bae140462d810d0096028c07d80cf028a121c5ed847d118e183c9804145a4da120c1ee8145008a02bc1508c07263a3c620a2cead1d1e3a5c74a8431092a1b5c0a3410d8b2608a410d85d30bae139400c8113014502f6173800f0026038408680bd06de0d6462d8145052e0a4c27f82cc828b164c7478e83028a18ac214804724810b3616685070c5a4c741b081d71df50b9e1b4810c859b164c72d8e8f1d32051408f80b1808e02c2149c5d501c2164c2e983750052046428994d1021a1fbc110872906d20f2c1498efb05ce0b34796864d1db10a4ea3680491166212c14981431cca0b9c1668e770c9a397a149c639263a164c10d822103ee0ebc1498eb6875f17442e983d907ca356a0a8c1510065080e37486eb075e3a620f7c6710ce63a545ed8e8083cb1bac101415b8baa174c77a94b11edd043605e80e10b261fd41148307021a056c0f28e8f1c6607bc09b893d0a2e0ebea688e8285a30b6c72041e585b623da0adc00f002602f411487f5060e0a6c1ee80af0b26056c2438bdb28621b5c333891b116210a47478f2d05a23b620adc29b015e4eac0ad86d70cce246c45884291d1e0b1476c415b9d2e0b1476f410d9d5a0b6c1628e591dd20b749d58f86817b08a410d815b05220ab4009800f04b20db41d7805f017a04340f28f311cb218ac1e241e58026135c1b585930442086c0fa87ef0fce23dc1f581e506ca1f221f5c629078b03fca2340bd82b60ab41b6836b01c2164c28b87f504521f9c10d81150dc602f41e28365080102f62c985d50ba6175c24387cb017a185c27d80230af6115a1e2c0530baa086c11085d30c7a0d9435181f70c2e036c01484fa875f0dac07085930a2e534400980af09ae1fd43f38e2f1c2e3844314841b008e3b5437588a9115e080c435891f1c5619bc386863d0d9107962e885d31c82075407f8b13161a1654587415b86da1fcc11283550716056c07081e50ac2158c1d941f9823a3be20f2c59306d61464070415b8fce086c1b2841681c307941b6815b03ca04fc5d0827100260eac15780e082b707e40f28ba1002602bc0ad83af078a3c847118e6d0c56017c45488ab288e21044158f850e650f160ad81f903ca2e841d780e104e208942e885d5043601ec0d3836b055d0ebe00982250ba2175410d829d0756388c1b581a700f5056e0f28ba100260a6c0f2836d03f22e8413887f504520384183815b0ba21754050807a82b73a6c1f882dd02b64eac7bc423580262e841b683aa81c303842e885d304690e062e885d5070232e21d5c2711c620a747054235982a32d42cb8cb283f3079438e81f883cb1f9c3f7859303f21f140f284830d3e08a410d85d3046a371c193811316cd08d607087e70fde164c0fc87c50d3e07942eb8483046a08a42e8821b0b2e366c1d783c507550ebe11485d10436391406483ab82262da211ac229043631641938113161507e607083fd17c1079607085930fde1f9c2e885d307fa2f843e4869f03f208d462c832507ea079211ac7ef0fce164c07083fd17c21f2434f868d0ba217542e985d7081a165c11a8dbb1b3210246e3880b064a07941f58d4b07fe06b41d784a11e762f9419083ab19650ebe40585d30baa36ec207892b120a17ac2a3854517ca0ebc6e4440f8ba6175c6cc86a710161fd436c832701fa0c445b382710f1233ea206c7ef0fce164c07083fd17c21f2434f85d11b9a17441fa840c83f31fbc3f3859301c20ff45f087c90d3e17440fc83f51b9a10361928d7287fb03842e885d307fa529c62b43fd8ba2174c2cd85991b8907e634f81f90b2e10247a441f98d3e03842eb8c5918a212ec7a440e181c20da40fc43f9808a2ffa0fcc1f918b60ff402383f887fb0ff407081c907f210c4459884b02860d4c12043f981c20fcc1fc85930442086c0fc81f501ae174478c840d16d20c8c6b943fd87fa211c457840f08563cc21fec3fd0392050c207c0471e610ff62ea85d30232047c27a8f72848317542e9811909ea141a11ec6e70dd21bac92f8ef083f30d9c070415b9c960b6c74d40e18442164c10d81f707fa07e42078ec51e06500c20c859516de175c6cf80e1047a08841208bed02da487410d81f7026e1fbc2e38c1302b60f2c3ea8d4f03664de220cc7ef0442174c6e583db084a352a207c1f91e060ff420c840f0b26086c11081f70fde17441ed84270ada108c6a68bdb1861109e3f785d10442174c6ab842586ae0f2a20cc1f90b26086c11081f71c7a3d7a0fcc3fd0b26086c11081f71c7a500c2e8840d03f23c146e8879d06de3dca0fcc2210b26500c1fe840d0ba2175c6cd83fd0442164ca01840d081e086c0fc80d10ba2174c6e28b690ada0f14211848308321e643ce8f0c884708842c9821b03ee3bfc3ce836f1eb910662c987f50ba6175c241847d281e518c470440f8ba23742206c5d7081a16546cf84bd16dd10362e985d716ce) (ReplayFast.packedGroup 6 0x174411085d30bae05440448ead1cb63a3c2b7872906d20d640c5850708360a4c0a28c091d160f2c7418bdf17f630044e0927500be210c42288011ab22f1c1db8631104a038c41a81b30f42118c04280b512a102263f785d1044202240c585471cf61ca41b483591bee39941e583db1ab9048608781210a9205842e8811b0a8a26e42e98bf70bae2f744dd872f00d6013405687ef044205440448ead1cb63a3c2b7872906d20d642838293028a300c74583cb1d0649d402f8843108a1ff45e283b70c562094071883503661d5c2318085016a2502044c08902790586035804d015a14141b78f731d5a14740c3412182361fbc2e885d5044204845f7818b030a0d9c1ab836f02c23c3c1e58c5f07b2354a0c2c7ef0ba217541108e7b0e520da41ac8de31cca0f2c1ed8d528243152c08d806b009a02b40908151030a3ab42b783591d32051474181c71085061602680ad0fde1f9c2ea821b044204f42b7872906d20d645fa83cb178606141eb84171799061677d8f051cca18e4956413d9e6239ec28a863924ea53440fc41218fde1754110836706ae0dbc0b08f0f07962e341ec8bc28237089410d956e821f06140cd818506ae0d9c09b813d00c601ac2e885d500f6058408781d31d063a3c7458121007a22249198635115222bc3a98751022e236c48f833b0a42506ca3d811b0a8a2e42087c03b002602bc3a9810e830b06143818063044a17442ea821b034e0b9a0c2c04d015a141403581850452396c747818b158d08a60c2804d015a1414114818b048108a6114824184c239a2114c637023a0a7ca0e4185a9a213340358e8304c20f4a09ec06b0baa174c2fc86e704061bac37481850482062c09e822909f6046493a83d484530614120818b0076397400982a324a9018e1148062848317542e98ab6830b0134056850506ae3bc2031c06b00c6316c1b781851d59018e1d383a9031601ac3f387f300261d9c031872307562e72114c7e70fe61c0c3b341d3809a02b474c85051cb506161308f30827b00eca00408980262e840448e60821f0a8c9a3406b86da043c14884d7054e003c09e80130c56011c057818522660a44717806b1c5e18ac05286eb253a11140c18b010e9649947114185821e135c153800f027a004c3158047015e0dac1948e2f030a145471184cd0ea63b440524185827a043c009862b054e003c14884d7008e02bc194804d015a13f4710806b8dd2047c3158047015e0ca4217806b24ea111445488b311b6212c1bb91e1045e1f4a09ec10f002602bc153800f09ae0a441b5804d015a1fd43f7822102a2385c1fb836506aa3bac1e5811d027a11fc78b8141116e3b620a0c41f04b202cc388413d9df60b84796410f86da06140a0810f08ba0dac1b2804d015a04f427e83c51e6106160a0810f0026013405687f50fde1f9c2eb836506da3cb477d8e170f8e3cc43cd84810db63c6478b86cf199e0a746dc41418026135c087814106ca0db43f387ef0f8e061402680ad08ba13f40e9862b008e150c057842f115620ac114811f1c423c1c7b74229802618ac26b80470fce0db41b2842f115e247c459884b1152045c063841b009a02b43fa814309021b6c1148f0d1ede1ba4a3d833b06aa3bd2114c8ad124208a47a68f051ebe19c43cd8936845322cc4258143115e247c45488db015e174437489f7089a0ebc77f8f0304ae19c43678adf10d5074e3158047009a02b47178f871ee63c3c736811f116622b44258921028612047b38f5d0d9e19c41f28692830b013405685d10ba617140e48355048202c20a0c10f02820dac1b68365027b013405687ef0fce174410d82210ba604f20a0c0130836043c22e80af009a02b428484fd0282381c72c8e551c8e39b437488a911e638e45ed848a82830134056845d09fa142426b80470836043c0098185115205045ed81d307ee08a47738f6f023e029a114c013021e106c22e804d015a142427e81851152074c455882b015e3c1a0e9c0af1c5e38847158e0f0dd223ca0c2ce6d085a38aa0a0c4d70026043c22e804d015a142427e8365008e0f741fb8e6d115222cc425814103a6050c08f82eb1edd050646d88b50c56011c0578dff1e1a3bfc7878f05290e02a433886e9023e11c48f0844d06ee134c22281410ffa1e4411781cb04b21c5c07e410f88ba135c009836b009a02b42e3868d08fe0d94936815111ee043c20d862b0452142427e83dd07ee39b445488b3116a236c42582df1bfe3bfc7878f0501521ba408f847123c211341bb94c7088a20943fe876f045e072c9cd81850e5e180412c894f1292243423580fd094a084a1eece131c423b2c91f8ed484530dac26b836524da0134056810f083623dc0a8821b044207cc31e85d308fe004c2e885c526ee09bc45488b306aa4f3c00c884b04821b4c326822907ee384c70881d3120d08a641280a704ba3b3a087c21b044207cc2eb804d015a11fc009822911ee3bec70b8f1703a6043c78c810116062c2414ec29d092a10e21e2cefb1cd2390479689c71e390ebe77d92331e1d0dd670b92331c5d0d8620d841d1e250ca614d9132814b17542e98e1129623882035c06b04b2047c057841d0ba6175c76a813b1152448433788db104a0ca4052846508fa3872173c51500f5061e7988e2f27fa061a044d1f9011104fe02680ad0a1204fa044c03b00be))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac0ad4069809a02b43a5926509fa391c77082d71edd003e000845f008a011c0099377115e247c459884b1152236c315806301020222000c06b008a011c0099377115620ac457891f1166212c45488db0c5602bc0318081009a02b403480011eb21b3c332874b001e2e847ae87531ea2069493284fd1e9a022608f86e923c211345d992ad06ee08bc97a816d25c9003e009829b010900063fa87e700d21b6c022804700264ddc4568921115620ac459884b0c5602bc04281370836018c02680ad0ba2175404480b10cca000407e8259052e3aa474881ef0d2611440dd8e9b1d5a26042b78144800301a404480b100d60114023801326ee22ac46888b3109622a441380af010a0a440318797092a003c21e84c700e2000424580fb03064ada058c06b008a011c0099377115620ac4548827015e021436786631d52039407e8ba1092a3e1c21e8445001617fc239408980d60114023801326ee22ac46888b3109622a441380af010a018c36b829b01fa003c24a843d098e000407d818324d501a6042829100c6022428580df0026021414d8dfb00d60114023801326ee22ac46888af123e22a445a88270c5602bc04280fd17421254756843d0406002c006806900ca527c222870d08d202c4331855309850226042829101123a5406fc01300d601140239377115620ac4854085808a011c042937700250216455882b00d6011400980af0c5646f2035c08500d63d8205ac0450c563b5445988af1096247c054406b808a013405680b50e96158406f8f5f0ade1414a688f6700d639ba06fc06301be04fc7b340df816a1d2c02286e9088a48cc26b80491d2d02d60228063002618ac2288f371c060214040804d015a17442ea85c7033a39bc02380df030615ac28484fd085e3d9c7af88a9116622bc374811f104e236c425891f09b211340a18bb30a4a06bc1178193109a23bc41892f500ca128448b40a9808a011c09b804d015a17442e984cd23c22ecc28a8754810b11b479b801301fa018c0428e97055a0052042c2d3008b01340568045090a390404280a905b63a3a054c0450113142c031408580c602141568e8e810b01340568045090a0b42022cf19008a3cc41ea80851e42018c22883611e26022478b8f2d0c5e19c424a87f50fce175c00986db015e1b3c5528867065e20bc005846a8113013405480ac810b011479883d5011202140c180130c521d4c38588d30a9d021604480450a861f9c2e885d50fe6175c0428da317ba15243b38db2810b3c640448085008a3cc41ea8063009a02b43f385d10ba602d421c8f1304b2513432188fb002618a43a98ae50e1637b4496892f10d620ac23080e11e2e1b3c23f8f2c816b013405684951e2e02a65ed847f014a3b6479682d71c81022602285430fce1fcc3b380451e620f542ea85d7002618a43a9870b125e20ac070808901520df45ef40a989763c62044c0451e6218a43a983d50e1624bc41580e10d8e018c2e885d7013a2d8c78c4085808a150c79883d500c61f9c2e885d50fe6004c3b386290ea601ec385892f013a02844158b6507020cb4070404580c604fc790836d1d1e0134056836f1cd201142b78f1d023e004c5d080af0c5a0a5c1fc8269283a21b42a4835911b6506c775406b847a1112031c06b010a3a3c03580851c16018c044874b0ec63ab41018bf88113022403580851c66382c031801301c6396c20d80371bf6013405685d10baa0fdc315810f030606242b5850909fa10bc7568e99115222cc4578203023e22d446d884b123e11141bb84db0e1a050c053874f035e1dbc7408bdb1d2a02a4412860104b211ac38b8574810b046c05a80890236390478c8101002618b4042411b81120b6c70340898112387c044806b00263c644988e96821f01340568e8f0c564ab474c856f29a23ab45638e8281c701342b980ac81bf013405692ad1ebe15bca688f67158e3bba05ac9310025029602684810159022602680ad00d617542eb801308ae10cc94980fd1846121431980a5263e0222052c0af00d6382c8ba8e8e811302bc02680ad1c2e0a8c730886f10563cd42428f2c810b01ac70b8e8f07ee2ea2031c0631e42388c0358e9b08aa10cc15a8295263d018e03180891c5e0214052806b1c161d2c0098235015e4d1c0248e16814b08942e885d50436232c03d4089810a01ac70582250ba2175410d87f30e06022470481a7008a01ec1a480df068602d437586e9014902d60358e0b0c6e1c2c49a8875064209a2044c703010a013405685051c421ba4044806b1c16385c02483748113013405685051c421ba40358e0b0ba217542e9834902aa17143c783731c2d02160358e0b009a02b404286371c2e01249f188a9115e045c48f80890a0a38843748bb306ce0d5c7098e1107b61f02044c06b1c161c0c70b804927c622bc48f88a9022e22cc6fc8e090a2a133405286eb158e0dd40be88c2810b01340568e2f0a1e382470b815100d6382c02680ad1c5e15bc710811f27c622a445981171096050c02680ad0ade38841b483591c2638441ec86f50675018e031810f010a01ac11285d10baa086c03d81a7074a0dbc1c08ead0546004a042c10f00d60484042836706de3c3c16c8eac810b018c08d87ef0baa08840428bf3031639ec394836906b237a473283cb07b63552042c063023601ac02680ad0fde) (ReplayFast.packedGroup 6 0x3f4852418781ce4264073909f214e04f49d5907f2456507c36381bb1f3a0abc22b8659284a0e741cd808d0eda1b8c3fd81870c56106c082941f0d8e48ac14880e7275641fc12d8e85003a19e44a194470342121445488ab00ba016c37390a5116a23444358eaf0996191c322823b086906ee14882ab20d60bbc0d1c8ed213104f6a6c813d03174cc409fc3a3011904f6a6c80e71fb20b2483f8683057e4dec06080bf24561b1c07382c920fe0d8c853909f020604f409f82af284a3cf4a4c413f85220aac83588d5213104f6073909f213a426c2598495169a0c3459841398c5647c207ecb250b362c0a075d43b0cce0c3c92940e783160b7416c80e7072a03ac07e82af284a04e49d58fc522e645fc1a0916682730b1416c8279224a3ecc1a0911c81fb03ac0c580e7075a023420282dd05b20074025809f0556024409c8363275602ec372813d057a00cc220824505ea12c409580fc82730b1416c8279224a436c32581a3172903ae0c580e7072a0b6c16c9015203203ac1578f8f284a0d0480840eb85563fc4325819b1729039e0c5840505ba0b6407381c3038e03ec32e8725049e48c405b8bc1009a03ac09c93ab291e3f148b9917f27ce43e401d862d0c96017c929813e82730b1416c8fb303761c9c86d81392235071e0e1923b058a0b6459d812526924d2c99893ab042a1fb413c91251f660f3434f82a1020a2c645958b15164a05a458141c385ba0b6400a81ab021648c408484170fca12dc0dd8363275605dc8b6917322ce0e1424a91af195506ee16e82c505b2449c13c9125223a120c36b82a1223e06ce24a8caa8357012c59d93492696092c91e40e7880a0b6c16e82d9003a077480d901520324dec01080bf032e046c59d8f8f26924cc41a08217011a1adc35a901101ce113a0cbc24f0225062e16e82c505b2062c0cb81ab055e06ec39281b3224e3f148b9917f01760d0415e9167025e07061c1942483670abc16282d9036506ee0cb818b03560abc16282d9283e04940d9d3ab04f244947d98341223a06be1c7942483570b1416c922b282e03ec3638125275609e48928fb3054218b401d8341223a1c9c86d805f0c9650d20cbc18b058a0b640cb8291013e0aaca0f86c7024a4eac89290db0c5a192c33381a3923622c4a36911a832f0b1416c922b282e00540928eb92756120c13c9125223a447c150819683170b6c16e82d903ba406c80a901926f61a0c01080c1057e062c0888f8f2456507c1a082af02ce404437194250fc252620c5c2d905b6077431682a10dae062c91582ab1fe2192c333819b923622c40cd419d8492044a0cdd46d201d05de025807102ed06660cc81a30099065e24a818883170b6c16e8363013e505c00a854d0312062c9d585688317404c8088495202906261958c9682ef381405d860f02ee0af20c3c483213900c6315944f092a00c448a4185a63e446a0bec62b092a46ec2174167803a1fb403782532a26059a0bbc01d00660a3c0de834b025d05b617a804c82c330441868c0a82b74bb4ab04157880e0d1405b803282ab0c242c44153863a0c2c6734151814a00ca0a7c1c1037a00ca0a4c1770269039e2ac80e6828b05240ab818e82870924076804c827f46bc33340a780f201d4026409586aa452c1b691830dd60a4402780a301020dac83091610c6a11140238137158e1d2c217822f115222bc4138117123e15e4386837b0ffa0ecc9dd828721f2005414d827504ee459c4ac843e80cb18d402186eb083a04742188ac7026e22a4457822f2466072c08b891f0af20cec386816b0ee21ff43d380951246029c0328862827b458400a8291055a04f48549471123504f6854917f027e459c228917b22e604f48c18753235e06da09ed161027a45fa09fd17f0c5a2624a2b413d86da370c8544137920e48fc735412d8d6e470c8e394fe805f10141c48387005e030402641238f1a2e9a000c00106b901de0008076824300049b2411f80020ee2079c00101e5046e0008196821f000411c41018002054a07ec00103a103de000828a81cb0004103402f800200ba071c00103550386000858681bf00040e140b7800202da05ac00118dd02c6000873c815f00046ce40ad80023b32054c00104d90296000812c811300048ee408580024972035c0011db501a600080f680c70004091406180021fe2026c00104550116121814e8027125403088d9098d00060348013000201140358049015e301a000c045000218ac0094001814a0004035804500c60134056801318b6135c05785051d2a10a445488af104e22d448f808501fa2e8424a8ead0876003c38582930e96067474d4085808a01ac009800109ae10a4457891f1152209c0e980a51d2a316c03187971d22114474d836f1d5a1ba473e4069800237c2007c5ff0bfa11ac005843c800302140228047009a02b4009862b26ee22cc457884b123e000422f8bdb08fe0294044829701621c0c00780a900d102c605880b505ae3e1c1b68ea8816b38cc1b68e58816318541b68e8081130004052804d015a11fc22f8ba101123e1c72c82d70c2902260098ba10002029402680ad08fe2f6c00780b500d302243a98f791dc60b5c725400f8a860004052804d015a11fc5ed8063001e02240d2806881130134056800108fe01ac022804700264ddc455882b0c5602bc33284450d9e)) (q (ReplayFast.packedGroup 6 0x2240f380790151009e01382d905ba45fc6e1916080774dcc5a24027801201b435c86e30fc2009c0c387610076473c10f83cb0906086405d92870d8e1a0c16c82ed0d3a12140cd92e903ba0abc02490eb22be3ef4316943a80930124a3688b31072077c7e190f722e2041402f808683bf0624321864b2a2a3eb487790f521da43c4082856d1645077600e804b2746074e0e98316807701b400486b90dc61f8401381870ec21b1c34182d90d3a121424191c7033603dc01d931f22bd00ee974801d0c5a4c7c8ab8fbd22ba455401d81050666454c32c929308ba091c2a8852d22b21a042b6872516cd03de17c80bb0ec21a0c205801d009601c401981bd07960d3c095824702020a0408580db01ee028a0cdc2d905220c7c15081dd22be45c48b5801528da45944558495042105de00e817682c31b5c476406d801201b4076801d02c21bcc183806f011a09943878bbb03350586013800900da0b640cd81df013e0a443b0848509064c7c22b845d22ba4ba48e3915722aa457c94986d70aa214b40b0915883bf009c0cd800900da0b6405d876101da07049078725022a090c0ee81df24ae03541318c1683bf4844241845708ba471c94985430aa200b20eec2a1053e3f0a0e0c0bb0ec20bec076840b003a012c0858237037a04040b9812b28de495c5dc419b80da0b6c16c90190222027c31682a1202a044400a90110336513a0bbc6f3060e1a8404682650e1e2eea098c517181902d63d980b480db061c013876105b20024176806d22be455c150862d0dae04c422b845d1f7a0414a1d90eb090a120c8ae92e9238e45545bd92930ada14b48ac4131830e009c16c806d22ae457c31682a100120bb409890eb0c962e5448a891d108221d48e08268826302ec3b093a30372102c03882ab02ed01b616c806d026227cc98f413180da33f4098845680db061c01380bb0ec200249d181b9038233f403641d3824e07da036d3a30816254c03681768383061c013876101764e8c0dc8009081601c467e8177a746254c122817683670aac00a418785b20b6c8078dc320310616324818882ef00749d1811f056620a20b3d2e11e8e055e037808d027b54fc32980e786362eea013c2d9058a449415081848027017c01e8087106620e442088b304f617dc4a14009827a039c01391d9024a49fc0b3872500120b1c170908f1f52434c862836301760af415290bd025e004c1579417246a333c06b91ac802703ec0e083572172410401c8012801304f40b387250cba039c013812523b2007474390a900120b2c83f80bb057a04bc0e082af282e093c06a807702ad059e073802724fe0494a0f8b3b055e0eb41ca808d284a002416382e1211e3ea486290b906c6041485e84b128a9002601380e7214e3e74854909f213604141658b4920fe00240b3413d827a039c01391d9024a49fc0c3809f0216005420b87e5098a074c16382e1211e431485c836302ee42f41c281b283a70054073802724fe04948ec90a9213e0b2c83f836302ee06ec0668caa830f039c013813d030e476209ec027024a0106a0f809f282d00c617788ec804f00c401393ab0082039c13c8725027a093c9189235082e2ee43f0881b090612142c7845d08ae48342a8852d1856072c163908d211642440e8c6d70f3a37520e5d0a7213a429485081c38dae05862b68dc6827b00c409e81c3004e4eac0738161058e42340188f9b054a010434f80d7194a0f848cc4161806204f40e180e7214e00c47ce82a5004e0104073869f01ae12146528161281642942cd94bc838700c40d7d417027b0abc031c1af08ad00c601393ab0082039c00e809f0216023c0848097002a09e40e18405246248d45dc80d7090a033c2419301027a00cc0318031058e4234845906920661b5c0eb829b183500c6853907f213a426c066803083874eac07394172486120c0a981bb058e420c24a90848377427424a909a831318ac8f1402781ce03f40208027022103a60ef82c705be3f5a013c09f002a06ec1279231246a105c5dc87e10fca4c040cb8ea5098a03a49bd823f004e0f3436b829b192632ac66783db031106ee04f801501ce505c75c815303120b1c16f8fd71fc23f741b181ab892a3f7a0c4c0e7213e3f6484d82c9092a41fc0b3c3632139054e0a98188827b4264163908081fb429c16f8fe881d7017c32582a5007a18ac0754041827a03f416380e702ce01049d5908d1f36421c152810503560abc59d934b0d3e46920d5c1ab072a070a0d5c72708ad01060b3813d00820abc0c58b3a808303f416f82c701ce3fa40b38f8b054a04f4020931882cf04f407e80e702ce061e1cf81aa82cf101416f82c71fae4dec05f839f023504f69158291283e03f416f82c701ce007409e82af00824eac84082c72756421c7cd8105211a48ac157862b08ae1964a12837b070641f49158291283e250ca2381a111520034373946480833fa47eb8fe11f164dec341802101820afc0b386e30fc20f2c1c1835706b250940208fed1fba18a4199413da45603f416380e70556061c9d5908d20d24204325941f0d8e48ac148813c830f48ac155941f0d8e0a4407e82df01ce3fa47ea85e11fb504f63158e7281fb039c853813d275641fc0c3909f0dae03f41ca81bb038f0abc0e1d42508ad03f691d80e7167606ac9a58f9d0d3e121415281051656) (q (ReplayFast.packedGroup 6 0x2ac3128107021e42dc85590b103a242ca087c10f128622cc441811b064a04e66bc83e51885046e8ff829106620f841ef8c68821f3e9c7d08f9f1f46070c7d241078396427a054c483238e1c9432e80cf01aa115c22e807d252600cc29683450269016e013904105c240d2024c0050236009c08782e11f520024205800d058e423c17c805b0dca01248208039218a3ea408290d324fe18cc22e82a50666150c08380a8821f016c08d800d004e42a4165907f0dca009c0028f9d0012102c006811b21520b2c83f82f9009240d401c909f0daa041484c810f245d016e08d8005001a009c00482ed01b204e41708fa900b642d209ecb0707ca2d6a02dc2e1218a0414869927f054a39b458888b307be016a09ccf9d213e426485481050c62250c36a810f915623442638493021d04c6296813082571b5c0828b568237003400480050906471c22b845d25261544abc839f1819043e84f8f9d020a429c22b845d0dae4a4c083c55116d503de7ce909d214a4284082856d16cd022600e806f011a19f409e4005801a00240028089024a4a1c02591fd239e086410f86e50d7238dc3b0848503ba46c4371408981124b5c08581250d7238dc025830108161d8408081bd0256039e9d783ca81134bb409286b91c6e012c18093a3090a1b8c3f080f7001f041c9654005801a012c004801d000a4d140448009000a003c170802705da039c83c810f052242d4869927f11d9043e0068009268a4e8c205895327da091410f83a1023d039e004800d000a4d1402593a3090a05dc10c814d031d017600e908f060601bc046867d0d82039a002c00f05c2003402580270012102c00e807100ba03b4085809f002a4eb408780bb038200cc86290b9014a001485e849524fe32ac18e93bb1ad1043e004805d001e0b84163800d004e007484792e102f6055a073c0e72a7d0176038800d0096002400e805d0dca0be417d810e80bb003c17082c7001a012c013805d211d03a60238188801f03a4092800e811303b4085808f033e0c1c01981bd0fda0222007c027001e41ac07490a9213e002417690a70daa0a6c0d1400f804e429c006804b003a009c07490a9059641fc05d80710066002417c909f0daa102c313811b01f6042c04f80a5002a42849d6909b08421924002909d037619c455284c7119e209c45a800f10d5001605d868b249e001423e411b801a007401380e921520b2c83f80bb00e2002417d82f92746043e155804b12a6028c122810e81d3009c0068009214e012c205801d019a03a435c8e370dc60c043f0811b25ae042c04f80f7020218140b9946e82371ae471b804b06024e8c242869d01ee231c083c2190299033684f86d705da03340d1906a81d30074074817b013e07040b340e980960176155807112a6028c94c839717720a3202dc88306610036013800d001203b408982430222065c04f805b0d721b7c371928717261f8402e8fd901d203f68cc83df07c2307a074c027001a044400a8fdd1fc23f6400493ad01da044c12482431d4a065c074831d07660e0c1e5924f03562cf202ec00900b61ae437187e1001a2e4c94386c70222027c00a802701fa03b408982491d4a065c07d80e905be427c84c862b1d8e22ac46883b3098e0e0c0dd83cb249d016e004800d0222027c00a93ad011e025c01380fd01da044c1218ea5032e03a402d8fd91fc23f7436b91ff00ba0f7c18e8c1a80bb3f6400e8d69189612541ec8fdf1a8a030c1af925680b7009c07e82df2132009c0068111013e005416f909b0c92427c36b8009275a023c04b80ed032e03a48ec801d02720c746b481bb01860c64927847f00664fe42738d748023102c02d400d804e004416f8fe100ba3e2c7f486d708ae00347ed80eb1fa90036013801105be3f8402e8f8b020a3fa415286d723b200747ed800d092602d2065c255009902d60a38e6c815309c45938b7504fa50645a2400da526146c32c8f8b1fd211742a8852d1fc62dac31581a11cda511c37388a9001a236c26c405d804e004416f805d1fba3fa47f0800905da3f6c31580a91faa006c3278877289d02a6038802701d2002417d801105be3fa402e8fdd0c924eb47f086d723b218ac22980b501521b7c37193310fc2205c065944f122a246c41388b102fa3f7c0618319249e11fc0e293f903120f2c01a82630dfe04cc12640cb863a0c7c5ad83db07ca06941d98b472a7a2c1a05ac62b003a0a4404d944f122a246c41388b102fa3f7c0618319249e11fc01981c50f164fe41e584ed09ce13da054c6d712a648ec08386d700220b7c01391d9063e2d8424a81a51fbe49dc23f8fcd03f63f9c0eb88bc80bb009c00882df001200541488fe91fc21b5c1768fdb036623b47ea405b8c76052c05a86a28023009c008906b019a3f64853864b213e1b5c09c90988023009c0048fd9002242647ce90a705da3a24742800b213d00de1989373036d002e315803701fe0a9436b8ec70116511c45988ab0016017402d883d110620ac46880cb066206dc26582330a96272c90288a3039e084a008c0272132009c85380e923b200247ec909f0c560be420586d702063b1c45988ab109620f441588d1098e0044a2b81b321350046249810300e2007414880150376046c18c924f08fe07143c590a50b1a0c4c008903481130ba41e5406d81d60c9c5f840498176) (ReplayFast.packedGroup 6 0xd4018cfbf1f663f0c36b8030806b004ca2382ef0c6a44a2011d0eb1f5a169487b401186aa0dac1728c2d089d00361e38023064a1e52005c00d0016004401a8b3b269648aa01ac0c300a20014008800b039200341b5836d06aa07ec01f8035269616fcabc403fa4d60e44941403580ba00d4171906122c2460c8a5803f026d017617082df1f2240848188fd301164032028c0050022002c061800d00a205fc00c850b003a039402e895281cb4b2c3268c170fa20a140d040898fc20f2a032c10301fe3efa028c01d043e08640ae81f28017030c00680050022002c59d922b00a2282c1a8808900420a22028c17f002e0142005c011018600340058cad00ca22f2056c63d01550196002805d1416019443d8815082e085440a836d06aa0e349e787c70d120b0c00c802104de18141464065815a00141b5836d06aa0e8c1c6820d23720394171906122c23c2478591832296459c0ea806481cb406480d900f1fa2407480590110d1e106c382825d027502b6002836b05c20b7c1f2902f20423f4c43d862b008e4a641c6926b23723e4481182a5295639b202ec17f002e00641aa83a3071a02341468bb9102a1c2420b864d0bbd002e008800d12a6002c09240359f1e403c01e80ac801700141b58011001a254c35c80c304e238d40bf850b002e006401a836d06aa03f402e80ad01ca03f460b837b050a0e4c1c886b90d8e0bb400e81a108ae117437186e70fc22074380852d00564a4c2b5864d092613f41da800a81cb0c8c18f80c91821002e072820122be45747de800b054a075458140e5915222ac08b88d1066e131c8a2400b8416417c82c8e630016414a056d0191f1e403c7e8901d20162b1c3758e6d030648cc454874b022e0ecc1bd857880bb254c16382df00ba0394056864d1f9e40247fe8ff92006041e0eb813681fb195c2ab40f7820a405202dc05b06460c3c67a83e51849016e02d813c819b115c22e85590055030e006800500a6004490d86050c0e01bc06192ed06aa2cec4a9838d08820a344748718818701bc06d92ed1c6e2cea007c00f064a2492007caf5064e2f4a006c00d000a0044ab087270c0a4c0422b400d801e0014006800502223a9402782a900e20054ab0817f275a181c50580b5803a122c24880c3249e11f42c293e10065022e01e8136801b003402980ed06d60a9c1b695610c0a1894303806f06aa4e6471b92e111d2022c10a8725037a08da045c3b501da03ec1388e35003a01341e5925702161e2c22b845d00fa46e4019837b0232052429683bd252613f4249808b016a3e5c7e38fbb1f7a3f0402381e4816b049405a85db22c6457c8ae82a528b502d64a188a9022e0cd48a491451f2602d2045d1731f8a45fc8b091af0169003631e800d24d902261538051871a0a1a011c0510622008a028c0511895008e66f83d91849003e002800f024a008c0449283071a0102044c0050046115c153872680a30f941ec8d9324a23512011c00f024a0b7c17082c7000a03b40119029200e40bc0cb81131d4a044436b824305524a0c8ff93c32495008e07682711c6a001400e805300460aa4941810b2ac2181c0378e3706024b840b988e9037a0132013c3a70119008e22b845d0cb2008c970802b0ab20232011c4572422499c392800f024a001400891b92ac2181c47493c301fa0c848ff4011854e0012007c0050c7a0a9cab0400d813e1c94088801d02f60a042418247019e471c340845708ba0b0c9498559103100260118300800b003c028800f000a002400891fd055e308c0068761239e08649a4821f0d72009c36f86e30fc20f2c04480fd003a121406c81d281130334853404980920c8c18f8c9f1946151464d4049862a05d418e8a9a801f003c024405d81fa0c7418f813c80930494008400f80120044002800d004e003c84f8483238e1214976801d08ae117432c9293034214b42a8804902aa03da007c0090022003424191c7090a1a7c34b86b91c6e001400e845708ba4cc432c807d252606842a8804900ba036401987d10586003a02ec1390646016e1f0817880934b5c39286810ec10046008804900a30014013800905da01441708f9d213241ac02f829924f20bc2028d0b51f5241e414c8013020a4312024c011000a009c00482ed00923e7484c906b213e041414c8012809300342428009002200dc3468005004e0b1c02e8177043e086417e804903ee0abc4a988bd09aa0f9440a887a809305dc01b9345003a0574028403781da05da008c011009203ec002802724fe115c22e8633006e016c0448f9d213e4264853803d12860a9405a81891152124c2fe88db2526146c296837721410226008800d0092033c00e80d5000a115c03e8033023218cc013927f0012484439280d701f60b8404490c51f5242d48698133007a250c15280b52192062445484930bfa236c46e9292806f003402480cf003a0354002845700fa00cc0088633004e49fc00492110e4a035c07d827105da04a409380891f3a426485390a12126250c15288a9116622ac0458117110620ac01b8338811318cc002802700120bb41708fa9216a434c4a182a51166220c08d833124ae1e52008c0490012001490880ed001a035c39280cf01aa03ec01382ed003a05ec0448483090a231c8e3876125d2115c22e80a90cb201f49498011006614b42a8812724ae)))) (q (q (ReplayFast.packedGroup 6 0x16c00681eb02d900de10f8223031e30b4910403588ba0e9c0468013000a0e9400e82af04fa0a0420588c7006a00dc00680398aba3032006c255001900de30480ab09120fbc927400d88ba115c01b87af0f720034030403790463acc1e083c3009a018402d8748806b0fb40ca401da612004e1cf82af0502004c00e80cd011a0abc1408013006e00141b48367003a231c2428034803b0a0401b82fb003900de176802508160014076817b044e1a8c3bf84830f72115c22e91c72526156404686ee80270abc140800500de004c00e806f118e0014242863b06ce00d622b845d0262488200ece37000a193417c83c10039008e3ae876500c1007620583ed074a120c22b845d238e4a4c2aa85330195004e71b92e10c9a0bb4012836701510046205817102850036298874880170314a9f4005803a004c002800d0046002c5058039009e09bc303806f057e0b041a880c11676093c1aa8089082d002e00e8013000a0034005817f0a1600640084023a82e056c915401d800a002c0068013003a102c01180350072013c137806f060e087c10c83a1024100d61aa83a3011a0c1c18184d5043e022445b4023800a002c0068013003a254c8fe91cf0d72087c05f8023009e142c180826f23ee181c3f093e11901008e005800d000a004c00e895323fa473c05f821f0d7200e4326835501cd007600e80ed060e01bc132826f0032013c9918b770d01004e006800b000a014c90d801300464bb459d4023801a001493680532436181c00580131c0a01dc31f8125013a023c0858f57008248ec20b92350fc20dac1aa83c9004601649b4803501ae00c201ac0050536025416591248063324c63c8c1b198e05a46674023858e0b848a090e320a244b488c913d008e04dc14d86d707b2324a009c06f0c0e00749a28307062e0c0c16180ed068a1b94976844112a500469bd8036801b0014156800d03920dac1b68355006a0044005805f004601b2008c00b074e023401a8303074a00141aa836d06d60e7c13582ad001a0724148801d00a2507c4b7876d0d8e0494008821d043e06e417a807f0892112c999803d034200c4371806d05de1f8c3f0805d00261c041918105099a021a008c00b001a072400282ad06d60db41aa806500da0144241839f074e023401a8303283e1b1c1d2876d12de0a4499980d1090a11740fb85030432470c01880110ad6145c26682ef00ba004c1918105010f33bc2918cea80db3eb487590e7208a022c87d4011855a115c2248447002100c601890da80cb002c1d3808d006a0c0c0028355025e0e7c028941f06da0dac15682910079016e22b853308b900f6363869f007a0c8c1878cdf07b633d2028c0d70019004615684570022117201fc52f0e9100d61d3808d074a00141aa836b073e09ac156800d001600d401f805b283e0144092405b96ee3f2a01fc01d060e0c5c10c93c4806b02ec01f803503720af201fc01d060e0c5c10f8219044604d40fb85b90b7e115c22e852d0ad500de02f805b004700dc03282c9224a008c88d4039801600fc036803900ca0b8c8bf802322c101de00580ad00b2021c03b8023224a0b2c8bf400d873e0032056c2c705c2438c89e8fb9004644b2043cfc505963eca03bd11b05964582036cfc505c63e3a032d0190046403a02fc2c705be3fbc8028f8d00463ff202ecfc31f7a05847df40138026457c8b191570c521b5ca1d403f85c20b7c7c8902f1fee4084011c06d062203aa006c023024a002c0118005001a507c13583a7011a0c0c372941f00160e9c046830701ea0c0c05f8223043e4e3400282ad04d6115c22e80110c1e02d2006c3a7011a0014156835506da008c148800b0f121c9401f800d1eae002c02c91af00ba3ecc89280eb2235017616582ef22fe3f140d8918280b3436c16590f8807f00d498440399fe20b8c87c4035817604bc15e4031a092449488d864b01d1008e01a800504d60a4400583a706d60db41aa82ad011a00fc02880230e4a00c402c805b0d8e00e202cc0b901b5008e002800b006a0d541d3808d007e0144156836d074a0dac1c7826b0522008c01886c70dc61fa440e82550016115c22e807700b2016c01cc0370072019407b403980720b241778013201d016e86d82c91fe1016606d8029016e14cc0c040318d3e016a011c005001600d41aa83a7011a00fc02882ad0222120c2a68059055a044432e80fb06aa0db41b58291019e008c22b803108b9016601a83a7011a0014156811101f6002c1aa803f00a20db41b586c7052200f61638485007a00e47d88f951f6e3ed408e80bc8073017c02c8039010e20e4459891d00ba44fc218912a80bb192c07586670c5244ba02cd04f01d6412a01ed0dd1f56410c87290d921c200f40834051a6f622dc06080e6807f47f48e788b7043e039a01ac00b000a0e9c1aa808d006a507c1838303043e22dc92b80ac806b00d498440379f660b247c74035874e0234002826b001600d4a0f86e5060500d6002848306aa002c01b93ab055a1c9400682ad08ba115c1d3808d01de197401b93ab01f60d541b6836b0522033c011803185ca004408c8643007e0964018911b1f7a414c8aa82ef00be00e420f80b308f100c601a805f006100fe8758fad21de43dc01e86d70311008e07d8059004600d488d8fbd22be414c8a191550c9600e408e8140806b) (ReplayFast.packedGroup 6 0x1400e840b003206642294019801a012c03882fb05f2001400e840b00fe1b8c62088170112028c00c864d07da015a044c07f05f6012c17c803b000a00740c883fb077e0adc1dd86e31882003400a8005102e01c41768025012e114c01982ed004a0d9c1d98135050a016203fc04b00e20bec17c800d0076102c0028bb912a64984432811304860fec1e18393104603f4030407d863e2d3a02dc00507a230cc1338b1b010e2c9202bc25507660e1c026404b801a00ec08889530d721b8c40b87e3188200141a9836700ae012c8e788b71846088c1f6838b0766088c10c81a70a8600342b1802c809700344a986b9188200141b4835305da0094205804b275a4e1c03e91b9056e0fb4019838707220954080404b801a016c4a9403b800a007400682ed004a102c05d876107da00ec35c86e3102e01fc025853d12520044076804d02e60eca03fc03b0d721b8c40b87e318820224002876107da0efc00683690116473c9438c23044601fc1c583b3044608640d3854302b200b2045c483238e00143b083bf00b7117422b92930a5a1964045403b811200143b083bf03b6007400682ed004a102c5dc895301da1bcc9cc8001021602a201bc2092101003e7ee82c92105003600686b926620034092800d001e47f413e82811c9e003434f800d001e4b2c10f82ed004a001401d83fb02ba0d4c11191fd00ea03c401b82e5026a18f41d2828100b61ae417680250dc6116c3f188f90055016e00686b918820bb4012800f23fa0a045c9805980b6068201bc45d000a00ec1fd82ed004a003400792cb02ba01641a991fd0502015c01b845680b3001401d83fb001a0bb4012800f259605741a991fd0502115c06c803680770034092800d001e47f414092cb043e0bb401280050076016403dc353079d016633f8787048d00ee34e800c801f003436f800e8013005c004400f801a32b402c82ad001a049402c82ab271a00348e780f105da009404d86b9062e001400e808906a6088c09a807b09ce13a42718c41014222dc1f6861f01ba0e9c04f807f0d1a020414883d103424aec27287fb0fc6164c27e865b007610cc00783230b0602ac25e8e2902de1f6406492c3189d02ae1be8bc880f70e9c02c80a1001a1ae46208089071e001404f809b00fe0aac45b83ed003a0d4c8e7822305da009418b8135015601ec30f80f1271a020495d87e302be13c40d0865b086602b41918d6f1a4a21a42cf40ad96162d3c5b482ff16dd02ae17680250136003435c831709de1ae417680250dc61f8c0d08095888e196a045c2ed004a068495d873f01f102261b3800480ff0cf43b04059800a0d9402c405b89d213bc2b54059801a049415782f9000a0d9c1a983a7074a0da402d83ed003a01fc13f827d0816022428c851508b207ac02c85370099022602d800507da0abc1a983a7074a0da403f8551094e115a043d20516ce16545b7407f801a0abc14086b918820bb401286e308ba115c3f187e10ad614b4086405b801a016c09240778e020294270818080b7003435c8c4108ba001400e840b055e0be41d2839f00ee0954026805b00fe09fc13e855103020294002836906a60abc140800d0d720bb401286e30fc6043202dc00500ee0e941d3839f055e0be400686b91882095402d845c80ff1ebc1e18eb280b70074205804d00b615aa03bc00d024a04443b0800506ce0abc17680250151011e20580f3244100fe0268135082a00fc030403d8cba04d2006c00d00730d9400240358e8a1d04123402785da009420582b7078205c4026401387e614f2007ca77059900361cf83a7004e003401c8eed069a0014007902d0ea60da4116400f801a00e4776803517061b5c2a180270142003c155938d069a0e3c0098b571ad212f4606855d007900e60138035011a14f41558303000a07c400683ed26b500d61d38027069a0abc006803923923bb413e8271074a003c01a812b170500e61d38039055e009c1a6827d04e200141d2800f006a011c03b83ed08ba115c9c392930aa2303203bc8a727b2223c429816b08ba150c0c98077270a303203bd3d9111624e441f803d257e04aca6e4039804e00140f48038807b19dc192803c80730e9412a803908b9009e04f802680db08c47a1405d8c0e23a2013c02700b901964388fcd05c6410202ec05d2611017e6e98c5917d237349f58dc680bb00141b4800d0c820e941a98367074e38dc157827f05020bb4012952b00ba0354019405d88ae4b8422e87250cba04d429692930ad603bc274926e808740ec81f90391f9a010c81b400d874e003202cc40b05f20074326804d00520602021c0430dae0612028d08d05923fa2027c57d1fca0b24844404796860c9c696400d873e003201dc04705b64c7c80f400d811a00341558303116e0c1c1768025013600ec18b403d864e2d5201dc00d013e00141df80f104460aac9b6938d0076026c176802506ce4f3c09a8bb9007a303427e8c8f12ad011e83990af0fb623b4865403d813e303427384e480770e9c002800d0136027c0468e3701b607b4494848505560c0c1f188b6806b00141e88323064a00ea006c39f001900761e080c10c99004e00283d106460c941678b44801b0e9c0468013000a0d9c02b83a506a60074157827f04fa0a0417680250816115c22e8037118e00d43e180ab08fe18248e392930aaa)) (q (ReplayFast.packedGroup 6 0x63400093ab0012001434f80cf01aa1c9479e83fb079e0d1c1a281a10066112c22b400d800a0004004812502221c949d5869f1e7a01ec759400980020084088800d071a0022010cb3b073e002200cd43124fe1b5436b84ac801b0004004931900120034127800500a6097c392845708ba045416a839f2ac218141b8835b241a14b401e400d8012000498c8009000a0fd4006401796962e8a008cc0b18ee083c63e400d8022308c06b80cf001a0024127840500021c9432e8bc1002e006415e83a328621d7c0018c79183632ac6498ccd199e321420186b127be1dc43fe873127c9006600283e70011005e00480d708ae11740088c23001a000400284851772252c906855107ce00c41888c7280271014209806107ce048a008c00d0012093c2028001050e1c94053400d8002071a005c1d90065002601c8001035d001e1b282ae80030034008800b000a004c35c91fd000e002499880008013204401387af00d5001e09280128003001c1c8800b002647f40038285002e003400892d70d72310401192cb01e2088c10c821f001200541768025081600141e892770dc61f8440b84530002150c1fd827303ea164c2d8920500fa016a003c017001a0044285800b00264b5c35c8c4123fa0bb401292610c0a184400383b3250a01240d2804e802f002c00992cb0432087c00892d7001a0054205811f034a114a009c021002e008409f800b0022008401583030032004c941839724d5004e0158005002646ca00cc00d001600841c6801880574b849dc8f4680430044005800d0816254c07692e11e8e023c04683930609005e1fa8004802300441c6801700420492013c6b905da0094205869510221a6c3d7803500c1000619f800080470aec18e831f16a900860058017002247f4142845d08ae00ac29686b90dc61f843f1800b23fa0a141768025000a0da450b81a0802f0044005800d12a60784970401180220e84008800b001a005c4a98c1723f9005e2058249002d00665dc84751905004600883a3001602340068c170605005e39280e08023002c00682ed004a00444a991fd259601d414686050c22001c02b40118016003417680250816001407692e11e8e0c143f6806f00f209940088017015e078c7bd4017818a0fea008c725068e0f3a005c00500160fcc008400980420022005c0050022002c00b83e72495005e00b80bb27464eec008401780220e8400b838d0021005e008801703fa002c0068005024a009c22b845d23724e3400c881b0ab2008c18380f1191a011a011c06f287e008a00cc54323720ac4002808d041a0c1c07883f5191a21ec02e87fd005a22f400c831f064238645a28afd0476556200cc07f003221ec00283d1117a01cc47e889307ce4cdc9df83271631009e0928eed23922e0c1528026802f005c008839908ae005c00281db002202340178413081601843a38046805f0234002801700220c1c208802e805b0fcc00240278dae04145934017801a00ec008800b005a0bf41a8800507ea21ec00b80271846076c22b845d0a86017400c804b07d207c49ad404b818e012c45e405d90421554023404b800a0f44107875f035a0f9c649402d802e001400883e7033d008e0118456802f0014008800d08160be401d802d002e0a34307948c805b1b941bc802c80774844008402d87d2078c474804d0c1e51ba008c01100160492013c28324360fb402e402388ba15644ad4011801a254c01180ed033a0bb401280bb01aa004404e8724804700344a980ed032200344a9802300160bb4012802d249e031401d93a70916254c00280c5249e4c9415880c703b60354013804b037e07fa025c00507a2019419283211916304464e92df0095019600283d100ca0c746c28c4b1b222f4c9f58d8a80cb00141e88064807700344a980ed0046001401680c5060e493c005840b00d2044424680710f621eec01d4069a37223a4307926108ad0196044804a805b008c1f78004804f203c0584023801a254c07680050046009c1fd80d7013a3dea013c24901da102c1e08027009a03540498714804700344a980ed000a008c0c883fa804700344a980ed005a1f9418380050782102c0118393070e208c128804c804700b43f2800d12a603b418391b9000a0ecc20583c30046114a016c00d12a603b40c8800507860ae4176802508160214016803503c20182016c00505720f0c04282ed004a102c02b82f300c2037c1bf876706ca0d9c00283bf07860ae4176802505e6099438086e70e9600344a9800b00ca1fdc0164065845a0194222806c805b0bec15b800d12a603b417680250816001406a802d125201a40a8402d9846150c2b0802c810b00344a980ed081601bc030830707120212044cba31986306c9f58ccc810b00344a980ed00de0c1c0358c1680ff2bc41938ba28097034c64f403b810a0a32005c039001500665928327198d002e002800b07ea0f9c32680f10de60bec010800d26622ee43de400b8d06003417680250816001400c83ef0f721a7c3d786a10c9a254c0058021116e018404280350519006600280190de603c432683bf05fa003407689531882088c025801500761b8c3f188170cb60e2c02b86f3028a03b44a982ed004a0684111800501e219341df83ed05fa4e3400e8099062e04d427484f102bd015e00683b28033012c17c800d002a) (q (ReplayFast.packedGroup 5 0x14092800700020022002c00500160fd4005800300021a7ca0f400b8016000c00083a72aed002e006800506ce0da400380010006002c046933124560aac1b2829112de1b1c00883ed116e009c016845100564c7c00780430c9203a2008c00506a6001c000800300160234998922b0122026c0508f3d1882058c75982550022053c1e7401180161a5c00283530002000c046933124560e3c1b48007055625bc620802101421db42a580910dc61fa43f18f3d02c602041e88363003a4dec09694ff005201340b28181277a528c04a802300ee0682006c005001602349988f3d00024eac1a98003000e48ac04d91fb079e0fec24184850b1e0da41558c41004202843b6823b12de152c04886e30fc6058c040869d0d2e0344019800d08a6020c21988eb004a1f4c5a7830f19d500360b184510cb6068402c87008017001c0008003167600261cf80408007001c00080050012049402083f5000e000402083a30006001c00080410776093c2028009000a0d948d983e701c5000e00380010082027c004808f013a033c06b808d000e0054262800506ca00041f3838d057a0a1c00c94310006002c1c282dd0596019a005c017199a333c6498c79190a306c65587fd07fe06b43b8816b0e6208bc247400980120e8c0054009800e000404f800d0016205c37186b5031a0024a78400d8016001c00083a30081002e04680050016001c04f87b907ea00043719416801702340059331011a0004003809f17724c04002800b07ce22dc1c6836907e60054262850b012e023c04e8453001a009c11f8caf0dae0044018801718f2324c60d8ccd199e32ac2aa8d35080606b43b8822f0e9a1d3c0da4011804e006c150829b059241a2006c00506a60d9c1c6836907ce0fcc02a808d000e00542628bb90826093c28580c70212121424180cf076200340198405011a01842a18001000e4c0400283d1014a145c2c4856b0a6a1bbc01f81a90026430c01883110021004e28b800507a20734190805e801b10143f58ba7002618340df81510b15002e0468007013e005404b808f013a00040029417031a3294a7294f307663ae46208f3d0dc61ff41a98153297a1f8c11d854b29e21a341e8804507f6002c75283bb079e0e2c158836304e212242c985a9003e481447e88ff10fe248c17b939b19d9002e9d580cf0015002635982052401001e0038001001a48ac1d180090002003400386bf245500b602780270ea632ba015c037058a0b6c7fe402780a20b1416d9004804b00141e88323010d008e0108b4f061e12f46734021a90a0c8ca414007800a001c0008062801b044406b8009024a0444004818b001a) (ReplayFast.packedGroup 0 0x8003000a001c0928b3a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36870 : (runProg 6 (evenMask 217) (s36870,get4 s36870 0) p36870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h98 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3267 63),Z6941,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4228 u42 42),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5052,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2520 49),Z5918,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z141,Z3542,(R Z7192 u98 98),Z141⟩,⟨Z950,Z4540,Z950,Z950⟩,⟨(R u102 Z1959 102),Z5236,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2732 113),Z6176,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z366,Z3760,(R Z7361 u98 98),Z366⟩,⟨(R Z1176 u88 88),Z4750,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,(R Z5492 u42 42),Z2166,Z2166⟩,⟨Z2961,(R Z6507 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z562,Z4003,(R Z7731 u116 116),Z562⟩,⟨(R Z1366 u28 28),Z4901,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2326,Z5742,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6704 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u127 Z3300 127),(R Z6999 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4326,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5089,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z6008,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3616,Z7242,(R u100 Z187 100)⟩,⟨(R u24 Z983 24),Z4634,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1990,Z5265,Z1990,Z1990⟩,⟨(R u102 Z2796 102),(R Z6222 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,(R Z7437 u104 104),(R u1 Z426 1)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4778,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2193,Z5587,Z2193,Z2193⟩,⟨(R u90 Z3006 90),(R Z6552 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u92 Z608 92),Z4048,(R (R Z7830 u104 104) u116 116),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4933,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2375,Z5823,Z2375,Z2375⟩,⟨Z3198,(R Z6757 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z7051,(R u1 Z41 1)⟩,⟨(R u79 Z785 79),Z4424,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1796 100),Z5140,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6064 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R Z7274 u104 104),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R Z4672 u42 42),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,Z5301,Z2050,Z2050⟩,⟨(R u127 Z2850 127),Z6272,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3864,Z7488,(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1264 90),Z4826,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,(R Z5656 u42 42),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6595,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4113,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z4995 u42 42),Z1481,Z1481⟩,⟨Z2393,(R Z5841 u42 42),Z2393,Z2393⟩,⟨Z3222,Z6835,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z7126,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4488 u42 42),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5180,Z1885,Z1885⟩,⟨Z2658,Z6120,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z309 15),Z3703,Z7303,(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4710,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2112,(R Z5447 u42 42),Z2112,Z2112⟩,⟨(R (R Z2909 u88 88) u104 104),Z6328,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z504 90),(R Z3946 u42 42),(R Z7695 u98 98),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z4880,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u100 Z2282 100),(R Z5725 u42 42),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u92 Z3110 92),(R Z6636 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z702,(R Z4164 u42 42),Z702,Z702⟩,⟨(R u22 Z1515 22),Z5035,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2472,Z5858,Z2472,Z2472⟩,⟨(R u127 Z3248 127),(R Z6910 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3271 63),Z6945,(R u1 Z7 1)⟩,⟨(R u15 Z732 15),Z4240,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5056,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z5960,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3561,Z7197,(R Z165 u36 36)⟩,⟨Z965,Z4544,Z965,Z965⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5246,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2744 113),Z6191,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z3764,(R Z7381 u104 104),Z380⟩,⟨Z1181,Z4760,Z1181,Z1181⟩,⟨Z2174,Z5496,Z2174,Z2174⟩,⟨(R Z2986 u42 42),Z6525,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z576,Z4007,(R (R Z7749 u98 98) u104 104),Z576⟩,⟨(R u92 Z1376 92),Z4910,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2342,Z5746,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6713,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,(R Z7020 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4344 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5096,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2543 49),(R Z6020 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,Z7246,(R u1 Z201 1)⟩,⟨Z999,Z4640,Z999,Z999⟩,⟨Z2001,Z5288,Z2001,Z2001⟩,⟨(R u63 Z2815 63),Z6228,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7443,(R u65 Z441 65)⟩,⟨(R u24 Z1199 24),Z4782,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2212,Z5603,Z2212,Z2212⟩,⟨(R u90 Z3010 90),(R (R Z6560 u98 98) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z618,Z4064,(R Z7846 u116 116),Z618⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4953,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u102 Z2379 102),Z5827,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3203,Z6762,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,Z7071,(R u1 Z45 1)⟩,⟨(R u79 Z789 79),(R Z4444 u42 42),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),Z5144,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2597 49),Z6083,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3680,Z7281,(R u22 Z261 22)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4680,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R Z2055 u36 36),Z5308,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2862,Z6286,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z488 90),Z3873,(R Z7585 u116 116),(R u90 Z488 90)⟩,⟨(R u90 Z1271 90),Z4841,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2252,Z5662,Z2252,Z2252⟩,⟨Z3068,(R Z6604 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,⟨Z1495,Z5004,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5845 u42 42),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,(R Z6865 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z7173,(R u1 Z103 1)⟩,⟨(R Z888 u26 26),Z4502,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),Z5191,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2671 u36 36),(R Z6132 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3724,Z7330,(R u79 Z328 79)⟩,⟨(R u22 Z1095 22),Z4720,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2119,(R Z5457 u42 42),Z2119,Z2119⟩,⟨(R u49 Z2920 49),Z6348,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3976,Z7708,(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4885 u42 42),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2287,Z5729,Z2287,Z2287⟩,⟨Z3124,(R Z6663 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z711,Z4178,Z711,Z711⟩,⟨Z1529,(R Z5039 u42 42),Z1529,Z1529⟩,⟨Z2478,Z5862,Z2478,Z2478⟩,⟨(R u127 Z3252 127),(R Z6914 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),Z6983,(R u1 Z12 1)⟩,⟨(R u15 Z738 15),Z4244,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u92 Z1644 92),Z5062,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2531 113),Z5980,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3579,Z7201,(R u100 Z177 100)⟩,⟨Z970,Z4550,Z970,Z970⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5254,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u22 Z2768 22),Z6200,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3773,(R Z7392 u116 116),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4765,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R Z2183 u98 98),Z5501,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2994,(R Z6535 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R Z589 u28 28),(R Z4024 u42 42),(R (R Z7766 u98 98) u116 116),(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4917,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2347,Z5750,Z2347,Z2347⟩,⟨Z3182,Z6729,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z7036,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4354,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5100,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2547 49),Z6032,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3639,(R Z7253 u98 98),(R u1 Z212 1)⟩,⟨Z1023,(R Z4652 u42 42),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z5292 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),Z6236,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7469 u104 104),(R u65 Z450 65)⟩,⟨(R u24 Z1207 24),Z4805,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2223,Z5607,Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R Z6568 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4080,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u92 Z1440 92),Z4960,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u102 Z2383 102),Z5832,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3213,Z6780,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,Z7080,(R u65 Z66 65)⟩,⟨(R u79 Z793 79),Z4458,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1853 100),(R Z5165 u42 42),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2632 113),Z6093,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3690,Z7288,(R u102 Z282 102)⟩,⟨(R u22 Z1083 22),Z4692,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2096,Z5312,Z2096,Z2096⟩,⟨(R u24 Z2872 24),Z6305,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3879,(R Z7630 u116 116),(R u90 Z495 90)⟩,⟨Z1287,Z4853,Z1287,Z1287⟩,⟨(R u100 Z2270 100),Z5693,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3083,Z6612,Z3083,Z3083⟩⟩,⟨⟨Z684,Z4132,Z684,Z684⟩,⟨Z1500,Z5008,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5849 u42 42),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z6890,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R Z7181 u104 104),(R u65 Z117 65)⟩,⟨Z917,Z4524,Z917,Z917⟩,⟨(R u102 Z1899 102),Z5214,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6148,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3735,Z7347,(R u79 Z340 79)⟩,⟨(R u24 Z1135 24),Z4734,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2128,Z5461,Z2128,Z2128⟩,⟨(R u49 Z2929 49),Z6428,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3982,(R (R Z7715 u104 104) u116 116),(R u79 Z539 79)⟩,⟨(R u90 Z1331 90),Z4889,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2302,(R Z5733 u42 42),Z2302,Z2302⟩,⟨(R u63 Z3128 63),Z6671,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z717,Z4194,Z717,Z717⟩,⟨Z1536,Z5044,Z1536,Z1536⟩,⟨Z2503,Z5867,Z2503,Z2503⟩,⟨(R u127 Z3257 127),Z6921,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3296 127),(R Z6989 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4318,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,Z5069,Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z5996,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3596,(R Z7238 u98 98),(R u100 Z182 100)⟩,⟨(R u24 Z976 24),(R Z4624 u42 42),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1981,(R Z5261 u42 42),Z1981,Z1981⟩,⟨(R u102 Z2787 102),Z6212,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z406,Z3797,Z7421,Z406⟩,⟨(R u24 Z1191 24),Z4772,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2188 u98 98),Z5505,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u90 Z3001 90),(R (R Z6544 u98 98) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z600,Z4036,(R Z7809 u116 116),Z600⟩,⟨(R u92 Z1427 92),Z4925,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2358,(R Z5818 u42 42),Z2358,Z2358⟩,⟨Z3194,Z6748,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,Z7044,(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4362,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1785,Z5127,Z1785,Z1785⟩,⟨(R u49 Z2551 49),Z6044,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,Z7263,(R u65 Z225 65)⟩,⟨Z1064,(R Z4658 u42 42),Z1064,Z1064⟩,⟨Z2029,(R Z5296 u42 42),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6256 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,Z3858,(R Z7480 u116 116),Z460⟩,⟨(R Z1259 u26 26),Z4809,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,Z5647,Z2236,Z2236⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4105,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1466,Z4965,Z1466,Z1466⟩,⟨(R u102 Z2389 102),Z5836,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3218,Z6791,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R Z7121 u104 104),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),Z4470,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R Z5175 u42 42),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3696,Z7294,(R u102 Z291 102)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4700,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨(R Z2107 u42 42),Z5440,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2880,(R Z6312 u98 98),Z2880,Z2880⟩⟩,⟨⟨Z500,Z3883,(R Z7691 u98 98),Z500⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4857,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u100 Z2276 100),Z5700,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3094 u28 28),Z6624,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z692,Z4146,Z692,Z692⟩,⟨(R u22 Z1508 22),(R Z5029 u42 42),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2454,Z5854,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6906,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z7186,(R u65 Z128 65)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨Z1911,Z5219,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6167,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3746,Z7351,Z349⟩,⟨Z1167,Z4745,Z1167,Z1167⟩,⟨Z2134,Z5484,Z2134,Z2134⟩,⟨(R u113 Z2943 113),Z6448,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3992,(R Z7724 u116 116),(R u79 Z551 79)⟩,⟨(R u90 Z1339 90),Z4894,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2314,(R Z5737 u42 42),Z2314,Z2314⟩,⟨(R u63 Z3139 63),Z6684,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z721,Z4208,Z721,Z721⟩,⟨(R u90 Z1545 90),Z5048,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2511 49),Z5874,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6933,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3268 63),Z6942,(R u1 Z4 1)⟩,⟨(R u15 Z729 15),Z4232,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5053,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z5926 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z158,Z3551,Z7193,Z158⟩,⟨Z960,Z4541,Z960,Z960⟩,⟨(R u102 Z1960 102),Z5243,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2733 113),Z6184,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3761,(R Z7374 u116 116),(R u24 Z369 24)⟩,⟨(R Z1177 u88 88),Z4751,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,(R Z5493 u42 42),Z2168,Z2168⟩,⟨Z2965,(R Z6508 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4004,Z7732,Z565⟩,⟨(R u92 Z1369 92),Z4902,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2328,Z5743,Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6707 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3316,Z7007,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4328,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6012,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z188,Z3618,Z7243,Z188⟩,⟨Z986,Z4636,Z986,Z986⟩,⟨Z1993,Z5266,Z1993,Z1993⟩,⟨(R Z2801 u86 86),(R Z6223 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,Z7440,(R u65 Z434 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4779,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2203,Z5600,Z2203,Z2203⟩,⟨(R u90 Z3007 90),(R Z6555 u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z609,Z4052,(R Z7832 u104 104),Z609⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4934,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u102 Z2376 102),Z5824,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3199,Z6758,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z7053,(R u1 Z42 1)⟩,⟨(R u79 Z786 79),Z4426,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),(R Z5141 u42 42),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2594,Z6068,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R (R Z7275 u104 104) u116 116),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4674,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5304,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6276,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3866,(R Z7578 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1265 90),Z4827,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2242,Z5659,Z2242,Z2242⟩,⟨(R u127 Z3061 127),Z6596,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4116,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,Z4996,Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z5842 u42 42),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3223,(R Z6836 u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R (R Z7155 u104 104) u116 116),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4492,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z5183,Z1886,Z1886⟩,⟨Z2665,Z6125,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z315 15),Z3716,Z7305,(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4712,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2113,Z5450,Z2113,Z2113⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6332,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z507,Z3954,(R Z7696 u98 98),Z507⟩,⟨(R u90 Z1324 90),Z4881,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2283 100),Z5726,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u92 Z3113 92),(R Z6640 u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨Z1516,(R Z5036 u42 42),Z1516,Z1516⟩,⟨Z2475,Z5859,Z2475,Z2475⟩,⟨(R u127 Z3249 127),Z6911,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3272 63),Z6960,(R u1 Z8 1)⟩,⟨(R u15 Z734 15),Z4241,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5058,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z5964,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3572,Z7198,(R Z167 u36 36)⟩,⟨Z966,Z4546,Z966,Z966⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5247,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2745 113),Z6192,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,Z3765,Z7388,Z390⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z4761 u42 42),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2175,Z5497,Z2175,Z2175⟩,⟨(R (R Z2989 u26 26) u42 42),Z6527,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z580,Z4008,(R (R (R Z7751 u98 98) u104 104) u116 116),Z580⟩,⟨Z1393,(R Z4914 u42 42),Z1393,Z1393⟩,⟨Z2343,Z5747,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6714,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7028 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4348,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5097,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2544 49),Z6024,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R (R Z7250 u98 98) u104 104),(R u1 Z206 1)⟩,⟨(R u92 Z1004 92),Z4644,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2002,Z5289,Z2002,Z2002⟩,⟨(R u63 Z2820 63),Z6231,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R Z7450 u98 98) u116 116),(R u65 Z446 65)⟩,⟨(R u24 Z1200 24),Z4783,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2214,Z5604,Z2214,Z2214⟩,⟨Z3012,(R Z6563 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z619 15),Z4072,(R Z7852 u116 116),(R u15 Z619 15)⟩,⟨(R u92 Z1437 92),Z4954,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2380,Z5828,Z2380,Z2380⟩,⟨Z3208,Z6764,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R Z7072 u98 98),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z4448,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1801 100),Z5145,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2598 49),Z6084,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3684,(R Z7284 u116 116),(R Z269 u38 38)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4682,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5309,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2865,Z6288,Z2865,Z2865⟩⟩,⟨⟨Z489,Z3874,Z7586,Z489⟩,⟨Z1273,Z4846,Z1273,Z1273⟩,⟨Z2261,(R Z5688 u42 42),Z2261,Z2261⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨Z676,Z4122,Z676,Z676⟩,⟨Z1496,(R Z5005 u42 42),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5846 u42 42),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,(R Z6867 u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z7177,(R u1 Z104 1)⟩,⟨(R u90 Z904 90),Z4504,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1894 u38 38),Z5209,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2672 u36 36),Z6136,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,(R Z7343 u98 98),(R u79 Z331 79)⟩,⟨(R u22 Z1096 22),Z4724,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2121,Z5458,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6412 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3978,(R Z7709 u116 116),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4886 u42 42),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2291,Z5730,Z2291,Z2291⟩,⟨(R u63 Z3125 63),(R Z6664 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z713,Z4180,Z713,Z713⟩,⟨Z1530,(R Z5040 u42 42),Z1530,Z1530⟩,⟨Z2479,Z5863,Z2479,Z2479⟩,⟨(R u127 Z3253 127),Z6915,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3293 127),Z6984,(R u1 Z13 1)⟩,⟨(R u15 Z741 15),Z4248,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u92 Z1645 92),Z5065,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2532 113),Z5988,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z178,Z3589,Z7216,Z178⟩,⟨(R u24 Z971 24),Z4551,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1977,Z5255,Z1977,Z1977⟩,⟨(R Z2774 u38 38),Z6203,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3774,(R Z7395 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1187 24),Z4767,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2184 u98 98),Z5502,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u90 Z2995 90),(R Z6536 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z590 u28 28),Z4028,(R (R Z7767 u98 98) u116 116),(R Z590 u28 28)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4918,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2348,Z5751,Z2348,Z2348⟩,⟨Z3183,Z6731,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z7038,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4356,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5101,Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6036,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R (R Z7254 u98 98) u116 116),(R u1 Z213 1)⟩,⟨(R u22 Z1025 22),(R Z4654 u42 42),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),(R Z5293 u42 42),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6244,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R (R Z7471 u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1235,(R Z4806 u42 42),Z1235,Z1235⟩,⟨Z2224,(R Z5635 u42 42),Z2224,Z2224⟩,⟨(R u63 Z3035 63),Z6571,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4092,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u92 Z1445 92),Z4962,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u102 Z2385 102),Z5833,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3214,Z6782,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R Z7118 u98 98),(R u65 Z67 65)⟩,⟨(R u79 Z794 79),Z4460,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),Z5166,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6095,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z284,Z3691,(R Z7290 u116 116),Z284⟩,⟨(R u22 Z1084 22),Z4694,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2102,Z5432,Z2102,Z2102⟩,⟨Z2873,Z6307,Z2873,Z2873⟩⟩,⟨⟨Z496,Z3880,(R Z7688 u98 98),Z496⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4854,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2271,Z5694,Z2271,Z2271⟩,⟨Z3085,Z6615,Z3085,Z3085⟩⟩,⟨⟨Z688,Z4140,Z688,Z688⟩,⟨(R u22 Z1502 22),Z5009,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5850 u42 42),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6899,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7183,(R u65 Z118 65)⟩,⟨Z922,(R Z4526 u42 42),Z922,Z922⟩,⟨(R u102 Z1900 102),(R Z5215 u42 42),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z6156,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3737,Z7348,(R u79 Z341 79)⟩,⟨Z1142,Z4736,Z1142,Z1142⟩,⟨Z2130,Z5462,Z2130,Z2130⟩,⟨(R u49 Z2930 49),(R Z6440 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3983,(R Z7716 u104 104),(R u79 Z543 79)⟩,⟨(R u90 Z1332 90),Z4890,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2303,(R Z5734 u42 42),Z2303,Z2303⟩,⟨(R u63 Z3136 63),Z6672,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z718,Z4196,Z718,Z718⟩,⟨(R u90 Z1538 90),Z5045,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2504 u104 104),Z5869,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z6927,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3297 127),Z6990,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4320,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5070,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z5999,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3613,Z7239,(R u100 Z183 100)⟩,⟨(R u24 Z977 24),Z4626,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1983,Z5262,Z1983,Z1983⟩,⟨Z2790,Z6216,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z411 1),Z3799,(R Z7434 u98 98),(R u1 Z411 1)⟩,⟨(R u24 Z1192 24),Z4773,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2189,Z5506,Z2189,Z2189⟩,⟨Z3002,(R Z6547 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u92 Z605 92),Z4038,(R (R Z7824 u104 104) u116 116),(R u92 Z605 92)⟩,⟨(R u92 Z1428 92),Z4926,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2364,(R Z5819 u42 42),Z2364,Z2364⟩,⟨Z3195,Z6749,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3370,(R Z7046 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4364,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5134,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2572 113),Z6052,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R Z7269 u116 116),(R u65 Z226 65)⟩,⟨Z1065,(R Z4660 u42 42),Z1065,Z1065⟩,⟨Z2038,(R Z5297 u42 42),Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6260,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z470,Z3860,Z7484,Z470⟩,⟨(R Z1260 u26 26),Z4810,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,Z5650,Z2237,Z2237⟩,⟨(R u127 Z3050 127),Z6584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4107,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z4980,Z1470,Z1470⟩,⟨Z2390,(R Z5838 u42 42),Z2390,Z2390⟩,⟨Z3219,Z6807,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,Z7122,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4472,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5177 u42 42),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2645 u116 116),Z6104,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3697,Z7296,(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4704,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R Z2108 u42 42),Z5441,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6316,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u90 Z501 90),Z3885,(R Z7692 u98 98),(R u90 Z501 90)⟩,⟨(R u90 Z1319 90),Z4858,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u100 Z2277 100),Z5701,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3096 u28 28),Z6627,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z693,Z4147,Z693,Z693⟩,⟨(R u22 Z1509 22),Z5030,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2465,Z5855,Z2465,Z2465⟩,⟨(R u63 Z3239 63),(R Z6907 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,Z7187,(R u65 Z129 65)⟩,⟨Z940,Z4534,Z940,Z940⟩,⟨Z1912,Z5220,Z1912,Z1912⟩,⟨Z2724,Z6168,Z2724,Z2724⟩⟩,⟨⟨Z353,Z3756,Z7352,Z353⟩,⟨Z1168,Z4747,Z1168,Z1168⟩,⟨Z2135,(R Z5489 u42 42),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R Z6496 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4000,Z7725,(R u79 Z555 79)⟩,⟨Z1341,Z4895,Z1341,Z1341⟩,⟨Z2315,Z5738,Z2315,Z2315⟩,⟨(R u63 Z3140 63),(R Z6692 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z722,Z4210,Z722,Z722⟩,⟨(R Z1550 u86 86),Z5049,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2514 49),Z5886,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6935,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3269 63),(R Z6943 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),Z4236,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5054,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5942 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3553,Z7194,(R Z163 u36 36)⟩,⟨Z961,Z4542,Z961,Z961⟩,⟨(R u102 Z1970 102),Z5244,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2738 113),Z6189,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3762,(R Z7378 u104 104),(R u24 Z372 24)⟩,⟨(R Z1179 u88 88),Z4753,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z5494,Z2169,Z2169⟩,⟨Z2966,Z6512,Z2966,Z2966⟩⟩,⟨⟨Z567,Z4005,(R (R Z7734 u98 98) u104 104),Z567⟩,⟨(R u92 Z1370 92),Z4904,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2329,Z5744,Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R Z6708 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7017 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4340,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6016,Z2541,Z2541⟩⟩,⟨⟨Z194,Z3619,Z7244,Z194⟩,⟨(R u24 Z989 24),Z4637,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1996,Z5267,Z1996,Z1996⟩,⟨Z2806,(R Z6224 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7441 u116 116),(R u65 Z437 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4780,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2204,(R Z5601 u42 42),Z2204,Z2204⟩,⟨Z3008,(R Z6556 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u92 Z611 92),Z4056,(R Z7834 u116 116),(R u92 Z611 92)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4935,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2377,Z5825,Z2377,Z2377⟩,⟨Z3200,Z6760,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,Z7057,(R u1 Z43 1)⟩,⟨(R u79 Z787 79),Z4428,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1798 100),Z5142,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2595 49),(R Z6076 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z244,Z3666,(R Z7276 u104 104),Z244⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4676,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5306,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2855,Z6280,Z2855,Z2855⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3868,(R Z7581 u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1267 90),Z4835,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨(R u127 Z3062 127),Z6599,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4117,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z4998,Z1490,Z1490⟩,⟨Z2397,(R Z5843 u42 42),Z2397,Z2397⟩,⟨Z3224,Z6837,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R Z7156 u104 104),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4496,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,Z5189,Z1891,Z1891⟩,⟨(R Z2668 u36 36),Z6128,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3719,Z7306,(R u15 Z318 15)⟩,⟨(R u22 Z1093 22),Z4715,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2115,Z5452,Z2115,Z2115⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6340 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z512,Z3958,(R Z7702 u116 116),Z512⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4883 u42 42),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u100 Z2285 100),Z5727,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u92 Z3116 92),(R (R Z6644 u104 104) u116 116),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z706,Z4172,Z706,Z706⟩,⟨(R u22 Z1520 22),(R Z5037 u42 42),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2476,Z5860,Z2476,Z2476⟩,⟨(R u127 Z3250 127),Z6912,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3274 63),Z6969,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4242,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,Z5060,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z5968,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z173,Z3575,(R Z7199 u116 116),Z173⟩,⟨Z967,Z4548,Z967,Z967⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5251 u42 42),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2753,(R Z6195 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z400 u88 88),Z3767,(R Z7389 u116 116),(R Z400 u88 88)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4763,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2178,Z5499,Z2178,Z2178⟩,⟨(R (R Z2990 u26 26) u42 42),Z6528,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z586 u28 28),Z4018,(R (R Z7752 u98 98) u104 104),(R Z586 u28 28)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4915,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2344,Z5748,Z2344,Z2344⟩,⟨Z3175,Z6716,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7029,(R u65 Z30 65)⟩,⟨Z758,Z4350,Z758,Z758⟩,⟨(R (R Z1735 u36 36) u38 38),Z5098,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),Z6027,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R Z7251 u98 98),(R u1 Z207 1)⟩,⟨(R u92 Z1010 92),Z4648,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2015,Z5290,Z2015,Z2015⟩,⟨(R u63 Z2821 63),Z6232,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R Z7451 u98 98),(R u65 Z447 65)⟩,⟨(R u24 Z1201 24),Z4800,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2217,Z5605,Z2217,Z2217⟩,⟨Z3018,(R Z6564 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4076,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u92 Z1438 92),Z4955,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2381,Z5829,Z2381,Z2381⟩,⟨Z3211,Z6768,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z7078,(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4452,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u49 Z2606 49),(R Z6091 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z275,Z3686,Z7285,Z275⟩,⟨(R u22 Z1081 22),Z4684,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2083,Z5310,Z2083,Z2083⟩,⟨(R u24 Z2866 24),Z6292,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z491 90),Z3875,(R (R Z7615 u104 104) u116 116),(R u90 Z491 90)⟩,⟨Z1274,Z4851,Z1274,Z1274⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5689 u42 42),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3073,Z6608,Z3073,Z3073⟩⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,⟨Z1497,Z5006,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5847 u42 42),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3228,Z6884,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z7178 u98 98),(R u65 Z115 65)⟩,⟨(R u90 Z905 90),Z4508,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1896 u38 38),Z5210,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2673 u36 36),Z6140,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3727,Z7345,(R u79 Z334 79)⟩,⟨Z1129,Z4728,Z1129,Z1129⟩,⟨Z2122,Z5459,Z2122,Z2122⟩,⟨(R u49 Z2926 49),Z6416,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3980,Z7710,(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4887 u42 42),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2300,Z5731,Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6667,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z714,Z4184,Z714,Z714⟩,⟨(R u90 Z1532 90),(R Z5041 u42 42),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2501 u104 104),Z5864,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3254 127),Z6916,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3294 127),(R Z6985 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1648,(R Z5066 u42 42),Z1648,Z1648⟩,⟨(R u113 Z2533 113),(R Z5991 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z179,Z3591,(R Z7217 u98 98),Z179⟩,⟨Z973,Z4552,Z973,Z973⟩,⟨Z1978,Z5256,Z1978,Z1978⟩,⟨Z2781,Z6204,Z2781,Z2781⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3793,Z7397,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1189 24),Z4769,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2186 u98 98),Z5503,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2997,(R Z6539 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z591 u28 28),Z4032,(R Z7781 u104 104),(R Z591 u28 28)⟩,⟨(R u92 Z1425 92),Z4920,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2351,Z5752,Z2351,Z2351⟩,⟨Z3184,Z6733,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7042,Z35⟩,⟨(R u15 Z762 15),Z4358,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,Z5116,Z1782,Z1782⟩,⟨(R u49 Z2549 49),Z6038,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z218,Z3642,(R Z7255 u98 98),Z218⟩,⟨(R u22 Z1027 22),(R Z4656 u42 42),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),(R Z5294 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),Z6250,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3849,(R Z7472 u104 104),Z455⟩,⟨(R Z1256 u26 26),Z4807,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4096 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,Z4963,Z1447,Z1447⟩,⟨Z2386,Z5834,Z2386,Z2386⟩,⟨Z3215,(R Z6783 u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,Z7119,(R u65 Z69 65)⟩,⟨Z810,Z4464,Z810,Z810⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z5173 u42 42),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u113 Z2634 113),Z6096,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3692,(R Z7291 u116 116),(R u102 Z286 102)⟩,⟨(R u22 Z1085 22),Z4696,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2104 u42 42),(R Z5436 u42 42),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u24 Z2875 24),Z6308,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3881,(R Z7689 u98 98),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4855,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u100 Z2273 100),Z5696,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3092,(R Z6619 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z689,Z4144,Z689,Z689⟩,⟨Z1503,Z5010,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5851 u42 42),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3236 63),Z6901,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7184,(R u65 Z126 65)⟩,⟨Z925,(R Z4528 u42 42),Z925,Z925⟩,⟨(R u102 Z1905 102),Z5216,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2712 49),(R Z6160 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3739,Z7349,(R u79 Z343 79)⟩,⟨Z1148,Z4740,Z1148,Z1148⟩,⟨Z2131,Z5463,Z2131,Z2131⟩,⟨(R u49 Z2932 49),Z6444,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3984,(R Z7717 u104 104),(R u79 Z545 79)⟩,⟨(R u90 Z1333 90),Z4891,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2304,(R Z5735 u42 42),Z2304,Z2304⟩,⟨(R u63 Z3137 63),(R Z6680 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z719,Z4204,Z719,Z719⟩,⟨(R u90 Z1539 90),Z5046,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2505 u104 104),Z5870,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6929 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3298 127),Z6991,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4322,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5071,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6000,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3614,Z7240,(R u100 Z185 100)⟩,⟨Z980,Z4628,Z980,Z980⟩,⟨Z1984,Z5263,Z1984,Z1984⟩,⟨(R u102 Z2791 102),Z6220,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,Z7435,(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4776,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2191,Z5507,Z2191,Z2191⟩,⟨(R u90 Z3004 90),(R Z6548 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z606,Z4040,(R Z7825 u104 104),Z606⟩,⟨(R u92 Z1429 92),(R Z4930 u42 42),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5820 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3196,Z6753,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,Z7049,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4366,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5135,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2574 113),Z6060,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7270,(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z4664 u42 42),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z5299,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6264,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3861,(R Z7486 u116 116),(R Z480 u26 26)⟩,⟨Z1261,Z4811,Z1261,Z1261⟩,⟨Z2238,Z5651,Z2238,Z2238⟩,⟨(R u127 Z3051 127),Z6588,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4108,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z4984 u42 42),Z1471,Z1471⟩,⟨(R u102 Z2391 102),(R Z5839 u42 42),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3220,(R Z6829 u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z7124,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4484,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),Z5178,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨Z2652,Z6108,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3699,(R Z7297 u98 98),Z300⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4708,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2109,Z5442,Z2109,Z2109⟩,⟨(R (R Z2907 u88 88) u116 116),Z6320,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u90 Z502 90),Z3886,(R Z7693 u98 98),(R u90 Z502 90)⟩,⟨(R u90 Z1321 90),Z4877,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u100 Z2279 100),Z5703,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u92 Z3107 92),Z6628,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,⟨Z1510,Z5032,Z1510,Z1510⟩,⟨Z2468,Z5856,Z2468,Z2468⟩,⟨(R u63 Z3242 63),Z6908,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7189,(R u65 Z130 65)⟩,⟨Z948,Z4536,Z948,Z948⟩,⟨Z1923,Z5221,Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6170,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z360,Z3758,(R (R Z7359 u98 98) u116 116),Z360⟩,⟨Z1171,Z4748,Z1171,Z1171⟩,⟨Z2163,(R Z5490 u42 42),Z2163,Z2163⟩,⟨(R u113 Z2955 113),Z6500,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4001,Z7728,(R u79 Z556 79)⟩,⟨Z1356,Z4898,Z1356,Z1356⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨Z3149,Z6700,Z3149,Z3149⟩⟩,⟨⟨Z723,Z4212,Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5050,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z5890,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6936 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3270 63),Z6944,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4238,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5055,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z5956,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3560,(R Z7195 u104 104),(R Z164 u36 36)⟩,⟨Z964,Z4543,Z964,Z964⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5245,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2739 113),Z6190,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z375,Z3763,(R (R Z7380 u104 104) u116 116),Z375⟩,⟨(R Z1180 u88 88),Z4757,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z5495,Z2172,Z2172⟩,⟨Z2976,(R Z6524 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z569,Z4006,(R (R Z7741 u98 98) u104 104),Z569⟩,⟨(R u92 Z1375 92),Z4906,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2339,Z5745,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6712,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R (R Z7019 u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4342 u42 42),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5095 u42 42),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6019 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z7245 u116 116),(R u1 Z200 1)⟩,⟨(R u92 Z998 92),Z4638,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z1999,(R Z5285 u42 42),Z1999,Z1999⟩,⟨(R u63 Z2814 63),Z6227,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7442,(R u65 Z440 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4781,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2211,Z5602,Z2211,Z2211⟩,⟨(R u90 Z3009 90),(R (R Z6559 u98 98) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z613,Z4062,(R Z7843 u116 116),Z613⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4936,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2378,Z5826,Z2378,Z2378⟩,⟨Z3201,(R Z6761 u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7066,(R u1 Z44 1)⟩,⟨(R u79 Z788 79),Z4440,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),Z5143,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2596 49),Z6080,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z247,Z3668,(R Z7280 u116 116),Z247⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4678,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5307,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2859,(R Z6284 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z486,Z3869,Z7584,Z486⟩,⟨(R u90 Z1268 90),Z4838,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2249,Z5661,Z2249,Z2249⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4119,Z669,Z669⟩,⟨Z1494,Z5000,Z1494,Z1494⟩,⟨Z2401,(R Z5844 u42 42),Z2401,Z2401⟩,⟨Z3225,Z6838,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R Z7170 u116 116),(R u1 Z102 1)⟩,⟨Z864,Z4500,Z864,Z864⟩,⟨(R Z1892 u38 38),Z5190,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2670 u36 36),(R Z6131 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3722,Z7321,(R u15 Z320 15)⟩,⟨(R u22 Z1094 22),Z4716,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2116,Z5456,Z2116,Z2116⟩,⟨Z2912,Z6344,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z513 15),Z3970,Z7703,(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4884 u42 42),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u100 Z2286 100),Z5728,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3118 u116 116),(R Z6652 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z708,Z4176,Z708,Z708⟩,⟨(R u90 Z1527 90),(R Z5038 u42 42),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2477,Z5861,Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z6913,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3291 127),(R Z6982 u98 98),(R u1 Z10 1)⟩,⟨(R u15 Z737 15),Z4243,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1629 u28 28),Z5061,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2530 113),Z5972,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3578,Z7200,(R u100 Z174 100)⟩,⟨Z969,Z4549,Z969,Z969⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5253,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u22 Z2762 22),(R Z6196 u98 98),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z401 u104 104),Z3771,Z7390,(R Z401 u104 104)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4764,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2181,Z5500,Z2181,Z2181⟩,⟨Z2992,Z6532,Z2992,Z2992⟩⟩,⟨⟨(R Z588 u28 28),Z4020,(R (R Z7760 u98 98) u116 116),(R Z588 u28 28)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4916,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2345,Z5749,Z2345,Z2345⟩,⟨Z3177,Z6720,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R Z7034 u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4352,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5099,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2546 49),Z6028,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R Z7252 u98 98),(R u1 Z211 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4649 u42 42),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2016,Z5291,Z2016,Z2016⟩,⟨(R u63 Z2823 63),Z6234,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3843,(R Z7452 u98 98),(R u65 Z449 65)⟩,⟨(R u24 Z1202 24),Z4802,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2218,Z5606,Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R Z6567 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4078,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u92 Z1439 92),(R Z4959 u42 42),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u102 Z2382 102),Z5830,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3212,(R Z6776 u116 116),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7079 u116 116),(R u65 Z64 65)⟩,⟨(R u79 Z792 79),Z4456,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5147,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6092 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3689,(R Z7287 u116 116),(R u102 Z277 102)⟩,⟨(R u22 Z1082 22),Z4688,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2095,Z5311,Z2095,Z2095⟩,⟨Z2871,Z6300,Z2871,Z2871⟩⟩,⟨⟨Z492,Z3878,(R Z7616 u104 104),Z492⟩,⟨Z1280,(R Z4852 u42 42),Z1280,Z1280⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5692 u42 42),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3082,Z6611,Z3082,Z3082⟩⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,⟨Z1499,Z5007,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5848 u42 42),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3229,Z6886,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z7180,(R u65 Z116 65)⟩,⟨(R Z913 u86 86),Z4512,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1897,Z5211,Z1897,Z1897⟩,⟨Z2700,(R Z6144 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3733,(R Z7346 u104 104),(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),Z4732,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2125,Z5460,Z2125,Z2125⟩,⟨(R u49 Z2927 49),(R Z6424 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3981,(R Z7713 u104 104),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4888 u42 42),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2301,(R Z5732 u42 42),Z2301,Z2301⟩,⟨(R u63 Z3127 63),Z6668,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,Z4188,Z716,Z716⟩,⟨(R u90 Z1533 90),Z5043,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2502 u104 104),Z5866,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3255 127),Z6917,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3295 127),Z6987,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4252,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5067,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),(R Z5992 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3595,(R Z7224 u116 116),(R u100 Z180 100)⟩,⟨Z974,(R Z4622 u42 42),Z974,Z974⟩,⟨Z1980,Z5260,Z1980,Z1980⟩,⟨(R u102 Z2782 102),(R Z6208 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3794,Z7412,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1190 24),Z4771,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2187 u98 98),Z5504,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z2998 90),(R Z6540 u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u92 Z599 92),Z4034,(R Z7802 u104 104),(R u92 Z599 92)⟩,⟨(R u92 Z1426 92),Z4922,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2352,(R Z5817 u42 42),Z2352,Z2352⟩,⟨Z3191,Z6737,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7043 u98 98),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4360,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1783,Z5124,Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6040,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7256 u98 98),(R u65 Z221 65)⟩,⟨Z1063,(R Z4657 u42 42),Z1063,Z1063⟩,⟨(R Z2028 u104 104),(R Z5295 u42 42),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),Z6252,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,Z3854,Z7479,Z459⟩,⟨(R Z1257 u26 26),Z4808,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,Z5644,Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R Z6576 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4104,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,Z4964,Z1452,Z1452⟩,⟨(R u102 Z2388 102),Z5835,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3217,Z6789,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3451,Z7120,(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4468,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z5174 u42 42),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3694,Z7292,(R u102 Z288 102)⟩,⟨(R u22 Z1086 22),Z4698,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2105 u42 42),Z5439,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u24 Z2878 24),(R Z6311 u98 98),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z499 90),Z3882,(R (R Z7690 u98 98) u104 104),(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4856,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2275,Z5698,Z2275,Z2275⟩,⟨(R Z3093 u28 28),(R Z6620 u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z690,Z4145,Z690,Z690⟩,⟨Z1504,Z5011,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6902,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7185 u116 116),(R u65 Z127 65)⟩,⟨Z926,Z4531,Z926,Z926⟩,⟨(R u102 Z1906 102),Z5218,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3741,(R Z7350 u116 116),(R u79 Z346 79)⟩,⟨Z1155,(R Z4744 u42 42),Z1155,Z1155⟩,⟨Z2133,(R Z5481 u42 42),Z2133,Z2133⟩,⟨(R u113 Z2940 113),Z6447,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3990,Z7719,(R u79 Z550 79)⟩,⟨(R u90 Z1334 90),Z4892,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2313,(R Z5736 u42 42),Z2313,Z2313⟩,⟨(R u63 Z3138 63),Z6683,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z720,Z4206,Z720,Z720⟩,⟨Z1542,Z5047,Z1542,Z1542⟩,⟨(R u49 Z2509 49),Z5871,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6930,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3299 127),(R Z6996 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4324,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5072,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6004 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3615,(R Z7241 u104 104),(R u100 Z186 100)⟩,⟨(R u24 Z982 24),Z4632,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,Z5264,Z1989,Z1989⟩,⟨(R u102 Z2793 102),(R Z6221 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3805,Z7436,(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z4777 u42 42),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2192,Z5508,Z2192,Z2192⟩,⟨Z3005,(R Z6551 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u92 Z607 92),Z4044,(R Z7828 u104 104),(R u92 Z607 92)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4931,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5822 u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3197,Z6756,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R Z7050 u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z4368,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5137,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2576 113),(R Z6063 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,(R Z7273 u104 104),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z4668 u42 42),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z5300,Z2040,Z2040⟩,⟨(R u127 Z2849 127),(R Z6268 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3863,(R Z7487 u116 116),(R Z481 u42 42)⟩,⟨(R u90 Z1262 90),Z4812,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2240,Z5655,Z2240,Z2240⟩,⟨(R u127 Z3056 127),(R Z6592 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4112,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z4991,Z1478,Z1478⟩,⟨(R u102 Z2392 102),(R Z5840 u42 42),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3221,(R Z6832 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z7125 u116 116),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4486 u42 42),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5179,Z1871,Z1871⟩,⟨Z2656,Z6112,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z308 15),Z3701,Z7302,(R u15 Z308 15)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4709,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2110,Z5443,Z2110,Z2110⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6324 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z503,Z3902,(R (R Z7694 u98 98) u116 116),Z503⟩,⟨(R u90 Z1322 90),Z4878,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2281,Z5704,Z2281,Z2281⟩,⟨Z3109,(R Z6632 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z695,Z4160,Z695,Z695⟩,⟨(R u22 Z1514 22),Z5034,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2471,Z5857,Z2471,Z2471⟩,⟨(R u63 Z3247 63),Z6909,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z7191,Z139⟩,⟨Z949,Z4538,Z949,Z949⟩,⟨(R u102 Z1958 102),Z5235,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2731 113),Z6172,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3759,(R Z7360 u98 98),(R u24 Z365 24)⟩,⟨Z1174,Z4749,Z1174,Z1174⟩,⟨Z2165,(R Z5491 u42 42),Z2165,Z2165⟩,⟨(R u113 Z2958 113),Z6504,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,(R Z7730 u116 116),(R u79 Z557 79)⟩,⟨(R Z1364 u28 28),Z4899,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z5740,Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6703 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4224,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5051,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z5910,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6939 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36870 ok36870)
