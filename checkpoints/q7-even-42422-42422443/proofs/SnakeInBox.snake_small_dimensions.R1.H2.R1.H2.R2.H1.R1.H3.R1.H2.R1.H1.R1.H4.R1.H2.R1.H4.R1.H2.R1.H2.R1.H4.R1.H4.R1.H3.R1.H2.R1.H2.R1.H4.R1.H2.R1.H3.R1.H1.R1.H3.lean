import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s29476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 860280998456541222) (lf 15772377291) (lf 15772377291)) (node (lf 8121147479) (lf 8560280119092047478796) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 6198808649475800924176) (lf 13624254603) (lf 13624254603)) (node (lf 12684976269) (lf 9150449851752004452406) (lf 12684976269) (lf 12684976269)) (node (lf 1549291054346977304) (lf 122608834707526) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139104664395965) (lf 1062950674377408548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182728842672787832836) (lf 9298167898639304491024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 1098999263142862940) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 1044932977064869938) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569869) (lf 6420223628153316507676) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 909832137485139980) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980484331) (lf 846751502105542664) (lf 16980484331) (lf 16980484331)) (node (lf 3260747) (lf 1044943972181147718) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 837759150552727568) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 138549740404776) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 990896932522786854) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077785) (lf 7748461254658811691028) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537279629) (lf 8264898028930557345808) (lf 10537279629) (lf 10537279629)) (node (lf 131403384938639) (lf 9150449853951027707962) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 111063492919370) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 129749620490276) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 7895963151853741735960) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9150593986731289870426) (lf 1515577) (lf 1515577)) (node (lf 15503777959) (lf 630578720528236552) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 891813887195267128) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 100066027552796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2072765) (lf 105013292859412) (lf 2072765) (lf 2072765)) (node (lf 16040943791) (lf 990866690986934280) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 115454627168336) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 8855274920576303972398) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271053890756624) (lf 891817741525762098) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 136905641238713) (lf 8560199058696801173524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222791) (lf 7896026197850478526480) (lf 11745222791) (lf 11745222791)) (node (lf 1369129474180055056) (lf 131954281152576) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 778327) (lf 120959097602128) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 846767995316830246) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107194376) (lf 9297978751853001097240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 860285394489851912) (lf 16711622839) (lf 16711622839)) (node (lf 136904835915945) (lf 74772159692808) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227955) (lf 8707908139066776682552) (lf 3227955) (lf 3227955))) (node (node (lf 1564823) (lf 123155772080156) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 122605479329812) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132507124990184) (lf 8559955859918876213260) (lf 132507124990184) (lf 132507124990184)) (node (lf 3490145) (lf 1098999263142838360) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268778631) (lf 1080981569252753494) (lf 10268778631) (lf 10268778631)) (node (lf 127555698237606) (lf 138550143057966) (lf 127555698237606) (lf 127555698237606)) (node (lf 1089990970954113170) (lf 105015709204536) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846250171) (lf 9003074038853966594068) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 8855364976076177129488) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 131955220676686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 140752589668512) (lf 1062972121699680338) (lf 140752589668512) (lf 140752589668512)) (node (lf 3187075) (lf 1062942977796210730) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 117657945423896) (lf 10537361547) (lf 10537361547)) (node (lf 33539064487979) (lf 1044940126038065160) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943819) (lf 801715506368626696) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 945859281747066940) (lf 3375425) (lf 3375425))) (node (node (lf 10805813401) (lf 8264925063722461151272) (lf 10805813401) (lf 10805813401)) (node (lf 14430036103) (lf 122608834625572) (lf 14430036103) (lf 14430036103)) (node (lf 16577880243) (lf 846753701128798220) (lf 16577880243) (lf 16577880243)) (lf 3309933)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 9150449844055423057960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212746) (lf 1004403883113906214) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130803) (lf 828743699055018004) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 7600761199080276983824) (lf 13624369291) (lf 13624369291)) (node (lf 12617859212) (lf 123157516910646) (lf 12617859212) (lf 12617859212)) (node (lf 67626206978123) (lf 1004423676470984774) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513899808129212) (lf 990895278289027108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1243008891927830532) (lf 6715317487938654404632) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 65424633258023) (lf 131956428636256) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564517) (lf 1099005860212703327) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 8707908135768241799218) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 92369446043676) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 122604942393356) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980517101) (lf 8560136001704948105224) (lf 16980517101) (lf 16980517101)) (node (lf 3490127) (lf 990902974870585418) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483134469) (lf 1080953530431176720) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 8855446054063609479208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998051014) (lf 1044957720237375526) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66527500640313) (lf 8707691946493453205524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 6715398548333900709904) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 136351925076026) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 1044946177043005514) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 127550328864804) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 7084333434206809341976) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 9298276037806919712880) (lf 31339772715033) (lf 31339772715033)) (node (lf 66528037642341) (lf 9002641686692668473352) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 8264979100320919928860) (lf 188431) (lf 188431)) (node (lf 532543) (lf 1004396185324437524) (lf 532543) (lf 532543)) (node (lf 8855513644349823500462) (lf 8560280116893024223240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293529) (lf 129749620555856) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13356032135) (lf 1080966176089964602) (lf 13356032135) (lf 13356032135)) (node (lf 7046766629) (lf 7896071250339426730030) (lf 7046766629) (lf 7046766629)) (node (lf 12470512453668972421186) (lf 122607492530226) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1121531563521933496) (lf 990873288056635412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187857) (lf 8855274904083629555728) (lf 1187857) (lf 1187857)) (node (lf 11289668611578869858322) (lf 8855401031261475225664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827031) (lf 127550328922192) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 91265371340838) (lf 17249050873) (lf 17249050873))) (node (node (lf 101715631349909) (lf 9150422813661565763608) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526441) (lf 891817738707189768) (lf 12953526441) (lf 12953526441)) (node (lf 16175145129) (lf 1098953083654012936) (lf 16175145129) (lf 16175145129)) (node (lf 3506487) (lf 8560181066288524214332) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 8265105201110486532124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 1062972117538930708) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 76971719819276) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 9003056064037875679324) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11342651529) (lf 1135039058432458864) (lf 11342651529) (lf 11342651529)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215052822) (lf 1044957721445335096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 91264834125860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 119856431841296) (lf 10134659219) (lf 10134659219)) (node (lf 12685041813) (lf 8265123242996786741326) (lf 12685041813) (lf 12685041813)) (node (lf 827459) (lf 120952655151192) (lf 827459) (lf 827459)) (node (lf 3285391) (lf 846774591849726002) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 136349643374616) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1098953083654496264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224444023324234301610) (lf 6936804508817045258248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 1062952873400926268) (lf 3506497) (lf 3506497))) (node (node (lf 12953329817) (lf 6863008542915004121128) (lf 12953329817) (lf 12953329817)) (node (lf 1630345) (lf 6375997476) (lf 1630345) (lf 1630345)) (node (lf 9224480056519836713138) (lf 8707754992490189996044) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 56628540137479) (lf 8265069178910537269288) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611403) (lf 909832139229970470) (lf 15906611403) (lf 15906611403)) (node (lf 16577880279) (lf 1044916484390027284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206973497100812292) (lf 9297861653864642740240) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129754989936780) (lf 9150593966940080570422) (lf 129754989936780) (lf 129754989936780)) (node (lf 104576584825608357357895706) (lf 1062958376529264710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 108857557303332) (lf 1007735) (lf 1007735))) (node (node (lf 10537345173) (lf 8264843990133075312664) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 7453331383668640809016) (lf 3375385) (lf 3375385))) (node (node (lf 103914386137229) (lf 9297915703657241051164) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 122604942458892) (lf 16980091067) (lf 16980091067)) (node (lf 7584211023) (lf 909801896888844296) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 8560235117180634153034) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 9298239969427482083368) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643491687329514818043960) (lf 846758099712180244) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3154239499) (lf 95667175669776) (lf 3154239499) (lf 3154239499)) (node (lf 7583686697) (lf 113262583201856) (lf 7583686697) (lf 7583686697)) (node (lf 16980353243) (lf 1098989367538212938) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 1099005860212703268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143619751945) (lf 8855220865286147522584) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023593) (lf 1004379691844468744) (lf 66524816023593) (lf 66524816023593)) (node (lf 108807751488355205487820840) (lf 7453151213295266594824) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 1044936275599687736) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 8265006121918684200988) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 891817739512496148) (lf 1564859) (lf 1564859)) (node (lf 62129722695761) (lf 9003074032256896827400) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277149) (lf 1098999263142838352) (lf 3277149) (lf 3277149)))) (node (node (node (lf 22541666230281) (lf 1116998271643877440) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541129) (lf 9298023799943902789678) (lf 3825541129) (lf 3825541129)) (node (lf 133605361377491) (lf 1044957721042681906) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 990873288056700948) (lf 8389615675) (lf 8389615675))) (node (node (lf 5435957257) (lf 7896071233846752313360) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 9150593972437638709312) (lf 12550856883) (lf 12550856883)) (node (lf 106389051217826615441096736) (lf 129757338239056) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249018097) (lf 1098969576328790054) (lf 17249018097) (lf 17249018097))) (node (node (lf 720660063086346376) (lf 8043645190834743672856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622825) (lf 105012487913480) (lf 16711622825) (lf 16711622825)) (node (lf 8255283307) (lf 747672310840082440) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 8117477222917199183932) (lf 3277113) (lf 3277113))) (node (node (lf 4362346525) (lf 9298167905236374257692) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 122606686879780) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255332435) (lf 801717704855011340) (lf 8255332435) (lf 8255332435)) (lf 3211625))) (node (node (node (lf 1812045835) (lf 6715299469142098378768) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 9298239972726016966702) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951382) (lf 103360469008444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 93463857414180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 16443220153) (lf 9298167932724164952142) (lf 16443220153) (lf 16443220153)) (node (lf 106994141370981130044981282) (lf 127558314950744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 8560199075189475590194) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 9150566928849641881624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 122604942032908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13429788193594314408036) (lf 7748461248061741924360) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 9003002003250161090620) (lf 3211591) (lf 3211591))) (node (node (lf 15101075617) (lf 8855256902879259574312) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 12818513956) (lf 1663051) (lf 1663051)) (node (lf 1675407239156768882) (lf 76971720179724) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810573) (lf 945860936248999974) (lf 1810573) (lf 1810573)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 7084306408210998558736) (lf 9731940491) (lf 9731940491)) (node (lf 3154468879) (lf 7600923351756606799930) (lf 3154468879) (lf 3154468879)) (node (lf 9224371956933029609626) (lf 111063492853834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 111056580591652) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 6715371531134182948888) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8855446079352376918102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638257831) (lf 6936606350433440595976) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8560136028093227171896) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 8264925057125391384604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 1062954524816015372) (lf 12953559197) (lf 12953559197)) (node (lf 16175194343) (lf 1044909887320621064) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 8560280153176907939914) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 783718705078321192) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 8855256906177794457646) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 105014769680426) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775554745) (lf 8560181044298291658772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745239183) (lf 9150368766067990708240) (lf 11745239183) (lf 11745239183)) (node (lf 4362412049) (lf 9298086860234290741312) (lf 4362412049) (lf 4362412049)) (node (lf 1135030266232520860) (lf 122609640030288) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 828753596807315494) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846089) (lf 100065759117336) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511308769138242289688) (lf 122604673597448) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 13282196226605860028456) (lf 9002677715489687502856) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244331) (lf 990893079266000952) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 8265069172313467502620) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 81370236452884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161873) (lf 6936642381429482881036) (lf 7584161873) (lf 7584161873)) (node (lf 3375457) (lf 1062964968028831826) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098951421958) (lf 15033720928) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128105521160359) (lf 119858445107246) (lf 128105521160359) (lf 128105521160359)) (node (lf 133055538446547) (lf 101160438980664) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980598971) (lf 8560280123490093989908) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170764) (lf 9298023783451228373008) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308986035) (lf 9298276011418640646208) (lf 16308986035) (lf 16308986035)) (node (lf 140752589668572) (lf 122609640079442) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248952513) (lf 828755795830571050) (lf 17248952513) (lf 17248952513))) (node (node (lf 828750302635262088) (lf 9298023787849274884120) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 105012487979016) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181262891) (lf 6789203534629336137736) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 990895278289190972) (lf 3440955) (lf 3440955))) (node (node (lf 6509830169) (lf 7084333443002902364200) (lf 6509830169) (lf 6509830169)) (node (lf 14430101703) (lf 105015708942372) (lf 14430101703) (lf 14430101703)) (node (lf 16846332147) (lf 7453313345080875483148) (lf 16846332147) (lf 16846332147)) (lf 3342697))) (node (node (node (lf 5033517067) (lf 7895891089861657165840) (lf 5033517067) (lf 5033517067)) (node (lf 15771984011) (lf 7600923349557583544374) (lf 15771984011) (lf 15771984011)) (node (lf 53332287348761) (lf 909835989198389318) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245805) (lf 846777889042399268) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161436819) (lf 8265123208911926280208) (lf 14161436819) (lf 14161436819)) (node (lf 134153036562610) (lf 123159664394326) (lf 134153036562610) (lf 134153036562610)) (node (lf 1990891) (lf 134153237332056) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1044932977064804402) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477269) (lf 9298167903037351002136) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 860288693293219852) (lf 1548349) (lf 1548349)) (node (lf 1639378441399517284) (lf 8707691939896383438856) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342663) (lf 990900775847329862) (lf 3342663) (lf 3342663))) (node (node (lf 352291) (lf 8855274917277769089064) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 127558314950692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712114419) (lf 1098955282677628940) (lf 16712114419) (lf 16712114419)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1315073083908046852) (lf 7896071247040891846696) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14698504331) (lf 860285396503117862) (lf 14698504331) (lf 14698504331)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 6420169578360718196752) (lf 11476787339) (lf 11476787339)) (node (lf 15906349227) (lf 9298023804341949300790) (lf 15906349227) (lf 15906349227)) (node (lf 12691900407449987498008) (lf 1004418178912763974) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445872513900345131228) (lf 909830483788398628) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1243008891927830546) (lf 9150666003643397701648) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 1099000919389798492) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1062947375842787378) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 6715371533333206204444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 1004413776973873164) (lf 12953559227) (lf 12953559227)) (node (lf 16980484331) (lf 7748479262460251439112) (lf 16980484331) (lf 16980484331)) (node (lf 3293515) (lf 9003056051943247773766) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 864780748316999696) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 8265105207707556298792) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1004423674323501094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 828743701202665492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537279629) (lf 8855193839290336739344) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 8265069188806141919290) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718605853) (lf 111057050468426) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 134148203872292) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 8264898033328603856920) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 9298239996915272777818) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076870068535266164902) (lf 8117197971152999383048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 8707755016679445807160) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 9150404801462079504412) (lf 270359) (lf 270359)) (node (lf 16980091037) (lf 122605478903828) (lf 16980091037) (lf 16980091037)) (node (lf 16040911055) (lf 1044909887320686600) (lf 16040911055) (lf 16040911055)) (node (lf 3178841) (lf 990907372917112912) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355835527) (lf 11678277678) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 9297996778346138517550) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1004411580500721714) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 8707773011286746021908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892706439) (lf 8855256889685120040976) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862459121680) (lf 136352327729216) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 778319) (lf 120952655151184) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 8560136018197622521894) (lf 8657969249) (lf 8657969249))) (node (node (lf 84122774184073) (lf 7084387477402337886232) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 1004400582565707784) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638257833) (lf 74772696563720) (lf 15638257833) (lf 15638257833)) (node (lf 3277107) (lf 9003074058645175894072) (lf 3277107) (lf 3277107))) (node (node (lf 1826967) (lf 131951865233436) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 1004423673115541524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140753663541484) (lf 8707529812508821061644) (lf 140753663541484) (lf 140753663541484)) (node (lf 3514795) (lf 1062977062656868440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342520455) (lf 1008926174237950042) (lf 11342520455) (lf 11342520455)) (node (lf 127554691580040) (lf 8265105211006091182126) (lf 127554691580040) (lf 127554691580040)) (node (lf 1761367) (lf 122607895248952) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 828753594659684388) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 9150512881256066826256) (lf 3422724115) (lf 3422724115)) (node (lf 12685090995) (lf 136353267253326) (lf 12685090995) (lf 12685090995)) (node (lf 843877) (lf 1098993770618060882) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 990885382684606506) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 119856968712216) (lf 12550643867) (lf 12550643867)) (node (lf 67624059232307) (lf 1044957718224109576) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 8560235109484052758588) (lf 3408193) (lf 3408193))) (node (node (lf 10805813393) (lf 8855220874082240544808) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 111063492804644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 846753701665669132) (lf 16846315731) (lf 16846315731)) (lf 3342701)))) (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 9298023796645367906344) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810635) (lf 860290894061338662) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 846758097832935444) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (node (lf 15839232170) (lf 131953610063926) (lf 15839232170) (lf 15839232170)) (node (lf 51133398212635) (lf 1044943978019749958) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 1044938474622779428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86321931657363) (lf 7084252369413516525592) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 1099005867393450088) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 9003056040948131495986) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 8264898035527627112476) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548475) (lf 1004418175020449804) (lf 1548475) (lf 1548475)) (node (lf 1974509) (lf 8707709954294892953608) (lf 1974509) (lf 1974509)) (node (lf 3178833) (lf 1044946171204337738) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 1134996725959720976) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 9150593959243499175976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 999912930287337614) (lf 1062954526560845862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445950943320) (lf 7305757411287486660628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1140973575) (lf 6862972500923845558288) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 138550948364346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861148) (lf 1044957722653294666) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 129749620555812) (lf 2023615) (lf 2023615))) (node (node (lf 14429905047) (lf 95667712540696) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 105014501302310) (lf 66524279136297) (lf 66524279136297)) (node (lf 66527500738601) (lf 666607514057605128) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 945857082321141816) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 8855274910680699322396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 8707854069482969071624) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 134148203937872) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 8265006131814288850990) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470404365078690807826) (lf 1004418177570586674) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315186360) (lf 1044916484390387732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140957193) (lf 9297996761853464100880) (lf 1140957193) (lf 1140957193)) (node (lf 11289920815357227327522) (lf 9150548936441364922432) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1827023) (lf 127558314950736) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 990883183661285414) (lf 17249050865) (lf 17249050865))) (node (node (lf 101715094446217) (lf 7600923333064909127704) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 1004411577682149384) (lf 12953526425) (lf 12953526425)) (node (lf 16712016041) (lf 6789149491433807593480) (lf 16712016041) (lf 16712016041)) (node (lf 3522871) (lf 8707755018878469062716) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 8265123215508996046876) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1098959680724262932) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 1044912086343516172) (lf 7852679251) (lf 7852679251)) (node (lf 3260771) (lf 9003074085033454960744) (lf 3260771) (lf 3260771)))) (node (node (node (lf 756688309946753158) (lf 5756068777307456864272) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10994736874783047434250) (lf 9150593962542034059310) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 1062972119954849848) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 91265370996772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (node (lf 16443220147) (lf 8855419053356566134862) (lf 16443220147) (lf 16443220147)) (node (lf 876647) (lf 122610311200856) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8560136024794692288562) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 138548666662936) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1099000913752653832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1941613) (lf 7305739390291907379208) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 1098981670956761148) (lf 3522881) (lf 3522881))) (node (node (lf 15100813465) (lf 7084369471799921393704) (lf 15100813465) (lf 15100813465)) (node (lf 15637995657) (lf 14965932068) (lf 15637995657) (lf 15637995657)) (node (lf 2007157) (lf 909804095912099852) (lf 2007157) (lf 2007157)) (lf 3195253)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 8855364989270316662824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832722061) (lf 1004413778718703654) (lf 14832722061) (lf 14832722061)) (node (lf 16577880247) (lf 1098959680723779604) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930122) (lf 6420223621556246741008) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15839232140) (lf 9150666024534118629430) (lf 15839232140) (lf 15839232140)) (node (lf 9224371956933029675210) (lf 1062972120894373958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 1044943972181000228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85772108734610) (lf 9150287705672744402968) (lf 85772108734610) (lf 85772108734610)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040927463) (lf 630578717038575624) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 846777890384609336) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 6862972507520915324956) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581245) (lf 1004423672578670604) (lf 1581245) (lf 1581245)) (node (lf 7584210991) (lf 8560199052099731406856) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 990902974870650954) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (node (lf 2751782949) (lf 9298275998224501112872) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 860288695306485802) (lf 62128917192783) (lf 62128917192783)) (node (lf 113643749955258445145505848) (lf 8117414150532183326740) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154239495) (lf 7895990169053459496976) (lf 3154239495) (lf 3154239495)) (node (lf 4362461201) (lf 8265069192104676802624) (lf 4362461201) (lf 4362461201)) (node (lf 14832853149) (lf 1099000918181838922) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 1099008059235991588) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 9150368770466037219352) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 860268901815189512) (lf 66524816023577) (lf 66524816023577)) (node (lf 13282160193960349040680) (lf 666607517010395144) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260711) (lf 1062950674377605176) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1004411578487455764) (lf 1564855) (lf 1564855)) (node (lf 7584194665) (lf 666609713080860684) (lf 7584194665) (lf 7584194665)) (node (lf 3293533) (lf 1062977062656868432) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9739988966106397196292) (lf 13825761358) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897705) (lf 113261375242286) (lf 7046897705) (lf 7046897705)) (node (lf 120410953375891) (lf 1062954527366152242) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 1044916484390453268) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 8265006115321614434320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 9298167925027583557696) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095537184) (lf 134148203995216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 990883183661350950) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302635278484) (lf 8265006119719660945432) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 74773166686216) (lf 16711622809) (lf 16711622809)) (node (lf 7315742795) (lf 8117315064743311228936) (lf 7315742795) (lf 7315742795)) (node (lf 3309881) (lf 8560199080687033729084) (lf 3309881) (lf 3309881))) (node (node (lf 6509830173) (lf 9298239962830412316700) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 105014769303588) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332403) (lf 8560090967907697573900) (lf 8255332403) (lf 8255332403)) (lf 3228009))) (node (node (node (lf 2885787659) (lf 7084234350616960499728) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 7084387493895012302902) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553853078) (lf 105015977639996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 97861903990820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 8265105194513416765456) (lf 14161207443) (lf 14161207443)) (node (lf 16443187349) (lf 9150666037728258162766) (lf 16443187349) (lf 16443187349)) (node (lf 1925351) (lf 129755190755416) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 9002920932959310135346) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 9298140881439586730008) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 860278797688422412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13429788193594314408036) (lf 828737104132898824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 8707908141265799938108) (lf 3227975) (lf 3227975))) (node (node (lf 8265006124671490523280) (lf 9150404808059149271080) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519692063694914) (lf 14965997604) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1675405039932162148) (lf 990868890010124300) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 734172510832263184) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 123156577386536) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941645) (lf 1004418176765280294) (lf 1941645) (lf 1941645)) (node (lf 9150697582724241866934) (lf 7305739396888977145876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246859) (lf 7600815242275805528080) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 111057050402890) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 5906235428) (lf 2105567) (lf 2105567))) (node (node (lf 10268893331) (lf 7084306412609045069848) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 9298167937122211463254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040911047) (lf 7305541231908302716936) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8707709980683172020280) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 8855220867485170778140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 1062972117002059788) (lf 16980123837) (lf 16980123837)) (node (lf 16175194319) (lf 1062924286098538504) (lf 16175194319) (lf 16175194319)) (node (lf 3293523) (lf 8707854105766852788298) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10134560903) (lf 864783498371137576) (lf 10134560903) (lf 10134560903)) (node (lf 3825541159) (lf 7084387489496965791790) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756686) (lf 1004423674591936554) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136905775456441) (lf 8707754996888236507156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892722831) (lf 9297942718657935556624) (lf 13892722831) (lf 13892722831)) (node (lf 7583834153) (lf 117660629778496) (lf 7583834153) (lf 7583834153)) (node (lf 1826911) (lf 12818514000) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8560118003799113007142) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 8264961083723387158552) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953526455) (lf 860278797419986952) (lf 12953526455) (lf 12953526455)) (node (lf 136905372803303) (lf 747672307484622856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 1044936275599753272) (lf 3244337) (lf 3244337))) (node (node (lf 1564827) (lf 8855364982673246896156) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 122605479264276) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 111225898279995991999184976) (lf 7305577262904345001996) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3408225) (lf 8707908153360427843666) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098951421956) (lf 16107044899) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 128104447402121) (lf 123156980039726) (lf 128104447402121) (lf 128104447402121)) (node (lf 119861130453138) (lf 105015709139000) (lf 119861130453138) (lf 119861130453138)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662170760) (lf 113259361976336) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308920467) (lf 117661569302606) (lf 16308920467) (lf 16308920467)) (node (lf 123709958095008) (lf 1004423677276291154) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248821441) (lf 846770193803214890) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959660571) (lf 113259898847256) (lf 3959660571) (lf 3959660571)) (node (lf 136901614182553) (lf 74773166751752) (lf 136901614182553) (lf 136901614182553)) (node (lf 16040960235) (lf 6936777487219280986120) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1044938474622943292) (lf 3506491) (lf 3506491))) (node (node (lf 4362346513) (lf 7600842277067709333544) (lf 4362346513) (lf 4362346513)) (node (lf 15503843527) (lf 122607894986788) (lf 15503843527) (lf 15503843527)) (node (lf 16443662547) (lf 828739302619283468) (lf 16443662547) (lf 16443662547)) (lf 3178861))) (node (node (node (lf 9597722763) (lf 8264825971336519286800) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 105565330604086) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526426882073) (lf 1004413780866187334) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 101160438923300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 8855419019271705673744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 131955757547606) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990819) (lf 134155384815704) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1062947375842721842) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 9150666008041444212760) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 1004403881369075724) (lf 35738222026781) (lf 35738222026781)) (node (lf 1639378441600868452) (lf 9002839845076273135624) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162443) (lf 1098987168514834502) (lf 3162443) (lf 3162443))) (node (node (lf 417827) (lf 9150422822457658785832) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 129755190755364) (lf 14698537163) (lf 14698537163)) (node (lf 16980549875) (lf 8560235083095773691916) (lf 16980549875) (lf 16980549875)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 1315106069458231330) (lf 8265006128515753967656) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15772246155) (lf 1004400584578973734) (lf 15772246155) (lf 15772246155)) (node (lf 7986798647) (lf 9003056020057410568204) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624270987) (lf 6862891436130552741904) (lf 13624270987) (lf 13624270987)) (node (lf 15906201741) (lf 7896134305132256542774) (lf 15906201741) (lf 15906201741)) (node (lf 1794139) (lf 108858027212870) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 103359462211620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1243006692703223812) (lf 9298239956233342550032) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796951) (lf 136354072559706) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852630117) (lf 1062977068226936936) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1098976173398622258) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 6862945485923151052828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559227) (lf 105012756348940) (lf 12953559227) (lf 12953559227)) (node (lf 1941739) (lf 846751502642413576) (lf 1941739) (lf 1941739)) (node (lf 3342667) (lf 9003074066341757288518) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 927831143100301328) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 8855401018067335692328) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1044940128051331110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305946681) (lf 8117396136133673811988) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187981) (lf 9150341744470226436112) (lf 1187981) (lf 1187981)) (node (lf 1071961176664260774) (lf 123157785346106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 122609103208522) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 1044950569250865188) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 8855193843688383250456) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558553) (lf 9150666047623862812768) (lf 35737953558553) (lf 35737953558553)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 909828285167910968) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 7084387479601361141788) (lf 270351) (lf 270351)) (node (lf 16980091037) (lf 860278798225293332) (lf 16980091037) (lf 16980091037)) (node (lf 16040911023) (lf 1062924286098604040) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 120952453791824) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208417415) (lf 864791194952532022) (lf 11208417415) (lf 11208417415)) (node (lf 3825541157) (lf 7600923345159537033262) (lf 3825541157) (lf 3825541157)) (node (lf 50033618214931) (lf 1004413779524010034) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445854497302812360888) (lf 9002920916466635718676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892968591) (lf 9150404794865009737744) (lf 13892968591) (lf 13892968591)) (node (lf 1369155863667081232) (lf 138551351017536) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1843423) (lf 122610311200848) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 891803991053746214) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715094462601) (lf 102264782405656) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 860288693024784392) (lf 101717107875993) (lf 101717107875993)) (node (lf 16712081641) (lf 990866690986508296) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 891816085681651772) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 136349911810076) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 1044957719029415956) (lf 581699) (lf 581699)) (node (lf 140753663541480) (lf 9002677717688710758412) (lf 140753663541480) (lf 140753663541480)) (node (lf 3539297) (lf 1099008059235991640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10268844169) (lf 1080983768276009050) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279962468488) (lf 8855401021365870575662) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106587207) (lf 1004423675531460664) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 846767993437601828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 9298086833846011674640) (lf 5570207763) (lf 5570207763)) (node (lf 12416606357) (lf 138552290541646) (lf 12416606357) (lf 12416606357)) (node (lf 876645) (lf 1099000918718709842) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 828760193340211250) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 123155503644696) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 1062954524547579912) (lf 32439015923739) (lf 32439015923739)) (node (lf 16846250155) (lf 8707664918298619166728) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 990895278289256508) (lf 3440961) (lf 3440961))) (node (node (lf 12953329821) (lf 9150368779262130241576) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442438) (lf 122609103093796) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846315699) (lf 8560136003903971360780) (lf 16846315699) (lf 16846315699)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 113260972589096) (lf 1368103) (lf 1368103)) (node (lf 1941707) (lf 891817740720455718) (lf 1941707) (lf 1941707)) (node (lf 16712130775) (lf 81369229459476) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 8264843985735028801552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15839084684) (lf 136351656640566) (lf 15839084684) (lf 15839084684)) (node (lf 50033349713947) (lf 1044943972181205062) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872510601273245884) (lf 1062952873400696868) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274567) (lf 1099008059235991647) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 9003074055346641010738) (lf 3293461) (lf 3293461))) (node (node (lf 88521223348365) (lf 8855193845887406506012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 105012756414476) (lf 12685107357) (lf 12685107357)) (node (lf 2072813) (lf 9002857859474782650376) (lf 2072813) (lf 2072813)) (node (lf 3211601) (lf 1062960569982255178) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 9298167911833444024360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998050958) (lf 1062972118746890278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950943288) (lf 7453331363877431509012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154255887) (lf 7084333429808762830864) (lf 3154255887) (lf 3154255887)) (node (lf 4362461225) (lf 9298167921729048674362) (lf 4362461225) (lf 4362461225)) (node (lf 15101305051) (lf 1062960575552520266) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 134148203937828) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 122610311200831) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642281) (lf 6789068426640514777096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 101160975990840) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 7600923335263932383260) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 860288693830090772) (lf 516151) (lf 516151)) (node (lf 62129856946281) (lf 8707908112678497615880) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490139) (lf 1044956066809086032) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 8855301942174068244526) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512451469747699730) (lf 105015306551346) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410180968632) (lf 1062930883168305172) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 44531361882121) (lf 7600923328666862616592) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 8265123235300205346880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843297) (lf 129755190755408) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 1044926379995037734) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715631349897) (lf 105563317338136) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 909832137216704520) (lf 16711688377) (lf 16711688377)) (node (lf 1117024664621465768) (lf 6936723444023752441864) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178809) (lf 909830484191166524) (lf 3178809) (lf 3178809))) (node (node (lf 2214830105) (lf 8855419025868775440412) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 1099000914557960212) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 1062926485121433612) (lf 7852679219) (lf 7852679219)) (lf 3309923))) (node (node (node (lf 1138699) (lf 6198790635077291409424) (lf 1138699) (lf 1138699)) (node (lf 10994736881380117200906) (lf 9298167915131978907694) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 1004411581171810364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 990883183660941348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 8855446074954330406990) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 127556167467096) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 891810588123512882) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 8855401009271242670104) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 1004384090159480844) (lf 103916399648939) (lf 103916399648939)) (node (lf 68727060930667) (lf 7453313342881852227592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 8560280145480326545468) (lf 3547567) (lf 3547567))) (node (node (lf 12953329809) (lf 100066832859176) (lf 12953329809) (lf 12953329809)) (node (lf 1908873) (lf 115461539381284) (lf 1908873) (lf 1908873)) (node (lf 68727597867123) (lf 9002920912068589207564) (lf 68727597867123) (lf 68727597867123)) (lf 3228021)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9150512894450206359592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 105014501179430) (lf 15906463885) (lf 15906463885)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094170578948) (lf 6715371526736136437776) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 9298239977124063477814) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 1098987168514957382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 1062958370958917668) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 9297861658262689251352) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 8265123247394833252438) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577798375) (lf 6124949611188743929864) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 846777890921480248) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730837) (lf 7084333436405832597532) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559197) (lf 1044940126306500620) (lf 12953559197) (lf 12953559197)) (node (lf 7449927727) (lf 74772696924168) (lf 7449927727) (lf 7449927727)) (node (lf 3162451) (lf 1044946171204403274) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764917767) (lf 1080953530968047640) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 7084369475098456277038) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 891817740988891178) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955257345633878072) (lf 8560136008302017871892) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956875) (lf 8264925050528321617936) (lf 9731956875) (lf 9731956875)) (node (lf 7583834159) (lf 8855365002464456196160) (lf 7583834159) (lf 7583834159)) (node (lf 16980386013) (lf 115461539381328) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 9002812839971183280166) (lf 8658067577) (lf 8658067577))) (node (node (lf 48929945329673) (lf 6863008534118911098904) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 1004384089891045384) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196222757368004648) (lf 8559955857719852957704) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 1098979471933440056) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 9150449837458353291292) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 7584194641) (lf 6567707499954620760076) (lf 7584194641) (lf 7584194641)) (node (lf 3342685) (lf 1099005860212703312) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9740061023700435124228) (lf 1008919577168183374) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 8855364992568851546158) (lf 7046766601) (lf 7046766601)) (node (lf 133605092909203) (lf 1004411580903374904) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 1062930883168370708) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 8855301925681393827856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308953267) (lf 9150666030031676768320) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471084095471648) (lf 134155384815696) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018049) (lf 1044926379995103270) (lf 17249018049) (lf 17249018049))) (node (node (lf 828746454143238280) (lf 8855301930079440338968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 122604673957896) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 8707773033276978577468) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 6715398561528040243240) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 105015306240036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 9002812825677532119052) (lf 7718199347) (lf 7718199347)) (lf 3260777))) (node (node (node (lf 5033271307) (lf 7600743184681767469072) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 9150422830154240180278) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 1004423675799896124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 1062947375842476068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 8855401004873196158992) (lf 12013756563) (lf 12013756563)) (node (lf 16443220117) (lf 9298239990318203011150) (lf 16443220117) (lf 16443220117)) (node (lf 1990887) (lf 129749620613208) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 97862441107506) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 8855446045267516456984) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 1004393985764278284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1639371844329750628) (lf 8117396129536604045320) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260743) (lf 9003056046445689634876) (lf 3260743) (lf 3260743))) (node (node (lf 303139) (lf 9297978760649094119464) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 122610311200804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1675407238955417700) (lf 1044912086343876620) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611341) (lf 105014501244966) (lf 15906611341) (lf 15906611341)) (node (lf 2039929) (lf 7453313349478921994260) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 92368640737296) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 8265006138411358617658) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 122609103142986) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 120952453726244) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 7600815246673852039192) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 9150666042126304673878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 9002857885863061717048) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615939724) (lf 6863008536317934354460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 1098955282677751820) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175194287) (lf 1098953083654373384) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 9003056054142271029322) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 1008898686447255592) (lf 11208302727) (lf 11208302727)) (node (lf 2751782921) (lf 102266258800686) (lf 2751782921) (lf 2751782921)) (node (lf 1513262256791076880) (lf 1044940128319766570) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303956283625) (lf 9002902902068126203924) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222795) (lf 7084369458605781860368) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 119859653066816) (lf 7583637521) (lf 7583637521)) (node (lf 794719) (lf 6376063056) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 8707691956389057855526) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252196339615170568) (lf 8855256894083166552088) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639145) (lf 1004393985495842824) (lf 12416639145) (lf 12416639145)) (node (lf 16175145191) (lf 828737101985251336) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 1062950674377670712) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 117658213859356) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151800) (lf 1004418175557320724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153054011731837160) (lf 666609716033650700) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3440993) (lf 1044956066809086040) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9731907719) (lf 16107462768) (lf 9731907719) (lf 9731907719)) (node (lf 128105521160329) (lf 131953073193006) (lf 128105521160329) (lf 128105521160329)) (node (lf 133055269986450) (lf 101161445752888) (lf 133055269986450) (lf 133055269986450)) (node (lf 16846315707) (lf 8707908119275567382548) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662154376) (lf 7896134284241535614992) (lf 87970662154376) (lf 87970662154376)) (node (lf 133602945163411) (lf 119860592590926) (lf 133602945163411) (lf 133602945163411)) (node (lf 1153045214564941984) (lf 1044950569250971730) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482761497348356702400) (lf 909820588586516522) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6107144219) (lf 8265069170114444247064) (lf 6107144219) (lf 6107144219)) (node (lf 9150449853405433495704) (lf 122604674023432) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15906726091) (lf 7453286321284087955464) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 1062952873400860732) (lf 3522875) (lf 3522875))) (node (node (lf 6509830161) (lf 95668786282536) (lf 6509830161) (lf 6509830161)) (node (lf 13893165191) (lf 122608163455012) (lf 13893165191) (lf 13893165191)) (node (lf 16443662515) (lf 828739303156154380) (lf 16443662515) (lf 16443662515)) (lf 3195245))) (node (node (node (lf 10403029131) (lf 8855121781696298680336) (lf 10403029131) (lf 10403029131)) (node (lf 129204361715851) (lf 8265006136212335362102) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526963769369) (lf 108864469598278) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527069) (lf 101160975794212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220629) (lf 8855446040869469945872) (lf 1220629) (lf 1220629)) (node (lf 134153036513428) (lf 136353804124246) (lf 134153036513428) (lf 134153036513428)) (node (lf 133056612319394) (lf 1044957723861254236) (lf 133056612319394) (lf 133056612319394)) (node (lf 3195149) (lf 1098976173398556722) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 9298239960631389061144) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 891817738975625228) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175177963) (lf 7305757404690416893960) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 8560235114981610897478) (lf 3195211) (lf 3195211))) (node (node (lf 1368227) (lf 9297996775047603634216) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 129757338239012) (lf 15772278987) (lf 15772278987)) (node (lf 16980582645) (lf 1044912086343942156) (lf 16980582645) (lf 16980582645)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 8855301938875533361192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 860288695038050342) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 9003074034455920082956) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 7084252365015470014480) (lf 11476885643) (lf 11476885643)) (node (lf 15906349197) (lf 9150512902146787754038) (lf 15906349197) (lf 15906349197)) (node (lf 51133398278219) (lf 122608834773062) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 103359999082532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1243008891726479364) (lf 9298275985030361579536) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693605) (lf 1062977070374420584) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 8560280139982768406578) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 7084306414808068325404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 76972189941772) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980517101) (lf 8117414143935113560072) (lf 16980517101) (lf 16980517101)) (node (lf 3457359) (lf 111056580640842) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409392645) (lf 1008895936393117712) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 9150548923247225389096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813078204559) (lf 1044926379995160614) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926621024345) (lf 8560117993903508357140) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1286285) (lf 9297915697060171284496) (lf 1286285) (lf 1286285)) (node (lf 1071961176664260750) (lf 131953878499386) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846489067610) (lf 1004423676739420234) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023663) (lf 120952453791780) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 9150341748868272947224) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 9298240000213807661152) (lf 66524816023607) (lf 66524816023607)) (node (lf 66527500754985) (lf 8707493781512778776584) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 909828285704781880) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 102265050841116) (lf 221199) (lf 221199)) (node (lf 1564735) (lf 1004393986301149204) (lf 1564735) (lf 1564735)) (node (lf 16040714415) (lf 1098953083654438920) (lf 16040714415) (lf 16040714415)) (node (lf 3227993) (lf 127550328864848) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13355901063) (lf 1080963977066709046) (lf 13355901063) (lf 13355901063)) (node (lf 2751766537) (lf 105564793733166) (lf 2751766537) (lf 2751766537)) (node (lf 63228026183699) (lf 105015306485810) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315284664) (lf 81369766690836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842263877932630150) (lf 7084387473004291375120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 8265105220901695832128) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 127556167467088) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 891803991590617126) (lf 8657838145) (lf 8657838145))) (node (node (lf 88520954912905) (lf 8043618169236979400728) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 1004403881100640264) (lf 136901614297241) (lf 136901614297241)) (node (lf 136905372803241) (lf 1044909887320260616) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 891816086218522684) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 138548935098396) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 1062954525352886292) (lf 614467) (lf 614467)) (node (lf 140753663525096) (lf 76971182948364) (lf 140753663525096) (lf 140753663525096)) (node (lf 3162467) (lf 8707908158857985982556) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342585993) (lf 1080987066810892384) (lf 11342585993) (lf 11342585993)) (node (lf 127555698237576) (lf 9150548926545760272430) (lf 127555698237576) (lf 127555698237576)) (node (lf 103367511432038939215151126) (lf 1044936275599810616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 891803990382395428) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 117657408552976) (lf 5570453523) (lf 5570453523)) (node (lf 16443187379) (lf 8855401038958056620110) (lf 16443187379) (lf 16443187379)) (node (lf 942181) (lf 120959097602136) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619))) (node (node (lf 12550627475) (lf 131951596797976) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 1062972116733624328) (lf 67623924949035) (lf 67623924949035)) (node (lf 15772246187) (lf 9002812823478508863496) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 1044938474623008828) (lf 3473729) (lf 3473729))) (node (node (lf 15100813469) (lf 9297942731852075089960) (lf 15100813469) (lf 15100813469)) (node (lf 1908935) (lf 12818448420) (lf 1908935) (lf 1908935)) (node (lf 16309182643) (lf 891789697402585100) (lf 16309182643) (lf 16309182643)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 7896134297435675148328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663117) (lf 1004411579695415334) (lf 1663117) (lf 1663117)) (node (lf 16712130743) (lf 81369766330388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 8855139796094808195088) (lf 1155085) (lf 1155085)) (node (lf 129754989936780) (lf 138550679928886) (lf 129754989936780) (lf 129754989936780)) (node (lf 104575551798932480008470554) (lf 1044957722384859206) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 108857020432420) (lf 1056887) (lf 1056887))) (node (node (lf 10537312403) (lf 8043483061248158040088) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 136355548954736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7047274535) (lf 1099008066416705644) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 7305757431078695960632) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638229) (lf 9150341751067296202780) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091067) (lf 76972190007308) (lf 16980091067) (lf 16980091067)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 1098989367538090058) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 9150666016837537234984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 1098983323579875366) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950812216) (lf 846758099175309332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301739535) (lf 7600842263873569800208) (lf 5301739535) (lf 5301739535)) (node (lf 3154452497) (lf 9298239979323086733370) (lf 3154452497) (lf 3154452497)) (node (lf 139103322218715) (lf 1062972121162809418) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 1062977062656868388) (lf 1958079) (lf 1958079))) (node (node (lf 13745439023113) (lf 8264925054926368129048) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 860264503768612872) (lf 35737953443865) (lf 35737953443865)) (node (lf 13282196226605860044900) (lf 6936642379230459625480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 990893079265935416) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 105563585773596) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 1004403881905946644) (lf 1581247) (lf 1581247)) (node (lf 70926084186217) (lf 9003056017858387312648) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178845) (lf 1062970465587003472) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13745036271621) (lf 1080969474624847936) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 9150449847353957941294) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668770955282) (lf 1004423675128807474) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 1098959680724140052) (lf 8389615707) (lf 8389615707))) (node (node (lf 5435957261) (lf 105562780467216) (lf 5435957261) (lf 5435957261)) (node (lf 11289920815357025861650) (lf 8855446067257749012544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555800657) (lf 129749620613200) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050817) (lf 1062940778772955174) (lf 17249050817) (lf 17249050817))) (node (node (lf 6789122479188201341064) (lf 7896071238244798824472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 1004413776705437704) (lf 12416524441) (lf 12416524441)) (node (lf 1925227) (lf 747672310303211528) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 909830484728037436) (lf 3211577) (lf 3211577))) (node (node (lf 2214830097) (lf 8855446047466539712540) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 105014500835364) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896947) (lf 747674509863337996) (lf 7986896947) (lf 7986896947)) (lf 3178857))) (node (node (node (lf 1006739467) (lf 6420151563962208682000) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 9150666020136072118318) (lf 12550791339) (lf 12550791339)) (node (lf 999917328870719638) (lf 105015977574460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 1044926379994693668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (node (lf 12685090965) (lf 9150593980134220103758) (lf 12685090965) (lf 12685090965)) (node (lf 942187) (lf 127550328922200) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 8265123213309972791320) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 105012755988492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68727060930661) (lf 828737103596027912) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 8707854098070271393852) (lf 3162439) (lf 3162439))) (node (node (lf 15100813457) (lf 8264961092519480180776) (lf 15100813457) (lf 15100813457)) (node (lf 15570878600) (lf 122609640030244) (lf 15570878600) (lf 15570878600)) (node (lf 13724936103172250681444) (lf 945832893065330700) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1941725) (lf 122606687223846) (lf 1941725) (lf 1941725)) (node (lf 16577781943) (lf 6789203541226405904404) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930116) (lf 6862945479326081286160) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3154468903) (lf 9298276005921082507318) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675162) (lf 1099000917913403462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 111056043720740) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 6420223625954293252120) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 9150566962934502342742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638257863) (lf 6789032397843495747592) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 8117414170323392626744) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 95667980976156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980123837) (lf 1044957718492545036) (lf 16980123837) (lf 16980123837)) (node (lf 16175194347) (lf 990866690986868744) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 1062960569982320714) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 100067235512366) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 105014769614890) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775554793) (lf 8707709960891962720276) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956871) (lf 8855220860888101011472) (lf 9731956871) (lf 9731956871)) (node (lf 7583686673) (lf 9150512907644345892928) (lf 7583686673) (lf 7583686673)) (node (lf 15101304989) (lf 115455096930384) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 828753596270444582) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846101) (lf 7084369463003828371480) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511308765289750265880) (lf 105012487553032) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 13282196226605860044840) (lf 8707529810309797806088) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162411) (lf 8707809059874974351416) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 113260167282716) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 105013293219860) (lf 1581121) (lf 1581121)) (node (lf 8657969257) (lf 6789068428839538032652) (lf 8657969257) (lf 8657969257)) (node (lf 3318163) (lf 1099008059235991632) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 1080977171206242382) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 117659421818926) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 1004413779926663224) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 1098959680724205588) (lf 16980599003) (lf 16980599003))) (node (node (lf 79724123619464) (lf 9150449830861283524624) (lf 79724123619464) (lf 79724123619464)) (node (lf 12550824083) (lf 9298239982621621616704) (lf 12550824083) (lf 12550824083)) (node (lf 106390194929471083827036192) (lf 115461539430482) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952545) (lf 828755795293700138) (lf 17248952545) (lf 17248952545))) (node (node (lf 828750302635278472) (lf 9150449835259330035736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184553) (lf 1004418174752014344) (lf 136902151184553) (lf 136902151184553)) (node (lf 7449960491) (lf 8560054936911655288840) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 103359999246396) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 6862972514117985091624) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 122607492284452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 7305739392490930634764) (lf 16577896691) (lf 16577896691)) (lf 3309929))) (node (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (node (lf 15772115115) (lf 9297996782744185028662) (lf 15772115115) (lf 15772115115)) (node (lf 66526963769431) (lf 1044957721713770556) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672121417788) (lf 1098976173398310948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 9150548910053085855760) (lf 14161240211) (lf 14161240211)) (node (lf 103366442500244) (lf 119861129461846) (lf 103366442500244) (lf 103366442500244)) (node (lf 1892515) (lf 129757338239064) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 990889780731052082) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025429) (lf 9150593950447406153752) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227823600260169882) (lf 860280996711710732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1639378441600868458) (lf 8560117987306438590472) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293511) (lf 108857557385286) (lf 3293511) (lf 3293511))) (node (node (lf 319523) (lf 7084387486198430908456) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 127556167467044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1675407239156768868) (lf 1062926485121794060) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3375481)))) (node (node (node (node (lf 89070240874630) (lf 819744752043212816) (lf 89070240874630) (lf 89070240874630)) (node (lf 100616656707719) (lf 136350717116456) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682572) (lf 122606687289382) (lf 129757137682572) (lf 129757137682572)) (node (lf 66528440295513) (lf 828743700665794580) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1155211) (lf 7895963147455695224848) (lf 1155211) (lf 1155211)) (node (lf 131403384971407) (lf 8855301948771138011194) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 1004418179181199434) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 127550328799268) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 92369177608216) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 8855446081551400173658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781927) (lf 630578719991365640) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 891813886658396216) (lf 3408159) (lf 3408159))) (node (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1099000914021089292) (lf 1548445) (lf 1548445)) (node (lf 16040943823) (lf 8560235080896750436360) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 9003074068540780544074) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 1080956280485314600) (lf 13355786375) (lf 13355786375)) (node (lf 7046766631) (lf 8264979110216524578862) (lf 7046766631) (lf 7046766631)) (node (lf 1513271052884099088) (lf 1044957720505810986) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303956283577) (lf 909808493958610964) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706443) (lf 100065222246416) (lf 13892706443) (lf 13892706443)) (node (lf 7583834129) (lf 123158187999296) (lf 7583834129) (lf 7583834129)) (node (lf 778331) (lf 14965997648) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 846767994779959334) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252200188107210760) (lf 9150404799263056248856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 860280996443275272) (lf 12416639129) (lf 12416639129)) (node (lf 16712016103) (lf 846751500763168776) (lf 16712016103) (lf 16712016103)) (node (lf 3195187) (lf 1098979471933505592) (lf 3195187) (lf 3195187))) (node (node (lf 1237135) (lf 119857237147676) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 105013293285396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153054011731837160) (lf 666609716570521612) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3473761) (lf 1062970465587003480) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (node (lf 101166412513416) (lf 136351119769646) (lf 101166412513416) (lf 101166412513416)) (node (lf 133055538421906) (lf 122607895183416) (lf 133055538421906) (lf 133055538421906)) (node (lf 16846250203) (lf 9003056024455457079316) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 8265069165716397735952) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 123159127523406) (lf 133603213598867) (lf 133603213598867)) (node (lf 1153045214564941984) (lf 1044957723190165586) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 93464394596394) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 9150512885654113337368) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 1004423672310235144) (lf 1531963) (lf 1531963)) (node (lf 15906726059) (lf 801715505831755784) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1098981670956695612) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 7895990182247599030312) (lf 6510092321) (lf 6510092321)) (node (lf 15503909063) (lf 108864469516324) (lf 15503909063) (lf 15503909063)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275)) (lf 3244397))) (node (node (node (lf 11476770955) (lf 9150269686876188377104) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 8855301946572114755638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956297302) (lf 108858027147334) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139104664527037) (lf 1044936275599491108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182728842672787832836) (lf 9150593946049359642640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134153036562580) (lf 138552827412566) (lf 134153036562580) (lf 134153036562580)) (node (lf 7315726437) (lf 1062972122370768988) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 990889780731117618) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 9298275989428408090648) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1004411577950584844) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175177963) (lf 7453331357280361742344) (lf 16175177963) (lf 16175177963)) (node (lf 3244363) (lf 990900775847395398) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 7600923341861002149928) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 134155384815652) (lf 13893197963) (lf 13893197963)) (node (lf 138555110105330) (lf 1062926485121859596) (lf 138555110105330) (lf 138555110105330)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p29476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfce1e383f2889f0f2422744d3897a134a268c4bd09a1432e0ef90ca8cb30ec432c44e1898a13821e1c1f10785137626284dca15307f4854508589924212858c1ff2161426e1d8909aa12f0d2c84b506b83ba41aa841c559210541ce0f69072a0b7179c82d50cd8a0e4072820c3c5208140161da9004a0030ec480042a5876a0a92155c3b5055510c626584308927131c249442b899610aa214c4cb085110be265842e86330ecc18c431d87660c7218fc3b3063d0dde1d8837686e30ec41b8436f87620dba116c1fd045908a60fe8228845f07f4117422783fa089a23ac4c908e911ce264847288e31324238431787660c5a18dc3b306353f8605e8fe085c30804170427f83fe09fa236c4c908d911be264846e877b0ebc1de43bf875e0efa1ddc3af0775126e263849a892f131c24b4495898e125224cc4c70931136e26284da89b3131426c44df898a137a1a3c347219941c60f29070a0271324809502187664082189c1fd0625437e2ce85c4a1bb04ec86dc7bd0e271fec38942a7844e08b428e82a68e3f1c7c0d547a18f861e823a3c7fb0e8d43662ce85bea1af07941e050d58e1a1fc2869c1eb02ad0a8635882a103914346024852107c9433e06080bd003d43361d9860f023e0c6a865c4bd0d8e134a864c5990b79431e09090b8a18b07441bd90c382b6060a38dc76d0e35196632c8370a18309ec1b844d7897a135a2ccc5990b2e13f24f5c3b3023e0c5a49bc7bd0ff31fec3fc4919926e27ac48d8327123127ae199832d13d524de19a832b066224da85fc5190a9942ce01e806a93e7179c859493f93e624fa85ec1610136065a85dc6cb0b121a1285cc4c90c2a0f7c23950b789923f94854861508e542d60f58152a16703e422e50b18ace13f21b9c3b106e52a060d681b7029d13760f584dc93e72a04197832513e52a065048329150124fe49f89270646255a857c0ef08bd42b608990ab802e01aa854c03d0459429e26384c908b1429628f851d0d61428e1378370859b07ec16650a183c2053a84fc2b7149d2aa64e28aa906f62b0a84ec0ef08b9426e32c837283431b2c0d046f98f6e1be284cc1fd0a3208a284bc3af03d20e5c1df437587620dd284ac3b10cb20dd2849c1630339078e0f180a101b10aa61da82a8a1230ebc0f283baa11f224c44c82b511454236152908b8b4a168427e44e18dae13821e1c6db0785422606780d11a2d421e34f86950c951ade35b8674a10b0484238508383f201e41365081835a06dc0ab507f81ca00ac80a907da01e0412386c7b70e191c3e3af870ea0f713cc27a86649fcb14847f25079875e1b6c0f883bea0ef1b6c26f50758db607c41e0507381720362838c39d20df1b3c1e0506d8d760ee2835c4bd0d8610e426a506983da0f027fac5051fe9419e39b8722a0cb17340718105059a03743835063a09a1b243585061899613241f241598db6056282fc13502091cf603c826a81bb200439e40d781ba06c406b505d85620aec4564159898a07c4270415582aa06bc0ac505b81f21182185c3ad0615416602180c507c9415e00f8fe905ba0c6a82ac7bb0e2f202438b505383d241460908156a09f11f42e3504d8caa194c27e504b83da02e406d422b83fa08aa7f2c1fd1fc941261d783c2885b132c062842ca08f1da43e0c7c30f81411639f801ea0870ec433081a18b2e1ac20cfc19f035a0682104c50304114106288803707ad40fe11b903d840e40ee02a90398e4a1bce40186f28c9b16742e146498c9a1a5c32450378fbe1c9a3cec79d10221c4281ac66b0af140ce01080cd01211b9e3738726a06319ac2fa420583ea0812817c2491cf940760fa901ca05b16c4815c5530ae9082e0fa820aa05315542ba502783c2054a3efc7f50fbd409633685f4a04716cc29946e98dd21fbc2fa50218c3204ac18d501f81960242373c6e70fbe406a80ec0290415406e2d98574a033051c0a181c8a02f039408350158a12082a809c619025611c2808c107201f1ca4385c7e50e151dee3bd88010df518de31b863d0d6140360be8096a017045c300813f0c66402638a87c30ff9401e2cd85c2a00b167415445c7875a0454301830d0c661d1440887f68af7131427043138a3209641898045045915de2bd84e50aed17062e086990b8d400e2a98578a00319841b84fff89d614ca003c007000a3ffa39fc0eb01d20722216c5a708591a361da82a68d171a2c34a868c80130024001873e9fff17341664ffd899610b27fdc7350eef1edc3bb476f90021dea370c6e10edd1cde40087369ff31dc43be4ff7800e000c2aa826a9feb19b42bc4ff3824207223ccc6e90f313fc600480011fdf14341ea47d18a6a1b8e37187d08e871ba43a147718dc61dc239fc55307ed1cc639888030e7d3fb601280211b8d1e0e2bc877b10021f6a3a0c8030e610a8e1da82a28ddb1bb43c1472f90021cba39cc7410fea1ce27f5c1250252007a7f4c1270246007a7f3c11d0236007a1e0c3af07813f96024822c9fc7131c1fd842c9fc31a7434c8271054d3f7e47788eb08ee239a7eec5b90b6a3d027edc1af036e06727ecc1b103720672103c1f5040d3f5e34e869502c60dca7eac2b5057e22aa7e9c5b50b723dca7e8c041008a07226d9c2b5057e22e2688cfcf1a2200840128db29a233f3c69580291a213f3e01180270056344a7e6c1df0771) (ReplayFast.packedGroup 6 0x19441b4480183e220028e6c617063d472e0f7857aa3930e641e051c78c0e046418651bb86ae46ea8e2c7470eb1470e74682471b15470616385eb05f946fe2528a20a37b0d348ddc6d5209146e612982451d5d1f163e28255048e39fa3e2cd77049234f23a5c74b0f8946de1c983baa36b3fa400f82d3063546ce1c983c0a3630b5c1b95073814a41ca822c07f03fe41128d7c603065a18b28d6c4a3161903de19680f6a26b1d5489a51ab865a0454301830c9e873d0c7a086251f953d0e31086291e8546a623d8af8a34f0eac32885910f91469612282531d51245624f8914a347193c87351a183b204fa8cfc6010c5d03de08a912881e703dc07981c8a2531afc0ec847d2251457e061859b22bd46760b284010931466e32e866109f94146571843511dd2bce034834f20a12bbe5778b25120610d45794aefa33610e421b8aeea33723fc21988e2a333169c062842ea32f0fa41f38262a30b04648c2519587d2464e1f38266a3231d5c3b1518f8232181c0d587490615030606082230551461e2d39186a2fb0a8c0df831e8f7f45f40c147878f0e1efa8c6c12b08e5462e0908472a1cb134c87286748d271d2c34950e78d72439a8c4d0cf0551461e06282a8a30b181c1855183880605b424c518187f61a5434c917f893206e47fe51738d2e1a648b9471b8e3606128bec7190eb545ee138868ca2f304848325177858e0c6a8bac1b9093145c610c82a505461a9c8b8517384320aa48b8c1bf063944de1c29136a2df09bc875c0c521d545b6026820d0a4a09928b5c58b0fd145a63528688a2cf4394269516587ba10aa8b1cfe507dd45860b78372a2bf0f74217515d9b32350411c8d4ea2b71c643b451398dae413a89bd13904de0f040d681b1226d45663509118a2af1b64834513382b644ca0b0c15f02c2007a899c37f2265455634b869f0d11454e38287e2a2a3161c344514f8c221ac28a6c5e10d61452e0f291498db20f028a3c535228b1b8c39251438d320aa28a0c769227f1f0426b513d8cc20dd284ac26f223206e484a459586fe165289dc4a50d72135289cc26f0d2a1a641ba81b9223144de88c86a106e944d60ad91338ca20daa7f9c4c91fe5438636b90e0a2631b642e2512f8cee44b63f78762a06b042c00f46db8db640d2895c4b703ce2002894c4d721b604fa893c6e30fb94496026820d04c543ee25a86cd21f5448e1398568a1e30ee4878813ea2433fa418e511f8a92171281ac1e906aa4122302c58b0b811656328815b0756129435c81d3097a1ee43dd87550e2e1fbc1b583690306061433b8675206a01cc2aa85cd01c615d43ed873701ba1c8413582cd0c0a16543e4511d823e0c6a88dc0b9223309bc34651178b1620362a485c08e371c6c406511584d20a32889c0b903c544460d881bf02a1443e08f831ca21b00f411550e7a1ce1352885c5190455442608b813ea20f12d426f510582ca1262881c591084512460ae84a30c9e1242880c50721ff433487ed0370af143ee0f884dea1c3079c87050f982de198c24c50f787b210bc3538472a1eb02e434650f3a08e1352878c7150ed143be2568458a1db167434650eb8b4e1a32874c1bf02ad439e33b90e58fde1eea1e1c3af0785438e0f5857aa1c312dc26f50c183ca412285bc1e92091428e0d587cca11b166c217507f802a01aa278c7e509e141de1f38472a0db166c2de506587b211ca82fc6b920bb12942695057855240142d2854ca09f162c326503f8b3a0a923aec75d0f8940d633a85050ced0a861da82a0a0630ecc82b42a783fa0a9a812c3b5211940560fd9064a01b009481f500b88f6402a7f7c1fd216d3f36011905e927f009c80645c7865a171a40cc5052061205e2849024902b141481a4813865a413a408c3b52181068632a81a090130ed48514807923224fa401c2bd20b9200626290768ff70ea483647f583ea41fa39ec5590e791fa636c85c28f870f147f747b7805640523d6c509041508260fa8208859307ec164420383ea080a136c1f904d909ae0fc826a89ab12f426a43d1878a0f421ebc3c507ad0c361d6830c842f07dc10b421383ee084a10ac1f704290fde1e383f6861f0eb418742cf83f60b3a165c1fb05951db61d48fcc87730ea41dc444d879211321e9c3c507a50f561e283d488930f24224444b8792112a247c4bf091d124625f84908847130c211476b8eda1daa3aec76d0eb91d2e3b6874a83571f0c0d547198f861c623c4c7c30f111d7e3e187ac8e2b1f0c38a40138ebe004a396c75f0e591c163af87048dd71edc37547b38f6e1eca3d4c7b70f511e463db87908e071edc381479b8f6e1e6a3f3c7e90fcd1e1e3f487868f3f1fec3cf47ef9012201a3abc8090ead1f2640887c88ddf204437747ab90221eaa3aac8110ea91d1640887448fcb1f943f747b18fca1ec23a8c7e50ea11e3e3fa878e8eff1fd43bf473b8fea1cea37fc7f50dfd1e9640187a48f1b200c3c6474f90061d3a390c8010e411b7e40086de8f2b20043ca469390321a4a407c8130d251f3640b86928f97205434947c9901e1a4a278c7cb09e11f1e3e484f08e431f1c278471d8f9a13c20d5c72103551bbe38e81aa80271bbc00946eb8dd6004a372c6e500251b7e36f801286d30eac1b4436b87560daa233c4c108cd11a62608468884b130c21243f5878e0fd21fcc3c707f1)) (q (ReplayFast.packedGroup 6 0x2c65e780b3184a140c162802b04161cac38180fd076206cc0dd83b5075e0de40588c0302ee2dcc0cb817b134a0d8460082990abe09fc036809485330de414981778162300c5e780b3184a140c162802b04161c9c3ef83b1076a05dc1b08c01050a01fc13f8c2b0a9e406a0bbc3b1075e2a6a058c177185e02cc6128bcf07620ebc1738c07049a0a645e780b3184a140c162802b04161cac3869227020e05dc6178bcf0166309428182c50056082c395837f01610a6613089f682ef0de45e780b3184a140c162802b04161ca43f2872b0e1a1c8c3ca922701fa2cac1d883a707660ed41d785eb0fda0bfc17e8321058e488c60c9017089a05ec0bb81790bea205c5b9837f185629cc51d8285231e0a6460045ef8e921c5409d42c5816630945d282c505e630bc29885eea4371cac38180948bdf2f3c0598c250a06486c11882050e521f943958703174a0b141a882f3185e1fb41728c0305de302c1d883b5075e2a842f7836106fe19b46008c2b0abe0a14919521b974a0b141798c2f0fda0b9460182ef18162f3c0598c250a060ec41da83af245248c4102921b13ee1cac39483610e061f9460085ef0abe0a141bf923384fe2dcc0368029012948c60598c2504922f3a914c2f3185e14c63108c1c858b02cc6128c07058a18a460e42c5858a2f3c0598c25180e09341d883af246227da162d22905da300c6038bcf016630941268503040a0bd460587250dc61abc34e83af06c230040ff82c50bf248c49198a070a6216fc2bf850b09f948ce2dc8c14a46302cc13042c5979e02cc6128c07049a0ebc1625229979e02cc6128c07049a1a7435583af185e191431182c584c22822059c2c5179e03f41d780b30a0e30ac9189233135e06cc0dd9228a46706cc0dd83af083226bc1cf8196a4632f3c059850718560b149188417184148c65e78507185648760be921ca453106c0cc484b8a0e105c61545c7832e10640cd40b3979e0b14015820b0e56171c617922901631c349138bcf005607d459583b1074e0ecc1da83af020a041c0e68ac51536291c53d884b0bfa056c08a8ac323561d240d580b301621baa917c5db0bfd48a62e38c2f179e0b14015820b0e561c349138105020e48a420c8b7302f648b660582f1180e48ae09b8c1ca4531a740d983af1842129426f8abe8b8f1fb45e782c50056082c39487e50e561c342e385f48fdb17343f68c028b8f0b1491383b3075e171c53d522781ca038c60c92231805171e2f98bcf005604142e3832d180d171e5e7802b0a4a0ecc1d785f3020a187435a812d06ba171c12e81351675488e1d883b3242b03e42f382e08fdb0ec41d985c90b960b8407c8c18858b2f3c5d282c505ea30bc28482ef0fda30ac5e78c07048a081439387df0e72488a88ac08f22291fb691382c505d2300c17a8c2f0b9a2f3c284820b0e521f942f982c505ea30bc1779215180d0b165e783b107660b1460182e505da03b46038c2f05c214242e487ed244e082c39487e5242a17ca913cbcf0052487620d8b72a42b189460e47ed858a300c1d883b301da0b842e484f5179e0bb4617850905ca301c60586a50d3a0ebc61586850e7219b454187ed0e521c9c3f287df0bde15cc30e832d0b56153490589588fdb2f3c6178509243a081239cc555242a3002162cbcf0e7230ac2838c0b058a1a9434e83b3076a0ebc91382f304ba052c617868524360d742e6866d0c3a29442f7828b05621fb490a87df0ae5489e5e787391856141c6038245040a1c9c3ef828b242a488e2ba85b518291ce65e783b1076a1ce4142855f16e609fc014806d244a1cac3819222a44b2f3c10582030a12091461782f3180d488e5e780290122033c60a52218406487e90980908e73106c1444693800600141368739059d0d8e56a832d14fd0b165e78b3b004a302c59583b1038a0e9c0d983b3076a0ebc12382030e4e1cec90f8b7301a6032c44c88c7117a22b4162825f06c6164c1a7835110e6235c30191ab0d7a1a4a90fcbcf1676009412382030e461cdc605921f18020a2c1b09083082a304290fcc0b179e2cec012824704061c9c3ef83b1076a0ebc142807f185609fc283921509e6487c90d9223244227da911ca0b0ae617f42d5854ca4430ebc1bf8671130e064c610521b9856302c352869d075e486c617521f979e30ac59d8025048e080c39487e51816097c1798c2f0b9a205a90ecc0b180e30bc352869d07661aac1d78c2b0d0a19b4541832b0c8e2b6290dc6850cda282a90cc4ff2035485e0398094a42b0ec41da854f0aa609fc0458c10a4271bfc393520f8e4a1b8c39387df0a0616cc90752118b66081439387250fbe1b8c907c57509d614c2906c50d00620f5a905c1c10366480a904c02b240f04148078206a40b1a74355864aa40701a40ab52018baa039c22651ff841617cc8fec7e50e5147ee2e685f2a3f3176c85751f787660ed48fac03d044d47ce1d586510f9147c63a28760a3df07fc0fe82a4a3db115423a514d8bca453233bc6510ced47ae16d80fb0bb60bea8bdc01f219e45ea8f4c02b0405479e34682a904e6087427e51e58d2e11ca8f1c6990af547860d88ffca3bf134c49b8634a3bb1a5c35385bea3b707a41dd51d9804a092c28491d780ae475681c8206a3a705bc3318496a1cb1ae487240b7816a02dc00f51078d9a441a8e8c15b239f) (ReplayFast.packedGroup 6 0x2f9c5f18553176d10c62748431081e32a2218c6af016219f40e283f108621a74274856b0b7e322c5b08cc70b6a108406888e098b716d46634c258dfa1bcc02a4c1996ee301c5c04bd587660ebc29b88d5064e230a5e9c0b10cfa2d2461a80cb180e024403a8c78976314342994b6f96de2fec14684e917ee16cc3e1823109d22fdc058867d17be301c5f1855309fe14345d84bb789fe14342d88bb18a66449c2ba4bad8df61dbc1fb4ba1838a1abc2178b4916a22d342dc80cf084223825b7c4e9016219f435781c50d3a06cc5fb8bdf16de10342178be717c610845acc5c501b216e406788e08f8713a4058867d07620ecc1da8227045200b400a84f304fe2fdc5ef8bd317422dbc0398b59081a2f9c5f184210ab21f0a5acc3b1076a02c41d9822909e6089c00a827f17a600b42748bf70cfa2f7c8fb8ba1166e2fdc35781c50d3a06cc91580d30b7e2d625d0c40f08362f9c5f18bfb0aa6108403c87c38f862dce7fc83f696b30ed41d78255211d2d1615b82bf12512cce30e835c89d302c41d983b52132146412d8259046208bc0168ce309d22cdc5ec8ba116e604cc5ea80570dee1c2c08244e999c602c41d983b50a3208bc01690990462096412d8bb104061cac27486f916662eb42b98bbe89d302c467183b3076a42645ac8509168a141c274825b176207d428c822f002e00b411887230e5630645db8b650dbe106c2068b2f00ea2d3260cc6f918312d161d983b521320964118825b168a316c81c91e896b30ecc05883b52132096c6718bb104622d641034bb180562dcc5994b59a46a338c05883b3076a146411780172132096412d872b0e1a2ec45a28b3300562edc5ac8bed826e04125dbc0e301ca2fb45a04bb18162338c39586f918b60ecc1da909916e61464117802d046219f46128bb101a22eda62dc3b3076a42645b98519045e00b4118825918b6015291ac0b107660ed428c822f005a42641188259246a0094103872b0df2015402b8c5b0272034465d5235876602c41da909904b62d6412c8b450c4a1a7435585eb0c8e19f435781c50d3a06cc21780db0af62d442a48aeea46719ac2e94ce3876602c41da909904b207040d9825b0a3208bc0ab801719c648c60538112a45b19c42e94ce3876602c41da909904b606cc12c81c10a3208bc0ab8017002a338c1cf811299c70ec41da922897db0ec41d9922305c217746714bd581c603945ea922317d948ae0658b6ea4530a4c14492278abe09fa62dc0d118b548963bb871c9763015402d803102662ec290ec3b10766463e07682e0a28f045c8cf9009027544fe15f82b7148d405e2e6866f0be930be1918a8c985700c402b4c25805604cc12591d69843176c84e4c1d84ae47da60cc13300ad305603f827e982301cc0484c0d8cfa0ecc1da850b0a1a08bc01e8b48981713cc1174c0787620ed4601c567011609fa600c02504112f3e8fe8818974b45142994b73804a008c5d04b3ba27e1d22595c4211982121c65a4aab998205f45db49a5845e13d417048ff88fa2c523c1c5010f051e663cc877491ef140c8a3820891e711e4590484b8a12081a40bc47b08fa23ca3f6c8f710fe11e447f47cb90e20c9c43947838b9a0a6239cc6af0d3a17140e2842f172a2df45c084210b72238233ec3b3076a173e2908049045d02c65e780b100522dcc20d8c2b0a0e1ce42e78783179e02c40148b73083630ac39c840f1822009459d8003182a0fdc21083e9181902c660a867d1856106c2068b73182201d4058872b0e06033c04840b1816248945d2467d979e19f45b9840f1822173c2e9c507041640dc80145cf8b9e30840588ba50cd6174a33ec739179e141c2e78c2101622e9486687270fbe15e440a85d38ce2302c17a8c2e8b9f30545e78417081610646158c1116e6141c39c8029219a01d42c9c7230e561c9c3b787030fbe0fdc04884370ae915ce09c8056874f01d490d42c58a1a0f420bbc5b10ae902ce2c686888163489c5e7802b016630840bb87230e561ca406e870d0fca041c08282c50fda30bc916884b244e02cc61081770e46037439487e5179e00ac395870d020e041416287ed185e19f461587390e4e1f7c0588b2b07620e9c1da837b070215cc3628817180e0b9c60182c90ba6173c08a830d0e8e28f42c987ca902f489c0598c2102ee2f3c015872b0e1a205a425d227016630840bb872301ba1ca43f28bcf00561cac3868107020a0b143f68c2f0cfa30ac39c87270fbe02c44258c0b070215e2425c0b105e20bac6038c03064a0b323f6c0b103a21fb42fa85f307021aec1998c0b0772301c3b282e30e8e300c8d582cc8cfb2f3c0159227016630840bb872b0e1a041408380b1076219f460e8137180e0bc4605853186f60e0455542c5979e02cc4258c2082ef2f3c015884b041502ce5e781f5016630bc3db80b3185e1fb45e7922700561cac394870d0fca14c2059d227179e00ac0598b3b058a1cac3868107020a05fc0998176858b2cec5e7824723d105de60582f1180d02ce24e80fd0d5e071434e81b303760fa460e84df181a305421784cf15be1084608840f16e606640be89c081632f3c0598c250a060b14015922704161cac38680b1181605dc61782f1180e205e91581048a632064615921d020d0a6631085f282ef1fb45e780b3184a140c162802b04161ca43f285310be5))) (q (q (ReplayFast.packedGroup 6 0x33404b4bd3851a0a4c1c5827e978f01d404843f780ea154c1fb4ba1862208b25ccc50d0a691d0683e90cc8d27039c16789a5041509b634984e7040a1c8c39b80dd04d91a4e16586930e861ca410142c98e821c92136c2cb059213bc007826c970b054412e815296fb1b1c26a4b798a1217341038b77859a269606e872284272694391820709ce138c16687310425269639780dd13492d9687e820696a30a5c39e4b4986060cda4c9c17f13251ffe09a80568ed71dac3ff4993852e264a59bc23d166d2d062b5828a94ef13e42ff499d87620ecc1d78a7314ee0e044ce4b2f8aaa15e2555c2f50d11269610984ed0599238636f87068f871cbc10a46e7846602c233ec02f046e475a274c6230be502c65bb80b0886301d424383f881631b9c27487c30862140c05883b3076a23844d28ccd188e0814391872b0dc21c0c597867d16a200f411784f5243a106c20b8b851556485a33ec6e7134a33343e184310a0602c410287230dc22cbc39286e30e561be439b867d18fa143447081f5006214cc02a840d056e1cf464c49a591c21b9c3e184310a062d044d28025040e1c8c39587250dc21be43718b48934b1b9c3e184310a0626940158b65165e2cac3bc4b6589d202c41d983b518a62d945e3803d243a13d411749a588621b9c4708b410f86140c4d2820696831f0c2188503016219f464882050e461cac39286e10e061b8c5978b41181a2d325a0c0b10cfa106c5be80cd1821238637387c30862140c058867d11c2013401282070e461cac39286e10df21c0c3718b411692324420d8bd316f92d2628680310a66015421b83d496831f0c01286e7016219f463e8ccd0062106c02a80cb1709238627480b107620ecc1da8b4116922de46238b5111c230da5a4cb4109d202c433e83b107660ed46208b4911c230d25a0c4e901620ec41d983b509e613e41178017007a0b845a04b798f8610c42818205134b1c94371873891c309fc01e801b13491b9e3e184310a0602c433e8b7711c2301c3738b990aaa2de461a4b99886216c43e1850317291b9e5bb88e1180e30dc2aa86e691c31f0c2188503016219f44708c7d18f216c42a98b95840a2e0681b857491c31f0c218850311c22de65b08b6f8fb22cae396820491c332642a986e788621f0c28186e7040913a63e184310a0607d4058867d03821a940dd86ab11c213a4207841909322dbc1e2850d16ee081c39187250dc62cac5b08c990aa61c842e485d5196a11cc22c4b2b8f862384218850316ee081c39286e316de13a420d8b2a96df13a4207841b11c21f0c2188503016219f46488c7d18f216c42a985750fc61cb41038231049e47dc5a444e991c21f0c2188503016219f42748b77040e2dbc39387df243215542a98c35180e31e25bbc43104921f0a5b7c4310a1a13a447087c30a06081c39286e320452d862868b3f8b6214ca274c4e9016219f464888e10f8610c42818249040e1c943718b2b999a1ce62868b4c89d310c427480b10cfa1abc0e2869d03660ed41d7840d085e03642e28b2b16fa2e145c087390b72108455a82b314a92cae0e281b301b2103420b88e10f8610c428180b10cfa0ecc1da81fd03762cfc02691f7007a30746068231045e081c27987230e561c943b787030dc62d84046801f16de01cc6089217019e31f464c8aab0ab203bc1fc8b2b07ed2dbe35784e90d3a17142188c371866033c2dc8bd496c3105c47083b1076a0a0c13f806d012202540678b60967f1abc274869d0b8a07140d980d9081a23843e184310a0602c433e83b1076a2e8412780cb040e1cac3818c1101222cfc036922696c333040c08c6e967f23843e184310a0602c433e8b77186a2cfc61b8031049e033481e4b4d8b7214ca470c7c3004a00a421885030162238459787790e5a0814126841b16dd2cbe05884310f8600946068029000219f420d840d16fa2e145b08b8091c302c421887c30a062cbc8fb823111c20812597c7c3004a00a421880b10cfa2cbc5a48b65081e2d440048b4c96df2cbc60e8b7891c31f0c01484310e4e1f7c5b788e117312dbe39286e30e461b8421887c3049202c40128c0d0a06103c81180b108621f0c0128c0d000219f46488ccd195a2d8621083d488631f0c27480b1086247dc1188b611a0a141c5b782050e4e1f7c62d857496c32d843e184e900522e525b0c0b1086247dc11884e90f86080c5b08b9588362e525b0c4e917be30f403987c300522d825efc0b107660ed4218803d045e13cc27491f704621f0c1d8827f050a01b45ca802904062d8639587030122033c663443189d22d845ef843116c12f7e20d8d0496c313a45b08b9517be34145f384e517ed2f9e2748b9517be34145b08be70a9e2fec61e8559081a32a25fdc7c3004a0ec41da827f00da091c065921f040d2fde27480b10cfa322c01884e3081a331c654842100ea2dcc1ea4be789d22f7c6828b950f862d84012820b09d202c433e8c8b0e461dbc2068cc71952108403a83f697bf13a45ca8b6117be32a403a8be70e561c0c8198cc697cf43343e14bdf89d21f0c5ca850716c200946038c3d17be2f8e123820697bf01cc3958703203d2dbe2aa8553187a301c65448e1a43215542a98c18886307140d980db0861002621080091ff23fc23e1cb6f0f86106c5fd47c389d22dbc3e18231016219f45fb8bdf081e) (ReplayFast.packedGroup 6 0x131426481b5193e32946538c9d099e2be42328c7b07d2035465a8b4e8d03140c80e40a3999633c437280a30d361aa43408cfd19162f1440c82f30c951a060518cf1199a1a0463b86e5188e337c26484cb08322e5c2058cab16362aa40b988f3191e43441f48c2916c62fe40178021019a30945ea48f388ca10844794819999a1314264881915f92aa634d84c5036a06f426384b905da0bcc2fe8915077e2aa2666c4c50992331e23e91a896372e5c678868118ee028c26284c9036a06f45e2819702f62c6a340c6e50d0233f464582f5178932d606688ea98a311946284c8b8dca311c66f80a3098a1324678813516c60fa46478465199631462678af88d031b946238cdf0146131426484c709961a0425c819508162f146658cab19e204d45b183e9191e30fe232842115b52c6e4de84791381251e01b851107a91b96372841919fa342c35686a30d3613142658ccb0836341c34185bd0cd62c34572843316211b96051869b098a1aa467886430dca11ec40cc47916151b9668586e519e21aa434d8643103232ac35184c50992102c2068cfd1996341c34184cf0cd62c6a40cc3e91032323a479c4c909962b6a40cc0a30992132c665842115c611ec56d46e5972e342c35181c70d3606d45b186e51956332c06a840b081a033467e8d070d0619ac47846e590322d8c5cb81c7036a332c06a80cd0dca23cc67e86ad0d3613144758433082e16f447648ff8992131c22d90a7002e13d483048f3890e337c0518c53178a04d4678481996c62e5c0e381b50996332c06a80cd11b51e063bf83f68e3b1afc26986ff926e18ca376c0330dbd1b96051869b098a132435484c719e2190c37288f3162d1b9626284c9098e11ec47f43cf8b9a17d2080c11703b211e435c90dd09a503fe19a900a8147028c20c86ad187e15ac34d85bd1996040465581c7098a06d426580ff15be2c242108437191e243c47540ff8d5a30fc2b5869b0b7a332c0808cab01fe071c0da83cf084210cc21a8c8f121e23b21e7c1c7036a132c57084391916236a051c0a319be1bfc6858c3f0ad6040465586a30d36131c67e8683090e19ac58340a3820232ac26484c708b6429c00b84f520c2323c05189470dfe342c61f856b020232ac351869b09960fdc5cb841919fa1a0c3358ae48147131c264845b002e429c27a9061191e1bfc6858c53178a416c62880e30b9a07ec61f8505020232ac2a983c701461e04376877f0fca1c7440c83cf19fa10645cb8075004e1b9237fc6ff196a33c2660c02523aa30aa65ac0ff0146070c0da8465191e31f61f4815118d30bcc0ab4bf9846e2fe261fcd07187e106c5cb49bf811e06d40de84c701fa05f40cc8487137d30fe6838c3f082e33f261fc101195601d463e8c69178a05f404a87010e1630fa63ec027178a31a60808c5319be32ac24384c5098e2c0463e8cca987f009c0be8108820331a466f810118a62f12080c40f172e009c6548c3f00e613242638c6919be416c62880e3081633f40be80950e021c2c0804c6998d2103c5cb4cad898a131c4e38b0709422c32634cbf9005210346838507195230fc039855518d21bec38287030e6e1f8c395826b0aea0ac41034ca9898e132c63cc08b0ace1022634c029182231a45b180cd199531a60518cf108ca0fa46474b338d0212e24b8c2f102a5251e2108cca81ff03fc356869b199616f420e490f87d2035220ec4c509960e8e4b2895b0866259a07fc41701fe33f426284c7083a243c1d181b5037a251c179819a928f03fc17883a28ce744b433940ff81fe2f146858cfd083a0e8c1778c770cde25aa07fcd0b19fa1314263841d121e05cc1d181b5037a03f40cd82e3072a31445fc80e30b9a00ac28480ff0e0e1c2c38680dd0e521fc416682070be60c041188b328cff1324263905a883b0e8c67e86a30d3606d40de841d0cfe1a1c179819b12a119fe33382e30cfe0bbc6288d0b178a2fe407185cd0a1200ac08290d50be91076351869b0d120bc434143a399fa1a8c34d86a9098e251c322841d0d0e0e8c63c8c6912e212844894c6998d2251c685862519e131e6262896492f30c6c18e82d512e7088427e441d99fa131420e896f898e258a4a3ccfd128e2542487c90f12f225bc252897292f31284251897892a31314263896312ca1284486494799fa1a8c34d81b5037a131c6548c77077e06740cd82ed18a60dcc66f89470d121054655848712c5251e2638c7912a2251c1be89729953131c1d1896318f3131420ec965093e25aa051c4c912c2107467e84c9098e2bdc2628af9094226f40e381b5199632640518c8a883b13242628af909962b6c20e8c7915f5107626484c515f21ab40e3869b036a332c2de8c99083a322a64cc4c909962b6c21a88e699231ab434d85be8dff311c66f46f58dfe1bd2645c06501a931f62678cf098f310cc6654c6f8042032c62dd1d500b5314e26484c71881311e2ed90a6988303bc22d4c3d86020b325bacb7f21a22dd261bc9c7186b127c4df4c338cc605bc1ba435983d20d648244c1d83fa098248ac38f2135243e4878915122130661a2831c902f095481147ed902e1fb214cc50105311e6e386879b020a11ec2264c0d806e0852227c4ef089d164e03a85530b25301e21088da97f7188423f4bf782f640441054be789fe2d845efd145040d0e961d2829297ab)) (q (ReplayFast.packedGroup 6 0x13242658525083616f45768cc519b6329c67f8ae78b6210842328ae695db1ab434d85250b7a13142658c0f16b2304c64f8aed1971304e2648465090e2bec2d88c9c981f3024356869b0a4a16f426284c719c232e42d884cf163d302626484c708ca2bda575c419081e311c59e84c7099614946528ceb19b2121c20d8c9119ee32fc2d8842115d53006232920097db285c23b8a1a979300ac8088206978b283450d843314392eee61b89c0889f2b84584843511d910c6243844f08612bb626785b108422bb25cbc4cf13812d2e0fa87b720ce1cf259ecb3d11ff132426588fe967b14945a58bc9167a093c48784c909962e5c86883ee972f1494356869b0b7e098c61685b314392d2e5e48b3d049e2d2c0128503172e04d49034b4b81ca038c5e28b4b0bce2eea5e8d00f16e92f261f48c8107d22f842dc896f0a0609245d28204977b00ac5de4bc58992131c06f80e508c22d2a40cc4c509962064585896900ca41425e1c0e517d92ef6281824917be1f1a5ddc4c909962ef24b7c50d0a1e25bc5cb4b1b81a20b0a582d1fd040d25be5e1850d0a1e2c1458d86210d52149434d864317762f142b8896f12d20d3c0a58a1f049e2cf25e2cbc30a1a143c5828b1b0c421aa4292869b0c862eec28580fd12d2070c0da8151069e0cfc1f490a9181d2f0e35485250d362c143218818960b14342878b05188e2d2a5bac02b02092c162218bbb0a1a143c27184ed0a16070c0de82f305ce0bc44b78b0501f600ac0728b75020a1c1c38580dd0e52081c1278b3d07d2303c6218c3d17552dd601586ad038e04d459e83e9181e31b40fe8257007a44345fb801f16ea01fc3464bbb8a1e14345dd852512de09345cb86290d521a6c32581c3036a20644b49203143d2ef662190d118092d2e26484cb183643446414b3d8992132c5a590d116792eee26484cb18aa43446044bb5849e30025bac4c909962dd25d5c25721512ea639786f096db08e41278b3c92df1324265896e96a307e45a8490f8ae2314c2228417081a106c5c98b83121e2e2a5a6c249014515c62228b6d0ae2106c5e447c78a0609245a64571888a2db42b8840f176915c65d181f5177a028c281844516da2eec5d48b05179a2eac1e387c70fbe16c42b8866b08322f0a5d4c5530aaa2ed46548ba8977b2f146238bbc978b15ac2228b6d01461ab434d84c5098e10645e1840f176a121c2de8bbb0b622c7c2678bc09757132426385cb0b9a2d8e5de905b17552d66657848719c1111e22389d29647060404a46e5805e4032223cb2309422c9a222c445081a1114654808f051911160518445088e00a420b86810e561c0c3728caf00ea02440678cd08dcb028c28180290d021c9437182490b661b945e285328dcb154c03a8bd0888f11142238b63082e028c356869b0b7e00846298b590dca327c5ab83e91906002465c46e5811e071c0da86e501b2304c65f46e5984606d40e3808f01b213fc0108001098a13242a98c1316aa16cc1f4901b1902143423286e51631304e2d88c1296b332bc5b38b5919a12ff6210894696c711145b1841717f90b2e06e82ca96c71ab434d856b0b7e028c5b18c238b66023c0e381b5193a0364609c0cf11d92d8e2b58b62974f10843ed876f07ed2d8e05184ff0d5a1a6c5f585bd205a2e9c5b187db0ede0fdc2108bf987d22f825e8c4c5098e1cac39387030fbe02542bc8bb382e6199c25c42158a1e00bc1218214974f01d427f902d22a640ca5b1c4ff098a2d3c5aa85b1205a1f6c3f0876f0e060fdc5e3843516112d666298ce107d2324c4798cf69667065426284c7166525be287850d11ff2f448688be0888f2ed42238bbb08422eec04780a30d5a071c34d81b509962d62372c7db0fba1b8437183d708ee14ba223cbb5088a028c5d986e5088e105c5e44447899613248688ba707d22cd40178243004223fc5de81f700ea0f1c58284ff0aa6111c3e78b3f1775111e36f84470e4123ee178864a8dcb2ecc1f48b35011e028c35681c70d3606d42638417177603545e485bd019a16c447d4445811e06d40de896f088a2f0c0cc86e4960b1324265850f0a1a2e9c8688bb28dcb2f34051869b098a1aa45e086430c421b9458584a113891b962638b04888b25bc22286e516c6314c34d86a9098e190c6098bf9098a2c2c2678cb8982f2d5c1f48c829827131c66c8bf9890e2c125b1c44512de1b9462984c50992131c5fc8cfb16c633925fcc08f014618844878cd897ab2d3c1f48c7a8dcb314c3724bc58992132c287850d1826434463d448b8e2204fa244c48b0912428a5cbc4c90996307c8688c8696c7121c580847715ed2c6e26484cb1862434464b44458146314c66d8ca7088a33aa554cc2321a232224b7cc4701461b944b78ceb19b611166628075078e13242658aa9088a30fc6444445998a023c0e384c9036a131c26590d107d2308c06a8b5f03ee00bc1218c990042033402a88e90de2111436f4aa9998a023c0e384c5099206d457c846519120fa406a8cb516bd25be623808f038e13140da84cb12de336465c84cf15be108464183e901aa32d45ab496f811e243e24381c7098a06d426384cb15ba2c044b784cf084210d4643890f11d125be26284c71602132457b80a30d361aa42658cbf08ca11dc23c8c81160a25bc86883e90c96305c5aa835b04862862372c08f038e) (ReplayFast.packedGroup 6 0x168c60452a385b20dca8ddc1f123754a8619e821925411cc639882cea5430b5418c529f8d321a9c1a885f90c894a7610085e709f94a6e2a5864aa2db0d248244b3b967603dc8b68092a5330d241cb83bca52f0b5418d5295864e024a949c2d522394a460ec847d24fa04fc3de528f8d321a9c947502fa05e3cea947c5f90682191a8c0c2471d51418610691c6986f07fc0fe90608c6b18d48c0468f9fd611ca31ac24904663b52318c6350d1e18c23e2cc370f894a360f584e0a5170d3c1335289869e4a1e0348266a50b074c443528389621262932c47324ca11b23cec79d234113460ec811509a143c608b90f0a50308341305167a2ce19da6aac2490466355293fd27f1d3e08cc766527f849208fc7344e6f84aa08f41238e6ea4fb11f435f84d6a1bb07c427044d1a1ba134293dc12b063d38461238e10a2970e548a552799f6a092475144678232119a93bc6990d4e190a09fc1150e261fe409f8255012549d610c8260a4e707640ea88a0a4e31afc5174a2788f2289a01fc03f08551dde3bb8c0ca4df322c1ae526d895a1362935c1ad092d2a4e1998325152549a63ce813ea4cf12941c09046a4cb049422f5263867a098248ac2d11229498616892611229497e92f825504923502930c1b7063d0c2e08a830aa4bf3a7c1238d98a1e71b1c879876ca4bb1afc59d525b8c0211a259dc1d91675496608a813aa47748ec388525781fa0b1c17e4b3ba35611f459d52558a1a23da929c47915f54946301832d0c65316e0128c5aa49f402409f524d886603da334c6690f91492e0128bb5006240ea924c47d0d7e04fc804862ea48f04ac18e5245859230323e1c7c30e45490e1a48266a483154c5ca4ff78fb61f8c39b872d1fee081a606c511181948fe0d78472a47b06bc2bd523b8e8a0c32909c1d107021fea608c0290346304282cc0290006068e909820682830db417d413d8282068c09e4187894a204482a8186964b434482c82a2963b2c944bd8479163948e65878ac1064e2a2a91bc32b14fd48d6503832713e148ae129823b1cdd489e36090f0a43b228c44d9217886622827eecfdd1e6616cc798520f866a2552903c045045947c64928a07064a27c269dc251047634ea878c1d721e147b60ec8cfa944b2494517847b1449479e2588682a33b467458751d5809208aa8e8cd3b047e351a8e4cd43047a39aa8d6c47d10f9425e36081d7212d2ad655a8435159d46a60eb876b87721dac319519d92ce11f4584518da33a46328d1cfa70b663ea28cec5b90b6a39728c6ce4d0b66392a8c0cea9047e39aa8bdc3130391451e01e803b063d45066e380cb1a8144ee35f81d908fa135a3bbc7350eee4102884c47b221143f60ef90fca25b11ec8205097a35647c41dc502da05a425c757502d8b6640b2893d0dd09ad411e86590470ed943f636391410ed943563118fc48dff1bfc26b4c198432306204bc703178d024e30186328007025c0018092a12f16d474f508f926e135a0b1c16306e5418605c82a2a05b16e47505023853a16a280ec4eb2431406e2e680e3059d4046083800f0129403e071874082bf057c07d4b958a0e2e52349c5d50d25403623d91469ff347bc8bd4d0ba116479a64cc611193113a628084e89a0f141c8164d0580522f9a637c24718dd2cfe27f8b3e97ef00a45fb417789fe05da40bc4ff102d33f6124920e99f7127c8d14c1383a6304a575c4a115d533c6014820699d700ac1034b6189fe2d82672c4ff2059338e25091ac90271afc4094cdf8db2412261ec1271879306608f8c18999b18448f64ccb86fe474265ac4b3233920460e9913a8e7b198440841f983f21cf23dbc1f50f6d1db6363876c995f1b3c84b4cab835a06e406c47c58f8a09141298d46993313ec7f5801f07c211ca647c3ff017e10aa645c6192319320e28985150d612d2611a8b4898f707948e4430b8c060c2a63bc07f00f61a323c3c4d50f0e1092636c165092d079e0f384da98cb1a9c35085e90b31315632d816508a212cc24b45618ac2102261fc6af0d4e132409484730087010c0e44c3d843e0c7261bc2510f8930b661680d1019e3482616cd95019637c2614c34106a208a2611c0e31791304e25084d2981f07440ed81d710d530262cf84fc972f12b41fd918109be06b40d884990d423ff25acc5dd0bfd2cf6364864286b31b541ac4aed83de0362575c15d03a606124dfc327064a25da3a0c5cd0599066659e81b5037a14946238aeb0e822e4466c844501fa2bb40cc8525088a33ac0be86ad0d36131426589bf138226dc652840d197e16f421989c295db1ab434d84cb0a4a102c20b8ca519ee16f4479c8f3197d1d066238b3d0d5a1a6c265852515da1d0466d840b082e327c67085bd197223ce21085b115c11d065768b3d15d614943a080fd088a2e4c2058b8311e62e223a0c525167a119426284c9099615c40728741082e2b6c57c8c9115f610cc2d98cd08e8314942b8896f167a2bac57684c9036a06f45c98199137a05ec63a8bf50e8204dc1788c648e83009c3a0810519fe1c1c20686e1194e331421083d095db2cf4575852515da119424e84c5099206d40de8b59137a066407e844515f2133c5c44b5988ca13142648c0909422be2576c49d15d6311c26281b5037a14945c5844502fa03f40cc8b9719712bae6238b3d08322bac20786ad0d36)))) (q (q (q (ReplayFast.packedGroup 6 0x4da60c98974a643075499052db8ca64b6a94cc6cf25314a5e3099296a543184c950430b865a0c2a8b0c66322c14d9e2838cf0a6cb1b4c8e552938c264a4a0b1c65d02c5491e30c9246a3ab14848ea4ccd824a333265ac65f1969122625f84888f3703943cd5363865e0cc44b4451b8a3613f29b0c6bf09a54d7e11d82531da94b269648b0aa6bb106414952c5a58a404a4d1c9a321154d6e0a281c8a6b328ac511847b12454d5e1ec8c8aa4a7494c5845355957e26bc2508abca3fb08148fe85f6a6a700f49a0535182d64c629a7c2ad0576297285dc3a1217525de1988976a3a30c9c4f64a91a3a20c8c1988a90a67302e406953379e7608fc75c451d8a3a08a2929d25312cd2b1e99c82ad057629a2513cac715a1249e99b8a049243289c49384771241289e23e8a26a69b247c50f847d1435408e28e9022a3a32b441958a7c9cdf28144f78327145535567378d5523a14d2e123903a90830ac415d8840a6930bfc99a82f8a68f0bfc18882fca68b140c7e55343802e08b29a0c51d04554cfe287823911ed4cf62e585f4a6770bcc0a85339959e0ac4525533794520ad44f052e3863e0d7296ac6a10d321a148aec5fb0b313b36766915c967b17f459e4ecd9d9a090c1278e689d9b3a7c11b8ecca4433f9c0ab4a7f8bce29fa039c073244129d628382068ba700ac2e94911922229d253cc32d14f1244e7a38f571ece3da46f18d051d0d24264848912a57f2b0c95f894c94eb4b8c96a49bf83ae0ccc300876a92130ccc484493b937e29d4199893a958f2b1c23d8952861f181c3a3830ea66b03b408952c995fa11e44b44cc78bfa191a556c9750bd12746348836a92f3331c964896492e70cf4953897882570cf4953812b12e6491a04cc27101320a32488d2e303ae074448849a993a20df41c089a893a32ab41bd89d093470e8413782d90cb1244e4d1832512254cce0528aeca66309bc1c5828aa65f03bc2f44a978bf6422a3aec8110eba44ca53ac9bf152125264a4832514e925fe4bf8325152d4cb62a48264a657221446c5323836e06fc0468fe6a4931abc356856304fe492404181c8a6074c8c15f9302a6530e8414953279bb6032c6b7532583fe0a22984c037042d493e2928092a33f045c927919e92e74a5c4b9505d8d6a11f482e52278666233a442c885110e0dfc46351258c060cb43b58525022a0cb48929226a5ff42e427e4a35946a4c22442c37d0702221297ad2f525fd4c860eb81cd110d4bfe99092fea6474c0c1598a70a6431a6495e92fca5ff1a6495e92fea63f3cc43108f34a63b3cb498dcfab0c463e9a892d125212d4c661c58374a62f044c17b530b83be135a982d30511b128d651a82bf26154bd697a8604a62b1a8496d85988dff1afc30084770dfd4c4e15a888294ff03e422f4a35946a29fa97ac69925ea4af61c992bca62304448505301856e2652963c2d1258e0dca97ad2f50a924bf4980523fa47e15ea981cad7056e2942980c54926024c0c46a53018a924c04476530f85b20bda984c8bd2612230a3e5d30f0f960ccc19688bca61f235c43f8325118928d615b8a348f0f1ae43c3530d8d821af446a530b856628e2984c2b511514c1e35a8ad6a60b22ec15a8904a607233c980c2b511614bf698082b725f94c0652e82bf148d4bfe97a92fb916223b415a88cea5f30e043b54a6594ca4be4459509fa13e4bea97ec2b31581299653282b705662b2284fd09f057e4bfa532ca49057e299297dd2fb11f94be646882b511e9427e56782b314d136ce97c8db315aa0acc5374db39b66427a97cd2f912052d1697e8b4510e60ad443752ff856e292a460c60111814bf64aa887d056624c297dc8b5056a234a97ccdb311ad4b9e14583c100fe06b49734a6788f2299a531c47d08f6298a3f6c12d0fd94bde2da88eca5bf365496f8f2c902716e44094943873e043c0cb490992160c9c484493592860c9c49a4dbf9c1e00a46df52f580ce4b428b3c4a522cd4bce0158b78a5e30e7c14952ef8636095c18f5249810e4b8258ec5b51f8d2c660ec924895a71b041dc4a9d93622a741bf8ad292eb03bc089496d963a2c644b68974963311f423d8b1892db11dc4b652ed8a360f92975cf5d0b663d6a974d2e90b7216cc6cd52e99b3216d46d640bb817610aa3b5c6c10ed54b9e350828106e64b82972c031207b009481e493d927a0c9c4aa436395260d8a8d4c6c1235140ee012903b04053b1e02a8031005e3b1a8d1d1a30b7216d47e152e383be074c0ec890a987b30f48da52e18ac609fa96fc1331c8d4b7656b89b306fe2a7a96dc3a10bf642ea96ccc3d20614ab60d792aca5af143c76352d592a607344d852d383fe0a32968c0a501ad061e0e98186a59f163434252cb8d5e1a84356869925954b3603e807b03914b2e852822ea59311dc4b052c7836e0c6a962c12b253a0c7a961c01b02254b060dc8376a57f11f455f4b3b835e2cea95ec34907790e360d7831a82c70e3416c8162926f0cb449b517d83fe07f4100917ca5770b5493e52b99a9e091c7345293867e4a4a95bc4510bd14ad60ee843509ad4ace1238d50a56313d427c85a8a2c30b648b0527d86360c64093822a967706fc06c493783b249f449b847d0d7e2cea957c1ad07814ab60df80daa1b7436c26952ab87b211b2954c2d106e54a9e0fe820106314a96289854c9813) (ReplayFast.packedGroup 6 0x319e07280e318cd32362e685cb18cf313c33f8cda972f05a407d4af78a06093c5da914517311f0e3e1820692e312940e990e48e371834236443d85ea25c20f1c94303c50f8e38d843d07c612b4257c4af09b613640d686d3245e2bda1f1c3e319612c5e09090b4895f1b3425784d895ef125c34a84d890b305b497c471b87c64e4a2aec1e102a111d632f855d0931101e38d867487c70f8c3c58c67172e101a228c1ed0775101e1f184bf098212f4203878b1629101e1f186cd08a2187420385ff087911461f18451097e130425e8b150da62c5a228c78b07c5109e0f784da880f109c67a83e3087a176c34c869707b2101a213c43d0bb60f8c34c869507f610a42138ffc880f11d421743e3887a32341f185db080e0f6464a440795ee12fc25e83fb16010f8e6468ce915ee12ec25e885918120f8c897865f09fa101c7fe81c508a21ac2674caf7277133768f4802b01c641f2646caf718cf130425e8af895ef319c25f84c1172e2bda633c57b035e06c487b4c278bb2176c636485382de198c1b9447f836215ea228c69f08d6109a224d3a10bb6175c0e08470887b33a421e926d08fe10f467484c30d2a112461384db035a06bc24c849721721144429926a984f33a4256843c8f171a6434b906487c713d427b83e3225d11fe26184c115b6112621e8b9719d110f69c98ce9098212f421e847f098212f457c845110b244ba21ec4c1097a4e4c21e878b0892309c1f38d0d15f1309e26084bd07de11fe1ec8af88893130c26084bd07d20fb48cc8cef191a337422487970ee21e941e8904108fe142c6138625221a095c633517987b245e43538428a727130c25e8adea5f305a400f526b880213f28bac35302a9456e1a98646a25f3024214842f080e06fc9d384fc884f06e4213849a9a1b11bc23681bf0d4e10ba684d12f077134068ad83b899d333a467ac4bf09822bda674d3b9098612fc67483d915b912d636684b509b133a626184bf19d206bc0d884730d4e10bc56e4ce98af61a5c34c8473272632c626184bf15b9328e1fe84fc992b10a421586a708eb06fc23a4bfb885210ac35091748b27164c866465f8cb6197c27e4b9d86664be25c7c5090cde4cf23b5c17f0ed50f4e3cc83d296b71e3c35847a7803a044a3c7c5150c2213f221ec78b087a16c428084c3097a1e3c310843b0f1a1e443ee87d70a5e13ac2ba478f8f1610f42d884c3097a2fec21d8ca30f1a102c3ee8ce90efb19ac2bb443d8f1e1e9c20d840d171e328c1fa877d0ee21e3421e8b5b07d22e7221ec4c3097a10f23d3ccf50f1f1e2c26184bd0f1e1e9a2aec55d09f910f6066843c990b130c25f84c1097a2c541ec8ae88f5f0fcc3d784a697f7130c25e83f308762f2e3c6877c973b0b146424b69802e044a3d3c4c1097a2fea3c9c72d21991e3e3d3878f27810fd626184bf07e9129e25f84bd094d112625f84c10b961122253c66b094d1e2e9358bcb098612fc64a8b691a121e2c3c9876f0e0a34345ce80cd1a020fd46584d01881624fc6804d0d883634341f9840f19610fce26184bf0aa60fca684d3b3278634229d9cc9516d2130c25e93b30ee61e3c068843ca76732545b484c309824eca64ad3b5277e1e2c37082c507d23252162c4c309820b129dfd3c3276b0fb468443f580ea0fd23d7c76f0f5d49ae9da8d0d24d632c49df878b098612f421e841b019e2e729dad3c51a1249ac65884c3097e13042a983f30efa1dc41f693b4a7670f9c9d953c5a4d632c49df878b2787130c25e93c18b7210ea9dfc4c3097e1dbc1f983f50aa601d4686841b173949ae205926aa77703bc00f526b898612f49dd83fb24d62b7a9dec6e1241949ae26c8d9303ce136c34a897524d54eee25f84c1277213646c981e709b61a5c4ba81af08e22bda9dcc4bf097a2c029dbc6d709b14ed61f38b69276732549d8c03107a54ebe3c78726859b175416653ad8d9e0ef29d5c55307f14ea6010805485971b4c26e426d846a0c0c101826d0e4613bc16550f383be43ca833c3b30c1e1ac27e8c57f09f903fe0ea805101fd364e0f584da9aaf3f441174d479a8e364c6928d570a1200a40fc906704154e9e30a8472a3ff14248ff47bf82b61efc899517ba2f640129d2c5e30bbe1ac29d1c51904594e862ec85d70d6116f62a285bca73f043c8674c638da21932630cc6318c20722304c60b0c1213f29cec58309f94e6e2a5835104cd430636a834d21814e66300847b0c654e5e3068642a72b1834832c3d920ca4e4e0df842e8ef72f1c3bd83f6a4b7045c23d925aa72314fc826538f8d86077421c84d6a71b1834239405b88ae126a02cc05b000201629c5c6d309b14e269c489e311460acc50352fba5fa4bea9c4d389057e0ad4449538993b20adc44c5387a3de007c867803d05514e1650488a5057e28ba75dc233048a3aea9c1c331161d4e060fe82aaa6ff0e7c088819ea6fb13ec8f5801ea6f712dc0f34943836206e40508943016d4de61a683bca6ef1a8434a85bf26eb14f48265373814e067a9b8c3a10d154dbe35086950b854db60cc80a28a8f07ac369857a8213151c36885c4820704240028102a6d7091c9b34ab98aa648624c2c37d13092a664d68a9906fe2ae254ec98714160dfc4fb49d386fa274a4d4c9a915394d4e14e9352958f1b0c35c8ad6924f2b1c493535184ea4d42811c5632045)) (q (ReplayFast.packedGroup 6 0x1e7623b8335022e1e7492d47f181720aa23d6c1210c1a11c23a0c6d10a8a437a36fc11f240d1a9630c927a8d0f09cc8124573827230aa1d8c02f07610f4e55190d0876309042b94361845a4264020868c86ab00c423283d308950d1619f82f684db07ac08f8345240508d61aa91da830b056c1bf81848427093c925419b8336229c15f8a0a83370aec15e88d882f7029c0ce4097816207040e281b30376025c626922319ae05ec673819b18e6084c5df82e505da2fc46308cf9046a2e3c284821796561fca109cbf1012e31349118cd702f6339c0cd8c7302fe039405881c1038a06cc0dd802b020e1c2c38687290fe22e3c67c82e718c208d48f4419b8376025c62692230d4a05ec24b8ce703661a7426f8cd7016207040e283b30d560ebc17582e905c62fc467c8bbf18c2191c284802b01ca08d458292091792128c2528693164105ee20c8b8d17e2105c2058cf3042e328204bcbf1012e05ec0cd841708320a420cdc19b042609b40148b8c8337339c0d9809718e605ec61c836101620ec40dd83b5177e066c4c9426d812e31cc0bd8c3906c202c40e086a5038a1a740d981bb04da106c179868918c2029c36f426d99ce1a7404b8c7302f630e41b080b10d4a0ec41da8cf90d0e19bc14b8a428427339c0d9809718e605ec61c8361016207040e281bb04da31841798cf90b9a1eb4284866f0dd21ca20bdc09718e602c41d883b5180632840bd8029171a0a1467985070466081439387df0832339c338900282f70ed41d88c031942084c679855302f5084e1da83b11806328404b8c7301620a145c6823304061cac3818213082e339a109c075164505ee04b8c730a0e48b41058ce70e561c9c38187df02f63fd467c417b8a0e10645c6807502f6084c5df42178b2632ea04bcbf1016206cc0dd81c1038a025c1778c61046a0c0c17a8cf90a120e7c10287230e5e03743a0800d01ce085c66b850f12ea33b41f68156812f2fc45df802b0162025c1418c3904660a5c10187230e6e07e42068ca0812f26745c68bf1177e00ac67990cd0a0e1c8c14680e301620ec41da8c03012e328467c83c70aa601d4108499d97e22efc01580b1050230e41438cf304660a5c53a87230e6e07e42078ca08d270ccc5fa421380ea154c86690ff0e461cac3b7870307f20254242837f23f21a4c66b409785022e341da83b11806328405881c1038a06cc0dd82f117e2318411a8303012e084a36fc3031339084606e81f70b9a038c39086df04221d0264ad36d27413236264914e99130e6c8a44c678b16313e05392f096b71b5c5a0c58b0b852cde05c933292cb103c05d490d86c625ea419cb37016120c630982d5063d20be36a83570f0f0e4c1de40a1872602844b486d526f102863c38877072620bc4b586cf1912259c2c4907512ca028421a900712b50286050890d072620bc4b586cf1912259c83a896518ea0c848a481b5036216245a0891f0f0e21dc0e783af1062313c49590d90a4a1bfc4b085890b3a4364346827326ea2d6a417c393105e41d44b2482f87262d0448f878710ee32244b3914918ea06c419d882f055e24aa417c9670f0e21dc050890d106620bc89b9005128a3f942ca908d18cd32265a0891f0f0e0af443b4c758db20ef2633c95b086a2042627c787055e21da61dc65d25452d061a4878710ee028448683c312ca1afc612896b094a0e4c95e86d912ce10e483587bb0fde30ec4a2837f0eba19dc1348b4098771e1c43b9137056e24aa612c39b27591e1e0f691b7069230943c38966984b247c83982b11255250e19d83ba8f0f0e4c8ab40a1814243044b440a1873241d40f2878710ee0284418894301b11e1e4b281e5073245244b3907112d631ec1dd86970d3230ec1a48c25064210e40ee891f0a5a1bfc4b083011062313c05481b9037e4e7c06284730336256c1e5849d0b221e1a627c68d055209c47f2868e987707941cc83bb069207941cc914912ce24ac158891e984b0cec49c49a58c1e192a2c9c5070b250b3607389a505993046281820497ef150427e4bf5865a29ea5c9c331241d2de64bd832f15a9164e014859296bf13cc2a64b4d9e8e3d5c2108f4e965b13dc2a64aa983fe4e02551d0131fc91d2664591d5248d1c7e1da86d70b3a1ac2375c60f063512ee1698316889b01a40aa417b804e05ec04a43cd8a0e2e049b340978aa64d9c0148b950e560adc04b403397ea331422680a3079a32241f48b5f176a1c9c3ef8033081e329c6728c94889b0f9c64483cd8066103c6538cc508420f342658ae1198a11342da8cfe889b106c01943cd8066106c356869b0b8500ce5548b5f00660fb45a64033972600cc653840d19fe4d9c39387df195230ec2aa85070aea16d4662403395522d7c019850306d900ce5c9807515522d7c1f48c89005207d41038c11184a00cc681436d87da028a019cc8d0052081c39487e50e561c3439187950e6e01d41e281f5165a131425d84cb18ce1bac5fb9209020e17d48ff8037006a00cc63a81cd02ea1bbc38f81ab0f721d5c3a4905d23562de46278ccb0cfe420c66d8c3b089a0db41e68aa2984b1cac1f48c89078a304463386eb006e0fb49b64c1187da1112554cb930052091c0658c11194e01d40488aa9184930466548c3b1822141c2068cfe95531324265802f00622aa264ac41b19fd2c162848b052679) (ReplayFast.packedGroup 6 0x4fa41dc6b922cd20d6196929080e700a4039482d876e2422415c333235120a630992d8904f141c7fb48258c2640c2410c1cd20b9207e1929096903b1b0494a481ba1d62c923b6c47d22760cb49e887bc8b1f163c18282b3056a20a22c7c30510460adc427448983fe0a2c20d9324884b0f8c638442388460d9e1b3884f060a0a544204423860a0a5441c4367855a0c121b2c1af077d0d5e1ab92b2861304849c643078d3206c4824430590860c241828c37104a0d9421a8cbb10510c16184885510860d9c10081fd03fe30dc8f7903f05462074353858f0d321a8441480a9037206c48be837722da1b0c41181df1042207c25e8423060e0e844158305073e206a182c65103be0eb425e815b102212943dc90f30eaa1bbc1828368860f0eb410081fd03fe3ba476d83071d7d108e1bc93d527ad0d9e1b38855108607f40ff91ef05461a640d88423236620ea211c84306ce47bc353917d03fe07f415181b10d32108c8b688448847210c184836703fe07f481f8425109e1b0c21181fd04be3074034804d105a03dc2a58850884707f4190834f06a220b42118850884b47bc0ff81fd054606c434c916c884711f407b913b009a1ef413187f9249d0d9e184885510860d9c15f81ff06ca32ec41f842306f20df48e28868884702bc0ee81fd03fe47bc15186a70b1e1a840dc81bf22fa211c2118321064a097c034883488471b1c1d4876d21e61da424e8789084a108c1e583f108e6126443088650c0e0464244436790860afc10081fd03fe47bc81f82a30d424b044244365955207f40ff903f10ad0c268f1884310aa20f465d886703fa07fc61b91ef0546209c34c81b1057e45b4426430786ca0d9c1838309214532ee0fe81ff207d215642181fd03fe40fc4218aa9186e215465d8825105210d442b4cbb908607fc0fe82a3036208c493f8b2d237a210c61b8cbb10520ae44274cbb908630dc15d8cba90ab210c61b91e310ce0af44134825a3c6210c5548855104a209a42ad1e310862aa421c843710a94f5e411882106f6206a412c433104923ee47d86429a8f351c6d74aa9818a169c55451e3908647bc0fe81ff054606c48f1506d8a8a41b29eac0a726494eb625193aca38b1634145465986164714665438f840207fc1c78658a7a7168415549438d3e1a5c1c1894306e54f4630181150e261d1c3fc813b061618bc8e0c0fd23814f3e28c825b21514f362878503047214d29e5c60b0a454e260e981d1039e234a907c80327113f4e50d89891402499c5104cef99de33b6676920f113925567e98954a1b31b4486c47878daa1e1a931c21924c51d3e3a78724a5371b4c94d53c98d72134a9e3c04d25a14f162c69328a24f076489353c3a5ea10a29e0c6bf1825430e1bf90c2a77f029c90153b9836e054a9dac35b08994ece2b58292a75b193c35d8674a47b11bc34b923c8ddb183c18c407780ee1bb25c0c0250a0e2e0410353939d0e091c6c252b38daa0ef2080c49f020147268e4823325654e1634f86950c8d331e3648cc6a61314449844fd788423d721c3c3871fad4e060478184a6f307a41a58cde928706b41df439583ca0e544a1535983ca0d241ca83baa55f1b64827509b8b2a20421c4c6cf07124abc84d534f85a20be22dec6d10b794cf6090846e8cef0dfc33b50d78b3610a267dc1df06fa33ea7ebcfd721ad432616886ea8a7713d429d90c88e97076482e874b06154cce1c9833b18e94be67f291868283050417f5191957e0ae44754e65a2664644909423f9d1608fc73252dda74a117a915d2dd1451439e168922897eb12940e990e6977f2efc9158bf4907320fc41c82b510754bae36a839326f14b7645082b713c1468623e8115065a4682962d26711014a8e41d881d056620e293dc917056e21b2658c5db05f90f0665883c0a4d318649624fd39fa60af415d8872a497161427e5223920a0ae456b520f8576233a567c2b9159d480e1cf819e92ab255449251b793862b045849267162146b634a85e8a2af3eac7238f871d362d2c76f514f8d92192a2adc55b0abe43d2897cf6704923a1a1e9c42d07a52abe14e828c93a70bbc14949aba5ba274c4d58381155d274e1bd89d2a1ff09c414650e5942610d451450df911e0acc4cd50d5821e0e7c17e50c189b61364841c1b10d321a32838c47b15f54196139828a92ab21f415c89549fa721b448d82bf12493aee35386990c9539fe2fc84fc9a1b0e4c1494d03a1aa3f0a67fc10d02a511461c9845099f34e1467c82bd0576235a67cc90305722b5267ac1b102a533ce7f282a899df23b450e82b9158133b615e8ce9857e2802673d2bf2345336e7e992ea924324849ac4cd793ca0adc4524b519f1a2d4477046818f8e45143404ca78696329a662d34f148e0ac45604ca999520abc15688ce9953291c15c88b0949b13b42f9468789f21a1a401c8031952293265dc84f057a208a658c1b1055132a615782ad11a9293645b82b91499329e1c991da99432d6417b4c73872a4242626d1ad11f911561ef812508a930e62e682ce88ab11c422a84fc97eb2efc731823f1cfd2fc636585c4977f092475d4b8f872631d25c6c899064e2252595c29300fe0a2a591d01d0a652c860678440929b02844a64b058d2e1a9c2e24aa396de1f1a521d1d51fca43ac81090d0933b3a6c2dc8ea8932711ec08b926924b5))) (q (q (ReplayFast.packedGroup 6 0x105c2de80d50a9625522b8c199064202cc01986a30386131426481b5037a1aa459c815717e604e42b88ba30b922ccc0238bdd198e0bb41b9894d12d60df44a245c997e6066419081c3036a055c34d84c509921aa44a145719672008c5f9819902720c840e181b502ae13245eb8bef17861c2437983b111fe2582230c40b169e2f045b3859316a91076123903c85c300c4121c0d1269506660cc8cbf17e602cc0198be51722090c2058ca4848702cc0198593082e33da11bc7250dc62ec20cccb7b033208dc5b582e11672187432080a326da4f3412187d885c3070c26284c9036a4cec02342379672070c26284c9036a08dc59a8151005625e417085cd0b962d0a170d1ff167108de59c850918a62d5c2e582370be61fcc121c72d167202cc0198419082e2cc48668b66846f02cc01985eb0d461a6c26284c9098e25e4177841c83332dec0cc8243016600cc35181c30d36131426481b5098e011c0a8834f02220bbc1798b6d09722ffc12782370d0a161c05190bf1861090e2f58b7b016600cc351869b098a131c12182ef05c2107608884b9082e1a12170cb7b033209ee26284c9008d090e0cc81c3098a13240da8151008d0666351869b037a1aa41a08351033217ac5b8864309ce172430385cd0b9614fc121841d026a19f42308c4b183608041718ba11852198c00b827b05c1118626484c70cfe11849a18c04883b13242638b628487314c1728c4a833302cc01981990ae20bcc5cf8bfe83330d441a98135033219042a2841d19a9066634d86a90146190c0cc8243123d2e7e2058419082e33546598b9f0b26343a2b8c5710c822f325b8c69b0d5217ac3218be316e22f96059841900652f8e30e80250a1217cc3f9872d17c52f6e01288f697af1a6c26284c90d52311c4a1467d804a19f2017c0a326da00bc5da4b7b97b602cc019840b082e106462b8c6b16f6164c62f47d18fa21faa5e0c0b3082e00ca2bec57d0b852d0e26484c71686416c5ab402fa0720094017823700ad21e643d887908ee21fa5b8cb3916e202cc01981c7036a132c20583e717d603545f28be1019a301a13dc27b06e923fe5f7846511fd10c63b7879508612ebe196832b18551e662328b470f3248025aec24717012d1e2329040943300a48ff495181a240f21e7c509079d181e2e585cd0c0e2fba487c2050e521c9c3f287df0bea13bc7fa46078cfe2f5a0bdc54309f904ce1988c2e816732b461a849d0d46071c0e1869b036a06f4303890f02a205ec0598231143225445ae8bc1026631843208bf3046e307c1789151217d2866051824326d902ce65680b3014628649b640b3838606d4303890f02a205ec6568c35093a1a8c0e3869b037a25445ae8bc10266318417880b292a3131426480470c8225445d781391669254609a8137168d05ee0bd8950943314941068a1904c6243e3038cad07da028c9b68571121e18745fc802b267d2f7e2818bde943305ec26284c714312fe66568c47098a13245f78beb17f231445f9490f995a1ab41f68c3517e2181c2b8936d0146131426484cb121e011c03280691fbe2db411c8beb099e2fb664d8ade96db13142648aab97da287a487c96f197e2ef45f94607995a30d424e86a30d3603f430383ed121e2aaa303c607195a070c0da8c689383270456ec9bd08ee2712121c20d16da090c59c460781fa32b46238c35093a1a8c34d84c50992131c26585fd05ea011c344840d1986181c56e4a199312286c2508a189887311462484211885330e20d8b91088a0f9c6528cbf0842321a656c69b0d46127461a858d0d0530d60bd8cad02f613142638cc3186a2702661c4c5098e12942518b00997b10d45584cbb80c2007a606c5c90b9617348538c4a9287191c023473188ee2c4a0bdc39f093a06d40de817a8c0f32942438cd88bab1be43ff44698c0e461423384690baa1cc460641d783ae44922cfc6a70d32168c2cf8e7f0c8d119e303846686cb0cec4a192c706361a541b24cb7802a021c035814d26b5326e21a8437161116263658589262a170a64ac92b08fa297a63fc2b305722782411d1d51915163e41184890726445c2c7482389120e4c1828295104531c623d882a98bb195c8f34c1d8d822fa623d90f090472fa495182ad10452fa61828295055e4a8a5dccfe702a1011e4bc92c88087011c02146638a7e13f20b7c16f0cc60e2c9544a8183c22a040cb4b878186007a274c437242d085e284824d042e13a2000c001001a04125bbd22507a913de27b85190a2e012c00f4b538bb6117229cc51903fa18f431b93a10aca13f229bc53909c614da3ffc0230ffd20567fd8c0c8fc701a49cd470599560232380c93f0cd61c0438287e50fc617d42778814964b00ac563c5cd23fd27ae07185cd16ed2426368906c8ddb08040fe83410dd921a610081fd067e27aa41dc1d3107520d635f883490730e049d6436786ce20e21c8c3912129219e0588c9488931324224482989f620a2412c4fb104920ce1a090c88d8f1b1c98546e78dce20ca432c6572505193636c864c8e3f131438f44bb824612ea02dc16900b521863638ac687c70f8c5dc485787c62d4a42ac3e3199121461f18cc2909f0f8c62e484d87c62fa2424c3e3170d211e1f18cce908b0f8c64d484387c632da420c3e319a520fe1f18c7e907b0f8c65e4329852a0c14867413f8652) (ReplayFast.packedGroup 6 0x33d2618c4c5186132e60df8313055132de189815099670bd40aa45698ad213f2656c4f104bd3296123823d1cd9327e64c845519993276330865d0cc529ae4978a6314d518ce35e8632939b325452d44f18a3213c2223c447094a127c4e64c9b8d4e1a643234c978cba19845fb4c4b8a2e4e9a1b6c36d1895324e35581c108e532462b4878e86ef19741bb4c8d8d3e15a443c460b8c1608ba643c52309f9320e2ba845c87ff0ffc7fe4c8184a208ec6a84c6b90f209ea5f5c01517d531a618e82e3063d318673f927698bf468c50e411d823a012a62bc33f2239314e222822c98a34a5c116414f869e053a625c65d09f91856646861509f931264a68abb08f22afa4acc95915b1311e44588cf11d6499c4784c1b919e23bc19388be94fb29f460d8ad0988b23a424f88f09627271458592671625236e46d843311d5310e0658058987b3d0c6814c358cbe4ada619c0f308b930c62ba80fa985f2b044b38325151530a65858b13094a271243cc6170c2613f23f6c7ed10f1307e32f88590931204e409925c98370cb44a9414f836206fc40c814e838b06cc0e280da980f020c0634623980e188c7ba86251ecd188e31186291ed5305e1dd83bd181b06c48a14c079e3a3c643108f14980b223c46488fd10762412541ca831bc12ffe5f7869f229d2fe66a68e15026a3b02541c0cf019636024acca83065a25620cbc1b903624e7c0cb4bf389121b2c96a85be97df17f4364868497d7005c9c34be58d3e1a543224be3941211dc5014be184b242fa16fc2df09f90f2630483c887831b3c1e04bd189122f425eeca6908fa24c25ebc14d028a07225eac33d0b9d2f468cd8374979b03b400f440782ba193c203403f807200fa5e1cbc31b9a13fc6e54bc38a06141c7014bc19f5a2eb62d98fae974706e40df80fa880b10140464ba19fce409a5cfcbd123d12e6e42c8496972306cc0e280d89717027c20f808b05192e2613b85689707197c2494b7f8d2e1a9c2e14b7b804e1c343819010927b486c101490d86c624f44864a87956e0c945434b718ce219bc7db4b6d916a0ab44694b6b8a1233aa5b3d037040d2d1e2da80cf26ce4ebc22044e5969e13945a34b63a06e1df25abc5070a1239825aac76f0f2a4eac007844a969f033c0d1c02903462cca5a3c0cf00ea2eb45994b438b6a490259ccfeb08dd2cd62da877c966700a45e34b318d561a7432344c98aa60f32042c089010a13222bec5970af92bf614690b1083d2b9e73d82331d6d277e15989de949308ec1228e6892f33cbc78986711e6525be7508e9d0ce23a124b5c65f09311c1e15782b9149110c6072817d004e10c43838106833301d40cc477b88421dea201c4030929258606c8cab01f602da4a1c2e3052505ae0b58167003d23fe010901e91e7136c26c81af23c9047e1d9811f039121ee6198a7e9033043419447f38f1e1a3a1b2c2d107060d923e8c247049236ba3c0d235066248da3bcc32905551cfe022804103911c3e219887a8e13108421d46f383120722358c47d0d7e494480491a08d5b021c0e446a9867a30f2351c29d25c11a6e306864a8087141c10240138026010a29cc0130a7119fe0098cb68c6f004c96e4607802645ea2e4c013259915d600993a48ae3004c9d044f18026355a265c01320cd13260099018898f004c64144c580264532230c013208903ce00980f28543004c15041a180260682222c01321490f260099062877f004c31b436d8026410a14cc0130e7d09ee00986b08393004c0e441fb83a20dec68090c483ef0ab415788d0838f247c50d8479142d070e2da8b5c800b003c0028090837b14043e885f282eb1b4c9cb40d581c205d408340b389ea177c18f92ef2219028e2da8574806700f412d910a805f0e048794013816600cc20b802f07d202cc0198419081606f40098c8719ee2e44652842107ee1dbc3ed8553038600ba009c1bd016600cc205802f07d2004c0518c971966108406a40a3837a004c017869b0d520fb405186430c4220620e1c17706d906f605980330816004c66a8cd1193a32fc2828553038606f465c41c3805e0fa4640846506da004c66a869b09921aa429286210c862bf20dec02f07d232041e2867f181a312465f83ed03f6028c4b784f1053106d621c8a1083334334014921e81ab00bc34d84c509921aa42658adb15be11e423b895b22b62062009c0b30066311c01784cb07d2106420b840b07da028c9b68c9101aa06640098c8719ee23cc6524199805e013460b8c9f197233840c9cbfd08421e043b94013805e02cc01983ed188e0fa420c84170816028c64880d5009a004c5ea8c811926164c5f04013805e02cc01983ed188e0fa420c84170816028c64880d5088a03941e4802726da07dc26484cb168e00dc23287990ef2004c56d8c430e1e01d41738bc318ad035626484cb17222e6c5c18b8917162b9c5bf402f816600cc01780d508322cc206ac02f0ae202cc2308032805f15c4059803301aa1aa40cc83210d3600bc32381c3036a055c13d402f805e15c4059803301ab106420b840b19ee32945c88593197d00be01781990642070c0da8157016600cc26284c9037a1aa42638047198e12e41cf85c6805f15c40cc8139005e0c840da80b300661a6c59983bf03320c840e181b502ae02cc01984c7098a1aa42648047198e12e40c986ad038e)) (q (ReplayFast.packedGroup 6 0x5b41c3839318e630948568c98915f4d7c99b445d915e117264ccca105fd301661d924a97bb46948174a71856e27524e7c88f180a0dfc46448bb939e0ac415e88ba94df326485c924a939f24141578a70937726ec4478435139d13a645784e90c690e1e1f68386915f22bc15882bd117122be53782af120513a627482b1057a22bc45a88a9249a21ba274cc4d055e2f7222eccd7145d06d690e81b521c90e1e0b68cd120fe0e4c2af90ab00d600f422e82e5215a31ec1c38699152e48a222ec3e900d600e401e803b081a00fc769841702da41d4855907f0b1e117492590a319320bf40238b53212d06d690e84e9036911762c784f5274e3fbc023845d0c6a28747d0921d09d20adc4ed50a39da6105c035803d081a00fc855907f0b1e492c94e8c99008e425e31a8a1d141a13a47d0ce471be23e1c7d284311f4141ee604842e9fdf422c1544cd182da0e4c1444cc7866628ba597c0c11ff1247683d84448ccb1b04597416d87da2474668816d100e105c21383e90cca2efc9a68eda8ccb0fa476d8617967647d47f780b915da011a0b6ccd1082e109c59d891d252e05b418b831d0402185c925416d882e4a5c1f48c8b1da607f401e924b0b1a161430b86dd198e40e422282d113e605b43324edb9e763c842868edaa0db472c5768697016a40e2833d1f7007a47d405c82a69fa7089427e4cd180d600f448e8ed3177e3344403840d082e3f4c9a68e7d1e5a3b6c7938ddd09c62d3a7e9c06b007a42ac76984d90d322a5c9074cd180d600e401e907f0b1e33442af93d3241d334643c8a7c942b0cc4577491d87da247450a81ef082e136a5f4d01314fe208a50ac91d1da6105c03584d9007a00e434c82a9241d24761ae83b31da624742448a1505ce0a242af8879228e163436e806b16760c7c9a98b12942b2fa448e84890b0a0d7443c858d20da0c8476983e919562cec0f1840d082e02ec6688975092a28547e94cd1a68e18d46688985169a28325f4c91d091216141ae887920fe2fa4833934705a20b5491484fd0b4a0fa4291491d86ba0c84769804d06f20a0c171839f074241b42c2906707d2322c20680bb1956105c064909521ea1a8448e84991429247648e8a1b143a26742198edf00e637c250ad1b7142a0aec29693551f7942566628fd2a0cf163c833506d97960d72833c879228e01aa490c96d0fda0af44904bcb87d22f2a47bc24911ed2fa68598be8a0bf36fc0138dc8a04b40242c78a7d0c26185c7e891dc9a170e4c1ae4be9a0fe01ac53e82e5228d111e266844697b7093c5ed4b2f86662fa2382c0b50e0901de1e2807681ab009c06a40b38bce02ca4d1c507165d0e3e1c789a2952f47bc8c44619986e2a5a095c61902552b9e61b8d0a932330dc812465b8cba2b9a11dc23b1321100e0e9905e82db05b4201405b8cb6016a61bcc370b1d418e03180670b1e007a222c20d088923ee47d84888c0f0ed430347bf86fe1efa81cd2a723693dfe24492d49da7162c81c40799dc63dfc7698fa500f23e4a82ec2d505ed411619a88d6a08706bc8a4504180fe0a0460a82df803e059e0b382dea07f485413b929ca0730fb42e05031a012404222ad0090b1e1152099c13314f60cac56150278db242da33fc0830cfd407e9e79019a00a206640c8cbea02332a4500889d056627726abc5dd1aad402630283ed25a13fee1238d949fef365c1238e9c92a70c6c9538fe89247254c4914da3a302368a663ccc703fa0c5a7face8504923d6a7bace871bc63d9c3408f569ed735bc1238e7a9e3b287c5008333123d2b46198832f12bd254e4a9832f066a2b42491ca0514560ccc4914ee984923cc276dcf2d1e7637743408e7c94fb4a9c890494186660c9c4a0493b927629f275fca1f23a2280275cc3a117dd39b613c828c86eb39e41238d6885bf122416f8374978f3ae411e8d7281eb03d40e44ae785b20dc254ecbc722a640aa11dc23b0161264657380b08c8b1b443224985932226124fec9f713d20c9c4fd4991953a0e041bd89fc930b26444c289869a131aec68446738d7619cc3fd4e63a5c2005496542df84ee0b7c1b94c3189f2159430d827a8ad33fac23844558b3215a2043c08704fd007600e845497232e446558c309c2b485417e4e038a8a18126e6c60d229d185630a827a8a771b4429d483b86fe20ea6e5cbd91a7a08f47314da18d961a226abc5db01f5354e2ce851c97b308cc12382451a952b9e1198bd8949329245734d459b42091c7534ca5994a354c1198d449aa309541248d429a9b35cc1238e7c9a1f195c13d4bf18d962fc42c38d038d421a22680c10f003d324634f8c9099ef043400f4cf58bba1662222c0b10889174e7238e9b1f52174c7c3482390461a92670c3df07c2307a66cc859092926268df898899ab06dc0468fe882032aec55f894d158a040455e4c1d8532044a589c5710bfd28565898ac2923b24744ff8a15183a283a669c64305e23aea4c7c98f13060c9c4c34bfd9fd23f9c1ae4bcb9916011a5b9c91d142a0ccc4ff4a3389ea17fa044c08910b2102203cc55900f210845b98bfc92ef1734751443f88420fdc5e5843e92a725dc4a945bf8da214ec8ee85bf0c8a165c73f49f593ea282c1938a3299a30b4418f461b8a2a186a667c6cb0d0933262b884c505f9331e43c831a998721e488e45ef822a17bc8d54cbf837e) (ReplayFast.packedGroup 6 0x26a60d981c102ad269e0d890e8934b2e344524405821a4a4c00f840509f91e7e3cf925b07960fba2cac595080523ee6a688fb04a235324cec42f0186442a4bbcdcb17b234ea4b0d089264d255e0ff83be863b21e418e463d90da2294199889886c314641b04565819a10fa0b8c01502e21cfa18cc87906310efe31e85f90aca0efc26385631cfd15960ff85650cc5253e93e9098924f198c480c5630aca0efa2fbcc8b12010d9e1b383ee8be3481c23944e78bee139c2f84925881e10a2490c1af2171244639f910a92033f94903938c8a3f404c7f2846d08de147c90348fb848a350a094c749044e47541148129274d23de6ba866b1af114c6604842883db17f40f68eb8816f14c405b8ac506fe2a6a472cf691ece16c47ab45318a6202da457c8e710ee11ec4774875a6ea0e846674861a0e22c3a419d08b055609cc43c8c868fe3233c65e8abe81eb03d43f88901086e2bc23f8c433087223923f5cabb158611ec4a647a792ee39ca3c3c5091f951c3e2d392ec8c87253c23b89568b430f6c65144e98832137a01fc3ed007d017624481910f4d00fe02e803e884f197c24b43d38b4239fa01fc3d3007e1e1c1e9834d007d0f4e769803f0b1e269c90785a50b4231821b3c3d323a900fe01f805d814a017201fc05d00d600f41b38159007e106c7698bbf084d00fe1f4836702b201740358039007a41fc769841b084e103c01f804d067613a2213d34d18bd0d9e02e806b007200f483f858f07d21fac3478ed3241e190c151840f050a0d9c2138bbf100e3f745128a131e5a3c842108f2686cf3b4c1b346358d4e323207ac905164e10d457a40f181e203d209ec4a5027913a62c784e90c6a0aa43878920884f01ac01e803b20fe0c7481284268fd71a9c58289a68fab1b4c4d2470f8d4e1a3a382d27b12491b3e3678d0e8c870fa48cc920e8c7f31e414646399436287421c889c860f10ac18384288c2f094c1228e9e827b04f40ec90da8997132c62945e99dd239ea2adc87d0e1e21d2269c42b085246640d881bf24911146353869919a50d9e035803d0076163c1ae883106cd08fe11f824904663b0a1d9c3b318d5109e35389a6884749940234387a69a467415e82b103df325445a41e3a5f2466205ac2731fa50266307903880bb026402e878701320fa41f6805d1d7602d47698423134e07bc59d9365138e468c76d8649234a47c41c3829280bb0fa41f68099016a3b4c02e84d3234611441e1804d00d600ec01e8039072622bc1de8a2f0d2e1a6418e842f036a078a02ec3e907da026405a8ed300ba468c2138eda80bb3b4c1f68099016a33bc02e88071fba467459b8cc51439134e1f6809907864d345e58bbf007a185c0354427884e24946638a06884f2e4c5bc405d80ba02648368bca870f0bac3754099816a02641788292813302d44e9809881470af41c3409981320d341a080b512860fa41f692771da6269c211861d084e4d940f780a3205a0fb42ad84d324a63ab22add2531d51134e28283e909a614bc285850f0a1a42a473344d38a0a1f543e987e50fbe17cc27792188147028c014802b1b6a36ec6e08dc50b9a143412481bc8147141c105872b0e0633f406480a31c0a397c0cc893f1f3a102c7e440a38a0e082c39387df19fa47fc56384ef01463be2213c3e907da109c7558e951cea3acc757850d0a021e0c3f586e3205a14ba213c42709a600a40158dc289a723dc11284ed1f0a28646f444279cba3f2c5928f08844b143447b41ef8c1a4e343478b3b20fd07b634f86950c85078e4f88a2901ee249204cc0b501320a4a05cc603022a2c62059c6a70d4217a4604409981320bbc1718379064202d476983ed01722cec96983931a160e7c1c583a1051a208c1348c03083e078c24e91a303da07bc05941ed924e244443084d3208e1ee454f8ad7226a26ca0f1cb3b008e07bc21380b392c202cc87740b98726483a04ccc3705de02d476981e300ba02e4839835d16762bb41d0828d013209cc36e801f10f231a45578225172213f20f1c2e31a1642ac83f806b270e1a9c8a3416d89ea153205ac0b503da1e1c76983e908460fb475d8649134e17e42c2840d24964d9402e86092796156c14183e916764e3475d8ed30f0e108c32485f924964f2c28581e30bfa05b48fa911b138e18e20b6c50b0c9217f4112883302da18e65ee89851ee9156e83387052071148e2fc924a83db02d47698341069a0fa40f6863f0c7219042fe85f905e20b9c17988fb2496142c20b840d09b24efc1b38cab167602ec9c6852323ea05b49e586351eea1a841b989848a47142c144826f138e3dd44c289ab13520aec4ce8a99049210cc7d34367a41e422c4d341ed816a0d3476983ed24ee269c9b283e9016a3b4c1a683ed24ee269c59d938d06820c8429183670b1a078c0f6452387d23b4c1f69277134e2cec9c6856b186e156c88987f121ea09bc30490a905062cf428589c71eea148c4c249c7838e312415d9252934f41fc8559387241d148e8db82bb158a2afc4d7883b15350e1e15d88d283db42540b6ccc5038d03660ff80f9242a09d400f40b7934e271c1be89ae816b05b41c3845102da0e1c0f690731da6148c5968cab01b20e4c83480b7016a1a548d892288a4705b419d83e902da0e1c83991f5072641a434b86990a4612240f68cab01b202d46029228870f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e83184d384e22cda219d2c312ea15a21ffc01f164e0ffa16fc43311a90b5e43687ed056e25b213ac27505ae418a033c5a709121a842d1828905be10ac2698167164d01960338065007d146e35392f50a3609c464f870e8e2b130c8d3413b9176279c51882b7114d024e6d98b45146a180c990811501261ff43fb87150e8a04ec92b830a903b27341314633a6064c120cbc19706920cec679457598764d440b385748127024c319881d260d137e0d884de90c31fac4578abf057e21823c7c78f2315299e1bd8aa694c74a94499c2a5241d24b68e4891e90db29ac436892d126521b65358a6314cd1db60da876d10d92cf611e82331a81234e60184d2886710cc46942df8912300c04582de9223142481e42a186260a8448847d18fa23ac412a8d488f3b01443ce4b3b9322333459bc32905452b7614e8ff894e3086c00f499b857a266a3b6c45d13e21c14939876d245527c653889f095b337cc0658d969337266c157898c925b11dc23e892c8c5f1afc3174a69857a0abc5344ac398d20d7255fc96710ee0afc4a6490796522b6415f89068cf723bc56182bf161d067623d8a64810f0674849808687230a1414e867a871f0e3c1c8467b8cf6067a55ec29d139919ee0878ff88cf3026c00f44458cf219ec2fd8444939b2f548ea4963885610a40619340928b427462084f512d524be4d5898503360af444248eb925e01444f048e995ba23a44a28abf16120afc4754945a3da2512474c8e9157a0afc5814945928a253467d8962856b4afc8ce82b513992c7e152899105461a9c350832901da4cba566ca1d19d22272219c4330872233247cc4a509462c7c56682bf11f12ace21b8ab2888f10e422345a98b5209ea593c0bf170d22262198888888b11149ce4b25950211c22d4c4450b512c6621b8ac116220e044e1488b919e23c41c0888a961702347f54aff9fd20c7a56ecac516220afc478491d923a08aa398c731094a2b724c4c98914352ade34b8ab695db0d74809804695a3059424a4ab78d3e1a9c30a4a99a5623322546c353007d2a0e4dd888d086e26e2540c69f0d4e1aac30a4a25867e00fa43dc87b24291cc657f87311619117e53f8cb108bd072e5688ab7066a072a356c6ad1501126e32f849a826704cc75f45c58d3a171226ec6d709b9285e55f8a89064e2c2a4daccb518aa13f2315c6bf211e1afc315499f936a267a504d04d0d09280e0658d9c93f72a0c06780d11a31277e3658f7f0b85267e1cf899e936b044435649a990f2443a4cfc11115011ab604d8fe72141020e04186ac931f15dc81b8042929702747f3463d865a29ca121c2430c790c9654683251585251e0ee93c890db225445388a510da228435a81d90ed9247e4508881114e20ec44b486b913243f4450482d9132228496288a6902b20544a347bf905a267c485832d13691ae60df8cd48c8f3114475458983ba074c43541718b164cb40b84575803e06dc0dc804a82e305c42e04565a012163c82690ba8a77277c501417182e244e41e1903088d7285c48f847b143d116678e9363129a0cd456142ad8aea1162121c243065e4112121c873066221fa0e5cad1129505c629d82ad02e214ec28c89a9134e14941f3846b211a090c84086472012163c2c48b7f02aa1b7c0ab81e1039603f481389a70aca23ec4c286b92526447427e82e90a9e3d5c6c28f6903863a1a35cc229131e39bc4fa90ed094a100c13487bd0f7e1fe44fd89f7103a27a22b2caab1fbe09445178a9916150dd605b8fdf1ad20344789424382e2420429d851902aa191c804858f0b122dfc1f386df02ae07844d3856525261ae488e822b05d200b41ba82428acb05c4840853b0a32191c804858f0b1226a423583e70dbe055c0f089a7274608a401690ed048615941ba82811ed642247ef42439ae639f41218f2c86eb409c2b280b706e921d62ce8b2e8d7340242c780b521d914ee2a2853a8be309dc98c456596fe462c555437786ee0a041b9453b82e2055407e90812012163c2d581110a760f9c29e887516fe462c50485f10d7235cc79e8f2d1e4215945764a0992ee2aaa368cb2b003d1ae6813900916fe443c4c78e6f13ea4e2425284030f761c5c86189fd0c8f40242c7838b18762f4413b84fc8be332045e3453b82e2055408689a72012163c17a8b2b1fce007c1f3804a8a3f0be48c782fe82e315140b842ada012163c29d86d118c62dfc2e1909924fa33d432341ef94120acc4f24171a0122e3c2f8851f0c7a201c0f780970a7a2dfc61683e719160ab493e82d305a2163c053809f081e10644f981f314fa40e45c181708be307bc2928d731e7a147c5c790090b1e162479680d1114222944368899114e499c35c927311020e7c78a86710cda477a28fc1ef11f511ae804858f0252147c2ce85f10d2e11ac51245f1825217c47f282ad8b3a030458c4251848a09446a041ef971e4afc9a680470a7a40241f38b7f08e617c40df900505720ab40f74a25944a322c094827306c117c664585f0963340e457ac01b1ff12bc62ce8a969237246c43682b3122d2bb66b98f3d1cfa3cfc79c8025158f141c5b1820695330cc455f4a2fa0a210d423b8ada8acb10642058ddd0aca3c9a512c4fd0f1e15d42364a19818e0a62509cd6f026a387a3a7c3390e9e081a503c2f50c9107a60f49220938f048464593a70459) (ReplayFast.packedGroup 6 0x48bc2ff816d127a17642eb828905ce1b744338add210a483c404892f047e2aac56c4add864200fc5768d5515b9219e10680932046219a49ec34b02b200fc1b38b3b12792e8e12b89cd169709641f745e39556178a06cc58d0b1603620fbc1f711652b667ba8f670a1e3b024fdc0cb1b7915fe5a58ad881b3106c2bf8087194e111c06c828905f20bfc4fd80611746243a4fdc57f010e329c20b8d93088e0bfc17c80ed08360a249bf80d90ad6163c465920f04de09c44fd8fe714df29bc5554ba384e2483a5c9c01f013e0a2206cc57f010e08d422380690b0a163c133825f02f60834058841b081a0f9c20b8289134e364c21586dd204603622bfc58b0afd1de612482551a5515fe2bf92eb088d15fe2c7857f15c64acc67746458536301a2bfc57f0a8a182432245839a5e38d41278e0a8793160c1e4449b8da6192a208c411093612e2155c2ab17461de25bbc0e51791298e531846e96df08242818ba488633d947b08de31e9e10c47184b258df2003402b45358a062dbc29a4ae38a961922568c95b12ce10dc43b4a91886e2bea50ccae311de10dc587481ba586286408943878cda0e1a222c81b26350dde0fe8444868319741bb409986820262543cc371fdd030e061916490db010443645f18cc217c2367c3af0d9d1a1e61b8686944b019496849cf867a2892487c201179921762c7900910b911a608c84688ac707fc82044c5865a4f421e2c3c516ed10ce3538c90880f158c61843df8946101a1c3c505121d079623d919e832f2a447374165864230f206cc4c505f1021e20d8165007e105c2c6856b0b1e0a242068087032e05649a4833b03ca24f49a680471aaa15340b683e70a2a0f7c211843301b243e41c3493d985a472444e41e5a17e458a0cbc087088e4d22043c165007e105c2c2858f26f63f6448f909118f6079434c80870552065c85f83ee923f111c465934d185a22721c3c387027630b448f89cf056222c2323c4d909b61a640d8868d241d179e298842b05b62c9a0b2c16517264d220b2d3590836105c0cf8fdb03ce05cc20682310b1e16342c284470dba221417c85e7008e059456888db178e377479c80cf0c8d236e7c38e9b127a37c22f3d2ff0bce2c92227c44f1796236a53cc5a707ba0ffa49ec075127925ce43c89728d731ae418e495f92be1f2c486843712b60ccc53c495f8f96243421b8a8712bd0f761ee8aac97a30ef484183ba961714c42158ccd164d2a0e1de83bb0d32478226bc58909ad27ee4c289fb123d298e0db81bf161526ee85f8a62911326ec54184391376222454143e587fe0f925e5c43917d924f6014893c8eef3b2c3bb8f78978f24ec3e5843912192e4e1a48446969703440678d2286371ae418d4b3b9aaa4d3255ec137027234ca2c4c1d90b112a0610c924694fb13d4309927c94e30ca44f2d08b0d1925ce35c8972938b030411186a714f9268615b88c693231a5c5404963a63a206c98f48f9a17e05b44c848e9922e279419989d891971f1485f8976903718943148fb48abf077494243b3903645c48b9869f0d4e157c1d948919342271419389ae910b21e44b9481d84e229c2195c331065622f240dd171043209c489043df87be11b22d1d32b110a232c1bd889089bf10a4215869909bd156e1ed85a30851146e15f9300888f0074152c35119dd007600e8cee81eb0ae47ef40d984de385200ec34f003a33ba049c42d23aa258a02dcc091ff9007600e858d082e103404980d90506465c08093bf25f60a544c88b3716760a9402d869909b2011c5a591570c8e111c07a88f91505036620d8093082e4dcc00e91970b0a16342c780d904ba150c925832105fa0b6c94e85e108da4bec54b869909b2011c6168c4681b3465c13180630512163c19e82fd25f6036413a82710e1e2ce416d84fd1fde142c0d884db008e02dc7ba401d84ae096400e83ee88bf08340588abd1991007620b85210b1e10340248c1f2496096412b85850b1a106c049856b003a0a0c22f84d9103a1a5c40d8fe1193d117e12c8257103a117c14a842d0a364afc8ce82bf0b72156c3238d47026a396228dcc2d0c8e2d2a22fc379071623a200ec0490a420834058858f0512146c00e86dd199100762c78c1f09b2136c34b81af03623ff41f2801d08be11c25c8d23d08d92e1e5c38b8f804e00ac6e34b879c1a00a46de4b4b9f823a9c7288ee316963e4a0cdc19b244628c2043c08705112b76616882c8127024c6774165988205944a24a03940637e2436c29b044d178e4c28f648bbf086c56e439184363fe2080d1992785024e1c8825904ba1494177834f067a0d4420b858f0a860f9c206841b0b1a492c04989750bbe178c7ed8473220a3102049c2ef0b1e2e0c049810126f63f6c23780468203044c4368ccd25f6011c5c382a881270bbc14482e50b1e024c86a8fd91fb6012c00f827125f5024e17780fd0642044c4368093199a0aa40808b878362136a1c8c2ef069e0d4420b858f06420e441f48257081a106c2c6828925f61c3c1388b87171b03bc59c4b8781fa1c3c08780eb01de12540808b7989b2303426d4101808e040462382bf236d0e461f7826305de0d3c20b858f103a1484024840d0836492c216828921a20e44308843296c7329c01f4a8d86a22a32556cb27085d06766d9819d168929ae42c849a90db1a8435382e51559)) (q (ReplayFast.packedGroup 6 0x40f2504c2810d19281e06892e493af0fb46b349bb88363c3211bc503049e08dc5da49a38a0608dc67549738e0640ca49ec0d11df924ce2dc8efc925b289400e491f81ae007248ec40f1de5242e20d8dd48e7f1cfc9d148db8ca20dfc5fa48c19656418a2a0c29b0515057e24486c90a822822085c10b02bd226600e8292904f12249c88bee874b163405383a4903b098401f43a780520e9c6784637904e268a237c47308de1a5c34f84990c6d11fe40e847e90cf011c8e4449b8c12126a430c30d041a461a23fc3d90f1611fc217481d87b21fd634c86a7247d1e1e1fd917f0ab6197a3b6c76d0d8649c23b6ca290d7a28aa38ecc9b25490f0634c8d0287370e6c1e0470f83d64882380c257018d1b5601291d68d73402400e465b8cb64b5c7c040fb837203ea359c69723591a1620d84190d1517a66fa8e9f0bd23eca0cccfc3033237f2339c5b3058519a62dc8b1c8cb714342888ed48c8f1a6435086848c2f2cf495c4613823633fa0cccea903323e522f4c1991f1516a67c88ea51bf6164c7dd4575837606e42ba45a3995a099a2bac0f30ae9162694f8c088aeb30cc9588c828863400421845238d3a45a214bce71052e39a222fd1b91e82092474044518c6a315a223cd511b4510c632d84fc882b141438043b3840e29d43c3431b9f063df471c87f51d250b7e2d68668854f180c46040fb837e03ec593429f93f2275c15b8896851309dc14542838b121c7211fc01d0b81089610c918682130b7c55a84391565031e0a5803e811b01ec063401d8b1a0072039c01707b9007611f858f003a152c0398649011a1054291408d847e01cc8ca801d0a963aec084840d0852163c843920504c2161430485a90daa4bea039c23f06a20072033cc0f1215007600e823f00ce02340348cb300e50236033823f003a46542c5840d00e608c414382830b1e0e4c20b922f14c60894144808c844b011c860819c811b0a9c796407380ce08fc00e858b081a0a1c141807300d242044d3808d047e01a40aa806704be163c1c9810d003e086c97d407380ce08fc00e91950b16103414382830b1e0e4c14f80730b0a105c4b9890d0f962f1c15f82b7086e430426f8a4480e7019c11f801d232a08c4143828300e60a7c0338393047e00742c582830b1e4bec1d9890d0f96105c15f90c1257d01ce6f88edf1d363ddc0398029185a0fb44b182251f4d0a7e0338283050e08fc118801d232a0a7c1c9858b25f643ac20b90c1089d0a9e6ee8e7d1db2033c039429f9dae39ec6ed8f1f00e600a44b083ed12c608947984289847e163c33d92fb157e0ecc349401d8b16019c1c982f1003908fe11f82a70a7e0a2403382830b1e1614925853f0a8a163c1c9829f1cfe326c499429f9cfe326c14f425184a23daa153c23f00ce0a0c1c9858b13750a7e14f861306c10a7e14f83610d1a06fc94b429fa576426211fc58d0b1e0a2418d8067053e00fc2c28061050e0a0c1f4840d1d7648143248e7f27964c8c175843d047e06c415344118c2e17a218dc29f007e0c6c20b8d928637019c1c58393053e00fc030858b05120a1c141858f0dba0c6c20693230822483c67c90eb036a258a208c2f50bfe10f40d681b1011a4df218dc585007e018411d8bbf07d2103420b89c70822206418d868c882347d448e8cc313e6336218dd08b25260a9a14fc58d06360a24033829f140e055214fc31b0512019c3e28287050615ac2c7838b073e055484089a707de0ba40868417081a290c9918d93011a29bc14f431b80ce0e7c14480670f8a162c14183a107260e2c18d82eb07de290c2088451126510462b5806706f20a1c14485eb08221034141858f100e161435c441192c2220445388971132074432886728637019c1c9858b05120a1c1418649082e191c48f42a5855e293a14fcc2d12590a660308bb88513019c17880670b160e4c22340678b1a019a11fc60f0635036600d816704fd019e03380d90b1e08fc15284152496177417b8289021a01a412f821b103a2e4a144c06701b2163c11f82a5082a492c2ee82f70bb220242eb85851cfe0ecc2c58411081a105c20d842d051209c464f829926f62184118843112be02dc78a4299876a1b7413d83b5053a0a7c12f870f0532043c0f9441180ce03642c7823f054a105492585d70bb6161473f82310b1631cc1de907907762f4434c81ad035e06c4142841108e2011c2068ffd089e10c646d8df11eae06047d244158a86087413042a5854a162c97d42a5847e019c06c882f18e6476c1dd85ff16b206b417b8c3b2586106c914423f81b2019c11f858b19de4bac2ff8a3316b20bdc63991db0776305c5b481af18a108fe2c780d90b16161411f82a506cf17e433142a59466153211fc58b047e4bac907423f80ce162c06c85ff14662d6453e82f704522efc9078c73077a41e48ed83bb25861acc0d68c3b24521054541876c80cf162c20680d90b1e0bcc173841b0512105c9df823f06a20d24917806709b613640d681af03621a6407d82a505524bea152c81d1745019e1a88a33245e17fc2ec85d706920d3c14482e705e61b74152919708da011c04b843116260d9c03180671532202405b43678b1e15d461685a2854b095c22f8b4a847f03642c5841b082e103411f834d054908fe2ff922f02da24f411f8d9309b600fc1ae81af06ce20c211fc2f3277e) (ReplayFast.packedGroup 6 0x16c439286e3167e13ac5c0465d953245149b344e19c1624b471b8e2f0cba102c20c8e2d1b72341c3ed876f07d213841fb465d8cba38bc7198e31099e0fa4715892d1c6e16c47058d0516c236e43eb840f0f221c24716465d8492382a06cc48909fa09fc32e80d889c3108471543b5a41a30ac23d8b9886df09bc1b781b910110ebe10d8b36864b0c943498939064e2532192c32512d108ee5d49308838b14242e541b38a0e092a033c8e12642019a058c23b036602c410683b5075e1a74131806525f506ce37381c5201215240d941c587da0ed41d781c525f506ce1da83af241e06cc1f3854509c11a76357869d076a0ebc5128b41241d1b9e1f686e69133289444c4a2f8c0618ba505ca25003a0a324f2c05f003d253e28c894e8deb310c37a88fe93c72c9c2154569932215a24dfc0cb01a237da02cc25501a2016247ec47726c1239e20c8f6e8f071e0c6d248d981962a72461cf6d1f9219b47e3488b91de222c47388cf137e21da3cdc79b11860ac445a88351151230e461883511f91e6e53482af057a1e6a3d2ca5114160abc46c43d189fe0f423cbcc0108ca1e5c3d28480904f019403540e18b6a15da011c0e11c1a008c6a0479b93c620d451c46ed90320aa2325c4f5252608b22e5c02b16d64824592872a8a471ca43f2872b0056172c3cd882689f713e4537415f8bfa057a1eec6ed0c95006600c83dc88c313ec2914097812e118208dc6d7200d042e08d810a90670a74731464580821912379c22d09ea07f44f282268abf063404b86f283bf077c512855e88d311a48e342a184b20a82398c4cd0e61179e61b8832840308042f348cb8462232a064c0c9145d29be27d8c9e933730dc53849518462266a2f7c32d0bdd148e27a8522816b07fc05a415f86a20e840af464b8c1e1aa2305c6d30c961f5430548db9022236c3ae87bb0ad609a438b93810519247e5bf918a91c307340e781d110e5185682686148fbb08c401f477b8d722dfa35ec6d90a5f1ae480340e1804a00ac69940d581c2238406a414185f6050490a4485890a4eaa0bbc77b0d7a05dc1f68d3907ce38f40188e4f01a2384c012895100aa138c37886e10a5d1dee35e817707ce38f472783ed1a72384c0188b5712a114be1ea84210a5d1af60bb83ed1a72091c709417782ee371472f86bd1a72384c28183e900ca38f47278e57003a39841e88a6e8ee31f3c3708ff087a316c42108ce507a21f720bbc6bd1a72384c3b88e4507d2019471e801d02ee39823b8c40d1cc2397c70982491cbe393c35e8d391c2634141f48e3c8d7b397c35e8dc5083639847278e13176a1c9c3ef8ce514dd1af672f808f0d7a3984026891e8d7b16cc27f80cb0042095454e8e451c9e102c72d8e57099e2d1c709452f881a39121e8c50d0ee21b8c3c683d10a5e11dc21d41778aa61af469c83ed1cbe393c5d381768d7b00a472780cd0ef508de1278031004a1b54103903d15ee08dc0ea87230d7a40349de424b8272092c36a4a998a0616c4541cfff079929be2078e4494c70d0c8fa46ab994e11222e2c0cd2079143e2878b6e8a47184461a446f9bb605f470f4317803e004c7f58c3f08dd049e0938316863342fc5af831889d318d488e42659366146c44341c1944a427c53284771b6506ee12e803e812f289411d83b5075e483c0dd834f03661a742bd809704ca02c410681c10d56011c8cb847284cb0d440ddc1bb1662099434e81b309d10996132806903821aac04b804707d211ca132c0b1041a09940e0869d03661aac04b857b02ae41dc023423b8d5e1a745a041bb876a0ebc0dd80a5241e08ec35785c48477029411d81bb076a0ebc2a2920e847706ec29183eb19260bcc11d80970d3a06cc2bd8aaa8a4706ec17980b1041a0ed41d7847582e2483a224ca25241d06ee531854b05ea0bcc531920b09120704357869d03761aac537844908e2312c2ff91f926d211d42914a6f812e1a740d9857b008d298e17992810161293e605827e9487140c5514a2b890a29fa1acc35301374ed4512858f03c2054c7f38359241e007404d90fe93af102c75349bb8052487c9b3493d85aa29f2135c00b005a09ac14a822a9267028c47e4809a2b22022270c3af012e324c90784e11555209e2e585f287f3023c149415f82be2ffa0f6c82703d90256866872b0e061c8c3b780290aa601d41fc9101012a12145d9491d956e11b2485c257007d040e0bf8102902f1424012824b040d08e64e78baa801339dc40b80291baa26ec40b8e77127a3c2c28180091d6a143c11c8efd0b6214cc3e987df1cee00a46ea893d1e163bf4672891c902f002475a893d1e16143c73b82391dfa1f1e5ef87c68427154c0e1400980123c341098efd019e242a004c2131cee24f47858249102e3bbc77e80cf17ce3754004891c902f3bf410980d107d2359a161d01d102d084e73b893d1e16092449989d71ace099c5da82130e4e3bbc39d8efd0b720b0c14a89cc93af24cc4eb893d1e16019412b8efd1e0a3b9c57185b90c52240a499c9d71cee24f478582491456359c0328933114528ae73b893d1e1609245da82130e4e3bbc39d91d51dfa0a542dc82c293af402411f893d9cee24f46ea802907da359c12389d70e56080a4ebc93d1baa0fb46b380cb1cee091c37c83e71dde00c49d4493d93ae0f9c7778031137639dc1238507127a))) (q (q (ReplayFast.packedGroup 6 0x13044db847f1379060690184c3097e130425e840b096612dc4318ae9162a32145854021909206041f483e710ae215441e8021109a093c25384c1097a0bcc104884f0e5618a409c87a90905060641f84a707ea21540c082c487eb129c1f688570b0e06063ba87730f621dfc3ce83f5108e2114205885103020bd42124181897e12f40c08671095500ee3bf83f2807300ec01c855e894f1bfc253841910911bfe253884910a224b44238841081e1ebc42244a7908224b4423879310a2213437f84a68f2724b4423840b108a213426183f70f261e1237fc6ff21991e7620683f51089148e28485228dff1cb43da467f98fe28141578a4a8b0f130c26093b08923018481a8ba0883b19ac1e743cb81ae25841f383cb1cf64bdc74043cb879635e497b8d6e87970f2c791803120750f2e0128507083a081c00580310e563c7c4b98dd6873b019499c83468533005414c41f1944a163c19482711fce025a08dca2519dd03de07b811b25d6404208dc11b144a445c97d411ba5d603de51288b10cfe03dc0ea81dd12564a3452d40f791ce291c33f80f726f224aa07bc8e7148e21b433f8a5f144a22c407b8a57073a296c0f883cb13ba014408d91090e221d142488c8914c1124651288b113ba297c09686b501fe149401f8a25116201444738a4710da297c6b7833b146e3b3410691aa87970074406411b8cfe0e7452d80f714ae21b452f8a25116201444c991090e221eac1e58a53003a046a1e5c67f11ce291c400842121f643842568a61132e124452c439d81ee295c096867f11ce291c36c8a5f144a22c435f839d086a294c2cd915f223e277407f879d0a4a0f2c03583ee873b03dc52b811714be21b489d91290dfe1ef402685250f3d03de33f8a2511620e743de871301ee014440d439d94be19fc4738a4721ba296c23e86bf144a22c418292b526c2294c24e859b07b210a41fd8a591826127c4cb8a61073a161c9bb8da081ef19fc4738a4721ba296c48088e7148e19fc52f80f7266628da480c8e7148e297c51288b102b2296c8d08435146e4d5c52948e7944a0edc80891170cfd21b6473886d1255239e33f832114be0c141998335065a291c4ee8a370db2337c2be81af110921b633f886d26f2291a436ca5f0cfe0cc440dd11713b907ee07e849d03f519fe512867f148e297415f88b08b8f12942e3473f864231ca042c085277519fe52e867f194e24aa33fca25003a22c415e89dd14be04b40ea815914b6325421c938f06923094639893714c2265c51b84a506ca171c51e46158a4a160a249c40f0925114e00f84531735178e2fd8ae68b9315ac2e345bf8a0e2d921d9c2090765168e065893e8ae3098c4e68266816302c430a453981622f5a18bc0b1062d02160588084810702c404144f181622472265c0b10e7d131e0588c1c88eb02c42d144138162206a1e4c0b107910a8605882a0855b02c4156440781622c4a078c0b101e10efe05884ca86cf02c42034347816213c21a0c0b10cfd0b2e05885c884f702c42b841ff81623fca0e4c0b1098d03ce05880f2834302c40d04167816209ea04bc0b1039101fe03290b2802702c40c48d01031a004a02fc26700be01fc0ff80970462106420d840f07ce152c2a18a77245e1fcc5c18281014e059c83c894d008e0a767d28f931f7e2d0c7534167881e025c2a1854b00fe17fc41485d916b2152420d823100be0a04053931702ce02dc165829d064a3c4a165c3251e350a762da890d1cf22d0c78842859eb23d447b78b431d11061e2fc8926812f02c4140818712ae017c03f8a770bfe025c0b18c14830f029c0c342138162084a0c3c2730502017c03f8187012d084e14e8538830f07fc1b34097946632642ff854d16d220949d1817080bf01fc0ff82850502476c053899d1fce025c67b805f030e09bc03090d30bfe175c2ed90850bfe176c5198419081e2e0c4a685e31fee02dc4738f511d12084c6c3418780be26740ff807f012e33dc14080611fce476c5198a2508ea4a5c2ff405f933a07fc03f809719ee29dc176805f04be17fc10d8c1521020d0204bc097250e02c40ff89010bf22fda04bc0b103fe0efc04b8a250502476c14281ff0b7e483a04bc0a7133a0a04142826f21b20bb41a381870b061f14436803d028e025a0c3c0fd23b6289404789850596104c216854719b606d44c68a29030e28c2165c61d059626247b68e891ede29462819210933b0a0417b899d0bba2944493c0b103fe249a528c99d276a289414091db050a3aec2de8cee93a314d4744499d8502326223ac22908e925365dd8ce3160e12945804185894a074c4089055030924e655e92de86db1a7c1b641cd839a4962470c01b07212026163830a861b1d943b087470eaa274418647158c061c522e3c7bb0e2e1ee43aa85c703091c262fd84fc89a7006c26946e7874217f417f439187222a5a357cc1904321a9c15484bb065100be252802e8d3b1bac9d146938a924a222e3d115226516867088d3480b7168402d4583977e3554118803f144a0d2c3028cee82c305842e344e18b3646644ce41c389c238d4717892d1c6e160c71685531c160fb40e18d2e8b07103c2708e351b72160c1f68d2e8b07382c4968e3726d624b471b8e0b0a0e1cac3818e2f019a40cc005841c89c338bc70584e11a5e2ed429284e10b0624b471b8d2f1c16) (ReplayFast.packedGroup 6 0xe842c7851906c2115c00f93a3183e037c180809919160b4c228894d008e3bfc7288ea71f82351497944578726010422b854519dd115e1408393217e43b4808436188324e2c25b408d8b1e0bbc174808d08ae2da427483610a3a167438e4457a74618d403e408d8b1e2c7c1008017021a023426381f305434edc9074201803e044c7f389a7009505469d1910b165e21d44cd928f254903be374865d0b1e0fb41f383a1073e0a0420784290402278c21585310d4e1a6435080b3199a115c0dc81b1037e03bc20c857b02a247ac4a682a1194a01e4023854b038d1ba632e83e708361ba414586a904ee1bbc207855b21ae1532377c3e70d52163c8cc8c9d0a7e158c20780c28dd3150c2c783e72332106c595828b0d520a2406c840f13c51aa68cc88d28cbb0f9c4b245d59eba3a141c38d81050a3d3401292328b3319ac7ac44cb88363edc751817700563d7c20c840f1f6248b47c744aba4f237e40148fb504121c943718fb70b66141c5414375860204b41ae415789ca413c34b859d203214640ab80c1095644720abc549209e1b640ab87410265055e0ab84e5209e1b2c36c86d70d2e15243a0859d201216642ea89a721024014876911909963f940f0918b06ea0a044b08fde8bab407c272459989ca413c34b859d018244748878519095712ac65f90ed04e209cc2ce80c12012163c41284fc82af152482786d902ae3cb427286cb0dae1674804858f0dda206428c86df21da09cc27e9297279e35cc98880d111f620b20abc4e52032139440c859d02ae2fac827869721da09c481c93ce82af139482786cb0db21ae42a487410b3a40244d3900521da446428c86df04e2055c0f08599185a05542c788fb134a030467b4599850223ec4c28d851d0e3da47ab8507140e0f9c7a344e589ca413c2ce87410a921a5c36c859918ee1754796803f07ce4664790865d0cff103c793465d9ae603442a49009084223ec44d459989ca152401f904f0db21ae43a09009185a090c6b98ddd1e7a3cb447d85991cf913962a4904f0db21b5c34b87410b3a40241f384e50cba005457a465d807e163c34787ed12c2175640380c120711396827874107ce1b5c34b859d2012163c63b868f008d0dae0ad81ab0eb60daa26fc3ad07520eac5394323914a235c19188c4874f141c1d344878c422e62006d2090e5600342ea43558b662c8a12ace1f04aa36dc1aa840f1c390d5633f82551b6e0fc42728e2508360fb47148d2d02aa388c1f384cf1c36108426f865d15be12d4572866b02ee2d649178e171c42039c24383548cbb152c9c58a1112ba029402888de89bf02ec0618c8f0852137c215858f003e30240dc81bf199a355c64d804689cb095420c8db684ab19fc12a83ed1a59095670482551c4e091c32e85071c52103470e84e508420f9c70d465d848e2d3c70e840d0b3238a212ac52504a9093e127865c8cff09546968e1f1c4e0fa40328e1b1c4619fc354801d1c511aa62dc8b6107a21f5c70e87910816103c7128db7099e2c8233fce270492382212ac2550b82389c70f80d10b724f1c47642559c4e387c06882550b72106c2068db71c3a01d447f86f50dfa1b8c3c68537088211f471141818eae0602321c24701a2316a245c191091518f619d8c248b973fec74d45a18ef216822ccc0cd0a0e33c481e872b001625ca2c3c39f16561aa210fc21f0c09157e49a83330c7915764a48aa08a373ebc3368fb0843f15241908545073e087c28d803f02e21464804858f20ba3f44627451b8a8a1524190803f02e2087c804801d16fe043c28c8549014e21d41cf822b129e005487344c3a6f6011a10fc32118e6201a093c21f024d083e19a860323420454107923a8983325c84344bf835a4ee222dc3a105490f561ea8421081a3c9a156c67f16da2282091c45b20b60ab400b812326820c7a25ec501049e172a25bd3b70a9a0fba259c1e3044d12ae0768ff8894f2abc97a44838e36176c93244819aa644c41ae43ffa012163c1ff447f813e39b223cc13519b911be39484ef0dd102567ae8e851bc202547a6442581a227ea08fc1eb023d0b36166804287eb146c98942a58d72277a0f7c1ef05720a921f9d20f04de0a2a1f1c3fd0a610b7e2378f2e858b40242c7859883ff289c321847908fa2b2a009c01305bd06ce00991f28357004c0d5419180261bba0c0c013101d052600987cc8103004c3e4407d921e254a03dd3cf196d01766fa85b31bed00ee4a5855c804309ec27e4013907a00ec41f80130042130425e83e910ae04d424087a30836103c3b7884707e62112009c3e300260604010818d058a12fc260805d12ea0fa420d840f10ae2114423884307ce2d5442a8723176a213202ec021035a0b14512814703d605242c7807b00ba007c077840f07e90176010802d0836215c423884d0366213a009c013144a163c02e8fe7058a31f4253407b8832008202ec021094e01ec040807d03fe308420c84bf098212f424a84db1629004e0108013013a4b0a009c2c50042004c4ba8419081e136c642805d16d23362009c2c500420644244801287eb125464242c5807620fa0c0c09f004100ee010818107da215401d82c48303008442b85870077106c2078773108e00ec4224021804221241f181810f2621440be84c3097e130425e83f5137220dc4e589c907f633845fd43f58986)) (q (ReplayFast.packedGroup 6 0x17040ac83e9009a01a4149841911e62bec5608b0f0cca259a043c06507da03e40438069222e467400e8cda810f01941f6823f010e031c17e803f0696018407c89cf07d201941f680951fea160c25989c701ea042204ac48915564cf48c5922f0bb61a5c34f89910b020f8c34481b50832102c04a40f987d20fb47ab8f471ece14347438f67225e290a043c3e907da0b940e1831500ca273c043806900c203e41f4933d06960fb45558fdf1fea160c25982b90fe103e6244887b01f20d0400f408785ca070c17389cf07d201941f68315008e00fc13a846d160a021c66d919c84eb485413a887a862b3d5c7a38f671d0e14345de431380ca113a126cf5b1d0a093478943099eae3d1c7b38bb71ed10b6e78986291eb5090609a84bc800f090409c862506060cdc3a6875301ba1be400383b0854315e481b8c10853b08c492f80c70821096e96f89391425093e030816a842706bc0df8fdb098d063e0ef93891361015602a858b0836084a02acf3d00aa35cc796818f0b823cec5ee8213081e3c9c2a98bb707d23c82109cddd031e3cec79685b9019e084c5128bdd1145084e1188ddd1e5a033c0c78f3b0b7201546b9892d07d23cf47908b61087e1f5c3e98f270e061e443ef840b000611042bb84a51e71063e02a83ed1ae501560c78f3b009a01520c7c92d1e7a3cb473e824f176a377439387df19ca19fa02acf2d1ae60f9c79080311cfa009447d80d1140e015427185070de23cf437083d482a3289455f40f18a960e842ff40d385b64f3c95681af01a6054418981bf031e03c417d418f808a0b6c0db81af068e0a84109825b01a60c4c0a881bf041a07f414e8679031e0bec17f82c706f20e2c1d08abf0cf60c5440f830915150c5653d8a9b135e19645624309903e0afc45f429d808a0b6c9d193cf06260a7216dc31501a6054418982fa84b70114189854905c1084e0698151008a0c4c28c854b04b608b2069c3ed06260a8402281bf035e14640fe821304560b6c069421385420c4c0df851903fa0c24272854d04260f4c346430987da0a8418981af036e07f410c82db073a0a7216dc3ed035e106c20c8b8b09b6152c1f38feb008e0b6a170c15722150b6e6b98e7d1e420b84796425b862a0bea0a8c04501d2096c88581fd003e09c40a840d381a60a7212dc25b01d2011418981bf035e07f406d829d013e007a150c5190dbe096c5128313053a0c4c28c86df035e096c0fe809f24410a762a48231003a0f2a0c7d04907761a64504418b8316063c04b428787f645e2100d23915822c3c1988a1d06420ccc4b386af25fa23b20ffc6c10d762ca20c6cbcf16d5043e69b817f1b550296015922c813b01a4840408d934a0cac191403b814a00ea03cc55f0ab900ee04680790b1e0f9c207841b00764cf4184918b218e322c219903f16fe0be41a7854c80770fb42c7808d007610646c980790d0a106c207810f0a860d3c84082f912d625342a58549046208d414286dd016e30ec168809d06ce05ea087c3ed0b1e023401d84191b2601e4342841b081e04b41f3809f1fce043c0ff833f02aa269c840810d19ee13dc4b5934f005a2534143818d0a8a24ba0ffc58f021e3f9c09681ff02aa269c840810d19ee13dc4b58201005a253484c818d2662055c49741ff8b1e043c096835303fe4264998828713120a7405b9392853b1cc48c8428782d22aac05b8ff72386361c7b88e890a0a190a0ffc3530b1e3f9c0ff804b03724444077894d194a2aac14e41ff8b1e043c67b801f05fa444416d8a87202100ee088803a831b3c5c6c38f7123b23a22087c34b03d103be4a28494811b027c05380790d0a106c20c840f011a163c1f683e705164d24077818d050e07fc4c4894d021e146429f8866850f1fcc347863b16bd07fe0ff92eb19dd07fe85f804723920a720c6c5450a7a2dfc3478047021e06264a681699a8a0a72087cc1f17062da44f982fc81df10641f683e710020d849c584db06ba2ff427984f50a3206c48e682d1150e305204ecc3b227a05ea04cc1ff12da0afc3f6408d80f2026404684cb07da08c42a58549010e1a1420c840f19320d242ea92fb014e4cc405b408d87ce01e4118854b0a92021c04c84190b1e03bc04692c312ea4cd49a48b390692011c26c84db013a0672077cf571f523a6c1c38faa81331524077809915a1027635981b115cd026603c86850832103c2a5854901de0f9c2928099089e2864400937b11e64c84445809d0c02043c58c8b4c821f2b944db8b9d1561027657d82bf1575026622788f3143222bc23d8a9115b5023620c840f098606340878189013a0c5a03cc0790a920e4c140858f013e02341a7844d021a33dc1d792fa811b0f9c2c7828705020e7c207809f08a2106403c854b0a8615241c983a101de023486092fa811b163c0f980470dba02344a6844f1f4902364b58c1f170605a41d7857480f30e7c207839305020e84143858f01de0fb41f38419013e023404c8451054215148ba938b00f2071c227861685430f9c2c7828705020e7c207809f08a202641f680ef0726106404683a10542364c888807905462aac7ef861701920ab2150c3e70b1e0a1c140839f081e027c228809907da0e4c20c83a108ae43041504457808e01e2228c4330d1d01e68e4898900f102661f383ed01de0a1c1cf82810726103c20c809f011a) (ReplayFast.packedGroup 6 0xcf4118837b02e6199c09693490bfa2c3c1998e79125a263c78d4127922a0d9408d82d110ba0cf4093816a813723b405680f7015e2b848758269230e08348b78aa7034e069442d885f0136270c0a08ac106920f0c65392eb184a2c248ce8595162105060d281a711da02b407b80af15c245bc5539187041a43ac134809b1386086c2d388e1043a02a4180885d076e0dec1868321040230bc1918cf705f605041d882c70f5a2c448e78afb061e1d62186c85d061a1fec5698b11161e0f240af409b81360e949ac8b1115821aec1be830d07710d163b287470ed223b40ed83a9076e05bc1a28a8b044a06ac08b8afb15024bea112c0ad015e03dc1128ae0868b1d943a39281235505be0ad815d154e2c0c1c5816f10a62024545432f905e4bea100c3b70401089e5128fe3044d0b4e42e8321065e0ccc50e8b0f24c645c4950827317ed026e1908c731582217404d82d312ce0cbc1998a1d161e183c496858685a70e7c1908c7310ba026c560842903c2044485e834505a6279450e83592705026e1908133013630ba236d2eb023511a66fe8dc90a1e373a10ec21d230d119e32a865317ee2f92113c547089d07b649683a103d901ae113804100d51166240858288af16e429b400d8a0e04d40068a7488a310cc31a861a864b3edc6fc8ea309923e3a16ac49f128d026e088809a83a307442508b7c82cf16ac099816704da046a0b3c0650b5604cc190845902ce0b5425d906309a644fa17cc1670b562b4421b8a1906662ac216ac21925f5059e477922710ed053e35792fa82670c940998a1726f607ac883845105f104ce2338133064a289460d858f0642267c22b814f08a24bf20a7c3250266115c26682d507420c840a7838f0bc6059c28f4467864a01a409944578a924a2a228c891064a289460d81330d260074998923908a2285c22b84a518522b141938a8e88af073c83582bf158a171c54d445182660c84192806904be086c512858f089a33dc7f090e285f30c9494682d5a472289489f8c1a82cf114419082f905aa0bfc19281330d2648e45128c1b003a17842f280ed02ce191c1c8913e82cf289400e86930dba059c97a828b0bbe097a228c3210e7e329c9a443f581a61a72132c26507ea437a142cfd514820acc46440878526021c3f4407b8d720a4c01d80218b160a4c1798419277e116c2ce82e72012163c29e80210db20a4c14582f3083209cc12985db07da0dbc03d80b71b0e3a24123840f050901ee36c869508b60b9c2ce8cb90e8215244a68497172e06b443a8af100f60d72010d0650041054e0308a250b1e3f9c9dd8152870f0e1c759443fa022055c08d438787d20fb47c28fcb1f6e14341c3443182ca192450f442f8a0e4d121cec39d25fd10ae023805480b7016c83d40e7a30a119c0738468823f42044d3811e843f0c8410f842982221ab2209ca250b1e21944b58499146613cc1a98663210d10360d68298880b201c1ae8054880700ec1f743ff80362e3214cca250b1e0a62077ca250b1e03bc863896a86cf43441b385ce82cb3d0c0b2805487f3007c10d8a9681730cb405c43d58cc22e221e9c58508fd0f462cd83fe86b304441ac43c18a9213821d8c3510dcd0ebe283902886db1a541b6439d8c2213ea126c661049907fe36281fe8033005c00c40f7944a03da06ac869080901c603880d487332da420940b18b0202c218ccb2d0631004e2d78012870f09245214371891210c20fbc70703ed0d9e5548a78868f192c2ff424f849e42021a0c399014e2262195ca2519f10c8e2fc8ae6862f091469f43158a12141c7db431396a23b3a184c7c70e7210843b842db912e27dc15f89f884ef086412f42758de60a8a129c53d09f9093613b8370847f31b45b48b9a817702ec2c789e2833f4e2c22740f99b7e00ac82f40f58bba0b12043c69925cd01ce2e4840280d7475428e842e8073019400e803901f2021c1f483ed0526103c66d80f50c52094c29b87cf0fb21f4c370872d0fbe01ac7468f4b1eaa140c1038fd71fe101ae27f902b18223a0a01cc293033e0fb47b98f5b1d1601cc2078f53007208c45a1403980ca42b401c806a833f0fb47ad83e91e9203e40398489025a01840a3814307f2379420c82cb1eda243c9dd84cf1dd61e5c7b140f9810e0fa41f68f6700aa094c7b38f691eae3d1c27f87390fa61f7c6728f4f0fae1e4438188e50816103c7b28de3061215dc59a80cf0aa2000c4b8844081eb3c4c78d8f191e1e0f4478840738386021c1f4806507da122407a82ff193212d407c8073082e102c07d8bf3089d01ce1f683e9010e0bfc07a8c99096a12240cf80fb081a103c8aa83c1047e4aac2178073197e209c0238231122503ee298842b0bb6177407d419f87da021c07a819f07d2070c07c8c99096a0c4a11fcc99091208fc17b40f99eae0b6c07c423f94fe27cc32b91830d1d067e5f88c9881eb070c04383e907da187475d8095271603e407a840d08521ae418940f587da0fa404381c30c3a03e404a938b1d7616f407a840f08520c4a07ccf5b1d0a3d14126802b24a903d675d85bd2716192430e8489033e107c07a8313085e01cc556878707fa06e40df8cbf104e18246ab8231229e13f44a6850b13a23db207acf5b1d0a3d141268b8724a9025620b935c810f2a34043892d012a00fc9ae8d92812b021c49683ed19b6)))) (q (q (q (ReplayFast.packedGroup 6 0x12d436b8406818b096432090bf018a0d7428c823905ce0bc44e68823008e0d8444c40c584b224b419d864d213102fe32080bf01a602fc1a4815905e21904061c489008e264407887090bf6031205fc0c305e60b9c17881a90c8206ec07b80bf245e02dc5fc81c3026a356c6c1879907ce35f207bc2e705e2190408b40c385ce0bc432080c301ee045e53b84b5125a011c352835d0a92289483292fa81ef030c32080d386922d7c2cb916a818719040618159008e0d2417884890c82264406980f18bfe48bc0b6904308e1034e2448709124241ba062c5170a261b3c21140c385e21224320892d017e17fc0a8854906ba20c45958fe8817f0bc424486410e1212d42a1851724de011a05cc00b012102c61788898815b180c3008a84815724b4145402f87ce24b46bc8d6f1ad601540558d75099e00bc6b486711ade16d42bb87e10f22110421d89610842103c6b6402f805e0bd412a402f85d6356402a8d6b125a35e46b7802f1a961e646b885db01e228942da843f01360b143f4402f81fa0554055892d1af235bc05685490b6a00ba056c0d300aa02b4058909902ae4664512819f217d02c6111874914fa1bac02384b50bfd02b628c822d04560fd40ab8318815735ac4968d791ade102c20c8d6d1a2e10841fb87850e5a106468b90cd1a79026e04d80b112cd026e0178a1d144a053c5608159144a00bc50e814f158223b4028812d015602b4588809b161e06a44e18b09039a17ac05c40ab815a2c4404d8b0f005e28740d489c3144a23b442d8a8b0162259c0a78ac106760d94553837f02b619440558afb20420b1c1b4875b0f8220841e18b088157056c1d5833500a21ad40e78601022e11ec88480ff1326079424587110a4e14ac2f680ab015e1d540d983c50aae44ca058cca7005e046a056c02f015a32bc08d40ad813600bc50e8a2512ce053c5608397015a2a2c0628a25005e28740a78ac1161e20d483a8b08815b0e5c19d8126813711b4017c02f1582026c94c8b108137026c587802f158203140d489c310b6217c056896706920564584893721362a2c1b28aa6815b00bc56080c50352270c42d885f0db608d4584838521362a9a04dc02f105e2b02017c09b005e0edc51288ed12ce30bc16992fc813700bc3f181a6805f0edc51288ed01622bec04d8b0f0c0205cc3b287690e8e1f0405f802f015a069407b40bf944a23b40d489c3039e2c2423b88fd093a030a017c09b161e05cc3b287470ed202c457d802f0752289447681a91386073c1368a8b023246140d582c702b605745538b030716214a04dc7e3005f026c587835101362c3c42e802f0d920e842fe8467259d00be0d4809b161e02c457d89c3144a2174588802f24262c243b287470a961f5424d832f15164184343409b92ce02c457d83a90352270c51286c102e61d943b487470ff2026c9cc8525068902c61d48a2511da06a44e181cf0162259c05f8b0f0d8205cc3b287690ec21d1c3fc87c10e321d54090866707022084584816f01360d14095814101fa060c24e83e711e504ae2928b0f0bd629dc8d7812b151505060d489c305fe0bec1c5816a824302fc58781730eca1d1c3b480b112ce0ea458881210137289447681a91386073c0b7833d013504864b38a2511da06a44e181cf02de0e84093809b9516045404d81aa817f02fc588858d02bd02fe0d489c30cce484c017876316121fbc369854b02ea17ac41c926d160502c6058835b0c1a0484017929b161100be58881a9138602fc017412186b6152c6e640b1944a23b40d489c3039e2c3c36081730ed21f0457981eb16120504581812109aa1274058414196121f0451288ed0352270c0e781d1094205740a0844e83ab0b2c041828c82e71b041db8a2511da06a44e181cf24260ee497d817316210076512801d25e106a6512801d189d031651281a908da46ec062844e8353075458740c5818a06a20eaca2511da18740678ca712ce2c3c51281d521f62c242278a2511da4a6431e81e3143907566538967161e28944768b1103aa44ac9ac8c731612113c50e833b03c7078c0288a8b041e03da0eac9c303aa17ac0ac81cd92ce2c3c42d885f161246742ca8821154e1ef41b283830e262a2c3a5832d24ae07320eacb0f0d6a2894476896703aa216c42f8201161246742ca8821154e1ef41b287f915160876301832d0c5d08064009075095a0de41ef8b028353289419740c5a3320f6c216885d06a20ff473f8ae2817f2c4451288ed099a113c0ee83b7070202fc3b482b30ff603dc08d8321018a0c8c57140bf894a1f048658a25099a113c42e80bf24a6053c9ca8a1d0a96162205fca2511da1334227885d06a6167c0d480191606089c05f8cf7197d06a61c08719019e2baa0a0c7c10ebe23f457d83d922f24cf41f88443091d04865128287089d02c6863812110ba26d432f89c32306114c252839d07c22c4420080b081872c24512885d0d8e113c0a08b0307f6030c2ad8c1e8283289447682d52782050458841a7944a08020d2ca2511da06a4057822515c22a2c0998860816312c48638865036e06b432b84730d2e1a9c0589155087a1a0a039c073107505ce1c78a6682d70b1c6658aa6829f0ae44764141874a270a093c14f024e0e940a04127824e2a9a0a7cc25158105064e183b702360cf40a08967144a053a0a0c3b70236) (ReplayFast.packedGroup 6 0x17e408880a7184e084c261841f05223f6487b8c78812b26244a68427013a08fa03ec041012901265b8851a80830bbc003c053000e01f402080b307d20bd47d38f770a1a3a6c024853481670bd40298007008201f47d38d9500aa3eac4b18e9b102e1ca43f280f680fb010474d82f507da36541f38f7700623eac488803b1859011628c82e10a990106022804100fa0bd4512861d03fa0bbc086896307da0f9c8409053267a1e3c8c584f90d2e1a9c857840101de105c228857d25f642fc13e83f880fb0114512804103fa0bbc17a810d12c614641f6803b00fa1c3c08f90e3002a08bc34c8ff880fb18747ef896100cb1894501404987de1c044b1404585ea010430e82ef12c60f9c1f68a25007624b40228159009225d45c8846b0fd6152409392fb0c4a0c9c1998219140621c2022c1fd00fa011a020c2ef125a01940208a1f05ea0114059804702b21fac05e83ef0806152409380d7033a086404d82bf0f9502f68ca8a1e8167464c0fe807d87fe313c0894049832a079a022c065125a010450f810d05d20bd4022807d213a4a4c1b3804880fb04345129053232a462c1f786a70a920e4497d4045808a465499e4045821a0114024c4031a1a0122022c521008901260868a2503fa0fbc2018549094e4bec47083f8808b07f402490d101660f92020c2f503fa192464d93850a32152c1f385450bee287403e8015008a01040c58b69144a07a4676407d8a320efc88593a30d2e1b4c03e81c7017a09c404f908101a9019603282f507da3ed475185350a1a0fa47bd406587da019474f850905d2081477c87290b9a1f942f940658e0217ac1f68649143e1404082856b0b66170429b87d900ca01a4396897b0c92287c1c9820501e22b5473d92751525041608285eb09da14d417487a6820b04140de850d07d23a3a082c5010e02085c799810519e2106c6ed41058a02002639286e317320fa478f400780a6001c17a82ef0c92258c1308a1e800f0bbc17a82e900760fb40038ec900aa36547d58ef51d36205c18187230e5e4c241f38f76800f0fb400483e7000e35bc6a78d5f1b1e350468f830300524c24164884a800f04147f6815f1cf639a40038e7282bf1424103872b0df2057c75b85731d89057e28482070e521d443f2872b0df2057c09c857316923bb20afc50923f63b92082c6251d6e35bc78f8e7b1fda212c28487230cfa1b84896400987da3cd46ce8ed100123fb418183e71ef608ec2b9405380a6057c177810482bf014c14e810502bb00840a8c03b1131041620883ed04a1014e0a8823102ba497c1288617004624b4010815f00a6091c6998d9d0f6e1c8c39580dd0e1a046c3a0913900f60b8c6af80e3201e0dd4082415f8462193497590be80a7497c12880230b9638346a083e71d1e00c46a08135004224b401d91411286014c73986f701c61c2c7e6415d82a20fb4208815d1d3624b474f8e0d0b0608c41f4803f007a271c0a68a250c0a0a541828ca7151a33e4310927905e20a4c742816108323a746c9817f138105761f684110b0608c401f803d025a273c85485a51ff2037c1248e4b125a09247d98507005641f41054151846205440ae803f07da289430285830822298c401415d848e08c492f82510c2e34cc01090991b3a0c0418887b713d6357a0a8c2311c1a054474f83ed04a2185c6a080230042426475185cb06020c4409a90151ce5054611885250c2a181492f8411121647d41a18cc4829f0e2c6014141925a2302095c0df241104260848a150369049e46583ca8243136426d86970719045e023834f155501ce0e9807282170a1451d89a1050a2a7a07bc503149a2f6a078c64912c636ca073c25b1689036e4968187051d034e300862a818b04d412a40c38a9200840b88157129d02fe9ba8da080430bcc05f80c3069e02fc320802117c228940b68a870696483a061c021017e06c40df8b850696046a010c53d017e031426e80c305e60bc4320892d01562264595802126de29dc2ff827f0ac6103461d40c5817e4a3406280c305e219044968a770bfe12e40558b2b0042458413f40c581860bcc17382f1017e28942c78641125a0784917810b05321b42061ca250b1e1b2c8ae8b40817f0bc4496828b113206ec05f864107ce10649db84db09b22f840d781b10d2a1b345bc804b146629dc2b140bf85e2226420c83e70186150c12e8549125a02fc24481a90c820bcc512840f01f605a4069922f0189034e333844f0ba503165c1894c81870bc444c80bf03521904496803f0186116c9b78419081e48bc2498188818700fc49682f1165602fc24481a90c820c842f5852517c215349528b5f2392145428b8a1f0c621ff43fb87c10f421d143aa868f01860b9c57f40c3807e47243b68a1d125a0a2c134832106ba0b9c062904b230e06d406140c596560a2c13f83891465030e26b88a11316288c4f782b701ce2784899839b145902fe05f82e705e2030c2a1834904ba1524062864101a61cf453b84b50569034e24484fd0bb6175c61d81ad036e06e423880470af6036c34c82a90339030e06280bf0c82034c2a685150186498451940c38c82034c1788b5f06ba056406140d3818a02fc17382f109121904496853d06da0dcc0d681b716fe452497140c5817e0b9c1788519018a09bc1b840bf8c8202fc12c90bf018a167417886410042)) (q (ReplayFast.packedGroup 6 0x22ba121ca2504850a4651287f0851f289431c40a3944a028a143ca2511110a1651288ba84ff036c219427d944a113a136ca25202109ae512845c84b3036c43c4251944a311a125c0db0fe508fe06d8e7e847728949c44239944a33b2117ca25189908b65128ca8845728944aa422981b62162113ca251469089651292fa844728949864219944a1f2a10bca2514c9084e5128b44841f289484f420b81b61a3a103ca251b65080606d8c0883fb289493941f981b631920f9ca2515dd079e06d8fe683cb28940f941e3944a21da0f0ca2510f9074e51288aa803f036c00f41d1944a227a0e7ca251125073651288948397289444041c7944a23220e2ca25118d070e5128896837b289444141bb944a22a20dcca25115906d651288b48367289444d41b1944a23720d3ca2511c5069651288cc833f289444e419d944a23c20cdca2511dd065651288ce831728947ef4189944a23d20c3ca2511a9060e51288b282eb28944374173944a22e20b7ca2510fd05ae51288a682d3289445e4161944a221a0afca25111d0546512888c829f28944814111944a2412082ca25116d03d6512887281e3289446840ef944a235a06dca250b1d035e0798b5281ab458c2c140c3965a2d7c85f831c817f072c5b940bd8072015a05bc5b30ef9015e05b93b30836362c05e80bf1b1a008402b8d68817f17ac01d40bd9b0224b46c5860500ba16c404d40b98c0a287205bc92d1b1502ce01280cd0172171202bcd3f1b0a360418b80571b0e133c5a18b471afe103c68c40578832102c02b407b89d62e52036c40b1ad9017601c805d0ad636247458cdb16ba0a4c2a9840f1ea501764968f7280af34642c98d7e80531b2c62e40179da601b402b80290c0a162c406936f16fe0a4c128861700ba14648858229002e0c4417e833f246101b602b860500420944302802102ae015c0198a4880bb1c7c03d405780ae00a40a8860480af18142c5880d07da015c01490090042017202bc0290b160a4c8048057005218142c5880d0b1e0fb401684191f4a4edc2a283e7017e3a747d78d97145a287c7bc850708fa330202bc0290c0a162c40690090b1e127402b8053017e4edc053898880bb31d40ab80b680af162c14980298c0a162c2d5802900ae003c76980b300ba3a8474e8d411d461df43f087030b4601b202ec60500ae02cc007858b062a014c678872b00ba01b40be8b7a80bb015c00780530b161814059831519e21c9c3ef80290b563ebc8158f8900ae02f42c5814f0519015e14080290c0a162c40690090b56014c02083ed004603540618ea11a82383474e8135081e3a5c02b877d1d46008402e80f502ae1fa405b40578b163a847388555101a18143ed87e10e6e1be40fc82970a3209ac02b40c381aa18142c583ed0082008c0298281081e030c7268d9b026a337477d80d705d60c5206bc58b01863b847c685590c0a203410387230e6e0c4c28c826b0da9030e2d5850716ce030a06ac6050b160fb414085ab1f523a6c6ca8edf0aaa2d72036c6050b160fb4020802300a600a42d58e491c1a393456381768053106406a806d0c0a162c2d5800f016600a418a80530082081c72687270fbe40ac2058e3e81ab01b40208e0c80db3b4c20c86050b16003c059806d1b363a847db87b70e56102c3818f8d137e2cca036c605016602f4007858b0b56014c205832501aa0f349b3854f0aa61cac6c8870311fe01b45e940d58a0a3f3c00785ab1a82236474b40c3a0560ebc76e40bd8b3a162c32690090e8218142a483ed07ce014c89c829302ae2dfc65c8379064211cc5558c2d10d502de0aa825b123502ce2c5829307da0bac02ec58b16fe030a007c0531be202746de805d1bf2371c2848b6b0e4a1b8c00781351a3e0fb41f48df5090e379a007cdc71be202746de805d1bf2014c00786211bea0fb40e28d1e801f24b46fb809d1b7a01746fc80531b8e2dac395870d1be22dd40718dd1001e1ca43f287230ede148c6f784e70cd637cc2058deb090a29fa02ec92d1b8e0a4c04e8dbd05d63744071805c813b010444c405d971e014c5cf809d1a3e37c409b8ddb125a00846fb8bc314ea1c94371805c813b014c5cf81351be101766fa8053125a0fa46f3805d1761025650d8a0d086a2272045c509085d01f61d085e306ee150202dc60d09050126020892d26ba1a2a018ca25033500b603e86670082014c496805b009200c43388fa501162d649178ef71f460bcc4bc896f0a0e081401682cd0e5618a437c8fad07da0f9c6cb8f79004a2eba045c07d00a60104496805b006219c47d280490c3a0bcc016c9790ce225bc28382050e4a1b8c0168d9707da0fa47d68b991ef100b628382050e521d4439586f90ce204e4012824b0cfa30ac19b802d1d963de41808521232a08b2018c92d00b600e46c08f570116187404a897912de141c012824b040e00c47a283e719fa3d6a04ac2f30091022e7ac8f57125a016c0248667245e17fc179809512f1012602485991ebd016e7ae804905e63d740248faf0cce12244bc805b23f230842ed84af011625d44c480692102104c863926a811712240538cb51fb64bfa02dcfaf1f523d7424480950bfe4e2c04e8111014e036c20f82911fb2421c045856700b608fc204409d931225341ab91d3016d0256176848909ea17e42ec809d012a05640908132813b) (ReplayFast.packedGroup 6 0x18842058f2f0cd647f201ec02f125a3ccc1f68f41007a3ca474083e91e461434340840f1bbd00f6017892d07da3d04799803d04623a0428191951e461434184403d805e24b41f6845f125a3ccc1f48f2308420fc4036803d1d7a205414a8032807b24b41f6843107d23c8c02a803d00fe271c0498c21141e119479b406d925a0fb479983e91e463d042868e81177a0952017cd6f125a35e405c8d3d125a01b40178d7b11ee35e4097813b1a2d04be097802f007504be4968d79017335dc2d882670f8a02e2036c4191a7a345c4968d790b2601b2040c6b50c9e128c33a880b100a1fe404085ad0c59009e0978027032105ce20c800e82e3162c22a4163925a34320adc92d128500be010802e802b00544e2415182520caa06cc3871b6101c62c5936e8037006c06c4027804e01c209fc33d04ed04f627c832e8277141c866846f2201041611d81df02a2063a07fc1f306660e8a035c60d041500ce035892d03920a4c043892d0b8200cc07f82b1013503fe0198a1d056e067a07ac3571f59021e010803a80d700cc03582af056e28742c585c1006601ac15782b7143a162c0e4808705120064129816318764c3c0d6824f0605021e0e4803300d60abc15b8a1d0b160a2c59592e1006601ac15981c9055e0adc50e8c75003227fc0768b5b086a0ab2035c19f045a00cc15881c9025241d463a91db04d608bc0f0833500a900ce0358605025200cc0b9813b039201ac0438c7503720cc402a80f5008a060a07ac1c900d6021c63a8129006605cc23d818902e9021e035858b0b8201ac2c581c9004200ec149403380d6162c09d81c90066160c07a8c7526660084145853d010e1fa481f80aa81eb04ec07f82b900d600645228435002d00ce035803301a2005a019c13b05720724035810521324ccc01980f5054a0c642c58057027a265410f8d79005e19b46bd413d83920414019805702760ae40359099266603d41528319127a0dfc51d82d1049a094a07ac0ff02520724035810521324ccc0f786bf02760ae42c5832108b60084188831905fa0cfc07e8c4f01ea2654028847d02790416302806a81ff01ac2c585c102760ae40e4810520ea01ac09f852502760ae40e4810520ea01ac09481ef08b60c6435a80ff038207da09fd28d12510416035813b039204a4156937908b6452c8a48c75007e23ac5368999035a015c1bf8a3f266630ec2f8825308b101ae09d81c9089241d40358a69036901ae0e4844920ea04a4135813b0d56041415e893100a204fc18a8a39086a1ac452a806b0c2904fe09d844902e20724355803f020a04ec15e893100a2015c224833b06ca31cc520837f12a10416355812904d6112409d810502ea056c0dd8395027604a413581050d5605d40ad81bb089204fc0b8c63d0509056e29686b1047a204a09fc1bd0d5605d40ec812904d611f409d8335020a14b435f8449104212943de87b9050604fc3aa86910c0206ec0c1833b06ca40840e982c702b60dfc1b4413b82e227840e781c90252287c0e881db143a10e465382cb22761ee43aa811513e20cec31e8365077a31cc1dd813b053e1a5c4c081af0ca2056c1bf917706d1045689d87bd0ff21d1c23e86bf065a04541858a2f2382449a0edc6bf039e07749bc845b2296245c4f38981104211f43de9333098a27520e8c17113c2073c22481d101d905c60e78129143e072483a844913b2162c36081db251a170448b88e90a4a005c068900b038205c20e8c4350032276a0e4c39304d9070636b858b025217049b7928d0b8607242cb87f5008a4754934835c831311dc94682ac82e314ec0e84119823228720a9d199178904a69758e03023503c609480f105760622094c2b9057a2b2208cc1cb057e261a07ac0f5055e24a2076c017089102160e0823505a501162a48045007e15240ab812902e101162a4858b02ae04a4022817100c20fac0a3933d23160b540a9808504f209fa022c58b02aa0fac48f40199da60064076911105b2423200cc6050a92162c48480190d7a0d741f3908d078206fc4188118803315242c589090b36006401f8549008a05c2076c1f90a5e1b5c2c589090f16011c36c86970b3600641e880e901da18142a483e7080a0f0418f42d987ce18120fcc59b003204341e8411984a60f9c19740ab8b2e167416281f905b20b8c44c8c15015503262be8252815f137c0c589c101922c3457c8adf154a2a24057865102320daa189c29b15cd05460ed815081470c4c0518ace86af18145d68a1c81b7036c65d4095944a0252085ca2502150266512809881cf28940734109944a042217cca2505f1093e06d824e83d3036c0f4421f81b6087a1a2c0db07fd0d0e512895e866f036c1ce42db944a0b6a07dc0db01f5094e06d8252865f036c1f1432781b613020c7ca25031d021606d8084864b28941f94323944a2b32156ca2505590c7606d849080cf28940334319944a1e920bdc0db02f50c5e06d8568862b28943cd4265944a0992189ca2512650c3e06d8cf6861b036c278430581b6126a141ca2505050a7e512829e854f28941534303944a0e62180c0db11090bee06d8b9a85c3289432241f7944a07da16bca250c650b5606d878e85a7289416b42cd81b629aa165ca250e0904ee512813a8593036c4c8429d944a241a046ca2501190a6606d89a88113036c0444297944a))) (q (q (ReplayFast.packedGroup 6 0x2ec0b28515005a027401b81bf22222b0a016c053037600b402482bf02d50276010815b05f9025e049861d0a960542049c39302b901ce2018292806f06f482b400380ee06f4010892d07ce0fb40b7803b1a220a4c146838b000603440678d1b1a5234546898d270a0a08cc288803716861f0c68e82951805000e19080210076058c00e93c5125a0a4c1c5828d04d200141f683e700ee06f40b7815b00061aa41bc85b501260674190865100e600f40bc809703420d3c5bc8067093a3422049c3e70216071413982710576070c1a7824b052d01ce89987550ec2484c0ca4005813a02bc0498e650149000e6888c2d00063ab47558dc91cd63a447078193082a275c74c4003a392080c391872b0e4e037437c87030fbe3b1c6908da71b4a3584002800318722cd42da8b4700e6263a0adc0210076056a09cc28d07161aa204bc9ad012e10dc0b040c5827203120bec50920b2068c7cd817d1c8505be496803b13a505b67e582371f09032615c80c881cb09bc07241658136280415e8194820f05b42ff40b984f617e405c404f90221eec3f787170f721d54252865106fe332c86186b7058e03f42f5839305f9004e92e8603075a41ac3dd87ef0f7a1fe43a387130f721b0c23e832d06164684268821d24a21734071804f0a52085439a87330e1a1f943a181070bea0b3c0098676825f08042b040ab92b225044bf40879f4e3ddc4d18e468057021c49681c90056059422285b5013500ae0e48245125a022c3248a1f00d20bfc05582452346463401581370e9e0afc0b740ab81560e4c09792750199061e09490570065059e0b3809a810f24b4816809a810719ac015818d09de16fa038c1890106061c0438071266203940eb41c19186017433786711f95065e2e6818c81ff03fc1484133864e4d42064c2bf037502fe653812902650236653815100662064496812900c2070413a831d03ce0c3c134826f007a42d40e386ed230e072404680c9032e042415e80bf0742186432341c9809a00220e3c061006620640e0830f03ce42d465383e9009a271c9d1800902a224b4094808d0192065c15e82bf17c6468a0e0c4d304e21bca078c1bb131610e40e54017802e03c2042c017010903fe00b80fe82a7005c0a940c3802e030a0dec01717c1042e00b810a8133005c04c40e7802e039a084c0170211026e00b809a8377005c50e41b9802e0d0a0dbc01705b506d600b81fe835b005c19241ab802e0c8a093c017024d068600b82648063005c01840a3802e028a0c8c0170569063e00b88ca8317005c47c4189802e0b5a0c3c0170539060e00b828e82f3005c143416d802e05b20bac01704f9046e00b811a82e3005c4864151802e05420afc0170455055e00b8b5e829f005c9294149802e089209dc017044504be00b83628247005c10b4119802e084a088c017041d039600b89aa819b005c10340c9802e1e02060c017217d02ee00b854c8173005c36e40af802e071a055c01712f5029600b8186813b005c0af4097802e26ca04ac017029d024e00b8110810f005c4be4083802e2b5a038c0171529006e05d813d2332156c00d403d807a011600b804513660ae40af4045857a0aec0b0403d802e0462014c0170426081c2f782268033005c17c809a802f1814043858b0a7a00a457e8029058a094c2c5840b008a00f49bc8017222e021c44c83e718ce4a34082877b0342462c29e80190642151419f83d500e205c41348379015e024a028c2ef113100a627c8045007a0084028802907ce0b54633928d26f20c842a280170032445c148809501260ae40c540518032021c2c5863f008a4a3463380870b16107c96d84b8808b02e42a29117008a00841ae80510dae4edc89c84ad17d22d6c3bd81230155014663381e50a7a011401091170a8a15942c5835d010e0a3444c815b071601440db81bf0c0e00ca028c77b0032021c2c5831f01060b84351809700a2107c63c8c03018208a2028cc67222e12e411480c10065011604e86d70a8a445c1f38045276e102c028880702ae24f40644051802e0064043911700120154235829700a203346eb8dd90842256a04ec545002e006488b80a5013902fe4fa875d13f900a62c580288173445c95780328127025414882b904a1021e3028087012502961218923086a02fa04ec0450855024e88b803302ae1812040c671131d01fe1c98c25193101de2a58128807b15240ab8032806b0b241054009805e00f4004802f006a00f2036c40b271500d62da83ed0c0a026a004c3ed00a601b47928553001200b473d8f3109fe0a82004cf250aa60f1c73d81f507da3cc427f8c5900aa0954015807f04121c8c004861d0c42187c313896300ee3cac1f48f1f0a1a268c39085ad006901de91786670b7d00d63ca86e10056154c0fa80e508ca174403b844b07ae16fc0a4848d006a02040bc81aa80ff01fc004ce7b04aa0fb479884ff001233aa03fce7b074e003c12a83ed1e6213fc4b184191e5e029401c82eb18463b92036c3ed1e6213fc73d805300aa01b479a840b1e5e01fc12a809d0172002430e80930cce48bc5bb8f2a81734d9c207800e80130fb40048f308127095473d802b07da3cc41048c230e563b9404982eb0071027620782de81271ecc386817f02062ddc611847d1e563b9451584a880ff103c04e406d9e6213fc73d805300aa) (ReplayFast.packedGroup 6 0xe41a280990292468c0724009803a005c0038063003e0134004892d189e044c4ba800307d20d1402391a3005630940b192bd0832103c34a82fb060e25340ba8fa48057044c07481e502e249d4180813d0605007e4968c4f00ee07b44178ae31d76421c130811325864cd417a80b9005a03ac1458373003d007600b801d00560d3c0968a8d006601840dd8145125a0fb48c691a307d200d408b8d9321c6106434c80b11ff2022c0954035938e1a1c024402b802e001c00e834904ae00ac20c803500772de40a440358056103c1f48017000e007454683ed125a106404f906302020d2412b8175006a0bc401c803b032202643438125066d00ee00b91a31f5202047d2403587da00744968a8d002e001c1a4802b07d2103c04f810102ea095c045820502921c9c34387df006a045c8d18f8720563ea2015c017000e007449683e90692095c54683ed113202c41c5808b040a1c9437181490d0e134c01a803f2346196c01d802a807f1fac03a8296807724b41468269234603e400c80cf08d100ae2998fa6803b0fb4015801d096a00ec0f58b17089a018425f8cbf21c6151c0198613068e035c34c8b5903e20aaa01dc01d07da0f0c00b800700c62074011c023125a0c140368ebb210e448c305401d87da00ac1f4801d00d232fc094808d00d2005c0198153052a24b49498c8b0bce02d42ff8aab1dbe199c31b8fa8803b0fa4496804d00120fb40158017003a01fc01d821902e20afc673403b800e01fc4968c8b008e468c01d80ff010d00ee64780fb007620a41fd812e803b005c003892d189e0fb41f4804d001200ac30e81ed105e3aec843803b02ea00fc020814f0d36016c035918302663f8424e801c808346348f481370e52078c3a882bf067100fe49680171f5229447d3403ba332323c09e892517a500b61ee822107a608fa011c04d02ce002200fc313149d007608281110312068446d810a803324b41909329003a001200bc023072608c40198231003e160c00c87dd125a008c029823107d2466403089c7003e04b4026828d04e20a6c13980db007600b4004814d029614e4079808905e2092411881650636005c15c819908ca16a201dc231025100b61188321021207ac3094023925a0a4c00cc0030b0609140268009046200fc03080c704920fa44e38b63002e08c40a8860102ca10640538d930146011408284771ca61dac7de40158b06001e019811b000e24b400a400782364bac00c8a1f000e00ec08d8393068200b2003c0231442067c00c803b03fa24b408d81bb025200cc15b8a1f226e286c2528439009e001c4f4801587260cec14583bd002a09c434b90388077046c83a80378726046a011c1ab0046006425a83971436060c1a68a1f067604544f6402d931603c408a8982804730940d540198032057a00dc3a126e207ec17e4019994e0282009c00304cd001e21c80128007006c1c9801f0a96006c001892d07ce0fb41d0800705ea48bc0aa8019027e008c146812704e605c410c830d185a0afc3f5402387da007c00c813f0006097c10d83e72332006c00382f502aa0e842a5922f073e0e2c2a1808f0502103c20c82cd2182253401180ff00f202ac3df81851275008e00181751e5d006600183ed0036001c17a815505d6007c2a5892d07ce039c00c828d081e106407d802300aa00bc0628118804703fc09081b88033006c00382f500060fb40aa80e7003e0e2c2a5892d07ce0a043548019024d001e00183ed003e006c1c5854b125a0f9c01d828d024e1aa40118007089a05d40204007925a0a341c58006804724b4146838b000e1134840810d03d6047c0f88474800f1aa400c800704b6078c4b480651859007e00f8129031600ca00fc12900360a04001892d07da055c0608127003e0a6405f401f87da000c00d818f143e0a0449681270182007c06181bf030d007e1c98918803701dc4968293014e24b401d828b00060fb400d805f020d006e00183ed07ce24b401d8419081e0a2c00d801f05ee2cac2f58525096a30948aa810502ea082c4a98023134e0c3c08e80c100fa0334042812301a60442011c1e5098e10ac170825f100d007e59582ed16b2055433384b5184a4554105842b008e03fc2e94003925a0f9c1f6802100e6008449683e707da000c20181388007024c0a4802d012e06f40498003004224b41f383ed003e100c14a80410046014c146826904de00749e2833d09be00dc07781a5038a02940b0819d02d204ec2c891330ca2180c0c04037801e450406582031a9e49146c7401f805a0d3c0168097037a1a1c0bd8093000600841f383ed003e06bc0df8cb905461a6414082e30af60a54029892d003a4f1401b846308c2253425c8776806f15ec04c809b00ea3ea46ca8e9b1d9206742b786e4803f00b404b81bd0d0e05ec269837907ce0fb42928049006e0aa402586a7003e01d40f1829703360a9c4154075857e026a00fc31f05ba007a01bc3e7012e06f40168687009205ec01b8259063e0b741944037812e06f4049800300420c841f685250076056c00e93c5006d01261648472806f06d41bc806707721d9c3f387690f12003c05480410046014c04d82bf006e078c0d881a7015a31c201bc1b5057e440c2c8819d078e01d42dd856f012226ec2b686fb1d4639a473982111c1900b604b81bd0126000c01083ed01da)) (q (ReplayFast.packedGroup 6 0xc840008015000e06ec00582930516029c134834b02ca1b1400682f3035a00f4002801b036d00360058293002a0bf40108001000e04b40dd8419231a336c8f4872b0e1a040c33480f48017000400383210016029c14083a107260e2c19f8353143e06ec0b286c5006600c401e81b7019243ac90981cd03661c543b0400b80020c84146826926524bc41c9838b000b0594018803d1cca06da000c0010012004a000c92d04620054001800105de0bcc04582050e521f9400282930832002c78481c1079e3f2a005c0150006002400082ef05e624b40458231040a1ca43f280050526106400587250dc6003406c8d9b0c42115a006c01500060024131800101fa0bbc179892d011608c410287290fca00146278293069e1064005840f165600bc5d1842d12ea419418b90d0801724b47818fc51ed2405c7df4005846224b4001800105e6022c10287270fbe1ca43f282ef01fa0024131820d067a0d3c1a88349000a029c20c840f0d0a0a2c005800d006a0704070400d8e4a1b8c39387df19fa2ae4310801d1f1d002e03391a3005240ac0728f4e800b0144000c003125a08c400a8009000200146d68d651a6e140c60887290fca002c015841905e202f40878c22801708c40018009000224b40028dad18221ca43f2889905e200aa002c00100060024118850700861ca43f2800b000a003420c805d081e00e46d4400d802a00240018d6305e236bc20c841d1b51001600480031a4a0d24496832105264bc49948a0b071609a49748d99019e0012005c23100861c9437187270fbe141c1aa4001800624b41188015001a00047848e5d08f23f0a000c92d001a08c401282030e4a1b8c39586f90e1a1c8c370850300160ed4007813500021ffa007c231004a080c393873b0006002471d8571052a39348c68b1a8017140c496800d001608c401282030e561be439180dd000600241318351002a3c0c72a800f05fa10647b48fbf02fe2ddc7dc922f00fa2e8a007c00306a20d24496837905e23f1480791a31f52034402c80a503ae0252006c00b0462009410187270fbe000c006800f08320174207803b1f322d0c7d6400f80160034118802504061ca43f2800305e210642078035005a2d0c7ce400d8462009410187250dc61c9c3ef82c2801708c401282030e561c34001892d002a003444c800b1e1239740718fcd1f85002e281892d001a08c401282030e4a1b8c178800b002205dc31084571c99002e0058503125a0034118840b001e3e5c5a78fa8801f0d244968321137e003c978932914160e2c2dc82690009002e1788503125a0034118802504061ca43f2800b003e0046120813518de381a005c2f10a0624b400682310016008c065817d03463e7a005c01900460d3c06581e302620de4118802504061c9c39d872b0e060cf41a4892d06424bc49948a0b071609a460184df000a0a542db82c107721d8409881f511fe002c008806f004d008e496800d1bfd0066496800d00060d241908dc301964bc49948a0b071609a48c68004801b2264001892d001a0064011840b02e6032c2f44019801a0d2449683210b664bc49948a0b071609a400280cb01a205ca006c2f104620094101872301ba000c1a4892d002a003401f8f071c023f2472c901b01960d7c5058269003216d45e0403f85e20034118802504061cac3818003007e000c2d180831c0900fe178892d1b8205dc065866b26520672006c2f10462009410187290fca00341a48009007e16cc505838b04d215fc00c403f807e0bc4118802504061c9c3ef872b0e0601042d185b305e20cf41a78351069224b4978932900e219ac55c8dec808302dc0bb400d804a08c4006801f803e05da01fc00914160e2c60182950462009410187270e7600fc2bf8672807f0bc44969329007e0bc4118802504061c94371892d003a020c00184aa807f05dc3358425033900e611880430e4e1f7c00a80090ce2400c69880391ab900ee2838231002a19c48018e411de200e60bf8c22806b005477c8fad083a3ed2017cbb50e521f94281892d0642007c0b6402d804a08c4016800d002a3c040cb8fbc805b005470c841d1cb100ae00a800901b236b43c18d64804708c41788003125a0bbc0048d1107661c94371872b0e06022c00e8023016637f423c8dc0804700540598dd2803b08c42d8807b167d00560048003003a008c00a87c5194e001a00ac023003a000c004892d05ca0b9c00a834b000e1f442238033048e09242d093310f6e48542918d9e80470074001800924850076011802b05da0b9c00e402b805600b420d802302ca000c004803302a24cc401787c50352188c0db837b007900be016841b004600ac145826900664cc40b280c9064206a43428239000900b644c802b8046000c00482e305d21f140aa8006803b00240aa801c8047000c004826705ce08c4496808b040a1cac38682e50046098c188828b000600ac9988148805720cc0a4809b072246348d192e901be3f32011c00300120b8c133401f8c4203da00ac33f0622005200ec009000e25dc3e280770181005e0048247048a00ba004c01d0012051c0868143125a075406d4009803a24b40048159002e1c04177935d0075005e00b800700c600240ac800300460982004c017000e24b4627801d00120bcc1778a8d069222640a0828b002e001c12e83e90d0a) (ReplayFast.packedGroup 2 0x3125a026c816892d0002001400b80070012002c04f81e90355002e0008005002e001c0198009051a09c40f4811a800b000400a8009000a002c14980a70066091c1b78057001a0cec001800100120352006c165007a032415d837b015d002e0008036800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29476 : (runProg 6 (evenMask 217) (s29476,get4 s29476 0) p29476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h98 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5261 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z6234,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3024 63),Z7031,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),Z5606,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6576 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3222,(R Z7236 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z481 u42 42),Z4900,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,(R (R Z5843 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2543 49),Z6699,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z7624 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z691,Z5058,Z691,Z691⟩,⟨Z1516,Z6070,Z1516,Z1516⟩,⟨(R u102 Z2787 102),(R Z6832 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3666,(R Z7788 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,(R (R Z5297 u42 42) u106 106),Z952,Z952⟩,⟨Z1978,Z6278,Z1978,Z1978⟩,⟨Z3085,Z7112,Z3085,Z3085⟩⟩,⟨⟨(R u86 Z287 86),Z4780,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1174,Z5661,Z1174,Z1174⟩,⟨Z2352,(R Z6610 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4931,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1394,Z5864,Z1394,Z1394⟩,⟨(R u113 Z2636 113),(R Z6726 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7655 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z723,(R (R Z5120 u42 42) u106 106),Z723,Z723⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6102 u82 82),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 Z2847 127),(R Z6874 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R (R Z7818 u104 104) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,Z5451,Z978,Z978⟩,⟨(R (R Z2056 u36 36) u38 38),Z6414,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3112,Z7149,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z343 79),Z4832,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5735 u42 42) u106 106),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6638 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7348 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z591,Z4990,Z591,Z591⟩,⟨(R u90 Z1424 90),Z5978,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2682,(R (R Z6757 u82 82) u104 104),Z2682,Z2682⟩,⟨Z3557,Z7685,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5174 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z6152 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6898,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3762,(R Z7845 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4682,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5493 u42 42) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2135 u97 97),(R Z6474 u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3165 127),Z7172,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,(R (R Z5820 u42 42) u106 106),Z1287,Z1287⟩,⟨(R (R Z2505 u104 104) u108 108),Z6668,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3318,(R Z7472 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5036 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u113 Z2738 113),(R Z6813 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7718 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z785 79),Z5218,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1800 100),(R Z6200 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2953 113),(R Z6985 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),Z5266,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1923 u97 97),Z6248,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3045 127),(R Z7041 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5634 u42 42) u106 106),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2303,Z6588,Z2303,Z2303⟩,⟨Z3227,(R Z7244 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4908,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1356,(R (R Z5847 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u49 Z2550 49),Z6707,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,Z7630,Z3413,Z3413⟩⟩,⟨⟨Z702,(R (R Z5066 u42 42) u106 106),Z702,Z702⟩,⟨Z1530,(R Z6076 u104 104),Z1530,Z1530⟩,⟨(R u86 Z2794 86),Z6836,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3686,(R Z7799 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z965,Z5307,Z965,Z965⟩,⟨(R Z2024 u104 104),Z6284,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3091,Z7116,Z3091,Z3091⟩⟩,⟨⟨Z300,Z4800,Z300,Z300⟩,⟨(R Z1180 u88 88),(R (R Z5691 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2371 u42 42),Z6618,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4955,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,Z5872,Z1402,Z1402⟩,⟨Z2658,Z6730,Z2658,Z2658⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z5134,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6112,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2855,Z6878,Z2855,Z2855⟩,⟨Z3730,(R (R Z7825 u104 104) u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4502,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z983 24),Z5458,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2104 u42 42),(R Z6424 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3121 u108 108),(R Z7154 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z353,Z4846,Z353,Z353⟩,⟨(R Z1256 u26 26),Z5740,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6643 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z603,Z5000,Z603,Z603⟩,⟨(R u90 Z1431 90),Z5994,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u100 Z2692 100),(R Z6763 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3578,Z7702,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),Z5179,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R (R Z6912 u82 82) u108 108),Z2912,Z2912⟩,⟨Z3769,Z7850,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4726,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1023,Z5503,Z1023,Z1023⟩,⟨Z2214,Z6484,Z2214,Z2214⟩,⟨Z3182,(R (R Z7181 u82 82) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4884 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),Z5828,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2512 49),(R Z6675 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3324,(R Z7581 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5040 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,Z6027,Z1470,Z1470⟩,⟨Z2750,Z6818,Z2750,Z2750⟩,⟨Z3618,(R Z7725 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z790 79),Z5235,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z6207 u82 82) u104 104),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2961,Z7007,Z2961,Z2961⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z937,Z5288,Z937,Z937⟩,⟨(R u102 Z1958 102),Z6262,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3056 127),(R Z7050 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4767,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5648,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2319,Z6594,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4917,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1369,(R (R Z5851 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z7635,Z3432,Z3432⟩⟩,⟨⟨Z714,Z5072,Z714,Z714⟩,⟨(R u86 Z1535 86),(R Z6084 u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 Z2814 63),(R Z6856 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,Z7805,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4094 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,Z5311,Z970,Z970⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨Z3095,(R Z7123 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4806 u42 42) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1189 24),(R (R Z5725 u42 42) u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u102 Z2382 102),Z6627,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z7291 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z576,Z4963,Z576,Z576⟩,⟨Z1412,Z5956,Z1412,Z1412⟩,⟨Z2669,Z6740,Z2669,Z2669⟩,⟨Z3500,(R Z7670 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z5144,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6134,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2871,Z6883,Z2871,Z2871⟩,⟨Z3746,(R Z7829 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z158,Z4546,Z158,Z158⟩,⟨(R u24 Z987 24),Z5463,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2121,Z6440,Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R Z7163 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4853,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1262 90),Z5748,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2476,(R Z6648 u104 104),Z2476,Z2476⟩,⟨(R u127 Z3295 127),(R Z7382 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z613 u108 108),Z5007,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1435 90),(R Z6002 u104 104),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2705 49),(R Z6774 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,Z7708,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z761 15),Z5189,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z6172 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2929 49),(R Z6964 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4738,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1052 86),Z5507,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2238 u108 108),(R Z6507 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R (R Z7195 u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4888 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1327 90),Z5834,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2524 49),(R Z6680 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7609,Z3351,Z3351⟩⟩,⟨⟨Z669,Z5049,Z669,Z669⟩,⟨Z1495,(R Z6036 u82 82),Z1495,Z1495⟩,⟨(R Z2774 u38 38),Z6823,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,Z7729,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z794 79),Z5244,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,(R (R Z6214 u82 82) u108 108),Z1871,Z1871⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7017 u104 104) u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R (R Z5293 u42 42) u106 106),Z948,Z948⟩,⟨(R u102 (R u98 Z1968 98) 102),Z6270,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4773,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u24 Z1132 24),Z5655,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2345,(R Z6602 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4924,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,Z5857,Z1389,Z1389⟩,⟨(R u113 Z2624 113),Z6720,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7640,Z3456,Z3456⟩⟩,⟨⟨Z719,Z5098,Z719,Z719⟩,⟨(R u86 Z1540 86),Z6094,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2837 127),(R Z6866 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,Z7812,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z974,Z5440,Z974,Z974⟩,⟨Z2050,(R Z6330 u108 108),Z2050,Z2050⟩,⟨Z3101,Z7142,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z334 79),Z4811,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1199 24),Z5731,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2397 u106 106),(R Z6632 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7338 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z585,(R (R Z4984 u42 42) u106 106),Z585,Z585⟩,⟨(R Z1420 u26 26),(R Z5964 u82 82),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2673 u36 36),Z6747,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3521,(R Z7678 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),Z5168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R Z6143 u104 104),Z1629,Z1629⟩,⟨(R u24 Z2878 24),Z6890,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3758,(R Z7835 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4658 u42 42) u106 106),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1005,(R (R Z5489 u42 42) u106 106),Z1005,Z1005⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6465 u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3154 127),Z7167,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4858,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z5752,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6656 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3299 127),(R Z7429 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z617 u108 108),Z5011,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1439,(R Z6010 u108 108),Z1439,Z1439⟩,⟨(R u49 Z2719 49),Z6806,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R Z7714 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z765 15),Z5211,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1796 100),(R Z6186 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2943 113),Z6974,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4745,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),Z5600,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2249,Z6570,Z2249,Z2249⟩,⟨Z3208,(R Z7227 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z452 65),Z4894,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5839 u42 42) u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u113 Z2534 113),(R Z6686 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7615 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z683,Z5053,Z683,Z683⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R (R Z2778 u22 22) u38 38),Z6827,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3651,(R Z7778 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5255,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6224 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u90 Z2995 90),(R Z7021 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5262,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z6242,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3025 63),Z7034,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4753,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1111 86),Z5607,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2267 u36 36),Z6580,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3224,(R Z7240 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4901,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1343,(R (R Z5844 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u49 Z2545 49),Z6700,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R Z7625 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z694,Z5060,Z694,Z694⟩,⟨(R u90 Z1527 90),Z6072,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u86 Z2788 86),Z6833,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3668,Z7795,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5299,Z960,Z960⟩,⟨Z2001,Z6280,Z2001,Z2001⟩,⟨Z3086,(R Z7113 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z288 102),Z4781,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z5683,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2358,(R Z6611 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4933,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,Z5867,Z1399,Z1399⟩,⟨Z2645,Z6727,Z2645,Z2645⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z5125,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 Z1545 90),(R Z6104 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 Z2849 127),(R Z6875 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3725,(R Z7819 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4342 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z5453,Z980,Z980⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R Z3118 u108 108),Z7150,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4835,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5736 u42 42) u106 106),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7350,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z593,Z4991,Z593,Z593⟩,⟨Z1426,Z5980,Z1426,Z1426⟩,⟨(R u100 Z2683 100),(R (R Z6759 u82 82) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3559,Z7687,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5175 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),Z6156,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6899,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3763,(R Z7846 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4694,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5495,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2189,(R Z6476 u108 108),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z7176 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1315 90),(R (R Z5821 u42 42) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u49 Z2509 49),Z6670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7479 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5037 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1454,Z6020,Z1454,Z1454⟩,⟨(R u113 Z2739 113),Z6815,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7720,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z786 79),Z5219,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R Z6202 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R Z6987 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5267,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6250,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u127 Z3049 127),(R Z7042 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4761 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5635 u42 42) u106 106),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2304,Z6590,Z2304,Z2304⟩,⟨Z3228,(R Z7245 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z486,Z4910,Z486,Z486⟩,⟨Z1364,(R (R Z5848 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2594,Z6708,Z2594,Z2594⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩,⟨⟨Z703,Z5069,Z703,Z703⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6080,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6837,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3689,(R Z7800 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4046,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,Z5308,Z966,Z966⟩,⟨(R Z2025 u104 104),Z6286,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3092,Z7119,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z305 15),Z4801,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1181,(R (R Z5692 u42 42) u106 106),Z1181,Z1181⟩,⟨(R Z2372 u38 38),Z6620,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4959 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,Z5891,Z1403,Z1403⟩,⟨Z2662,(R Z6731 u82 82),Z2662,Z2662⟩,⟨Z3495,(R Z7667 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),Z5135,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,Z6879,Z2859,Z2859⟩,⟨Z3733,(R (R Z7826 u104 104) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4527 u42 42) u106 106),Z139,Z139⟩,⟨Z984,Z5460,Z984,Z984⟩,⟨(R Z2105 u42 42),Z6428,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3122 u108 108),(R Z7155 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u24 Z365 24),Z4848,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1257 u26 26),Z5741,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6644 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7379 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z605,Z5004,Z605,Z605⟩,⟨(R u90 Z1432 90),Z5996,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u100 Z2693 100),Z6767,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3579,Z7703,Z3579,Z3579⟩⟩,⟨⟨Z758,Z5183,Z758,Z758⟩,⟨Z1765,Z6167,Z1765,Z1765⟩,⟨(R u49 Z2920 49),(R Z6914 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3771,Z7852,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4733,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1046 u22 22),Z5504,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,Z6488,Z2229,Z2229⟩,⟨Z3194,(R (R Z7183 u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4885 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1321 90),Z5829,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2514 49),(R Z6676 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5041 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,Z6028,Z1471,Z1471⟩,⟨Z2753,Z6820,Z2753,Z2753⟩,⟨Z3619,(R Z7726 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z791 79),Z5236,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1854 100),(R (R Z6208 u82 82) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2965,(R Z7009 u104 104),Z2965,Z2965⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z939,Z5289,Z939,Z939⟩,⟨(R u102 Z1959 102),Z6264,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3057 127),(R Z7052 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4769,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5650,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2342,Z6596,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z7262 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4919,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1375,(R (R Z5852 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u113 Z2621 113),(R Z6714 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7636 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z715,Z5090,Z715,Z715⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6088,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 Z2815 63),Z6860,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3696,(R Z7808 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4095 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z971 24),Z5312,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2038,Z6302,Z2038,Z2038⟩,⟨Z3096,Z7124,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z317 15),Z4807,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1190 24),Z5728,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u102 Z2383 102),Z6628,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z7292 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z579,Z4964,Z579,Z579⟩,⟨Z1413,Z5958,Z1413,Z1413⟩,⟨(R Z2670 u36 36),(R Z6741 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3503,(R Z7671 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u24 Z2872 24),(R Z6884 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3747,(R Z7830 u104 104),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4622 u42 42) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z988 24),(R (R Z5481 u42 42) u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2122,Z6442,Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R Z7164 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4855,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),Z5749,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2477,(R Z6651 u104 104),Z2477,Z2477⟩,⟨(R u127 Z3296 127),(R Z7388 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z614 u108 108),Z5008,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1436 90),(R Z6003 u104 104),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2706 49),Z6775,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3586,Z7709,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z762 15),Z5191,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z6174 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2930 49),Z6968,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4740,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z5587,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2240 u108 108),(R Z6514 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3199,(R (R Z7220 u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),Z4890,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1330 90),Z5835,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2530 113),(R Z6682 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7611,Z3352,Z3352⟩⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨Z1496,Z6038,Z1496,Z1496⟩,⟨(R Z2775 u22 22),(R Z6824 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3645,Z7730,Z3645,Z3645⟩⟩,⟨⟨Z810,Z5245,Z810,Z810⟩,⟨(R Z1892 u38 38),(R (R Z6216 u82 82) u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7018 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R (R Z5294 u42 42) u106 106),Z949,Z949⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6272,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z3068,Z7109,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z281 86),Z4776,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1167,(R (R Z5656 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2347,(R Z6603 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4926,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1390,Z5859,Z1390,Z1390⟩,⟨(R u113 Z2632 113),Z6722,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7641,Z3458,Z3458⟩⟩,⟨⟨Z720,Z5099,Z720,Z720⟩,⟨(R u86 Z1541 86),Z6096,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2840 127),(R Z6867 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3704,Z7813,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z975 24),Z5443,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6336,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3106,Z7143,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z335 79),Z4812,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1200 24),(R (R Z5732 u42 42) u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2401,(R (R Z6634 u104 104) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7340,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,Z4987,Z588,Z588⟩,⟨(R u90 Z1421 90),Z5966,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2678,(R Z6748 u82 82),Z2678,Z2678⟩,⟨Z3547,(R Z7679 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z749 79),Z5169,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R Z6144 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2880,Z6892,Z2880,Z2880⟩,⟨Z3759,Z7840,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4661 u42 42) u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1006,(R (R Z5490 u42 42) u106 106),Z1006,Z1006⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6466 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4876 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R (R Z5817 u42 42) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6660,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z7437 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5029 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1440,(R Z6011 u108 108),Z1440,Z1440⟩,⟨(R u113 Z2727 113),Z6807,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R Z7715 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z766 15),Z5214,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1797 100),(R Z6188 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2946 113),(R Z6975 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4747,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R (R Z5601 u42 42) u106 106),Z1064,Z1064⟩,⟨Z2252,Z6572,Z2252,Z2252⟩,⟨Z3214,(R (R Z7231 u82 82) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z455,Z4895,Z455,Z455⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5840 u42 42) u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2538 113),(R Z6688 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7616 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z688,Z5054,Z688,Z688⟩,⟨Z1503,Z6056,Z1503,Z1503⟩,⟨(R (R Z2779 u22 22) u38 38),Z6828,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3661,(R Z7781 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5256,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z6226 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u90 Z2998 90),Z7024,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z5264,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1907 102),Z6244,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z3036 63),Z7035,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1112 86),Z5626,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2295,(R Z6583 u108 108),Z2295,Z2295⟩,⟨Z3225,(R (R Z7241 u82 82) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4902,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1344,(R (R Z5845 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u49 Z2546 49),Z6702,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7626 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z695,Z5061,Z695,Z695⟩,⟨(R u86 Z1528 86),(R Z6074 u104 104),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6834 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3670,Z7796,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5300,Z961,Z961⟩,⟨Z2002,Z6282,Z2002,Z2002⟩,⟨Z3087,Z7114,Z3087,Z3087⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4782,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1177 u88 88),(R (R Z5689 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,(R Z6612 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z7280 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4934,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1400,Z5869,Z1400,Z1400⟩,⟨Z2647,Z6728,Z2647,Z2647⟩,⟨Z3489,(R Z7660 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z5127,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u86 Z1546 86),Z6106,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2850 127),(R Z6876 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3726,(R (R Z7823 u104 104) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4426,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z981 24),Z5456,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2096,Z6420,Z2096,Z2096⟩,⟨Z3119,Z7151,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z346 79),Z4836,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5737 u42 42) u106 106),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7363 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z599,(R (R Z4995 u42 42) u106 106),Z599,Z599⟩,⟨Z1428,Z5982,Z1428,Z1428⟩,⟨(R u100 Z2690 100),(R Z6760 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3572,(R Z7698 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5176 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6900,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3764,(R Z7848 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4698,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1021 u88 88),Z5496,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2191,Z6480,Z2191,Z2191⟩,⟨Z3175,(R Z7177 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),Z4882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),(R (R Z5822 u42 42) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2510 49),Z6672,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z7571 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5038 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,Z6022,Z1464,Z1464⟩,⟨(R u113 Z2744 113),Z6816,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7723 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z787 79),Z5220,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1817 u97 97),(R Z6204 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2956 113),Z6989,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5285 u42 42) u106 106),Z917,Z917⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6258,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u127 Z3050 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z4764,Z244,Z244⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5636 u42 42) u106 106),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2313,Z6591,Z2313,Z2313⟩,⟨Z3229,(R Z7246 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4914 u42 42) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1366,(R (R Z5849 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2597 49),Z6711,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z7632,Z3418,Z3418⟩⟩,⟨⟨Z708,Z5070,Z708,Z708⟩,⟨(R u90 Z1532 90),(R Z6082 u108 108),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6838,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3690,(R Z7801 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨Z967,Z5309,Z967,Z967⟩,⟨(R Z2027 u104 104),Z6288,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3093,Z7120,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z308 15),Z4802,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1187 24),Z5704,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2376 102),Z6622,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨Z1404,Z5938,Z1404,Z1404⟩,⟨Z2665,Z6736,Z2665,Z2665⟩,⟨Z3496,(R (R Z7668 u104 104) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z5140,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6122,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2860,Z6881,Z2860,Z2860⟩,⟨Z3739,(R Z7827 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4538,Z141,Z141⟩,⟨Z985,Z5461,Z985,Z985⟩,⟨(R Z2107 u42 42),(R Z6430 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3123 u108 108),(R Z7156 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z366,Z4851,Z366,Z366⟩,⟨(R Z1259 u26 26),Z5743,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2454,(R Z6646 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7380 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z608,(R (R Z5005 u42 42) u106 106),Z608,Z608⟩,⟨(R u90 Z1433 90),Z5998,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2695 u114 114),Z6768,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3581,(R Z7705 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z759 15),Z5184,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,Z6168,Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z6915 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩,⟨⟨⟨Z194,Z4734,Z194,Z194⟩,⟨(R Z1048 u22 22),Z5505,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),Z6500,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R Z7184 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4886 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5832,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2515 49),(R Z6678 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7598 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),Z5044,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,Z6032,Z1478,Z1478⟩,⟨Z2755,Z6821,Z2755,Z2755⟩,⟨Z3620,Z7727,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5240 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z6210 u82 82),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2966,Z7015,Z2966,Z2966⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z5290,Z940,Z940⟩,⟨(R u102 Z1960 102),(R Z6266 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3061 127),Z7057,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4771,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,Z5651,Z1129,Z1129⟩,⟨Z2343,Z6599,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7263 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4920,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,Z5853,Z1381,Z1381⟩,⟨(R u113 Z2622 113),Z6715,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7638 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z716,Z5091,Z716,Z716⟩,⟨(R u90 Z1538 90),Z6090,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 Z2824 63),(R (R Z6864 u104 104) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3697,(R Z7809 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z972,Z5432,Z972,Z972⟩,⟨Z2039,Z6314,Z2039,Z2039⟩,⟨Z3097,Z7125,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z328 79),Z4809,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1191 24),Z5729,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u102 Z2388 102),(R Z6630 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),Z7331,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z580,Z4979,Z580,Z580⟩,⟨Z1414,Z5960,Z1414,Z1414⟩,⟨(R Z2671 u36 36),Z6745,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,(R Z7672 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),Z5146,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u24 Z2875 24),Z6888,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3749,(R Z7831 u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4634,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z989 24),Z5485,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2125,Z6460,Z2125,Z2125⟩,⟨(R u127 Z3152 127),(R Z7165 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4856,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1265 90),Z5750,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2478,(R Z6652 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3297 127),(R Z7389 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z615 u108 108),Z5009,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1437,(R Z6004 u104 104),Z1437,Z1437⟩,⟨(R u49 Z2707 49),Z6776,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z7710,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),Z5209,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R Z6182 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),Z6970,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4743,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z5596,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨Z3200,(R Z7225 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4891,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1333 90),Z5836,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2531 113),(R Z6683 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R (R Z7613 u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z676,Z5051,Z676,Z676⟩,⟨Z1497,Z6040,Z1497,Z1497⟩,⟨(R (R Z2776 u22 22) u38 38),Z6825,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3647,Z7731,Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5246,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6220 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7019 u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R (R Z5295 u42 42) u106 106),Z950,Z950⟩,⟨(R u102 Z1970 102),(R Z6274 u108 108),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4777 u42 42) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1168,Z5659,Z1168,Z1168⟩,⟨Z2348,(R Z6604 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4929,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1392,Z5860,Z1392,Z1392⟩,⟨(R u113 Z2633 113),Z6723,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7642,Z3460,Z3460⟩⟩,⟨⟨Z721,Z5115,Z721,Z721⟩,⟨Z1542,Z6099,Z1542,Z1542⟩,⟨(R u127 Z2841 127),(R Z6868 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,Z7816,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4238,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z976 24),(R (R Z5447 u42 42) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6338,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3108,Z7144,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z340 79),Z4827,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R (R Z5733 u42 42) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6635 u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7341,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z589,Z4988,Z589,Z589⟩,⟨(R u90 Z1422 90),Z5968,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u100 Z2679 100),(R Z6752 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3553,(R Z7680 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5172 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z6148,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2906 u104 104),(R Z6894 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3760,(R Z7843 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4662 u42 42) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1016,(R (R Z5491 u42 42) u106 106),Z1016,Z1016⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6467 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3163 127),Z7170,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4877,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1277,(R (R Z5818 u42 42) u106 106),Z1277,Z1277⟩,⟨(R Z2503 u108 108),Z6663,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3316,(R Z7461 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z622 15),Z5032,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1445,(R Z6012 u108 108),Z1445,Z1445⟩,⟨(R u113 Z2732 113),Z6810,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,(R Z7716 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5215 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1798 100),(R Z6192 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2947 113),(R Z6977 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4748,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1065,Z5604,Z1065,Z1065⟩,⟨Z2261,(R Z6574 u104 104),Z2261,Z2261⟩,⟨Z3220,(R (R Z7233 u82 82) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z459,Z4898,Z459,Z459⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5841 u42 42) u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6692,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3373,(R Z7617 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z689,Z5055,Z689,Z689⟩,⟨Z1504,Z6066,Z1504,Z1504⟩,⟨(R u102 Z2782 102),Z6830,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3663,Z7784,Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5257,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z6228 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u90 Z3004 90),(R Z7028 u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),Z5265,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1911,Z6246,Z1911,Z1911⟩,⟨(R u63 Z3037 63),Z7036,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4757,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1122 86),Z5630,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2300,(R Z6584 u108 108),Z2300,Z2300⟩,⟨Z3226,(R (R Z7243 u82 82) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4903,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1355,(R (R Z5846 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u49 Z2548 49),Z6704,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,Z7627,Z3412,Z3412⟩⟩,⟨⟨Z697,Z5062,Z697,Z697⟩,⟨Z1529,(R Z6075 u104 104),Z1529,Z1529⟩,⟨(R u102 Z2793 102),Z6835,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3684,(R (R Z7798 u104 104) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,Z5301,Z964,Z964⟩,⟨Z2016,Z6283,Z2016,Z2016⟩,⟨Z3088,Z7115,Z3088,Z3088⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4783,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1179 u88 88),(R (R Z5690 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6616,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4935,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,Z5870,Z1401,Z1401⟩,⟨Z2656,Z6729,Z2656,Z2656⟩,⟨Z3491,(R Z7662 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5131 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨(R u127 Z2852 127),(R Z6877 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3727,(R (R Z7824 u104 104) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4458,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z982 24),(R (R Z5457 u42 42) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2102,(R Z6422 u104 104),Z2102,Z2102⟩,⟨(R Z3120 u108 108),(R (R Z7153 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z349,Z4838,Z349,Z349⟩,⟨Z1235,Z5739,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6642 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7365 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z602,Z4997,Z602,Z602⟩,⟨Z1430,Z5984,Z1430,Z1430⟩,⟨Z2691,(R Z6761 u82 82),Z2691,Z2691⟩,⟨Z3575,(R Z7700 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5177 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6162,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6910 u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3765,Z7849,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4710,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5497,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2212,Z6483,Z2212,Z2212⟩,⟨Z3177,(R Z7179 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4883 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),Z5825,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2511 49),(R Z6674 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5039 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,Z6024,Z1465,Z1465⟩,⟨(R u113 Z2745 113),Z6817,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7724 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z788 79),Z5221,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z6206 u82 82) u104 104),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u113 Z2958 113),(R Z7002 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5286,Z922,Z922⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6260,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u127 Z3051 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,Z4765,Z247,Z247⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5637 u42 42) u106 106),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2317,Z6592,Z2317,Z2317⟩,⟨(R u63 Z3233 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4916,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1367,(R (R Z5850 u42 42) u106 106),Z1367,Z1367⟩,⟨(R u49 Z2598 49),Z6712,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7634,Z3420,Z3420⟩⟩,⟨⟨Z709,Z5071,Z709,Z709⟩,⟨(R u90 Z1533 90),(R Z6083 u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2806,(R Z6849 u104 104),Z2806,Z2806⟩,⟨Z3691,(R Z7802 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4093 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R Z2028 u104 104),Z6290,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3094,(R Z7121 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z309 15),Z4805,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1188 24),Z5706,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2377,Z6624,Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z7290 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z567,Z4962,Z567,Z567⟩,⟨Z1411,Z5954,Z1411,Z1411⟩,⟨(R Z2668 u36 36),Z6737,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R Z7669 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5141 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6124,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2870,Z6882,Z2870,Z2870⟩,⟨Z3742,(R Z7828 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z152,Z4542,Z152,Z152⟩,⟨Z986,Z5462,Z986,Z986⟩,⟨(R Z2108 u42 42),Z6436,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7157 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4852 u42 42) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1260 u26 26),Z5747,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2465,(R Z6647 u104 104),Z2465,Z2465⟩,⟨(R u127 Z3294 127),(R Z7381 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z612,Z5006,Z612,Z612⟩,⟨(R u90 Z1434 90),Z6000,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2700,(R Z6772 u104 104),Z2700,Z2700⟩,⟨Z3582,(R Z7707 u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z760 15),Z5187,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,(R Z6170 u82 82),Z1785,Z1785⟩,⟨(R u49 Z2927 49),(R Z6927 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4736,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1051 86),Z5506,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2237 u108 108),(R Z6506 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R Z7185 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4887 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1326 90),Z5833,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u49 Z2518 49),(R Z6679 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),Z5047,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R Z6034 u82 82),Z1494,Z1494⟩,⟨Z2764,(R Z6822 u104 104),Z2764,Z2764⟩,⟨Z3642,Z7728,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z793 79),Z5243,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6212 u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2987 u26 26),(R Z7016 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5292 u42 42) u106 106),Z941,Z941⟩,⟨(R u102 (R u98 Z1967 98) 102),(R Z6268 u104 104),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u127 Z3062 127),Z7095,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4772,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1130 24),Z5652,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4922,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R u113 Z2623 113),Z6719,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7639,Z3452,Z3452⟩⟩,⟨⟨Z718,(R (R Z5095 u42 42) u106 106),Z718,Z718⟩,⟨(R u90 Z1539 90),Z6092,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 Z2834 127),(R Z6865 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R Z7810 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4174,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,(R (R Z5436 u42 42) u106 106),Z973,Z973⟩,⟨Z2040,(R Z6322 u104 104),Z2040,Z2040⟩,⟨Z3099,Z7126,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z331 79),Z4810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),Z5730,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z2389 102),(R Z6631 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R Z7336 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z581,Z4980,Z581,Z581⟩,⟨(R Z1418 u26 26),(R Z5962 u82 82),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2672 u36 36),Z6746,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3517,Z7676,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5165 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R Z6142 u104 104),Z1606,Z1606⟩,⟨(R u24 Z2877 24),Z6889,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3756,(R Z7832 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4638,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1004,(R (R Z5488 u42 42) u106 106),Z1004,Z1004⟩,⟨Z2128,Z6464,Z2128,Z2128⟩,⟨(R u127 Z3153 127),(R Z7166 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4857,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z5751,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2479,(R Z6654 u108 108),Z2479,Z2479⟩,⟨(R u127 Z3298 127),(R Z7427 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z616 u108 108),Z5010,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1438,Z6008,Z1438,Z1438⟩,⟨(R u49 Z2713 49),Z6790,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,(R (R Z7713 u104 104) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),Z5210,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R Z6184 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2940 113),Z6973,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4744 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u86 Z1058 86),Z5597,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,⟨Z3201,(R Z7226 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),Z4892,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5838 u42 42) u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u113 Z2533 113),(R Z6684 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7614 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z677,Z5052,Z677,Z677⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R (R Z2777 u22 22) u38 38),Z6826,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3649,(R (R Z7777 u104 104) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5247,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6222 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7020 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z951,(R (R Z5296 u42 42) u106 106),Z951,Z951⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6276 u108 108),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3079,(R Z7111 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4778,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1171,Z5660,Z1171,Z1171⟩,⟨Z2351,Z6608,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4930 u42 42) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1393,Z5863,Z1393,Z1393⟩,⟨(R u113 Z2635 113),(R Z6724 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R Z7653 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6100,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 Z2846 127),Z6871,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,Z7817,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4242,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z977 24),Z5450,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6340,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3110,(R Z7145 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4831 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5734 u42 42) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6636 u104 104) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7346 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z590,Z4989,Z590,Z590⟩,⟨(R u90 Z1423 90),Z5970,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u100 Z2681 100),(R Z6753 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3555,(R Z7681 u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5173 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,(R Z6150 u108 108),Z1655,Z1655⟩,⟨(R Z2907 u88 88),(R Z6896 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3761,(R Z7844 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4663 u42 42) u106 106),Z175,Z175⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5492 u42 42) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6468 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3164 127),Z7171,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4879,Z406,Z406⟩,⟨Z1280,(R (R Z5819 u42 42) u106 106),Z1280,Z1280⟩,⟨(R Z2504 u104 104),Z6664,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z7469 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),Z5034,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1447,Z6016,Z1447,Z1447⟩,⟨(R u113 Z2733 113),(R Z6811 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7717 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),Z5216,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1799 100),(R Z6198 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2952 113),Z6980,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4749,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,Z5605,Z1075,Z1075⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6575 u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3221,(R Z7235 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R Z480 u26 26),Z4899,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5842 u42 42) u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u49 Z2542 49),Z6696,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z7623 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z690,Z5056,Z690,Z690⟩,⟨Z1510,Z6068,Z1510,Z1510⟩,⟨(R u86 Z2783 86),Z6831,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3665,(R Z7787 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5260,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),(R Z6232 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7029 u108 108),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29476 ok29476)
