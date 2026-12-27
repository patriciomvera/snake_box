import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s27553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 7516520464) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941645) (lf 1008906379606097974) (lf 1941645) (lf 1941645)) (node (lf 16846332147) (lf 8117315066942334484492) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960357789828) (lf 3391869) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 1008892084880736284) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 882780300131205128) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956185273) (lf 108863999754296) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 117658683621416) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 819754091852234792) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517664) (lf 14764728412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 846777890921480248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069837) (lf 1008913531397734458) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 1008916274136809518) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751456828358694338600) (lf 1062977062656868447) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490079))) (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 900818886352863248) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 8043708267617806041160) (lf 1843401) (lf 1843401)) (node (lf 16712114419) (lf 9932832788) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 4496621584) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 7600869292068403839004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357961242) (lf 1004418175020449804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 188435) (lf 138549404860456) (lf 188435) (lf 188435)) (node (lf 12685107381) (lf 1008908577555300392) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 882803389875388466) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8707809062073997606972) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 113260637323342) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 1117015860944044078) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 101164197019656) (lf 16846266603) (lf 16846266603)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 129754989936780) (lf 102262098051088) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056095482002) (lf 1135017065582559304) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 93469628776486) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 85764591607836) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 7896107269240841109532) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567320846489067548) (lf 909808494965243924) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329235005) (lf 13556711498) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5972877321) (lf 13087146030) (lf 5972877321) (lf 5972877321)) (node (lf 516155) (lf 117655261069352) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1004423676336767044) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 123156241973344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 8043681235024925491252) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 8560054936911655288840) (lf 16980484325) (lf 16980484325)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 1117012562409111568) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184144532) (lf 9298276023513268551766) (lf 134155184144532) (lf 134155184144532)) (node (lf 66528440393817) (lf 11409227818) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1224996691971768328) (lf 1116999920441557020) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622837) (lf 9150593952646429409308) (lf 16711622837) (lf 16711622837)) (node (lf 1810589) (lf 14966734898) (lf 1810589) (lf 1810589)) (node (lf 139104664395965) (lf 6567806593440074252326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 927840484519739438) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1004423676739420234) (lf 15638257863) (lf 15638257863)) (lf 3326229)) (node (node (lf 270353) (lf 900805692213133328) (lf 270353) (lf 270353)) (node (lf 15772377291) (lf 9150593965840568942644) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242088) (lf 8560280116893024223240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3342675) (lf 90119) (lf 90119)) (node (lf 127005875298439) (lf 100059182383120) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 9298276005921082507318) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 810733698323693596) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 1004413776705437704) (lf 5973401673) (lf 5973401673)) (node (lf 1121531563521933496) (lf 127555697705016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946329107) (lf 123151745089571) (lf 1946329107) (lf 1946329107)) (node (lf 1126002723126591642) (lf 981883680853491752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564941984) (lf 15838576735) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 8707854095871248138296) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 963883575726948398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 6789032397843495747592) (lf 136355080093924) (lf 136355080093924)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1008905279020367888) (lf 12550758539) (lf 12550758539)) (node (lf 63227757748243) (lf 8265105225299742343240) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559947) (lf 98960543219728) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239992635415) (lf 810733702350274588) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 9932890132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 120959433146436) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 98960543219758) (lf 3691175955) (lf 3691175955)) (node (lf 16980091067) (lf 963880277192015912) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 891820484265033796) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939732) (lf 1008923975214694486) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745223) (lf 1135043453861691438) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 111059801817096) (lf 16846250155) (lf 16846250155)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 1117002666804314128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400389) (lf 9150548944137946316878) (lf 16443400389) (lf 16443400389)) (node (lf 113038991888536552793096246) (lf 107763280150566) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301739535) (lf 810737553593761820) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 9150485866255372320796) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 81370236518420) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155861) (lf 819754099167117364) (lf 5973155861) (lf 5973155861)) (node (lf 1548449) (lf 119854284357672) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 1826977) (lf 1117015865977405536) (lf 1826977) (lf 1826977)) (node (lf 15638012041) (lf 9298059832039456702516) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 9002812823478508863496) (lf 7584211051) (lf 7584211051)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1135030259721961488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1135026961187209306) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 103366038880306) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 98966985670696) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 9298275991627431346204) (lf 33539064422427) (lf 33539064422427)) (node (lf 794719) (lf 12617244732) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 7453331375972059414570) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 981884785264377910) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259681833026) (lf 98963563118638) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (lf 3473689)) (node (node (lf 15100813469) (lf 85769423388688) (lf 15100813469) (lf 15100813469)) (node (lf 1663173) (lf 9298276004821570879540) (lf 1663173) (lf 1663173)) (node (lf 1657395039200723048) (lf 91268860657676) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 117653515911184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 8265105217603160948794) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 93468420816916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 134702322573461) (lf 963856087935991836) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 1044909887320743944) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 108864268189756) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516339626131) (lf 7516520483) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 1135006070465789992) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 801731999512805414) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7748515319844572790844) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 109958679560227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 1135020364117164078) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080077512) (lf 8117197971152999383048) (lf 136355080077512) (lf 136355080077512)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 1400973) (lf 900819985864507408) (lf 1400973) (lf 1400973)) (node (lf 12470512453668770955282) (lf 8265123239698251857992) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664461493) (lf 7305712375291212873748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1206980094170578948) (lf 117660831105040) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 801722103908155412) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 111063962566726) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 113260637044782) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 1117002666804314152) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1062952873400983612) (lf 1990819) (lf 1990819)) (lf 2105569)) (node (node (lf 270359) (lf 1135024764781297750) (lf 270359) (lf 270359)) (node (lf 48933166948361) (lf 8043600170231632674868) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 32439284441139) (lf 1117005965339246608) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832672917) (lf 1117005965339525198) (lf 14832672917) (lf 14832672917)) (node (lf 16712130743) (lf 127554489745446) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 963859940924637212) (lf 13892706439) (lf 13892706439)) (node (lf 3825655849) (lf 927827292662120476) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 1044916484390510612) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 15838576728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330573015638220111880) (lf 981883680853491747) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 2105505) (lf 1117015860944044072) (lf 2105505) (lf 2105505)) (node (lf 7986815079) (lf 990900776048754758) (lf 7986815079) (lf 7986815079)) (lf 3408145)) (node (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 8043744285419708792884) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960495) (lf 8117414143935113560072) (lf 7449960495) (lf 7449960495)) (lf 3547567))) (node (node (node (lf 1140924421) (lf 3375481) (lf 1140924421) (lf 1140924421)) (node (lf 33538930286643) (lf 85764994301980) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9298276029010826690656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 115460666966066) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 100060054863912) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 109955994992680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 13288333382) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 107214598438966) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 927841584031383598) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1098993765584617535) (lf 1908841) (lf 1908841)) (lf 3440925)) (node (node (lf 352291) (lf 98959536488464) (lf 352291) (lf 352291)) (node (lf 15906463941) (lf 900819988549009462) (lf 15906463941) (lf 15906463941)) (node (lf 7852679251) (lf 103363488743436) (lf 7852679251) (lf 7852679251)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 136347495284752) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 107762072190996) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476770955) (lf 100066497421366) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 1116978477548290076) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 14966423564) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 120958896275516) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147990677) (lf 136347495235619) (lf 12147990677) (lf 12147990677)) (node (lf 12685107381) (lf 100063074762792) (lf 12685107381) (lf 12685107381)) (node (lf 1892581) (lf 122606687289382) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 7453376421863937851452) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 1135017068199903304) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 1008926169741606958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 8117233999950018412552) (lf 7449960523) (lf 7449960523)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 1548429) (lf 100063074762768) (lf 1548429) (lf 1548429)) (node (lf 16309248211) (lf 1008916275210747976) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 7305757411287486660628) (lf 2023543) (lf 2023543))) (node (node (lf 10537246853) (lf 10939662352) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669491) (lf 7379535384781250838556) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 882786897200971796) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 127556637229126) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 119857706909742) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 1117005965339246632) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (lf 3227907)) (node (node (lf 221199) (lf 119857707090010) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 7379535397975390371892) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 6567788562548890320904) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1117010363385823248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960373522580) (lf 1008923971792142422) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781943) (lf 101166478721066) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 1008913529384468508) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639541) (lf 9150548916650155622428) (lf 8120639541) (lf 8120639541)) (node (lf 15101304989) (lf 14966636582) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 134155183489116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330573028833030733832) (lf 98963563118627) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 581699) (lf 1135043453861691432) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 945866978798223434) (lf 7986798631) (lf 7986798631)) (lf 3522833)) (node (node (lf 1318945) (lf 85764591550480) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 8265123228703135580212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 909801897425715208) (lf 16040911055) (lf 16040911055)) (lf 3260741))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 64325524299827) (lf 900805692213231644) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 666607518017028104) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 129754318340146) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 109955995164712) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 123151745138728) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 14093639762) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 8707709977384637136946) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 900827140340645946) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613957) (lf 1135007169977434158) (lf 1613957) (lf 1613957)) (node (lf 66528037642281) (lf 129749620613208) (lf 66528037642281) (lf 66528037642281)) (lf 3359007)) (node (node (lf 1466531) (lf 113254932480016) (lf 1466531) (lf 1466531)) (node (lf 1941701) (lf 8265105215404137693238) (lf 1941701) (lf 1941701)) (node (lf 8255332435) (lf 115458116829196) (lf 8255332435) (lf 8255332435)) (lf 3457359))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 90117) (lf 90117)) (node (lf 56628540137479) (lf 136347495235600) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062970471896088716) (lf 9150593966940080570422) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662547) (lf 8117414146134136815628) (lf 16443662547) (lf 16443662547))) (node (node (lf 13422895238) (lf 3416479) (lf 13422895238) (lf 13422895238)) (node (lf 64325524299797) (lf 85769423487004) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 1004410478170505224) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 115461069619256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 117653516083240) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450858) (lf 837768490630152232) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 106390194929471084095537184) (lf 14967079004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 8117414170323392626744) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 102265521045562) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 109958679560238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 1099008066416705644) (lf 136904835915977) (lf 136904835915977)) (lf 3522847))) (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 927840484519739408) (lf 58827831894059) (lf 58827831894059)) (node (lf 15034073288) (lf 8265069196502723313736) (lf 15034073288) (lf 15034073288)) (node (lf 16980549875) (lf 120956211920916) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 10939121680) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925844) (lf 7896017197248293535772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357895706) (lf 122604942458892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739))) (node (node (lf 188423) (lf 138546787147816) (lf 188423) (lf 188423)) (node (lf 103916399665309) (lf 102262098051112) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1044938474623008828) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 1117005970372755534) (lf 121508719730837) (lf 121508719730837)) (node (lf 48933166964805) (lf 1135030259721961518) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 103363220307976) (lf 16040943819) (lf 16040943819)) (lf 3506479))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 963880277192015888) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787653) (lf 9298276015816687157320) (lf 14832787653) (lf 14832787653)) (node (lf 7986896951) (lf 97867675353126) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 89620666974236) (lf 1140973579) (lf 1140973579)) (node (lf 1107986675685277846) (lf 8043681221830785957916) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305051) (lf 1004413777510744084) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 120959835799626) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214764553) (lf 136350381572142) (lf 2214764553) (lf 2214764553)) (node (lf 516151) (lf 1117010363385823272) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (lf 3326211)) (node (node (lf 1319067) (lf 123158389456992) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484325) (lf 6936777487219280986120) (lf 16980484325) (lf 16980484325)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 1135026961187029008) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1008926170815397978) (lf 1761367) (lf 1761367)) (node (lf 70926621122649) (lf 120957688315946) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 9298167905236374257692) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353181) (lf 12348547128) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 6936777503711955402790) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 900827140072210486) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 963869282075574318) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1062960569982378058) (lf 15638257831) (lf 15638257831)) (lf 3375385)) (node (node (lf 794657) (lf 963856087935844368) (lf 794657) (lf 794657)) (node (lf 14698504331) (lf 9298167918430513791028) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 8707908112678497615880) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 100066766635142) (lf 102258474074128) (lf 100066766635142) (lf 100066766635142)) (node (lf 12322920488879339945998) (lf 900822187572265018) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1044912086343942156) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025331) (lf 819740897712652316) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901719) (lf 1004418174752014344) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315186360) (lf 129754720993336) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946329093) (lf 123156241842216) (lf 1946329093) (lf 1946329093)) (node (lf 1548349) (lf 1008905279020367912) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 15839518828) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 9003002001051137835064) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 963880284506996808) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 1008919572671741998) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 6936606350433440595976) (lf 128108541542600) (lf 128108541542600)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 98963563118608) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668972421186) (lf 963880278936961096) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 6936723450620822208532) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944059559941) (lf 100066497314832) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 9150395794262824747036) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 14966489108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 100066497314862) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021021) (lf 981894675969933352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 891816085010505788) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 1044942872669519940) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939724) (lf 1008923977362178134) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964745) (lf 6863008549512073887796) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 115457848393736) (lf 15772246187) (lf 15772246187)) (lf 3277107))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 1135017065582231568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 8265123242996786741326) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 111061815083046) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239499) (lf 819744752848519196) (lf 3154239499) (lf 3154239499)) (node (lf 31339772813353) (lf 9298059818845317169180) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 122605479329812) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 134154512400466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972959241) (lf 900827139937992756) (lf 5972959241) (lf 5972959241)) (node (lf 2105533) (lf 1117012562409111592) (lf 2105533) (lf 2105533)) (node (lf 1099008067021611204) (lf 945864779774967878) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 1269911) (lf 1135030262339436640) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 7896134304032744914996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 6936804508817045258248) (lf 7584211047) (lf 7584211047)) (lf 3309885))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 136347495825424) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254343) (lf 9298276025712291807322) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 107764085456946) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 98960543219752) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 98959536537640) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 14966816828) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 8117414162626811232298) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550643867) (lf 1008906383028650038) (lf 12550643867) (lf 12550643867)) (node (lf 1459205866317692932) (lf 1116991671687872558) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (lf 3490073)) (node (node (lf 1843361) (lf 1116978477548142608) (lf 1843361) (lf 1843361)) (node (lf 1810635) (lf 9150422830154240180278) (lf 1810635) (lf 1810635)) (node (lf 1657395039200706664) (lf 93467883945996) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 119852807602192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9150548933142830039098) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447573) (lf 981870486713909276) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 1062924286098661384) (lf 8120901705) (lf 8120901705)) (node (lf 8389615707) (lf 111063291478076) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 10939662376) (lf 10537312403) (lf 10537312403)) (node (lf 68723570810909) (lf 900819985864507432) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 882808886963765308) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 109958679560259) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 1008923970718318638) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 8559919828922833928200) (lf 7449976939) (lf 7449976939)) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1941675) (lf 927841584031383568) (lf 1941675) (lf 1941675)) (node (lf 14698602707) (lf 981894677446475848) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 7748434233061047418900) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094371930116) (lf 119857706909712) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 819740901605031964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1004400583371014164) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084829) (lf 115462009143366) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429642899) (lf 113262784528430) (lf 14429642899) (lf 14429642899)) (node (lf 1548445) (lf 1135017065582231592) (lf 1548445) (lf 1548445)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 129751499767816) (lf 68727060930661) (lf 68727060930661)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 63225610018867) (lf 981902372551442448) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443482261) (lf 8265123247394833252438) (lf 16443482261) (lf 16443482261)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279))) (node (node (lf 113259295359110) (lf 963877533110681628) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136297) (lf 9150512887853136592924) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 1062930883168428052) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 16375513176) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330573028833030750228) (lf 981883685752750132) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 140750106329248) (lf 1135030259721961512) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (lf 3440913)) (node (node (lf 1826967) (lf 138549404860528) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 8265105214304626065460) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 8560136001704948105224) (lf 7449927727) (lf 7449927727)) (lf 3178821))) (node (node (node (lf 2751602697) (lf 3408249) (lf 2751602697) (lf 2751602697)) (node (lf 31339638579221) (lf 810733698323644444) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 1135043453861691504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 11946098738) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82814444134824463330082835) (lf 102265520603176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916399648939) (lf 113254932529192) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 14966898758) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 7231970451485188653106) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1116992774085738550) (lf 12550627467) (lf 12550627467)) (node (lf 1646789) (lf 963870381587218478) (lf 1646789) (lf 1646789)) (node (lf 62129454243881) (lf 1099000918718709842) (lf 62129454243881) (lf 62129454243881)) (lf 3473693)) (node (node (lf 417827) (lf 100059182333968) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 9150485880549023481910) (lf 15906611403) (lf 15906611403)) (node (lf 7852679219) (lf 107761535320076) (lf 7852679219) (lf 7852679219)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 138546786975760) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695945) (lf 1116994970223247418) (lf 1695945) (lf 1695945)) (node (lf 13724918087124272316468) (lf 108861583835156) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624254603) (lf 89620666875920) (lf 13624254603) (lf 13624254603)) (node (lf 846777897163571348) (lf 1134992876326207516) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 67626206978123) (lf 882782499154460684) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 127555966140476) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925125) (lf 136350381572136) (lf 12147925125) (lf 12147925125)) (node (lf 1548475) (lf 1116992771199516712) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 9002902924058358759484) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 119854284357678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 91268592222216) (lf 8255266891) (lf 8255266891)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 1941693) (lf 1116992771199516688) (lf 1941693) (lf 1941693)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 8121147507) (lf 9002857866071852417044) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537246853) (lf 13087146000) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 1004410478975811604) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558109) (lf 129755660517446) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 963870385950048390) (lf 123156241842222) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 1135020364117164072) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 107758515585092) (lf 7852630117) (lf 7852630117)) (lf 3260675)) (node (node (lf 188431) (lf 1117012562409111587) (lf 188431) (lf 188431)) (node (lf 128106595147973) (lf 8264979113515059462196) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 6789149491433807593480) (lf 16980484331) (lf 16980484331)) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319405306755432466) (lf 1135024762163740688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259220) (lf 9150593984532266614870) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 103365502009386) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 89620667564060) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639529) (lf 981870488190664732) (lf 8120639529) (lf 8120639529)) (node (lf 15101304989) (lf 11409285162) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719037) (lf 129757942218856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 98966986162228) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 819754091852234798) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 111057050468426) (lf 6912794663) (lf 6912794663)) (lf 3391763)) (node (node (lf 270365) (lf 85764994203664) (lf 270365) (lf 270365)) (node (lf 99740291233317385788735498) (lf 981883682330198068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 945830694444744712) (lf 131407344877774) (lf 131407344877774)) (lf 3293509))) (node (node (node (lf 9195012228) (lf 3187075) (lf 9195012228) (lf 9195012228)) (node (lf 64324987412501) (lf 927827290380107804) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 1004384089891045384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 134152364916786) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 109964249595944) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 7516569640) (lf 138001260109995) (lf 138001260109995)) (node (lf 70925010313305) (lf 14966997074) (lf 70925010313305) (lf 70925010313305)) (node (lf 974959) (lf 9002857882564526833714) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 963877535123947578) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 900822184887795758) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 129757338239064) (lf 62129453998121) (lf 62129453998121)) (lf 3408159)) (node (node (lf 1368103) (lf 117653515862032) (lf 1368103) (lf 1368103)) (node (lf 1613965) (lf 9150548930943806783542) (lf 1613965) (lf 1613965)) (node (lf 8255332403) (lf 9395961868) (lf 8255332403) (lf 8255332403)) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 138546786926608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1116992771199991862) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 882782498684698636) (lf 16443662515) (lf 16443662515))) (node (node (lf 13422895236) (lf 3441021) (lf 13422895236) (lf 13422895236)) (node (lf 11363716799950966136882) (lf 1116978477548240924) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510288983) (lf 1004411577682149384) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302812360888) (lf 12348751928) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 117660831105064) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486450842) (lf 900818886352863272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976450695200) (lf 15570108511) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8707709980683172020280) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 107214866874426) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 1117002666804314158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 5460866824533992112136) (lf 136904835899593) (lf 136904835899593)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 963869282075574288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 9298086864632337252424) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 127553281785876) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 98959536447504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 990868890211549196) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 115461874925636) (lf 16846315707) (lf 16846315707))) (node (node (lf 450583) (lf 98959536537635) (lf 450583) (lf 450583)) (node (lf 139100906021045) (lf 1116994970222805032) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 97862910935090) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 8560280145480326545468) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 1135020366734786638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 136347495825454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787)) (lf 3522863))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 1008916274136809488) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482323) (lf 8043744299713359953998) (lf 16443482323) (lf 16443482323)) (node (lf 7986798647) (lf 101166210285606) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973575) (lf 85766403588124) (lf 1140973575) (lf 1140973575)) (node (lf 1107986675685179542) (lf 8265042150715703230492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 127556905664586) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5972959253) (lf 136352529055790) (lf 5972959253) (lf 5972959253)) (node (lf 516143) (lf 1135024762163740712) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1062957271447494724) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 1319063) (lf 1117015860944044067) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 900818889037381684) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 7748434226463977652232) (lf 1941733) (lf 1941733)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 123152819290128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587207) (lf 9150593986731289870426) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 127554758180906) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675923) (lf 10939121704) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1116978477548830748) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 12348809272) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 6936804525309719674918) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107389979) (lf 963870386754863158) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 981883680853491758) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047)) (lf 3408153)) (node (node (lf 6509830161) (lf 981870486713761808) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 1116991671688364084) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657386792662171752) (lf 81373255860236) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 126456052375714) (lf 109955994992656) (lf 126456052375714) (lf 126456052375714)) (node (lf 12322920488879339913230) (lf 9298059835337991585850) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 8560280119092047478796) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 900805692213280796) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769417) (lf 74773166751752) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410180968632) (lf 134152767569976) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3557007381) (lf 123151745310760) (lf 3557007381) (lf 3557007381)) (node (lf 33539064504349) (lf 98963563118632) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 16375513183) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 9003074058645175894072) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 981894683016511560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 113257214492718) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 7231754255613330292744) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1116991671687872528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 9150548940839411433544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114357) (lf 6789203541226405904404) (lf 16712114357) (lf 16712114357))) (node (node (lf 1206973497100812292) (lf 102265520603152) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424633159703) (lf 6863008536317934354460) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 747678908379611156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 129755526299716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659591) (lf 102265520603182) (lf 5838659591) (lf 5838659591)) (node (lf 1548469) (lf 1008916274136809512) (lf 1548469) (lf 1548469)) (node (lf 1925283) (lf 909830485197799484) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 1044943972181147718) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 117660831318102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 9127526408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326259))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 1008919572671741968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 9150593980134220103758) (lf 16443400341) (lf 16443400341)) (node (lf 16712130791) (lf 11140792358) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 3825655861) (lf 8043708243428550230044) (lf 3825655861) (lf 3825655861)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 14764703832) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5973155849) (lf 963869287243235380) (lf 5973155849) (lf 5973155849)) (node (lf 1515681) (lf 1135026961187029032) (lf 1515681) (lf 1515681)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 1269903) (lf 1135030264486920288) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 8265069185507607035956) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 7231970428395444469768) (lf 7584211023) (lf 7584211023)) (lf 3326269))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 138546787516432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 1117015860944175200) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 108863597101106) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570224147) (lf 100059182333987) (lf 5570224147) (lf 5570224147)) (node (lf 67623924949035) (lf 100059182383144) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 13154115652) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 1044928579018358826) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698127515) (lf 1008913531129298998) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 1135006070465789998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 1335331) (lf 1134992876326060048) (lf 1335331) (lf 1335331)) (node (lf 1941707) (lf 7896107283534492270646) (lf 1941707) (lf 1941707)) (node (lf 1990771) (lf 97865930522636) (lf 1990771) (lf 1990771)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 123151745138704) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165199) (lf 9298122885732774887482) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 101165002326036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 1008892084880785436) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691900407449987498056) (lf 666609717040283660) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615675) (lf 115461338054716) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925139) (lf 7516741672) (lf 12147925139) (lf 12147925139)) (node (lf 1423171021246464028) (lf 963870381587218472) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 876579) (lf 909818390569893926) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 8117450201319434911804) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 1117002671837872200) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486173319) (lf 1117010363385823278) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 12684976269) (lf 981884780365135888) (lf 12684976269) (lf 12684976269)) (node (lf 16309215443) (lf 9150566955237920948296) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 6936804515414115024916) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537246859) (lf 123156241842192) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957927) (lf 9150404801462079504412) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 828743701672427540) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 13288276038) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159239) (lf 117658683621422) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 963883575726948392) (lf 2072765) (lf 2072765)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 778273) (lf 1008926174237950042) (lf 778273) (lf 778273)) (node (lf 57730333745161) (lf 819754095744565300) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314408036) (lf 134149546344456) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 32439150206995) (lf 1008923970718318608) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443285653) (lf 9150566962934502342742) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 134151559610406) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 1843421) (lf 1062972117538930708) (lf 1843421) (lf 1843421)) (node (lf 139105067049149) (lf 127558113624156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330573028832359645192) (lf 1008905283517022260) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1597507) (lf 136347495825448) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1044943972181205062) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 1826959) (lf 138551552344176) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 963869283820683316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 882780299661443080) (lf 7449731119) (lf 7449731119)) (lf 3195205))) (node (node (node (lf 4899086345) (lf 3424633) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864371) (lf 819740897712603164) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1826879) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 120958225186866) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 109955994943523) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 117653515911208) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 13556768842) (lf 1827031) (lf 1827031)) (node (lf 1056831) (lf 8117414167024857743410) (lf 1056831) (lf 1056831))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 1008906378532012078) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642341) (lf 122610311200856) (lf 66528037642341) (lf 66528037642341)) (lf 3490077)) (node (node (lf 1368227) (lf 102258474024976) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 9298059833138968330294) (lf 14832722061) (lf 14832722061)) (node (lf 7986896979) (lf 108861046964236) (lf 7986896979) (lf 7986896979)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 819754091852234768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1843407) (lf 9298276008120105762874) (lf 1843407) (lf 1843407)) (node (lf 13724936101522781798452) (lf 111060607123476) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476787339) (lf 2684641296) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675520925874) (lf 6715425576528734748700) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398212635) (lf 909804096918732812) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 129754989428796) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 136347495456808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107357) (lf 1135007169977434152) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1062942977796333610) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 7748542341442337062972) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 1008919577168183374) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 1117012562409111598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 93467615510536) (lf 7181262891) (lf 7181262891)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 1941645) (lf 1135007169977434128) (lf 1941645) (lf 1941645)) (node (lf 133605092909203) (lf 9298167929425630068808) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 8117450179329202356244) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 136350381572112) (lf 1155205) (lf 1155205)) (node (lf 135802102669479) (lf 9150422815860589019164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 891794096455729172) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366109) (lf 134153707094086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675913) (lf 123158389325870) (lf 1543675913) (lf 1543675913)) (node (lf 139100905971869) (lf 981902372551442472) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 122608700555332) (lf 7315693637) (lf 7315693637)) (lf 3285391)) (node (node (lf 516119) (lf 1117012567442522202) (lf 516119) (lf 516119)) (node (lf 110514274869385) (lf 837768494254080052) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 747672310840082440) (lf 16980484331) (lf 16980484331)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 102816619602099) (lf 1008926169741606928) (lf 102816619602099) (lf 102816619602099)) (node (lf 134154513055892) (lf 9298167937122211463254) (lf 134154513055892) (lf 134154513055892)) (node (lf 2039929) (lf 107763548586026) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 107212853608476) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416639157) (lf 9150566931048665137180) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218653) (lf 14966669354) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 134155988795496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378259) (lf 98963563241524) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 837768490630152238) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 122609103208522) (lf 16040927463) (lf 16040927463)) (lf 3277077)) (node (node (lf 2214830097) (lf 810733698323546128) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 9150566944242804670516) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 9002956938666584981512) (lf 62129856946281) (lf 62129856946281)) (lf 3342661))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538930286613) (lf 963856087935942684) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 9127583752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 103366441533496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 113260637044776) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 136347495284776) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555800609) (lf 778328) (lf 53332555800609) (lf 53332555800609)) (node (lf 909407) (lf 7305757431078695960632) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 981886984287633466) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1008908577555300398) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 134155384815704) (lf 66527500509225) (lf 66527500509225)) (lf 3440927)) (node (node (lf 30239724216359) (lf 119852807553040) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941725) (lf 8265123229802647207990) (lf 1941725) (lf 1941725)) (node (lf 7718199347) (lf 120955675049996) (lf 7718199347) (lf 7718199347)) (lf 3539279))))) (node (node (node (node (node (lf 548869) (lf 3293523) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 98959536537616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 1135007169977909302) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1134992876326158364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882121) (lf 909801897895477256) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 120958627840056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 119857706909736) (lf 1220629) (lf 1220629)) (node (lf 1126003273486385306) (lf 963869282075574312) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450662432) (lf 15571083368) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 9002857885863061717048) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 1116994973108994106) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1135017065582231598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 76974940848136) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 10994736881380117200906) (lf 981883680853491728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 8043744296414825070664) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582645) (lf 129752305074196) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 98966985670672) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1062926485121916940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 13154058308) (lf 16846250203) (lf 16846250203))) (node (node (lf 712727) (lf 98966985670702) (lf 712727) (lf 712727)) (node (lf 12685107357) (lf 1135009369000722472) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 1004423675128807474) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7453376426261984362564) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 981902379597906006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 138546787516462) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 108860778528776) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 882786900221427845) (lf 3178861) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11142112669538808283150) (lf 109958679560208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832787605) (lf 8265105228598277226574) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 103365233573926) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 89620667023388) (lf 3154255887) (lf 3154255887)) (node (lf 1107986125593821334) (lf 900805694897848348) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 1004418175557320724) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 14093582418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972860937) (lf 138549404860462) (lf 5972860937) (lf 5972860937)) (node (lf 1548473) (lf 1008926169741606952) (lf 1548473) (lf 1548473)) (node (lf 16443613413) (lf 1099000917779185732) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 1319055) (lf 1117015863829921888) (lf 1319055) (lf 1319055)) (node (lf 13490495625) (lf 9150485879449511854132) (lf 13490495625) (lf 13490495625)) (node (lf 2072813) (lf 8560090965708674318344) (lf 2072813) (lf 2072813)) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 1117015860944044048) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426915254355) (lf 1117012562409291866) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077753) (lf 101167015591986) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 98959536488483) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 1134992876326748188) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 14966784056) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 7453313361573549899818) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361555) (lf 963877534855512118) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1008905279020367918) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 122609640079442) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 1319069) (lf 1008892084880637968) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 1135006070466281524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 7231790286609372577804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3178841) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 113254932529168) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198023) (lf 8265069188806141919290) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 927827290380156956) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288969) (lf 1004423672310235144) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 107764756545596) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 123158389325864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860085) (lf 1116991671687872552) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 16376389748) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 7305793462074738245692) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 1008916280780783688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 1117005965339246638) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355080093896) (lf 630578720528236552) (lf 136355080093896) (lf 136355080093896)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 1548459) (lf 1135006070465789968) (lf 1548459) (lf 1548459)) (node (lf 12470512451469747699730) (lf 9298122893429356281928) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 6936777493816350752788) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206980094371930122) (lf 109962102112272) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93694038668630720082395158) (lf 7379517370382741323804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 1004396185324437524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 109962102112302) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 109958679560232) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 990895278490615868) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 1062977062656868440) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 1117010368419266646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745221) (lf 7896026217641687826484) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 120955406614536) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 113257214492688) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 9298167932724164952142) (lf 16443482309) (lf 16443482309)) (node (lf 16712130775) (lf 120957419880486) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 927831143905607708) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 8265069172313467502620) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1004423673115541524) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 15570108504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450144256008) (lf 963877534721294388) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 2105529) (lf 123152819290152) (lf 2105529) (lf 2105529)) (node (lf 7449944167) (lf 122608834773062) (lf 7449944167) (lf 7449944167)) (lf 3375377)) (node (node (lf 1826971) (lf 136350381572208) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 9150512901047276126260) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 846751502642413576) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 1140924423) (lf 3277175) (lf 1140924423) (lf 1140924423)) (node (lf 1482805) (lf 1135043453861691408) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 1135030259722092640) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943288) (lf 111062620389426) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 100066497314856) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 102258474074152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 14966882372) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 6936804531906789441586) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 100066497790006) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 837769590141796398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 1062964968028889170) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 319523) (lf 3087335440) (lf 319523) (lf 319523)) (node (lf 1663117) (lf 8265042165009354391606) (lf 1663117) (lf 1663117)) (node (lf 7986913395) (lf 101164465455116) (lf 7986913395) (lf 7986913395)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 7516569616) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714383) (lf 9150593969139103825978) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681444) (lf 103364025614356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 10939293736) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 85769423536156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 9396019212) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 12617187388) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312389) (lf 13087146024) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656064114740) (lf 1008906378532012072) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 106994141370981130044981282) (lf 91265841168422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049438) (lf 8560172059089269456956) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506572230805) (lf 1135017065582231587) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 1135024762163740718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 6936642379230459625480) (lf 7315742763) (lf 7315742763)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 15906349227) (lf 1008906378532012048) (lf 15906349227) (lf 15906349227)) (node (lf 14430134419) (lf 9298140907827865796680) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 9002839851673342902292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155211) (lf 123158389325840) (lf 1155211) (lf 1155211)) (node (lf 101717107957911) (lf 9297978754052024352796) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1004406080929234964) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 120959567364166) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642887) (lf 117660831105070) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 1008919572671741992) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1004413780731969604) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 221207) (lf 1008926176385433690) (lf 221207) (lf 221207)) (node (lf 12101532535098123534344) (lf 9297978767246163886132) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1639371844329750628) (lf 6272640657369000624136) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 92484965266054652776169490) (lf 117655261069328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134155184259268) (lf 9298140915524447191126) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577781975) (lf 97867943788586) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 1008895937198424092) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825639465) (lf 8265105201110486532124) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 1099000914557960212) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 129757136912476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028833030750216) (lf 1008913530995081268) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 565315) (lf 138546787516456) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1062958370959122502) (lf 7986798663) (lf 7986798663)) (lf 3490065)) (node (node (lf 999887088542466190) (lf 1135043458626453624) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175328513094792527882) (lf 9298122882434240004148) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 891787498916200456) (lf 16040943823) (lf 16040943823)) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834773) (lf 837755296490520604) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 14965997631) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 127555295051826) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 109962102112296) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 119852807602216) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 14966931530) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 8560136024794692288562) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 14698373275) (lf 14698373275)) (node (lf 1876165) (lf 100063074762798) (lf 1876165) (lf 1876165)) (node (lf 66528037642313) (lf 127550328922200) (lf 66528037642313) (lf 66528037642313)) (lf 3522845)) (node (node (lf 1400995) (lf 109955994943504) (lf 1400995) (lf 1400995)) (node (lf 1810629) (lf 8265069186607118663734) (lf 1810629) (lf 1810629)) (node (lf 7986896947) (lf 111060070252556) (lf 7986896947) (lf 7986896947)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743432) (lf 837768490630152208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15101190345) (lf 7896134315027861192776) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250566708) (lf 115458653700116) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476885643) (lf 10939072528) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319124) (lf 7379508363183486566428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 945832893937762316) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 134153036005436) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 138546786926627) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 900822184887795752) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 1099000916034355242) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 8117477222917199183932) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1008919579315667022) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 123152819290158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 97865662087176) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 15906349197) (lf 981886979388424208) (lf 15906349197) (lf 15906349197)) (node (lf 133605361344659) (lf 1117002666804641864) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 8560280123490093989908) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286285) (lf 138549404860432) (lf 1286285) (lf 1286285)) (node (lf 828762948696850582) (lf 7600959364060951412764) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1567320846287716380) (lf 1004411578487455764) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366077) (lf 115462277578826) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5972877333) (lf 10939662382) (lf 5972877333) (lf 5972877333)) (node (lf 16980091037) (lf 1008923970718318632) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 990899676537126980) (lf 7852564549) (lf 7852564549)) (lf 3293443)) (node (node (lf 778255) (lf 1135026965952036954) (lf 778255) (lf 778255)) (node (lf 15638012103) (lf 7896107282434980642868) (lf 15638012103) (lf 15638012103)) (node (lf 1941739) (lf 8560036922513145774088) (lf 1941739) (lf 1941739)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 133603213615283) (lf 119854284357648) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098999269451923604) (lf 1117010363386036310) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528440393833) (lf 111062083518506) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 1116982328255512604) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622839) (lf 1008892085954936860) (lf 16711622839) (lf 16711622839)) (node (lf 2072797) (lf 11946156082) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 134156257230956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 107214464221236) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 900818886352863278) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 990902975072010314) (lf 16577798375) (lf 16577798375)) (lf 3293461)) (node (node (lf 6509830173) (lf 819740897712504848) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 1008905280094470196) (lf 13893197963) (lf 13893197963)) (node (lf 70926084186217) (lf 1044909887320686600) (lf 70926084186217) (lf 70926084186217)) (lf 3162439))) (node (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524332597) (lf 981870486713860124) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 14966390792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 107764488110136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 117653515862051) (lf 14161207443) (lf 14161207443)) (node (lf 138001260044443) (lf 138546786975784) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695256) (lf 1826904) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 909375) (lf 7748479288848530505784) (lf 909375) (lf 909375))) (node (node (lf 33537051025421) (lf 1008908582051905594) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687948871) (lf 963880277192015918) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820872) (lf 1062970465587028060) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473695)) (node (node (lf 25841275035655) (lf 123151745089552) (lf 25841275035655) (lf 25841275035655)) (node (lf 1810573) (lf 981884781841825846) (lf 1810573) (lf 1810573)) (node (lf 16577896691) (lf 127552744914956) (lf 16577896691) (lf 16577896691)) (lf 3162451))))))
set_option maxRecDepth 524288 in
private def p27553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc0e047798f0607023adc77d03811d0e3bc81c081e71d6c07940118e86004239fc73f00211cee39d80108e731ce400847338e6600423b7c1df09d2141441588830ede057c0c688810d2a1b24414888d0f8209ec177c34105dd0bc61a082f0894313ac250447189da11c2237c4ed08dd11ce2768472881b13bc20643d586b60f521ecc35b07b10f4e1ad83d288630d74218450389d2140a27fc4e909fd14062748500810b13cc0424ff183ea3fc2811c1e51f853f362ce8fcc9f77183c7dd4f8186ae3e027cfc1e91f3d3e861a08fa09f2f0d647cb441989ee1062253c4f3094d0f9e1b183e69e7f07e479f421183ea0842106c1f504193d060fb8f4084cb07e4132426983f209a2220c3650881082e0fa820a873b0d841ce447f89ea11fa23ec4f508f911ee27a847a84db07e4136426783f2099a135c1f904d508b60fb822c873f0d841cf439b86c20e6a1cbc361072d0e661b0839888ef13d423b447989ea11e2284c4f10a1112be27984ae895713cc25544a989e612a2256c4f30959402e1b0900a9eff13d47bf41af83f206ba810c03f1fe6047280fc153203b20b43b3c8770ecd1dee3bd81c0a03700ec1b75019821e3f1c1b750178a86162480ac5250c6d1e4643b87908f7321dc3dc50138c3640461b7900f8fb621a2806c05d00d20f2a805c0690ada0e7a1b7c35706dd008e2938023041d402626b8508a00f057c0c650058a821632801c1df106a06343bbc7d10eed366635083028a0f13a42834d918cda362e416887590ee21d26c2cd8b1b2206240c58d849b2336640c28d909b2f158c2c44d8b9b2e362c0c38dd0a00301747ffc03f00f53ff61b2835f08b93fee27a8657071a11f27fcc07314913fde5a8807314cd1e763e7879c9feb006c011807a9fe7007c03d4ff180ba08427f7c56b0ace1c5a12cc1f304b13fb635083049fd7165c0f88f8e9fd31cac1a94fe783ea158c1064f6d818e0d0c2e787251f4e1e7e2f487459eda1e7a2fbc0c7049915662ac85f70556145c103874510813f9635083069fc705ac0d54fe18e3618543644fdf8a7216027eec1f10116089a796c3cb08260e7a794cf2d1e560eb47944f3d9e7a0f2a796c3b3074e3cb27edc49318513f662458485091230ea7ebc3b30a720dba208c41107cd3f5638587030d153f4e38e86c89ebb0d6c2ce8f5d1f993f4601c83709f9f180430283029f9b07c404982269f97180c22c43718a7a0dc239ac53d0b2e0d5c0f8808b00721cd23edc8270fb51d7e413875e9f930d5c0c38f811f323f1e3ee87618f9e1d827a2c5230a4a1ab23ccc56d1e891e2639881eb06a51d5639586e88253079439284e90b9e0d1406382e5105220bc446885d0ef21e7c445875510b63f1412680dd01be179c2f482210aaa013404580310b2e14d4113879b0f32209c436873f10761e240088517040e04a432181c10e02056c34783069f8b173c1a280c70495215e440888310ad3f0e27487250a093e4629d8f909f830d8427b84f5073d3efe33c86810e2d1e9e43d87a69f7b3ab429d8eae9f77041422042b186860ac21b6c03506d93ee6446879e9f6f20ac7dac8830edd3dc62488f709f4718fc7d1469b8d3a1a6c299420f83ea083a7a2c1f51e893ece11d83529f63150c31385889f5f150c33f85889f5b1a7c26986e89f5705842514fa98b9e17a27d3c5cf03fa09327d2c33f0dd520c641988309f470d0c0fe85cf049a06ec1594fa18d3205941774f9f89e213642844f9d89e61aac38b4f9b8c4e1b9a0d7c60f020a09a20d6c1ad038606ba7c7c5171f1e16e27ccc27b01d2043a7cbc55b00ae0e1a346c3c900fd1a2634687050d113e5635e85b89f271f7c3e9436986ae0da27c8c6bf0b713e3e423887b106d3e3635e861c9f170d5c1b84f898b2e16da7c3c36d0b72212e3eb879590da212a39ec73d10ce187239ac2270f2a1cd43e983709f0b196c09c82c28fd71fac43d87d29f07007400a807c9f0314fc01d83709eff196c09c847a9efb077c0e085030ef222344144f7b86ba17c407584309ef31b2406f888111061d423aec8530eb93dde05887eb10f61d1a7bac6750cf61c5a7b9c1270c7a055c43cc6730ed71dac41988789ee30d0c092863f056619cc3da888d10e1021634f84aa8107021400980829ec31bb408e4f3b8b2a16e2376c0f701ea075a375c6eb0e061bb23c7c1f905223cea003c00700063d823a2c7450f1d1f9e41387e69edf1c042f4888b1edb223442a4f6b90f61faa3efc7350fbd3da62cb85951cbd3d9e43d87949ecb1b0c2dc4f638fc21fb27afc5971ebd201639e88049087160439bc73710851eae39e87aa8fc31cdc3f04f618b2a0f5a7afc8470b713d761eb8f5b8e821e6a7acc7eb10f6211a7abc71d0bd11e1e43e87868fe7150c2a28eae8e831d043f94f558e4219c23c2c87b0f091ea63d48f5390da1e627a8c5550b013d3e0708f4d905e3d2e42e87549e9304cc09b802c9e8f04d4098802c9e8b01a41084f438f82223443f4f41813a08b279fc28901f209a279ec39d08360e7a79dc0f90c0a09a279cc1c5039606aa79bc16b04c60c02109c1f50046149c1094f35838e07340d54dd7874a0ecc1d78dd69e673ccc79a8f371d3d3cce799827f04e239ea79bc2751cd13cd673e8f339d1a09e4733436b86ae0daa798cf311e6600c46f24f339b2a3cc601980371b0d) (q (ReplayFast.packedGroup 6 0x43b606480c7171d419638f90649deb094477a50e7a1ce10cc38584aaa1d70d941b184a8a1d3191c15850e7886612a423d83e31e9142be2e6874f0eae1fdc42f90aea1cb01f4871c01f023943863bc87fca07340e406f477381be1dcc0c650df8eea1f1a3b7c4b90edd43761a087c10e860bbc08f824f058520de39b8836a12f10342058553212e0f6286dc4331efd436605690d78e9a1f7286ac227009a434e39f879aa1a31cdc3ea50cf8d5208ac18350cd807e432e7d5807a898f05b426381aaa17708a485d446f890a049c283846f2193203441650c789be1d52862c81b1055430e0f090c180e6037a85fc0c901b942f640588290a0d42ee130802ca173048c09082590f561cea843c15f210d42de2e78fa7216b1d142f350b382ce05a401650878622421a858c12502ad42be20683a90bd142b62478506a15705b40d550a99e961df2555c8550bcd0d2e1a58aab17d3136c0f48be58e6214225f0c57b00ee40d25eed07701bd2dae0b3811303512c3e283901d02b128b6382870b0dd121463a6885086972dac5ee8be917c22f943928a2d03ca2aac1a581e70e562c3c84590230962429e05f85c71fc606ac37481690d3a4296116824097bb2f8455580bf17ca28b45b5872503ca079c5ee8b0f2116408a851c6530e2d42862ea840aa13f1a9418286098c121c5a84ec5d50495426e0f38fe2a13320c428350978e821dfa84ac0390161424e02f807ca12316a41164fd78d520c1a7ccc70b08f52f761a584b109663f5c0d544c58d3e13143744bcf83d621de3948876978f031c2e78f988ba70c442e94aab945a2aac5878bdd08422f945e3857b00ee1cc40f58bcf0e3a21dc5f44bdd95562f845f28a2d161e424c5f4872b2122171c5ee50918e4a07748488504a127077438f908f17ca42468458b6aa11f12e4846c71f0a09422e417885b1e9620a47dc80c70b9e3ea42fb821901bd2f761a584b1096a1ba434f8bdca113057c843c69505e11fa63f4882ea10b20f44068472a10701d406f50818d3e41fe0b6905ea0fb411c2f3507b83ca01d424790798a0e40740ab40bb8176045c0d3502b8e4a40ac81150778ece1d4a83ac075091e0384839cf4d0a0d41c67dc874ea0df3d1c162506d819a1032827c6ab095d1916323812f08e5174e34a815f068212e438f81df09d220a441587c11f6a214c17882ef031a063c36586c9111e022c2cb85f301d216dc4238f670f4e1e0c11282590c8a174c41d48898b9a413a3bbc777111141ae0c7877301b941a61b98456a0cf01741075065a0561412831c563041d409e093815686970d2c81350618ada0e7282fc3dd0959414e0ef9052a0bb0f7c05250439f72092a5e7c1dd083a410c5e787570b9a416e42f85e8a0b30f7482bc1770d5612b22f5c71108f917962f586f10bc941560ef8504a0a7408c7db818ea0a31c9481f8fa8a09f0324205504d9e96037a813c335204d412e02b90498e661f4a823d03d0a0d41160f48508a04f0ccc813504381be032420e8bcea08317342f4503f8a0a40f6418885ea0773e5406f502795562fa481384b109722f840f58508a0731fdc3a75027961e2aac81c8be103b6409a81cc1eb206f135428448618baa09323c9c79310c140d606f90339f2a17a23b9cf4b0ee540c640287d8a05f1a4c250502d821e0034058502b8d9640a6429882aa04f28b45b58be5204b01cc0639013a04640267a680de9faf05b45ee4fc98e8620a27d5c05900b6075a7d1c5410b113d3e7a790229f37070441f4f9981ba179c7cac75910c13e3600e807a9f0f14fc8094f7d8a82365a7b9c4b108c13dc606480de9ebb1c7c44ac4b90a05224e3e4883491230414307826a911f1b2429d86ca88230d8c208488d89d23df2445c3571f0d15660f7855885a70b4c7d1488389163dca440c53b1f1921f629d8f9490f70b547b8487789e24022437c0351fad21b60498f5c8bef0d142fb437186ae0dc21b6c35706d9217601d8fc8906713ac7d5482780763e623fdc7271f35095e0f9825684970d14125422783e2089a112c1f104490f6e1ad83da8a0b13a4282438386b20e0a1c3c359070d0ace1a182b2840f07bc103420583de0812126c3450499091e1a2824687af0d6c1eb42af86860aba124c3450491096e0f9825a8fa300ec1b5442f86ba10ba1c2c35907090e261ac838888570d74215442d86ba10b2251c4eb0945102e277840a8ef31f443bc47c98fa21f223dfc7d10f7d1e963e887a48f271f443c947598fa21d620e0c83303811dd641987748f9f20cc3fd475790661d5a008c7cf00211f363e787cc8e9b1f3c3a647ad8f9e1eb239fc8270e7d205e41388168e97209c3a54807904e201a42dc85d10b51fe642e87f88fd321743f447a190ba1e823d9c8770f65203643b880c81e7220c07948539106220240dc88310351f0e44187c28f63220c3d8483b911a20ea3a1c88d0e85206644688189017223440547f7911a1fda3e0c88d0f811ed644687b48c93214c324486790a6219a412c853104920564298814904721b441147ef90da1fba3a4c86d0e91204643e88108f0721ec3c1473390f61cca3ffc87b0ffd1c0644a87009083223c380483f91261c0241ec8910e0120ee44587008c9321bc3244517907a145a41cc83b0a2d20de41c85168f0720dc28b47819082145a3bfc83f0a2d07063c081c08efb) (ReplayFast.packedGroup 6 0x421239dc35b195e03c439d423799de15246818d071a1e08dc3328cfe846f331c11b4d1989ea13dc68c900b1a9d335601f808180ba0202663c5550aa6330e27a84f7196f33648058cf2846f00e429c835709ea13cc11b8d651f161f4c7b58cb708ae0d947dd8d2903e61e0c2ca859d1b0608cc68f4cbb89ea13cc8e04cb789ea13cc28985ed232647046b94237807214e47c587d30fb2219c11b8456996703e413542378a7213d427983651f7603ec22085ed0c2e1af4360853906ae33dc6858ce119d607cc3c1859d046e33722a4cd071a4e333c661808d0a9233546598449197614e401c8f8b0fba1d34058818b047632da659c3f908b132be24c91a08a93023468385350b2a15246638449197600e47c587d30fba1f5c7b5874d232115262ca835b1a0e12648c987f50fe23dac3ce88050fa6211c8d08fd1196632ec2a48d41195e14d479d86c3045e32da6a0c6051a0e14d4384871322be3cec17286af0d8632dc14782670c6e0b7c3454d279a0e115422691ef19ba022c0f891f71aea35ac6b08d4106ba167429c80391f161f4c3ee8f670ffe47c48f98d2701e217f421780110f061194024854d1f82354a8fbcd0708aa11348f78cdd19ee16748fb8d390932464c3fa87f10f3a20148d08d2323e247ca8fbc59d0a7200e47c587d31ed6464c67d51f585ce3f328f9c60501f20a4413551f185ca3f728f7c455014e08cc20151ed831602c28f5c7dd0e9a02c28f4d16121ae0dc28dcc51307b1312601e807a95ab12446244acd89322b3456a837d15851cee402873aa1131ce43f791aa903f362c339481d8be61d8429f835704f6209c074861d0c36076c0b091b904b6096425b84a10622049440e881f0f721f243bc912b00a242228f3c2db110547963f58370a3c70f048224f779eee0f621dec4f509ee0ef239ec73d0fb10ef602f83bd073147861b984871861477e27984f723bb028c2d583e6a3b7181413551d9817e069a8ebc0bf0355475627a84f32379474e27a84f309ee0e5c1cc8523003a0f9a8e8c70f0e12171c37451cf8c661b9a84ec0cd213947361628266a397077c8e4d1c50a09204640887d4a18f171c86351c78e4a408c8e2d03d0bd1470e32e84f109ea12447ed4845908a1f6c1b451c181f611028dfc48b17a546f61b28fbaa08b017c1cc44dd8e52137482251bb8d5605dc18351b98bf61a5412d506180d241828dbc3af0a7219ac10b8580a2e745cc8b85193811a464a8dacd9f04f636528d9c5f90bfa0bba8d8c561073546be332857ea35b0bcc13551ab811a16541eb51a98d421b92884c5552211449632d9124a34f08a40b98300a34b124c57051a38c5a2eca8d0c0f10bfa10c28cfd16f107d2136006825a811f219c426405183de023c0288010a33b1264218475d8eba1f647c5519b877e161a8ccd031085d465e276842ea32b005c00f807e80fb00f403e51918f2a464243ec59710f9464e24c83d8a3230f6405884b71e75214605888511e751e6e3cd874b22c1463e295822ca31b1f7c3e9836ea3171ee43ad518981f209b28c3c127223e46163b58152a307454c3a285f6a30314ac31b517f811602b28bec5ab014608b241bc8370b0145ee2cb8782a2f316741eb5099a1321ef28bbc0eb0be210ba8bac8050fc945ce245849114a945c652c848514cd45be27780cd0381459e2f99166a2db154c1c1516b812616741ec5169811a02c28b3c6650c354596082860f04d9458e3028266a2c3022c058515f8b2e3f728aec3b106dd456e1d68553009e0e1a8acc5fd01e210ba8abc5f30c35455602e820aa2a7173c2f34471891611c28a8c3410d2a20ea87ec1c7039a43f25dcca9f17920c445dc514f887a11fa304c60d0c111b2e34a86caa1430334850514d83c6054c3b3882d0a0d452e0bb86ab0955452639386270d0d43ce38f90f2a28f1cb4343514583c601d4587514389b245063969044a27f057c34a82eea27b0ca47f2513b8cb20b1a89cc71f0966141289bc72d206d42fe0f290bea26b0794283412f8c8e04bc1594471824e18f423851338f721f12814c24f0c260a82366d0290d991786416882f10ea216c33986fb0bc144c63df8834a25f12442428c60a25b17342f3466f8c7e0b54337410385aa040a895c2d5024a18fc1594fdb9fb23f6c62d5121891e4482894c57716b141062bc9040a24f449c8948483186a12cc6215129958212e46175127891a120462a84b318c1449609c847ea0f3078c83c50658d264192891c1e302ad448624284911859447e31e86708207049488c40ff820603fc0eb4041878e0104040511d886611da88dc3c90b1d446639181e3092241e288bc16b0646069288ac16b03ad43a60b58306a16301d4858505d819e4172840c12f21d1133e2679080955705ac7f6459190762aaa2c7c58f0a321642889cf4d01b942a685480dca223079427480df0e9e3d2c3a1882f027e141a5eecbdd02b1443e219847a9f9313a424281271f92141a886c75b0ece053a881d10302e20992885c5470c6d44260268206a20706bc8818266a20f04340ed818ca11f077c84751058d261b2a86fd0df0319440e30684aaa20300fc03e50ff8ff220ba193c0bf064e3f8a87ec0bf034943ee1288fa0a1f3094417750f1825e43c287bc0f904c943d609c847ca1e7140c81486c8a1e313b41a0864704a243be15887bf0e01))) (q (q (ReplayFast.packedGroup 6 0xb1a90ac72303c612442835213891e41e23f3c78d0fce3e5a908c2bb04213ad675a92111b4a0e8c6d3521187560ec47504eb59b5a3a9c1d38eb48fd31fa4283403380663692907c37d08e5483607c8268a41703fc220481f891a02ce40f8506815f02cc00180aea4130a240d243c38786017c8d852078792020a6c5cd8b0a0d48162f980e904b5480e2ca888aa40303a4647473b83e61cea8c3c48b230d2c3e0f18b0e9f93078c7e4507583c241d2208c5a30821222e29e888aa3e3194c8f851ff811647b263bc53b18ed47f601d8f8aa0cb12cc8325145891e45128c1c5cf230542c60f090b08edf0c3c3b751fb8a7a0da28cec55d233945ee0ef917aa10b07948424d1f896a347a238c48308e1014e29c8052a36f15548db51f980723e2a8b7c53d1e75453e1a2916e8177138405d4fa7868a3e9a43dc72310f5442610c9108a27f194c8a744c7862244fa0f4c1e9098d41fe268907e9fa30d5c7e845498a7215228fbc08b044b165c112515d8a7e45728f8c5310a5e3d24016838f08f943d632d90f4a3df15742af8716a05712e481551eb8c7e0ac28f0c50521fe10328dfc2811b6946862be857712250e660338398a33b167c2a08532a333018c0eb51939c4209dc73951918c1209aa8bdc4b50a05328e2418ca2a1c3208c40150d19742031c533428784a20a1a85ec5d70a654216063911320453f0606485cd08192f960f58be49f771c9c3414f4f83ce0d4a6bac62d0d11359e2e691c69a3f058468f4d5d83be063268fc1df031d328e391911e991f17cc12c4c8b89e213cc6188ac3097230da238c72303c642f42384acd84f63382029c3a52035010666181c9039e15c402984491a3e01046518d67001e041c22781a70ae2003c6ba818709ea13cc27b837307d22b346ae404180a61154029844f1956014c6458cd90082051c6474c8b99860ea468f80531916119425884f50392073c7dd8f4f08aa069a7ddc46509e213d42798373184e12d46144f4f86e62b02645cd1f00a6112466c85711942003c645804180ba0102645c1471915347e1fd805290df03ac8ce405399fe347c2b88053195611346618cef19b20dec4379001079521be6558cc319b20d6466a8ce119f621bc23285fd01e24662217c7ff085d360e232915890df21bc63f4d1f8ae2014c0078c9900a632ac66c878f056a339c661857100a632ac2268cd90f1e0ad41f78cff0e261c243458cfb19ee347c24c8d7d88a6340a4f1c28b04d11d06301844080a733646be84f509e6014c3018441002e1d02029ccff1986014c2328cfa80a7360c6be8cef1986332c29c803b06de1f6440a84f109ea014c24a8c5909e213d42bc8b3e80a7332c29c803b06de1f5439b806d028a1f4c3ef8cc7070e014c248857f0e4a14144178f4b01be041c22c84e109e213d48b889e30c5a04345124d83820e12c422c4d7d99fe35ee0a38c7e9ae7181431b4d6b9f8e043a438c80b10e13596681818919d53586670827719d5354e000836e9a9f0f046944d4d80ba31226a4c44108b935061b983ca9a5313d427b90449a4f12448df4d1f89ea13cc3358d1988ca315266bc00f047a3262667c4f309ee026c1f34ccb87520e9469e4cbf8fbe3e5a65bc1e51e9d21f60f8853522f51dce3b98ae6801f003c1f68cab1a16003c8ef8d0719ba0fac6818cb719de112c67d8cff10fa1154687487d8a6a19942f8887d011e31da65bccff18ea343c01c8597011614d41d7888b06de1cd43e987dd05ca1ffc3a691f30162338425b91a1089a33ea644d0d11fbd31de35e861698eb0d5c43e884b1fa131a62f8861a985b009408e49bb8fba1d348bf477398d212d4637474180ba01ea35dc0f902390ef6868836e825b47ac7c540ad83ba1dca007c00f1956111c68380ad1a1614d40968cf70b2a1aec2288d0f19de0ef467f83af11161afc1178cea8d77003c359c453195515261d9836c840b15540268219040904b601c845119dd02b60078cab08a2341c09680ad0a7233ba096c03919dd02b60078cab0d661f7422885490fa633bc3ec88670ffe341c3a6845306ae111c25884e719c2343c67d8c7519ee07cc07885fd2342023424f8011085e02c405680c5025a07743a18cff0eda19940c682790c351ace2288f8b19dd15262288d0723aa114c11983bd89ea13dc6778d0f19f633dc66e83570a7200e42f88f8b03e216743e987830aaa154c65b4237a1ae0dba007c0a70392073c2a4800f199e069c2308cd71a0e1c24278871319961a0c3328741046e0dcc0954237876a0ea463d83bd197d04ae56484b51875003e2a48d03046e1aec007844b1a0e1c2438986830256112c3a0849913760dcc35949bb876a0ea464583bd1a991d0627884f509e6319462a837309021aca095c4e709e631dc6be8d67093226ec616812a801f340c2a482370d76112c68387410a6e19946b385f11a0e322468c8555001d32262a9800f801e30b62ca83f91af51d0627884f509e635f46b984990e824784629474189ea13cc241848d06e6309a35dcd071aca1d0435d86651ab91d0638487130d051aee6838d5d06e61acc1da83a919120ef46a446b389e213d461d84851859102e870840a8a9f41cc06f400f89320d6c8c987f10e8220143bf800f086104ae24c85f10a6e0d6c8c987f10e82219c402877f0c2e10ac218854f0aa2154c35986bb0256) (ReplayFast.packedGroup 6 0x48a2996c7211edd4cae2749329979e2972993c26f0cba0b8a992c69f05b627f2991c6330dd501060208d06a5bb150429185a11f7e16228e5c72523954a166318c6f096e2b7a932cb53096e2a02921c5af25b948c63299284a4230b54921515d8ca64992836c5d520d944fe01a915ca1d7196c91850e78ada4842555c133227d0cae1958aaa881713bc20550b9a1d6439a85bc345216d429e09290b89e7b13948534d8b9b163cf204bcd8b012d4b6e96d923ea64315e42be931f987230cc25a8ac6a63b3b3c10b8e4ca6371c8c28149bb93760dba93bc1e324ed4c6610b8e4ea62f15742a2858aa52b4a547bf531596a2122c59f45db8aba176a989c38b21e94bd602e92f4a623072c25552e790461f5a65fccbf0fa5404629f803b2022187a972d2e525cd4c3e6c2818b26014c360c28e24a5ff4bfc6d7530b8ace0832984c125024e2fe281fc725207e179a925c49124954c1e33285f300723e1a773c5950b2e3b9a982ce8b1b66085472952f9a5f236ca950c5650826176a94fd2a1253d45e60499178a607085472a53019bfe08646f452ff9daa086472752fd8a7e3b7297dcec50432392a97cce5304323b6a824c1f301d2024c8244e519ca236c46cd82171b41394697c821b042a394297cce4504323a2297bc53d0a723b6a97ac567041d473e19891cea5e700d47c34dc58be217cc6e252f18be61872977ceab1c9208646d252ed9b463a6c10c8e46a5d71574974c5410b15472639291c8a5cf2cc42488b2ca5cb123c2498b50a5c7399410c8e40a5c300ec7c352df807200c46d252dd8a7a3ef2318c6310a954b6e39291c4a5b343fc850525b85aa496a96bd23f0aee471296ac5770bd14b4e0b084b51ab913fe27f903da07a1792961c2b32586092283ec72520f94b462488ac49b170d841af83ca9947041422e48938d26058425b84a08fd3423c44990868f93151c6b947bf8e46120c6c58ca28e2b1c542d2822d0fd202740eb4701868218fc16782510e021efc3e492cfa3d606dc177420780ae081a966c11903594b2e08c927c912b1c6c2488894a5930b64248922ea58f130c5f252c58192031c5c552c38f421eea3bbc3130eed4b061898c18a57f0ffc5f252ad821a4ab295ec321060d4aee19a85c70ea94ae62e185328d8b214c36250c7866a431a059c7230c7a120c05940d985b2036294cc25d25320c12919c05724650e4e1c9806a81b31c8c03a907b0376036295bc8911efd35262648d48972b12145ca52b58922122c5c952b381f6115a958c89123e6116255cc30f15714abe0e282c482230ce408881a4a55b094485e520982d6482418252ab84520292954d1db112211723f4c09f252d0ede3f483b6a54f14a429685daa45b04941574c59a45a12442458c58a54b181413452a3886e11ea5e0cbc9178612cc5e052a1a5420ebc1da8dcca5433c5c1d88dd2a53f3c8c78983b31b9d4a5e2d2822ca24343d47ed4ef184ee3bc271acf071c6a09ec7774fdba2423f6a933d27124cd3cb63029296812f3cb42b283ca812b025c04a81d6a53b004c00a80d2a53740f427f529983960b0a94bd26f08b9489e1b29226a52b04e493782c6a5270ecc6c752918992129a3bbc693096e05843bb521b8c7e486a947c4b502c2223290dd21b1079461631e8127230a19ca90dc1250c7e486a097c1fd025d4a362ae858aa51707f46df4fe18a4a14ac2ed4777831a1ddc7f0525b824a18fc92d413585860b0409a820ea45f1c7c08684b9245d4a264168502a50f18546515285886a11ea941c37308c14a0621c83dd094d49fe021811ca4fb13840d6527b83ea07e4160522f83b6140c416882b0ece3ed49178152a1bf15742c450bd898e0c440af90de8bb3176485e527984be0c1293bd01d02a149d621a927388f611dc09b839aa4e30d941b08476a4df07e41b2860f0a6549b634c816509413ae675c83a71d5549ae307845ca4d3051c70752679e9211f2932c43508ed498e06981d6a03f078c092901ea4c31a4c0b086c90eee063292fc7c30ef5497638f9078a4b746143384191821a064292cc025003e034a80fd01f0a01495e09c82c683230c4c0c846cd8972423c18986cca4ab1c1c3888682a4a701cc0815003a006141258ac125024e2c52928c2df0d09493e0f181e113fd49363918b54a49712145a15249821a054a923c1c3095548869108c39092631b2922c12520f1490e09291ea9e531c8c79452418c7a11ca794c1e31e5148fe3928506a13304940a944ff8e4a13fa794d12b092242626eacf291ba948f61d983ad1d4148ee376813aa4731c5438882c705f2075a91bc63f05aa19ca31ac63506ef0ddc2a552138e4a484a785c6c30d7e3c2a91ac6b1107548ce2ad83888ed7055c3b58670a46304e41625223891e44d206cc1e5091a141c7a680d8836304049114159821a053a0aac15903620552917c1b703193f7e26a8be4832312e48478fb703211dbe38f876e908b21147ef522d98da121462f522b80ca08428d6c28f235948a644882c6903f1c8c40f5227886e00b2912c17706114846034820ea163019490848798c7e21e485851b5a36a36d26ebc615223d37566ef8dd71ba9488e17a826aa443123c2488c3ea43b078c248863f024a1c8c90e521f899210cc22b521d8a0e20b490dc7670f7221d48f5815304f619c290cc63f024a3e6a90bc05d00b6)) (q (ReplayFast.packedGroup 6 0x4f3e0f2903ea0f3124424289a32766266a4c6c127090a41e24bcc36306ca25e4827898ca79b0d841b28125024e25b489289aaa79716bc2f353c983860d4a9e3d3c713921c944e853c78e421c8c4e153c5a5f24bfc36192eca76b14bc28f835f06ca11649da8456a787079483e53c183ce0cdc7f449bf937e27324eac3350dd52616015835f00360d9422c84570c5a04724afc9d512be26143b789c2937f12d44df53bf8e424ef62bc91e6a777173483e53b9a11e1dbc2e953b7936e2604188926091ab235425b84b9136d235646c84b311a94ed608c8636a5af123496b53b38c9e49c28bdc3110d9544c685f90712139447e0af81df0e46120c8bd882d105220ac43a87c11f6a3e840c6827304f6447a44ac1e3112a44c490853b1a76238a413c8e12a76309dc1418e7aa75f124c2488bc2a55705cc955500383be12d480143b7891a15f41db40a181420f9a85cc4c9217116862cf85a10e2d4eb6248812505aa448a931c09524c54b2618992c8a52b0e3432d9294a75717142df8532a7530ce40d653a78ca245228c0c51b23014e960828f7ea74704cc8f652a38c9e4a8a97bc7110e0e1a2a756d2f71d5a14d475553a19d9e199c76953978e5e4e5a98acb5505b22c32925d24b26294e7e327865b05c546a639591a8a1b33f4401c90d8a65f389413b8e76887b0d841c6813308f610f429952579d121994746484d85ce21341135019807640626b5c0e91ad547b6327847aa317077c25a850490af15ec392848f265d178e42b85e2a267196c92b4c89876632242a4479b8f36457a840c30f04a243ec89990808853013c1ae87df0e6610a48ad40f381e61dea1cdc40f0735428e092918b24211e7e2e7879f1f89063e0af8311031d3f2e7e58636991f02348f642038f4e07bc2f980e90f061ccc1018c8e887713d485141b38c1209b2070c171087612a206dc0db036603829cec343024a1de281cc0c920723f02862c505218a128a9b5c6f705dd19ce10a82190ce549e63529278a0871a843aa503da07a408a142c30f05093eb6397936a8f23410c42a44d382da134c7d6823d0355087e3c8821ea73707f406385cf0bee41c406f539985ba43aa314c6290d114e5e16f93958ca21a2a8e2c5cf0e4a471499653938a4614ac135813484b303c412c523ba476075a97ec53925f94e46291851b0b114e3e293851f0b114e3629485210b114e2e87a90e721d54e2632882c2a70f15142b083bb0b194e1685981a4a707103c1e15381806e0614058537f8b2e16e286bd0d706d54df60f8808b0e654dee65d8456a6f343641b653778476100a967c46522b51ebe2b18fae859f17c42184285859e094434a8615259e1ebc14252cf8f6a1f0496753758972077c8795373818e42a29b8c64f08ed4dbe31586210a6545762b0839682eb05d48ae536d886612a29b5c2df1e9d4da616e8788a6cf05dc3558304a2bb05c401643e58866457488e84790e16195c0e58f490a660f94257529187c24a4291ec2d524794d9634f84aea09f05dc82753638d461a9c29953578a7e4d5a9b0c55f0ca614ca001c4ef09d6000a031c063073d4d469a8935487b713bc27580930b3a0f6a9afc4ef09d613b42748c530716312a36ad34f0daa4d4a9aec44708f14d6e9ad836e80071f8c3ef87ef0fa60f54001836ea6b7204424a534d89de13ac9a65359888e327a818d03106dd4d5e1b7903126ab17c427584ed0855438627584ed0be24d4c870842aa6a713ac27486bd09754d463ff880ea69f13bc275859507a545b627784ed22d94d3604683d4897b061c9a490e109794d2e0c384bca69313ac27680eb08594d1e1ea86d59ed620820b1c04f070902467b38091044e058c39942598bfa0962272c4e50da943262ca83d888e748fc86484728b6b1afc29d85b4a683194438b523d892621e28f3c1e100e6479a75cc06926810cf619e86ea9b4f369c91e8eb8a68b01d44f8534380e628829a0c56d0735369e6d88da5074a369a99fc65708f94cf60398a78a677182c303871688ff194c38b860b08fd3d0e38d8695210e3d0c36453398c0217fc38b52818d464a02430c0cd10c14cde326864b0a654ae62de92b8a6631cbc1709330a66b18f42458672a667193c3415241824e122c9205331865e3d3a997d0471f514cae2c1932aa42701e4909532d8e4a44d2995c5850d354ca639386e28e8b15e439080c71f521d147d350938782424a336c721226a20b4417887510b619b437d85e8a64f193c23e443f887e12ba992c5cf018e2f8296ac5690e2d486e8f7858694c31cb42844a3f8aee2c323a0c4610e82116251ac72125a91b5619f85c70dd50abe34f86d514c2297c15786270f771c0c3858686855f1a7c19a89fd0daa298450986a1147e1a3c16482e105be289c51a8251024a07f415787b70f761f0c3d08fa703720bbc18689e50c4e294e27186ea8dab1a7c5098a5f0b9e1b545138bcf14ba0cc434f86330dd612c427189e5239615e44fe46d58d3e4c9452f87211426173c3508a3f06821a3c99593270daa294c31e848b107620a499481e3247d1b5634f87212656284c2e786a1147e0d0434786d514ba078c248932d243628d2996c26f256f4adc7c252d78e424b5a36ac7890daa2f92993c69f14be4cac1378a130b9e1a8451f83410d1e1c2c99389fd0af24cb431e8a53245304e487a8f7f21ce) (ReplayFast.packedGroup 6 0x1544e489bd13ae274437a84e90d2603bc41f405583b60d841b18419068612444db899f1386273427581610b9a1a4c90c80cd1279008e02a802313561364471402380460cd44d9830b065a25044a78ffd0c2603cc19988d281e7078c38f84b106c60d940869261134e413c3b7897a8047008c02acfc7135d008e07988d30056006c397893709be26cc02a81c306a60b8416f894f023a24140118967062604340fe8e2a80ab03cc46984df1366015412788b107020884180897b120a3fd4188843180e6368a1c0c38111c626aa1c0c8b1126e234c84788291f723f144d640f380aa093c27184d9136626ac38f80f30702253c49b8fad12ce09444bd816b06020c14110870b03ce1cbc45881a508a61a0c4d685710f3d03ce21889aa80ab136c02a80f312bd10c624889ae885f0d4c33f8ff5079503ce02a84d509c203ca1ecc1e100e64e6a1c0c1190c5a3ff21aac0c9209903ce24288d880ab0154245805509b63f1a077c8312315015626a84db09620d8c1b2805501de26ac4d381df209e132c4bd89b30d2a131c38f8311217a1f04083887f1ffa184c36440ef80aa10bc32480ef06ca03cc2328df881e70d846fa40ef81de03cc1b1836506aa119475f435586c20d8c75840f3830a12041b080f308ca0d542298e1a86ab11941af83611d4202341b0803906d61f4c3ec8f6b10ce0f6428685131d7a3e1c189861681e70d841b2843108a63acc046818502fe12040ef836508da03cc189835500720dac76587d31f0e3dac8dc435586be0d9475240f386be0d94752808d09da0d541b2803906d61f4c3ec8f6b10ce0f641ea850d0a2614541c084090c2e1ccc6b880f2886306141b28e1e81df12041b0836512f202342ab803906d61f4c3ec8f6b0ffe219c1ec90c90a1a144c2cc859b01de0ff479040ef83be13b4258846508ce10c469580eb01de063471c876d08a620ec78d871f0c2d155e1af836106ca155a324c4c9136d155e78884651e1d015626d80550aae26ac4cf84890836263a2abc4db00aa12144cd848f0836262a02ac16109d6136c25884df0ef6077c24289b3126e1a4c38f9139068a17540668829106a478424788190e8620ec9ce84a100aa155c2fa86490fca0e1a3bdc9ab139a1a4c0b084eb127a0d14066812703b61dec3be881b0ff21284232906c92f30d841b183651e32119478e44db885e0d841b1836524e211e49d986390e0a1c2c388811f039607140e884af08321b8446e82b10f7a25e44de89a309b623840ed8161128b453c4a244dba7660d841b2847906c649c40e5870b095e26f431c811f11ba0ac43de88311bb2136c4e44dd983c6138c89c89d692f3124421784d524e218e41b083650e0a11e40e286e1023e237415887bd03a20d8c388841903961c2c25789b7133e138446c81db02c2453c49e48dd86c20d949d9912512ea124426a896c8dc30b241a9442f86be0d94217826f11ba4ecc4a089790dc211724bcc52f0a3e0d7c1b2863708b9258e328868691bb0d1c217826f0a5e147c4a08ffd0c261b8431b88dd06661214137894112c625e40868e6c92f30d841b28e3308ca38c24b1c26f0a5e00ac18d826a928300ac00d894091bb10bc137830b096214bc015836306ca2374134826b274e413c4d989a7063a234c08681db24c21c744d648dd885e23744afc4e111a52376137802b003605ec086811d1c5a0b5c482442f92f237640d188dd051a39ec6ec81a312c623746ed8fc7051a0d7c735842f091e39c2217c53f12be17c430d8f8710c600142174fc7892239c626a89aa9bb737644bc81a309622374149828d020e4ecc6ed88e1092239b626a88d89bb74ecc73383190662376c3348e7a9bb7275c4c481db2179258e00d8963051a1aea4b1c36512c537667fe89798a5e00ac28f86e108a6376c31b897904d20b7c9d9894f06c237642328e810292386a6ecc3651d06052470f49799bb225e26edc295051e25e26ecc52f0a3e0d9414a86372766253c4b1c96308ca39c24bcce130292399a4b8cfc706d5258e1b08e6c92bf0d94738494b839e1c5a4a0c1a3023924ce32882c08f5303c4173825b0f523f3248bcf6b0fa647e247dc16b0601127e38f928e854f422c09442139fea127c28f835f0a4e0d84109858b1ba9084e24f851f0a4e0a9c1098dad0b163b3c47d890f84323932153cdad054e0b7424f8e8511f6147c293821b0b163b3a153c49f129614bc015836306ca3b04763891712c609a4739825112f2126476682a71d0a243c73982792326114c76942a7854e084c7264917893e36b44a58917093e0b5c47d49179d0a23ec28f852700460b7c726858d04323b3a487c3471d2d2376015801b023922ee22984028deb173c4a2449f88420d841af83cb093e22ec4a0938f0046245c39786f500e636f40fe897105be194495783528deb0ccc19a832d0636257c46e449f92660d8c1b288b703c24f7437986f50e3a273449e890f018e430c03993cd1e96376c6ec877d02b6127c9b289b6a7bb24cc45b93db86c20d7c1e58571127a173c063890f0bd24f6642f93d78eae430a499c7251266078c28349338e4a0d841af83cb0ae220bc42d85e90b9a173c20d8932a7ab12648b542078ab6081a9b2c36306ca4d929e9c0c72227079406e49bf83ca444c28248e389aa261246ac8d5137e238a9e8c721206b03242e685792069)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc2d78771817e0902337c325125a1a543b28431065e19bc429893f11a63f4a3b2c8dd12560b44472466f90e623744958431065e00840fa80190eca1dc449382e1065a250c472871b0cde01ec2b892ec8ee3076c46e892b064a24b446992ac8ecb1d9446e892b024a10c40108019114601ec4728073116e372c086877091bb10c446e82df11c20cbc16e85210a6218dc1a38e9e91c307e40fa9133126a237416f894309162394218802100320cd4451807b00e6373a46ec1f903ea24cc16082bf0e0a07141a988dd12860cbc29885210d5e0cb4493863705b23a3246ec335128d1dc619689268ed70c944968943050a251c12888e5086207e42bc938d066a3bda218c8e5127e228c3b882c9065e07e40fa81e100e610c4495913305be24d44a1863d024e122c390876a88630c9449688dd124e094421848dd8ee223941708943064a24b40fc802103ee0064451807b127e4e34039857911ab37041738dc68ee30c2c192892d03f21dc4493829d053618cc4a3831111b91dc6192892d061a0c3c46393c1128d0cbe0fc8613065e0c2c3b88f33053a249a3b8c2c9065e0c2c30981f90ee2249c15082e105ba041c46a892a91bb046446348d5824a250c4728325125a00840fb8019114601ec03988b70ec61ed490882e71b3922de0f08073029d1dc619782790863228c47281f90042006403d80731b3d0cbe192892d03f2008400c8771118e0cbc4938431128e18544a188a3116e0b7c495807b11ca094403983331b8522de19789270ee2231c30981f906663cca218c771118e0cdc47288a30042006403d8430865f1dc4463861303f20cbc08c82a08ee322dc4a3877111aa249c19888d991ca008429081f50a52006403d858925d923563b8894302f600a400c826f05b2043408e8e15068e385a3b8c8b7128e184c4648927021a22dc4a38bcf12761dc425884b51272233634f92ba8ee322dc4a38bcf1276077c30988c9064a24b40af818d0eda1f043b887b9124e0c94496815f02f600a400c811d11aa0b2416f892b024a09449b582b0919307e41708331053922de0bd861303f200a400c88c9116e047417088cc916f05ec3098325125a23541708347116d23560fc81f512660a7c4958927059a09440868e2c9193184c4a18615124e2324469c4b109722f9449d48c991922392466c32d053923264a1832d05b6076c192892d03f20a7415082dd020e24ac07981250ee21d9c0a7807311450c960fc81f706be231c46483190602070c181870306a607d40e5870b058e24ac192894705c2250c0ed871b11ca228c49f80730af2494c81a923d127624c420f892e919307e40fb835f063636644a388b7918e249c1898029003222c608e8871821a385a184c17706110c960fc81f7064a366240dc1df09724c6a405c70b0e0a0c649e4830486fb0df43fb880b081a1bec90747f98c7e04943b387b910ea054c90887b78ce21ec608390288f53006c313870b26563eea3cfd33510e249023bdcc3d158a12dc61846f58c9a15ba370c8cd12fe12d44be46c59b8a37242fe8ddc8c93248445f8077133117564648955096a254a2cdc597006a222a184c1f903ee1aac18445998b3237341d68f168b330e9c1d28dd28aaf15ec8e2454f8a7e0dba297c7252299149e20c84228a3f03242a74515a0e217da26ec72f06663d3a26dc6510589136638f850288cf1c7c063928e885f1c3495e402b89de00aa1c0c7210aee48f21b2c10d25a50d8e18684b5223d0d8680e931a86bf0c7447d432b85ae0b6c1a542cb83ca402214cc34725d9084e2e792d681e70c44803405586020c0c0e1870306a500ae2ea919e80471b14415401b842600ac1af801b06c20d8c1b2802300aa49c423c87050e16071428484a708ae1164079811d0c660a6414b88d50dc23a1a079c36500460d7c02a8459276604649da805506c20d94892852f005609a419580f305924f02079c2cb06c20d9402a8479038a008c93887050a121c441b181d1083203cc38584a7023e18e49d99125070225d44de834b1312078c0b28251056225143de438189220b2e1b0836500aa11e40e2802324e21c14284811f0e164ecc892802b06be006c4e4896d05aa115c22c8613020e1e3c16589cd0c6604744ab832b130209448f587b70f620a1c18586e9047a3ce2165c02306ca0d7c02a836108f2071493887050a124ecc4e48457224a11643c781070c260d8c38584a7039614bc28f86af0e364ed446a863711b20a640ed8305276d04be165812e80ab008c1c0805517ca26aa02ac023085e261402a848b091210844ca442f804610bc02a84dd276910be011835f06ca450422b8489085e263a1c0c485091e0e04011836506be115c24889af130a10be0f383330e5e0d7c1b0842e870312144c540f3a0f2267a011c3ff004503be2fe87a880ab122c4e4402389aa008c02a80ef0912263a077c4d509b2119c02a835f06c20f2c20d83fd00da22dc4cf838109aa008c07981dd0e3a032407784ed127a037c3a78fb90fee092c836822108d609048a8831b1301136626a8023090a270a233c4d500aa147c2938467116e162c1e493da88cf1c741c0c4df139903be2e7893c80ab1214011c0232766015426a80ef092203ce27088d881df1384470405586c249c4388836306ca11e40e881cb0e1612bc46e83430c724ecc26f84d5278e) (ReplayFast.packedGroup 6 0x229a154c725050e0d1406382a911e624041748fc885531c9414380210a52422c811932d03163f6c36383fb1b150a660fc81f51196236c19e91330e4a230c46f889b277a2342121c2991106090c0f488cb11620a1c455896f0e4a23bc8458505231612c44668968848707e40fb81e91b320a1c0fa824310f623ca121c1f50486391a122c5c703d1090e2188883116207e4734828704860914274834505d6094445782a8916307940ef889a915f1c8c39289cf0f66256a441c29912d60a1c0fa890b10f707f4723429983f207d489981f703d2366414383450042006419e807b271a0a6447988c31216244c480889f02be1c943b2c0c71f9116660f481f90ec910c60f482870862230c48589130b9e1c9444f8fc50f463ee441888552046462c2f384b1120e16bc34f8754886307e40fb81e91b32008400c843112fe235c4e088e3061a25543d9807b0b32271c9c685791b8110c60fc81f703d23664143887b130622b42e787251f8a3ee442a93cb086121ee010801900f607dc6ce8599850e07e429081f50a5207dc2cc92e30b121ecc19e87f903fa3b841288073114d1fe6465830d129110c60fb824103d207d429483ff0dd610c43fc8fb125c51fe60fb8d9c8ecb18cc14e46498b9e1c9485a8fc48bc712dc883422385de088c178432f865e39a219ec1f903ea192215fc2c1057e0c963828309838a0d4a0f4c28703f207d40f488830eca0c2445f89d303ca1c94845932d00e612149cd89b1226625da184c765086207a444181f5067a22e40f2832513720c244c187f9271a0a642f186c3062212c497c88db047a1daa3fcc1f90f66256c03982d7061e370c470825112dd0c960f28287018e13a40fc852103ea14a425985e30b121ecc4ad807305ae0c946dd893303fa25ba192c95b0a5214842c48287068a07e401480191f5e0b7c8da896f020e0474092910d064a05944c145e38e3e07e40fa81f7053239442f1895b061e0c4c4c1835f11b5178e16487b305ba273c4b784910ff24a2219ec765086207a4441828703ea0cf445788b30bc60a6472888e505ba1ecc45588bd03fa15e443d45e389660a1c2e7871f0052148429481f7003215c42c487b311ca229c2f185af048202fc458889a8bc7178c88248af83d2220c2188765067a22bc264852103ea14a497f85890f66239474c48af896212e444d8879817e1daa19ec2870b9e1c7c0fa80c703ca422c81184b110f2029c5e380dd0b5e1d5c9e2885f067921e614380c70b9e07dc12085af27b2179a3b5c1e721551d960f48883050e07dc44f8913124207942e7876511e621e446181e7115e42143b5903e915f12c4259890702da475a43cc69503ee0c4425c815f2056414c3b5c5af014e09023b2c897050e07e40f681f706be04a484788c28c930b7c499459983ee396a0f4c1e913a624843b5855908422664324840d8af636c20f4c5210a5221e40f4876b081a0a620f4c021003215643b281e88ab31484294840d8842162a0f4c9130e3a227c43c873103ee07a4461840d048216bc14389130b9e10841fc841d0bce23dc47e885f0b321f3c836440d83ba0a1c2e780c7014e03743a787f708420fec20e88f711fa166420641e992261c7419288f30d2a02fc0f44223844615620f4c325050e244c2e784f1068a14c429681f703d2090448386ad0b5e13ac20e92a70b2218e438b48798f120b2445788d511f623a49b488ef1236244c38e889f10f2108447b48798926468443c48fb83f207dc187831311e60d7c46148d58f6623a41899143118522be46a8079084201cc45748d58f120a1c010801900f623543d982df11ca23ec4ad8949120b07849cd48fb850e07d41899143119607f46cd48e583f207dc453830f062622b41af889a91ab008400c807b271a235445c88bd0af236c246ad38d0042006403d87310f1214c40fc80290a4207d40f088d505c618dc89988e527623e7c08e48e592b60d2c38e857923ce253246ac1f526d2235447284d525fe4f140c584010d8d239614381f511b6237c47288ca91ab0a1c0fc81f503ee0c9447d88d5120a25bc0fe8db905ce36da482c2870af24e6c4b948d583f207dc46a48fb850e07d44c1898712c223962bc928a910722d448580731396238c47289550f66271c48588b5004200644e0871d00f607849c6888291cb07e40fb830f062625fc1af88d6910707d472882c9050e07e42bc88831b7e26a40fe913312d5238e45a88e30042006403d8da291c701cc48548e18a4214a414c8dcb05be162246ed31d1d09236610a8e4c91a714a42c448c98af217a214cc1f505323942463c1e500e6147a451c4df26451ece0fc82e10f65221639285cd206642fa439cf3902390cf62b885e885db0dcc20142ab8c660cf2154c2ed05520aac7cd47b38c5a0a723b5c02100321d96210807e8d8f07d4337d3011b0d10c6010801900f50cbe13d8e9e864b07e40fb835e850f19bc1438947066a23744958431065e0c9449681f91df6094449388c911b119be49f8287128e237449586330c4e1dac49342878eca23744958431065e0c9449686950cde231c0f38333127e1c7443986c7110a21fc3d987c11146249c128828721f60bbc083893902b613340d448a3886219bc4638333127e1c741978325125a1a5443986c7110a228c0f0876511ba24ac99889430ff212445f4893a90e7)) (q (ReplayFast.packedGroup 6 0x41f424d849d08d907b614384bf079e0f441ad80c703da081c81188d7210a359c4148031009e14d42a988190b723e3c4238697012210a42504207850e12fc0f284b50936127415690bf040e3d2c417923e855b0d6c0f28287018e1c9427485cf03d20c2c1a282ad238a48fc28f85351052422c018804f1f721f0441d879b04460932156c37b0e4a13a414385cf068a07e40fa83870bd23dbc42f88550c7211ac8a78fb9023e0ab412643878a6a154c1d480191e76211c42788490fbe1d2c39b91610b0200042418386897f0f440f280c70e4a173c7e291310f463ee4418875710aa462c06f91530bd200c429a885088db0dec14385cf068a07e40fa91830bce164442f863908d6453c08f82ad855a0b1c23e8964840f079414380c70e4a13a42e78345217e42a43a790af08da3ee441d8019049a0ab410340578ab2008401386411112148414387250b9e12fc3d1885f1f8a454c2f4853500ad190632081e8897f0a1c0f484bf0c830cd44d244bf83ca031c3ab80dd01be1c944188505265a13a41a288891f8202341d5864108da07040c084bf10423dac864916b0c91190606385cf0c8221547dc8fc5049a45ac7b18f968c83173c8a985e921923d8c8ad4559804e07a419a88be8a5b10cc23c4057a2d63dac7af40278a42009c2ac889b120e20743b788ac804f148401081e50e4a0a1c02b80c70b9e179c42f875701be21547dc87cf207e12e40f4830b20ca41f4013852c80af015c14381e50e4a423c84581e906360cb4474863b8ede23ca02bc2870b9e031c392852d1172416c14380c70b9e079445c87a3049a3f142d885b30e4a13a402b87fd0eb2037c06e8219009a225c4674057850e031c2e788b90f4609347e285b10b661c94274834503da22247e0835b0126015c31d8219075a233c85f90850e9e12cc35a883b212e190c32082068c770a1c3d18fc51112024c1ad8fc1018e173c12685550b6216cc0f2872509d20d140f6851f11ae0ea425986b5003245ac84b883f0fda18ec42148cf8f8e07a41858287068a07b401882190f36458434a8747107e024411148b98b62079441887570f9e44e406f80dd006222240468f768a5b07a419988ce8a4300647ef890a804f4284836909d10c20eac8b587ed0fc212147cb40218042156446d402180422704013890113a5009e0f4832d0636256c3b789828043009c01080d30ab24a9c4d089010a42274c45c88db03ba13bc14380c709e20d142988029004e14b44ad81eb0e62241c4c1869502be4b1c4dc81790d5a075c38b811f0c72070401587c70e361ecc4e7934112dd241e18d81e892030cd40f448fd83a60754035406780ce466247dc5850b0614ca47bc72520a923be39591ce91cb07ec7f785630081134e3e287b924590cde0f3872b066e134a471c0d10059238626f86ea817302e405a885691bf05840ef90c491af079480948d588ee43d4329826891a71a7c37248d1898614240e2910e919b078403a903b14691f9e19f81ac840f1f9c10345658aca4b521dbc72303c601e41db401b80364eaa465c01b257122f600d936e916b006c9b143e580360f92459c01b26c105d600d81749163006c9c248af803642ca455c01b2655229e00d9336913f006c8374899803642ea2ecc01b0bb1220e00d919c8d37006c34d487b80363d1a42bc01b1e9100b600d802c8a67006c29947f989c20c9a3d9c30f21f501fe693834a803307a41a387b300fe07d472282db004207d400c88bd00f601cc6cd47b383f207d449987f903d20cb43d9481d83d20cb445347f980fe07d4722407f80fe148619681e880ff07a41a3828703fa07a429088ab00fe085c1998335119625bc4bb85cf1fbe25ac14cc4b9238d01fe290828703fa22ac44c894903d208ec3fc81ff03f200840f681f503ee006414c8e5100fe15644658e8b1cb2399c6f7808b01560dcc73f83710e6a1f4c12a87328ab30ccc0f442998ab215c414381fd03d225ac199831b066a232c14c876f12ed14860fc81f50032008403d8e510a4224cc46947f9847207a23d9c2d105ae2522394d2e31b391b8610b8e648863147421846cd80720daa363c1e3215910fe0f188568553192c154417182e210fa2eac4c925011666275881c8a530d0c90c44c59a921182218c5251e590cf60f990a686470cfc79e42eb86464822174c313245d0aa629292748323076c0c841678e3e1b32088c1670221090e16c921c83d3090c0f481e70e563cf214cc28712fe22b447989831eda2582122c7290989090e0f48bcf03f207dc0f48d99050e0d140fa843104860a64122897f11ae242c45a82e905ce077418681fd018e255468887b32146271a122c245116213a414c8243086207e40fb81e91b320a1c1a2898311b622e417482e7061a031c4ad87b32146273a122c24303f207dc0f48d99050e173c1228241014e0aa484288ad1136227c18691cb0af2229c3d988bc855307dc14c824303f207a46cc828709624aec375869f0dc218cc31385d5061a226c461874511bd0a6614c824303f207dc0f48d9912fe235c4b5830d05d6255214cc24303f207dc0f48d9905320aa44c1896f061a256c175c2dd0b310aa639282991162090c21881f903ee07a46cc82870552258445588ef0ff2422c3d9932d092225ca154c1f9004207d400c9133067a01ec9c682a9115a227c1868e5105ba) (ReplayFast.packedGroup 6 0x13cc5e082cd17de12145f6470f99fe05240a6808318f51a5e1fd84588c9333cc1d18cee847f158c2c58543047d163601f811c847f12c428e85450d2d073e7ed8cfe8393158c2c541a7908630f2040c1c919de069c67f864919560de41b980811af507260e481cf034e07ec25883670d2e17b46878cc319fe14fc1d183690fb2219c30e86c1047e33aa0e7c1a703f61c3c38481cf100e184c47280410fe619fc67783730b19201e0e784b119de192422d84250d69192667f81a703f6330c1b9844b19aa33ec63f84650756202a0e7c367039e0724687823f23aa338413c8cea847f069c0fd83670962072434b8cc319fe0e8c687853f06d21f6443385ed0c92341c42e866518ee08fc6854649834e07ec1b384b10d2e14746618cff0746343c29f83690fb2219c2f68d970cba31dc11d8d0a83ab331c8d741c9834e07ec0e441cf834e07ec258845703931ebc02041a9830e40620d3ccd9035220746948cf3034e12c40e481cf19fe192467783a3100e341c29c83690fa61f7c3718cfb089a225c31391d903a9225e6948cf3074614e41b487d30fbe3e5c2788fd88c9306a440e8d2919e6069c2248cfb08ca202c1d48d0707d219fc3248cf6901713d42798c2707d2202a40ec1a718fe33fc40e8cef08aa22060a38caa903b33fc63f8cd90352069c27884f5103a341c33f8fda903b331c40e91c3191121be33f858e904f13d427b915c900f069c33f81a90b1d192627884f509e6119424c8649091a314a3e8cccb09ea13dc69e8d33076a4114641412b825630d20d4c347035107be007886e8353069c0d4865d03de341c6638cd906e60e846778cff0a720da43e987d50fbe1cdc2c0881d0fa232ac226803f19f61b8c03d805f19e51f461b984b1020e1f4422c91d51ac11f461b983a10fa2475440341a9868e209c0f78d07034e1c3c86391810352041c226800f19ae22042798ceb1932342c66786c310162d32440c4f109ea13cc6758cff1932342c62c8ccf0d8615e44058c6a8353341c25884f10392073c2798cab035222046b28897113612cc56f857915c1226e574857915cd225e56d857915b9220625884f109e635945438a81108f12cc53f482783de341c1b983a1034e09bc14b828b1956201e2588cef19c2359429c8369007635aa3e8c373074212c46558cef19f63594075877f807625c408741ef86e60e840d384b109ea13cc0f7874101c632ac677803b0fa21f743b0877f04de0a546b2810e8eff0d1c1b981a70cfe12c40f7854323a23f2a0f7c77f047a07ba3bfc1a7089a0dcc1d08cd91a1633bc67d8cff0a7a0da43e987df0eb31b8c4038cf28dc711947cb455b817e49fa0f7c1a7089a0dcc1d083bf03de33646858cf319de326467d8cff1fa2119465f41ef834e0a5c33f85431f5e14942e3863683ab13c4279877b191612d42598aca834f1d64371855b06f6069c0f78541096213c427b8019240e23f411e83ed0846115c34b83a123aa03ec29285ed0b1219740ea81cf046608ec052802d005e343c6778ce119d609e47c347599ee61b8e1fc81ee8d6b13cc27a8759237a33ea2adccf3100e069a167d0c9001a0b3a0f7c6b50e121c3c25886e3034e13d42798d0f19b2342c655853b112e07bc35e8827108e33dc2ad835b0efe1f6c4038cf3110233bc2258cfb101633fc2328c5691030da41d18cfe900f13d427b8561100d211e6878d0b0d7a225c29d884719e60efc8e94847904e07bc423486f8472326235ac1a7020e343c66c8d0b0a7607bc35e882710a21ad467b886f19e6211e1ac884690df12c494191d28d6b343c42881ef1a16156c35a48518be217cc4288cfa8ab713d427b854d0ab633cc403c3bf072d1ad61ad88271a1e14ec3bf8783100e218c437888119f6475435a48278b2a165c67b91df19b911ae2f9846a8c7719742c7445f8c3a144c7c841a79a0e069c1fd845f195618ec6638d0f104e225c6778357046208f466e8feb1a15225e2f685f1197633ea413c6c1047233aa22fccef1a1e12c4083845f109247543ee8ce10ec2209c11c8d64834f12c4387870909e213d40e481cf0e2613cc42e83731a1e32640078187020e069c1fc86e31a161af45718683224e33fa42ec4b11a1e33bc64c800f020e217422f8851a3aa3382427c9ed13ca12cc4f3484d8aee15ec54248498a7247f2423c55b1f1d210e242848f185d207610c8c7e901733dc24c8cfa8f4b049c8a6475999561ad65668d0e8d2f4dec230464989ea13cc24c8d188c8300845f1463b8a6e343a2f1c5f10be634e48ea8d228b2302fc0d645598e3e41ea184c2dd10164a6416187030611154e39783092711148600a8f8c8a3f00f486544bfa1ce43d224ec48515a9126e2428c1e88db17cc29d86bf0b2e18744318f670f4e2132235c53f0d7a1cf41b8442984da09a414791ba87a323540998478870f150c33f8d72855b06bc8274021954e12dc5ec4019803207a4010832d11d10a1e3a39160840f193c34341ed82c2178a010c9010032248401081e9083a0ccc18d890b0c76230a02bc7250bd1009e06388d680430a1c0108521004e156402b81e5018e1c9427485cf0ffa1fdc3d2875910aa3f1412680df01ba454c2f480310b2e14d42dc8847109e3d9c3c2874b22be44248b0815f2739015e01080270ab2190429081e5050e1c9427485cf11123f0402b81ed207e))) (q (q (ReplayFast.packedGroup 6 0x1840e9487d8a6e3d4242ec27b24012146350831f0dcd209e04f81d2903b1944928481b8d2a0c449ba481783ce05ac18e81a49017074c4578406900f193c3454067878211f2007c00f00cd1fce00790ca8a3f003c28f4565801e15923cfc00f24c5168600785a08e2f003c91d41b3801e06ca23fc00f08fd1c4e00791908e13003c90d4095801e0252376c00f2675186e00793388c13003c96e45e3801e4d02294c00f23dd13de007860889eb003c88a40ff801e03fa279c00f219913c6007909e89cf003c7d5449b801e3fba232c00f1f7d10260078f74880f003c7b043c3801e1bb20ebc00f0e2d074e00781d6839f003c99d920a8347229c34341a1801e064c7b040e781ce05f408740818a4a181c83382c6808318148d6400f99fe068c90380811a060ffc1e181d308ca020468180411956003c2238ca0808306841e183a303a611942038d070082343c33281ce880f0204681844519f50f0e0d18d4f19e5074e1e181d319ee02041f58d028787010438484f50e2613dc5e5849b0c5a0f3a0e9c0811a0613d4204840707861e7c26f84e109e2178c30d8529211e20a441a87c103be074c27a84e70e2613cc2488c5502c24e745fd82c3049e09742638c128c37124456c45e389223182294d08f106a077c27a84e709e6124462a816105ba4e745fd44f183a613c427a84e70e2613cc62d8c5318ba2b5c349871b02c2076c2948bf90bc60b7416145e383b613d427984f118a6058404084e7049e09746088341217a131c09f925e878710241e181a10746068c02080811a061c2427884f509ce1c4c2f18bbf17a6138426f81e315462f5c0b0908f106a4e745d782df07921a2a2f1c1a30e121c4c31692070d050f0e0d083a30346010438484f50e2613cc6138bd10c5a1fca0d0c3c30341126e27884f509ee126c62341a19a7a06840d1837f8742020a0d0c1a10106068a0eac5250a3a162a0d0c1d50342010438484f109ea1c4c27b837f179a311c2458c4d079f0b84343437f83aa06846a385e3034601040408d030e1213c438984f307920f0468386831a6614dc33289c506fe31941e783eb1a6d0dfe1ac861b10c621a43c1881706fe12520eac1a103461c2438981d50fe70f2434141d583460f240ea449b89ea13dc24e41d58342351c2f1804109ea13dc68385370cca186c432873703aa12740d08d471a0e199427884f522e2068c03680810192235a0d0c1a119dd068e63f8cff029a068a0e7c85125c1068e67f8c7f19ce068c24d81cf0f3e051c65582971a1d1e7e02084f109ea01fa324c1612005068e673849b039e010427884f500fe339c4408289020e21440d180410102340c228864919c233bc01a913f1f0e1f4c33286630ffe360c3cf91588d6714742c446498102340c67d84471955073e32e81cf0cfe068c0208d0f10a2192465592f30d6633ba324c8510346010497083c519dd073e3848713039e1a0a24dc1a30e121c4c24d86490d0618b43f9449b99ce15c40d180410102340c324849b09c2201c1708bc5153e17348e54807808213c41708bc2893713c427a84f70936308a3f9c04109e213d45df84851785068e0408d0307560fdc0d147d18be221f23acc00d27011ad6074877e8ccf174c40d40418fe601020d1c3a10346341c4138c85076234ca1e1c08107ee340a0d1c3a1075e1f420d0c081089e340a020c1a10786068c68380410d6a020468184f509ee33ec3338cff089e33bc01d83af0a720dbc3e987df0dc6478c67943c398fe33fc0d081cf8102340c2298880834706840e781a304de02046818ce109be0e1a0d0cd0f19d6068c13780811a060a0c6708cab01f20f0c0078c99034249fa1e1c80b19de0a0c65581a319c2073c67f83c30fa61f7c4038cd90ac60ad47f88758878714fc0d18ce104de020468184f7227e31fc01f83c30d7633cc0d083a3193200e41b7480799fe201c4058cef09ee1d641e18cf307461b8a3accc7f100e202c67781a319c2073c67f913f0fa61f7c3ac8cd9056a3f9a3accc7f07621d62405c2830d6632aa403ccfb0d6b02046818425088a111c35a41cf839e339a0d1c1a304f209dc3338d0e8347093c0d18d610fe7073c1a38ce6847f0eac38741ef87521c3a0d1cceb19560204681845303de343c0d1844704de33ec67f823919321144677853f00721f54403823f19e51f5600990e28d6702042288d02847f0e8c8188d82839f0b5c359823f0102340c68781cf1986111c67d82c90e1213d43898cff0d0e11943348b428d67199c0a48cfe8ccf02043598d02839f073c67f8149195508fe68782811955073e164871303a607ec16281cf0fe609bc6878ce104fe43dc18d8cea839f35f4040c66719de0dcc11f80810e1213c427a87130d16073a333c667007608fc683853919fe0ebc40e83688ccf08fc68385391f160d9c3ea80410cce21723eac08119ce08fc68385391f161f5439b880a903b020467387d50e6e08fc683800f1932199c405d1b719fd199e0408ce70fb2219c11f8d070082343c333885118ee10046854021804212e42598aa4900f13d427b88068fe709d4687423f99fe08fc3f983c9029a31fa403c561073d1fce0408ce6847f020411f8ce68e1f1194371917522b1192627884f51fb508fe413823f19fe1c3c040871303a60b1438484f109ea3f6c34391490c5a115432484f109ea) (ReplayFast.packedGroup 6 0xb6458d4ccf869612445854ccb8a2e115a032c06520c5331e831801f27252ebe2428bae99871e649159326994712dc52e4ca199420b5c6514bfb86562fea65fd397162d32ee9c5820b21ce083409b933e995f173c83e4bfb97f62cc2655c5610b15328e1668b1291b323646d64ca1975a0b445824c999d2e09fc7694c8b81fa09aa642c72f1e9d320e8a581af26cd31fe44681af01f2116a63dc2bd25ea419c0eb852318461a8436790a48f970c341898c1c8b0f161c3e58314983337a40c28e0e982b30642428c1498d710840414c619d4a39247358ea103de3aaa4a0c941045e4d9a451c3091d990cee12f8178833f0cec4514197807e067c0cb87f298af1a0c37688fa98ab3abc13c8e6a85df4ec41774c2f985e381c0c48de6985f062c0c28e3c97df37c47348e171d1e2fbc74c49cd83962732451c5c71145308e28c901496030d2c16d834b05aa2c02609c26b1fc21c4a608c2d118111cb6396939497f70b645824bf9866606b25f7c1870d69059e59f816714f92fb6514848514492fa65ef848517a90f9e368869f07ce100a5ecd2a501fb040407e81d2947f0d2c51f8b050af22f1251fc57d147d2c6e19582cd163502060408440933f1cac4cf4bd3863645f22d3cfe10c35168e2d185a697970ccc3b54155821a05525e3c6d31549178e2f1821096fb42045be4bbf81f2328a5a1c767116d273e2d485a5124119f64eb84e10b1917ae33e89ce88ff17ac23f4add8b86241a56dc7270dcd2b660e3841895af0be456ad18f04d92b3629092668a37148c28d858a958749ac262497d807225f2555c16b08792a9638587030d052a8e551917c8b0f06142c34aa3a6ce4772359c5250d651cee01c808b0e7529fe0fb810522ca08a4016484d909a2b942be8a82946b47c47fd801a93cb0ff494149e38cb2227a4ebc0171fe5274e248834a93a339ac70c82771d1d273e33b85a1117927360e281a48ee713e43b947a5890a1e9246fc4b511bd11b613c846c916307a445840e7806e039a040c60f010110a630284288d4b00e48f444318a5610c212fc6a504bd254e39089529137077c7ae46a78d4e226a4c3c60513c5214639588508aa70b7c2a9438785160e1a351c60d130d04ce09992a282e31a8c0b847ad8ad6075a2ccc7ad0b31272e01a937880570d1401545e18e421782048c1f1012127263909040938f0cac98a49c5a52a43d24e1c65b245118261888f428b3f167c304489983f222624e0d1bb237926f6115926e8eef076c3bb4985a42e26124dcc15f220d26de13c8e7493670b0c93d887a906712bc2238832913f49ec44f49b1a496499c23d838f244d097e12f8302935f2c5c5a98b0b16a20a1459049ada3263a5a4d5cb0b16a60c4c54049a989122b5a4d3c85708f5234e4698178934b2e140fe8bf2887b027c1164029805210f207fc45901fe1d02011c71f00461412028c4b500a110ee21d81d693470194107493f82da24fa4d0d0e71ca1267e34f81d693371c34374490f9b5a243c767493f929605ac49f49999b46085472349959cfa3a6c10d8da2931f39f472382171d351dee24d820c897f12fc89943098ef60c2456584b5186d262e5998b2d097229e20bac175095126260e580a510f5261e17e810104d9261643d802d03a60404163413b8276074a4c1c2a1222e09b22bfca7916662c141748b2c877b14e41de857e93032d142428b52919f233c6ff497f83fa218223fc47f267e14ca4bec03b1bc925ee32b856e92f314cc495c657125525de10b8e4892eb4bec6d44973871e00b24b8cb2d090a2ca24b7cecf043636b24b6c61b09ee0a824b5c1e113cd25a616d82d513e5259e3918d91226925968f8843d1555258635486a511f5257e1b9845c92b714a47d74957a56a2e824aacb210d2a2d4a4a9c7230e3631ba4a7c53f24863b7a3b9c773097212cc56d494d8e221c1c3434949a74a3e124a3c561267d251608a802c9287229c34149418d56489249fc5a10d5917062e085bb0cb124f630d910a92770b344f9413b803a04ea3bbc10d0eed24e6397881c801f003c1ce491392260d2a49bc065041524d638582f7058524c67468e6704f63852497c3fd17c9084624d821087a306bc1e8443b8876195c299492d97920b345fa492b871a15ba32cc6590caa14ca2d3c5a703ad249e93b86c6924319dc33e81d6923736b476783b31d4d04ee012813a92272f542388bde921713dc79f4907914e1a12480ce0b2526381247ec35906b63c62479c7270dc923a638587030d09239673c82771c4d220e7f0888291b70a0474f48d581f200b2467cded1bd237d46fd81ef1bf1230e9d7834a917f22d4253474b8ffe32ba2c3c0370ebe1d2c81644db89b60b142af85869173205424a48b38c9e49ca456c8bd03450bd617a82f90481223627b82689073122462e43e78b4e0f9a419c8b509590bfe17f822c8a2f224482b91bc859f14ec2ca835b093217c441c85170fde2014167480982ea0f8c052432f9bde3a1c0c38e14861312e42598ac282e705cc0b7c16f00590bc696c908e85df0cbc70b425d9166499a12cc25d06320c22028c69903be124498d8829103220cc1ad8161094220ac7da87c1105a1ee41a087231a3e357417882ef2366441c046810b02120cf48ac888d101201443d6912b04b1226e2199290912f10cc264914a91030bcc448406580ca)) (q (ReplayFast.packedGroup 6 0x15943868ae301020f2c873834f0742171c11d81e9046608f42d7845708c203ec37683ed003615341c68441092e46ec60e826f05121dfc6df4c1d8a2e370c68189b71b8a307497e83690fa61f747b5874d18c2323a6e2ce9b1d1e3a7c6d186651911159604083cb07fa15926e1cd7d13c915961a78dc10aca08ec0f48dc51b86115a571c3fd15c5371e15b82fc95c7020411d83cb069e0e842e381e9046608f45718dc50e1a1ad649e826f05160a5c35a4dc58aca37042ff801a95c702041e590e7121e08ec2e381e9047a115c23080fb1b8a182c00d838d08821dac33792ed25fe062c4c286c115d212445714dc5869e08ec0f485651b82370e303801a9b83168495081d69b7f3a5c976924a912327044484dbb83d206b479c8f35022e44ec104880a9b734bb44c540ef81de3a5a4bdc39112f536de2e785cd15e52eb65af8bc514422eb41ec8b0482e305c41324c5598aa3a3a655ce771c8608646cf4beb8a8232aa55acab518120c445f54da9814a215a035c3bf00d5362e7698dad1bf6398429f808b139530be2948fa28c1b183487442fd83a60bf4645487b90f60b1a1d9cd851b1630bc1d98e3f030a38326c9d30f25fd362e6e88f1507663c92573d12916ad27b6360818b15ce2a6c54389ed15d21d1455b4d7180e628c263dc7051ae125762bc8fa892b305b4254452787da149a2f0c5790bc1199e5ef8aa912ba2f9c5de89590ccd2fbe49f81aa936f26dc74c46a3841a24dc351849a93cb2c3458589f115d6173c9e149859b6a3b7410c8e54919f36d413c8d9e91970d149b9433b9c4a0a0c76e408198d602020f7ce4b1cde3b1475881ef1d7d03be7638e611d8203bc739408181020cec16e823b03d208f44eb8521069a0d3c16f8c7b0eb200fc2c68fff08a621ec7f1805923b644ec4c287110caa232c49e47598a8e171c1fe8fca86ff3a4c8bc8e5a832f305455d408186760b7411d81e90106275c290834d078243d46c9803f0b1a13cc43d819702da020422b433b86fe233c119823b047a0cec145829704de0ff435ac3ed0b0f2fbc6ae86b51be6397470c8e6b05ce161a35ac97d0eb2379435a8dec86770d3446782e1223614844eb808304de08ec0f48233047a171c96583fd07da279422b803f05123ffc279805b146a0cec24b91bb0efe3a7c74b8e9b1cd237c49838e8e8eff1dfc60ecea71d5e39747558e6b1d521b04173866518391dfe97e83690fa61f743ec8f6b0e9a219c3bf8c8f18c23b5476c91671ce9323e6fb916b1bd5318601c818b1ac91dfe760916b1cc10cee19d84408b0f06142c3475986d61f743a68c61030a1d643bf4c619c2247fc71148fd9b6e27441b587dd0e9a23f46f88d611b5123f66db89d106d61f743a68c8f04ee362c0c48e74919f08ec11e808305c6275c1a6834f22aa0f041e488fd0b1a05ec0cb8fe321ee08ec0f48233047a17142df83ed128611346308d990072233a630cc611d4d36a68b080b1011a3ba26ccc36b0fa61f747b5874d1aca37dc6fc8dfd27aa37aa6b2d1610162023472f473b9bf639847538ecd1ce63b0439d8ec691fb020c1e483c122aa0b8c4eb806d047607a4119823d1b26189c4c385eb0dea0ff41f6870d035a0c0c47e890517de3576617897d06d61f743a68d5d191f38746478de4920b29cc5548a89153a24144ee48fd935a36dc6d4846311fa36dc6cc8db704ee27446b28e429b6f25f44e84da99b5223f647e8e171d1e39a47498e911be2391c1b581f301d202348254da9982a36646c5c27713a237b46c58e569b33274470e8de506d61f5c3a48c8f991e388a55dcae3061e2aea60ac313061a30526c9c9e50105364622e81af05dd36365b68a2f17ce2f8c7b68bb69b17435c8b049b7936e3b626bece971da609e47394d7b97c62a9c1888bba9ae31c2c388843a9ad703f41344d6586d61f4c3ee87df0e9a3e5c6fa8eb1191e3ada6b0ce991c2e061c6f84d5d830a06246fe4d4798062e848688fa68b6f351c2db421b84363b52257c8b5095d3386670828104ea38ba670ce3b04e63bea278c4f11a3e33826a7c69b0dc9209e04e882699c313c4670439d81f21c4a007c39d001e00740bc49019202353c6c983af1b19353e1d883b51c11034e00f80d301f90b3658b82cd161533be3268cee9a9301d40f290090d8d1ab67858f0d0d823c221c9c2fb0d59034609b80d10725351e425836e931307444c44d3d950a0b5453a4d3984f20a0c7164d378e1615ba699c0351b41211e25c88469a57188c31785329a5339449728e849a4f36d413a8d9e9a4708ac95e4d1f845614ca68ccb0b162229cc3f48b0296370a748c482a296032c6c5804d1193522b12687c3f717c91ab62d486ac9a17126c4d143999d720e6226bc4d70dd5326664c8e849177115445d4d07871e01aa681cb070696120c5854cff8ac2003a3f5c7eb22f133ee2e9889a99ef14a429948d991b23a122b4c65905890e668758397073215a416249f9940227fc4fc8cf3a49e4eea12bc0e904ad33be327839c97e70b4416d8bf299d725bc7424ce796260b545984ce19fae14ca4b8c971091e122459f432588ee0c9423c42c18cb20b0266ec5430b11336647d85a50b52102266bc0fd04d9335603981e127a122e63ec86651171187e638848b18b9186630f850f0c31251608d8944837312cc89c88d7105206e440c902e9637) (ReplayFast.packedGroup 6 0x254c1958e84918f10d44bc451780fe3ccc30789c119650296200842107f20fb4941885908ae047479a8f39014a28d403f85171e6520fe46d920d1e65202e4c485688bc3202c41f81e30e46141c39182db0bc227a44638ad090172b8440589ea955b072c0e88da8934319644d049f986e6003a4f2c0bf259522be45781aa802b00546164113822e044c01649c596722d546798b508c1b03e4906860d04c926a605e804693432624161497b96a20b5458b426784d2099c0808fe48cab149432a813492a7333c4f248db92a6255c46d8e1692af09fc13e8e2892a739f474682831c29083e3ea9021041e394249fc9a1079524ae1df84189227220c62c918322e524166708e34920303f4132402f805e4bb2439c38d08ed05a61fc800e814b05a405240fb81f634442428ac0833b2efc5614195833a065427348458a722112404ce971d9a37ec37a871703162022014c96508f600a405b887291fb43dc35d88e383ce1fe2458c10722992026404830f04862ab2451c45710b211023f5c4e117f11b363f586cc9107255c95a8b94855b0ab4133430592c20c12384c6cf0dae1c2242cd2b308c120fe4f38adf19aa2b3a405c1e515a64eec572480984862ada3e5cae1062631c23a5c1e711611d1609c85871efd1c5e3e58ae9061e2af237acabb061a4b0223ac3cb08ae11d480546b5950211c453e447588ea161a338cb5916a212e454246678e4619c2305c28926cd181e0d58fe3087917ae01a803b1b2903de021927f0d7603dc18045e580e62be22eac4e30fcd161e7fd8435003515fe0e681c703490e5620a83ca870f06bc22e42fd9f9e442a007cfdf001d09e615b82b905fa252c0e9425f9666292c6128cd51881065e5dc819715722b2a0cbc313061a30320b3c313070d02066218313159100be4c28279119e390c10c8e7680573a6c74b86651d3d003e040802b074200bc01583a10846003c16f83ed0b7e17141fe823b069e0d342e38081047a4a7c2cf81e9114e24044a186210bd617644bd891b17de0e844b892ff031603ee24789a8805f2fac75a402b801e171c040823b03d208cc11e82c900560d341a782e105be0ff42118bad0b8a16fc1f6840502ce19fc5f5928d08ae118463f841901f6041c6be89b7039a074479a80cf06024c9c0178c5506d61f4c7b5837f032e305427d825f1595059e21183ed0b3e2eb41fe81e9114e16bc16489430c2618842f585e50bb21bd41ca897b11fa105438b844d127e17542c38b2d02ce15fa2eacdb91d31167e873820b2616018420c425f89721e94560402b801e0b84007823b03d20d3c015867f0b3e23ec1fe841b08ae220c376402b801e08ec16f834f069a097c2e3808103d208cc11e85af079617142df83fd07da106c45392a11286169c6e085eb0d1e153449585e517de00ac2ea860716162c1c24289e48c0f19bc48792ff03162fb403989048bab4bb474c8b11161612e4539402b8c26175401545e58f1e06bc22c45d58c2623f422685871356059c4fc873b00de36b20b3c981090a059a2c3c66f25fe062c4ba92df1aca36643a38e6b0e963a92015c65d25da3a646f8924f00563c8c7898c891b9d00ae4c0802b02ce06042428a80805726040b38485024e32fc5a78af9166e191c38e802a870f0c3c53b425f801e0b7c08ac20b1fce4032007c587047a08ec96583ed07fa17141c3808103d2108c2f2800f052e189400d85d9008e07a422c81151fb60e4421b80cf083104562c78e971d9e0454480884d03160eca08acd5d155e2a3456489e114f21d14563400f870e163c2c3834d08460fb41fe85c7010208ec119823d259617140f4846108ae0454007801b0bb2182a007c52504be175421a800f0c0d182e2308457022a046c0678419072a0e4401688090881179616e8587870e171c040823b046608f41fe83ed069a0d3c211858f05c6161c61184570bca3f6c28b8d7d147e3b3a2f2c39121e9161e0f485bf0b8a19641f683fd003617542f285911e723cd408b8f37101601244e18fdb0b0e35cc301873a8b0f163c2c384571386183c7ed8d7d17823b322f2c58f0c1618046e091210bc9182e2c784570c1610d46e086079fb617966ea88a28b0f115c30586071b82369a2b2c1fd14290f962e7883e870f0e842e3823b046608f42b283bf07fa0fb420d83e5202e0e1c13782970b0d0f962e38fa30abe15042b8823b03d208f42d782c908c2041c33392cd02360d3c16e8c2f07ca179492589f91da63b3474b89530d822d4a2f2c49d0d690f961f28ffb24ce3d140e892aa893b31648b9849d0bca4b149ec46b59da63a5c76689ed1bf5127624e8c5922e603249ec85e48ccf115c33382e30d663e8c2af8f7d2722150411d85af138a145c163834d069e074492586b5185d199e230810708ae03ec21285c70d663e8c2af8f7d272215042b883a1010208cc11d823d0b5e0b2417189c50882145c8dd876b058e047c333885900fe238c51448599afa31648b988590bc9199e571807f12263a9c333932d1b152b8e3bf8d7d093a31648b9912d10b32d0c42c4983897229ba088c1111305199e1a585e10ccd254e3bf81e50f4a254c5a085cd1669254e3bf87a520fa2d02471c1e100e64b145ee477f92a61c7c3928c72819f033c471456587fa159235ac2e313ca371c6be45658aca1c341a783a10b8e08cc11d823d0d6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5de0bb86ab25792b0e26880bf17952af64e2911895771c8438e8c429333266473e417583ee452c8be817487330e6487a4ab98c5a24e255bc0df1f2a015a557c62b0b0a1a22556c32d0f1129167ea92f70b590ab601e909284ab09540084171835e0ab4827817087230e449b847738ee64a122d5c4b9194508fe11f8b1d05aa2d6211fc2db1821066e7808eef1b963b9477f823f1df9064e2d58083005209040cd81930a3d16ae22a84530a4216ac1188967045916ae11882330b56100a356c6ad1e0e3c0c35e8f04825b00e4096475d80761d7408747098a8e1c224bbc53d1ec918360b5860d060113de4bb8e7e84f313dc13c49838e161c1424d8982915f27c45858b0d210a2baa446c7050572223205ac33303d2079c08b8113016a22ba4b1c72f05be258a521c4931bbd28d611082408bc73f5497b85e28e9331ec23b44839492290c2418a4489cf15841dd858a80fb017403e41a180524ba2009c7d500b2004c0d0819b09cd02c60458f530e921e548af80b106224dfa4d0c44d08f525ce176841b23ba090236ccd391de238da368c40f07950aae27182aa817311ec0f480b913990aae2e382aa885f499c21789728bab07a44d044e587f6175422a84e48c371b64368861b19ed28964be8f8a93f34b9c7c549eda26e108a4e4ce8726323b52335d2570cd619a476e427984f235aa3e8c1af2296440a1aec35d0fa115660e581e7068e156428f81a48ab3072c0f384f289ff1b0427f41bd8e3e15640de9144938b20bc0dd904c837b06ec0db81bd2221270616f938a86fb03247b8837d0e9d26c6392904713910d861b0872524990d865a7872116a1054e24881e306c2054a297c48f0a5d26961df91b0934322ac47942278b2e089a11bc039046e42524cdc2d722451c1e383899a91a323445408b53167e10cc2f048d191a212e425a8b4508662d32468ca7d150e10cc423439b8ac20efc1cd4509898610cc46885090e16491a305c27b24090a4e149860a9313017c8804983857a08324a9c21924d11e663cc893703964c9a4a7c6bd0c32023c79d494ba5a22b224a1c57b18e524fe37d881e922736c40a38e24872713dc1c981d691a747741804437886e233e383870d0dc9231e2a589428dbf0ec41d78db088eb11d454245bd986a15e461942ff8dbe16f204fc09f129616a417f484d909a29e45648579158d1fd64a78fbc80d307d4034802c87af00443fa83d680ff01fc743484b916a234a133c60504cd202e4678da2901314ec2dc884b1f011eb631388e087e70fcc22c475989920f8c2014659965a196461d47458af2269239ed32f1d351cee6d283b51d551c663d488f28c2f14fc39e46038c062cb229bc5370c2d1ad635a8edb0a763b7235ac5370a6a3b7a32cc57d0af230e230bc6650c2d180e59584b514f117fe2ee92348bc312dc25c8b468b4f260c53345879f3a0ae49b34565946e15944ff443d947610f450c45178e3e141a24ec1e1119510f60fe8a02886f1b9469b8d4e885f009421b89a687a343d41e844298a720da21accbbf11190bf65eb848517c50a6e1ab83591e4d03be077834a843713a427684ef188d00a611d8028841f1cbc7d941cf889212a20b7c301234e05ba09dc20d26163d143d64105845a10f404e813a81df28a42418a24805327e401440a5a3760c040e681ce805300a4119823d041e171c2df85c5014a0064312801b01de0a6c1b983fd07da1164082821b1efa481c4d48517101610a4220421b805208cc11e820f0b8e16fc2e280a50032189400d80ef05360dcc1fe8459020a086c8b28429088232ec2c388c7039610ba10dc029046608f410785c70b7e171405280190c4a006c077829b06e60ff422c8105084a106c1f68789259616bc1d087450882086c49f83c105fa316424e81fb12261c84392871d18e1127632c85690ade072c38684ac85fb3a5c6ae85e08437492c4e289890d6903be965837304de046c148844d0cae01543c485af00320fb420d89a101de220c62c924b22e6127406385710af224fc0369001131e2ad485b939b0e3207641a9420f805200646ba85850b7e26c203fc21b1b5d00a61b989c1014a1d642e389c1014a405c88587c90caa308c1b98b011cfa17fc301823305fa1e242e285bf047a16bc22983ed0836169c38c8351005201fc38b86f50922202203fc019022e3ce4457923100921cec4418c59249645cc06393d922a500a63c4801912a601fc1078325022e00a24e0c5c50b7e00644d8c72f115b229c3458583115901fe03f80ee84ff3a1c74c827f1db126267668e97031637ea36ec8db19663cca2dec5bd0dba2b723f5c0bf0fd525e604f8ad690e7018410546578cae21ca4b3c31d21351dfe27c877e91ab1aa469148b5863e46a20fcc1f911a91bde4d892e484471bdc11142a78e4a0a9a2ccc03b0b31080e13d8202906722d441949658a3a2592493c1dd20d5183e24789268343070c0d045cb891a259a2e4c5c90b961e0a23acb4b096a2d42052c233047a0ff4052837308ae003c14e860f2506046c2e285bf0032106c1f68517237a415c58d880b1efa400423a4517955a161a052c92f07fa0dcc0078457250608cc11e85c70b5e02944bc851727162c047438e7d1d1a27b46f74979993225e2052c92f06e6003c1fe8457250608cc11e85af00323ce43b581170b0e46f40528f3312f3) (ReplayFast.packedGroup 6 0x4d3c64e4235809e2f2c1ed8ca70136343411a8c9f08a2438465243db87f6026a0b1c4ef09da058a11ac44b013720443f28821006a22e411a83ef013508d63f28821102200d445c8bcb102635fa04dcd0d0a7e3e2c3ec88250fa63dac5e584eb09d2026c25d8d630d820f6c69882351a3920866868bcb1a8a1f9469f86d51a6a013c1f78c9a90231f940278bcb1a1a204464d8d451a7e1b541f78d3490231f944088d009027204c1f78d5e902333f45e58d091a1a14fc9a98811104220947b587d9269e0da41d18d0518fa33d49c18cf0813714fc04d48b99a1a14fc0278bcb194e329404dc9f926a5026604d809917b9208e01a803b18f1204e8f2934e8fcb013c5e58d0d07fe0fac6538c9b193a4d3c3f88f6b100a1f4c7c08c9526aa4d62027cd0d009e1f9401c853b1f161f64412935310260fac68048138a76245c67a47e58fca33b41f48cf48fcb34340278ced07ee13bc8d587f1104a4d4c680454f89de13b49194397811a13bc275934717ad013e5e5804f1a8a0fa46b1808d1796013c6a28d0d09de13ac1ea87f1100a20949aa8d6f0896334c5eb84431afd013e0278bcb1a1a14fc01c8d791172245c6c08d630a9e355c9c18397192635bc1d893568a9f2f2c68683a30a9e1f4c3ef8b950106324a1cbc4ef09d64e0c2b0840f19260e5c1d883b988663082027c04f17963422027c3a11a1a13b42748bbf07720f141e38cfd009e1f943328495101e204c3ef882322da4d4c60847e59922112c606404f89de13b460987e5182a013c6aa4c1589da13a4332916d092a4d446a54c1389da13a4402881526aa12543328d6c9823110c6a84c0d9aee051c6684bbf89de13ac274842108362efc6254bef8866086a027c385009e32425eecd1b07b634d2408c4ed09d219941d78495102210a245cc4ed09d222e25ebc4eb09d24d2a48bc91726992f567c9916c91730ebc45c854e979708f4686823b04660ff41fc8c9719da336c6748d010a7e022c0c5812c97830e948b64bbfa43e086a5dcc0390a7a0dba5cac4ef09da013c1d383848d2301d42c3907702a1094e129869121dd1e6e2e780c70b6216cc274908511ae408c01888291f721f047e285a10f36458402691510e8e02441114b43805208ac1204765868a1d9259cc23b03592cc61bd8644955708bc1188aab03492ca603a81e1105a20bc3b38f4b02ae06ec2c349b9861a26e234ec69d0da642922b7ca2d0ade03524d3c66b0695252e4a58dee89ef13dc75549799db6085c729494b9bfe085c6f446cb9bfe4c3474d446797be2f6c5ea8aa916d228ac5f38127068a119a2eec02904810af615e809e8b7b443c219931083ef07dc66c40238cb22ccc59789f703ca1b2c0118b1f0b7a252c7e145bd89662b0c59540238d9619644fb81e516661dfc2de80a700464b9428b402396621964415885310523ee4418869513ee079459784e9066625e44d38fd300460c3c2ee8b0522a218f431f8b2916264e640fd85f715e1269e25884b30ed62caa4bcc695165e197c1f28af08d9727dc5988b2f166619643bf84e9109a262c84788291056214c4a58b1f06821a5418886cb0d92197c2ff494b91f223d418d82a715e116f632c8b33129221345978af1158616f4259908513ed252625c81df211e3edc0c7493f9fc21bb2069cc13004a034a446d1db24b209e2340c8270459161e0f09082873b076c84c4393869a08bc49f839312f2105c2c38f3f083607521c9c681051211941ce86a10725161e15b82b524721c521c9c28901f22234485839d0b0e0e4a49fc28901f222341a6893f056e0d3c359939119660bec17c81d703a6105c2ed493f8d663cfa448d2d70aee24fa24dc64f221d07d62a381f50c0a1f2429986cf0dae126a43ec3dd083121761fb845a90130a0c35f880889cf1514273427184e209f4709484185b2375a1f2c34507c919ae33593a11d0901ae1e4806a8f8b0f1498b416f83d208c405e816e80d3252403447c39296123c8d2435b86b60234844475d8c7e199a278c59709e11ae61e888908c2f31ec4d3459394e601cc4ee4143828604f47cd4203843221f20bec03b06ae17cc0748acb1fa21d7435c86b10fa61f640ed817d0f4e219c42e860b22ae0494843863f0f8a1f1c3e187b90382210415980870b26080a289c6170a26222a173c2e70126089a008c0a900de0042573cae71665023e0478618929f14ec4a74ae39b9e06146c74add83ce069256bc4030836477222fc6bf0a76117a404cacb0a262022569c3ff08c1185e30b854e95a34cf44f04acb8a7618748078fd085770aec49b47198c4e1c624e5c4df12c923262e78b608d370e341e54103a42a20b443a84910e463ca431f867302050b4e7dc87b505a516f62de8b2a8b43173c126421d85a207f410e40e58e42232206ac5330d361684374404b811614f41ab8597030605f4018888b09e20db44e5871d0fa603547b391f70b9e17a442f81c101ca012c9be4ac9878e020a237c52b08dd25e62d285da911b1c444464965863e410a080c10112f10a6e1ad829a92b34b346dd470d9b264bb2153c1e5054d16de1378d908a63331c7f344f18a7a16da267c1e909e10f9e36783e688df14c44b2430583d20c12070c16d099a0064267907f07ba1074620870d12b2038461c871f084a10cc5648a47185610640f2837b08dd2b260e380bb019d)) (q (ReplayFast.packedGroup 6 0x14a443e8f44806b00e401a8d86877317cc13d92e0875336848df8d9486fb049c0f0807506f90e9e0ed82d924910e9610b8e5487474a6c02b408f8d7e023c2da439788ae1bb445143918d0a23a4328877a871b0b744e143898dbe1cea1c2c85d08b90e0e0da8fdc8703213c2d58a63096a29a21b8c833238106de0f2872300e6124416d92db22322c3c37f81bb036e4442130c02504c208b219fc33f09c618140f3872b06a625941458b6b04d5094e7a6932c8003000412942ad80020f920a1c0010285012e000804a82fb00040be42a580021272142c0010bfd08d600088ca843700047cd41f980024e720e0c0010e0106fe000910c836b00048a8418b800243720b1c001107903c6000875a81c700043be409b8002070203ec0010e85014e0008778809f000441d40138db61b4c0eb400f814e0bb2005c8e915b5002613c82ee80071584459915c800333f4001814718fa003c156800119e1000e007800303f208d4001c04f0006113400484210012000465e935f0006106c5f74009801231e41d8801309d613b42748c29001630c2009c00918f20ec427784ed07b6002463c83b1000613bc275841d0771002e21980028013000465e82ad001d000e000800f000632f41568003198a000465e84ed09d2208c63c80090762334400583bf0c761252004c00318f23314004814d1969002602784eb09da15243e987850ffe10b404d80e31962261c15282b5037d00162a185612335000e002800109da13a46828cf119f20efc2b0800918fa00d41d8800b092a053432e8003200a201468487d906e1002e27584ed101e20543ff87d90856143c1b74005800a00260008cf107822622002cc7d075e14e401a836f0fa61ffc0a68003809e13ac2768cf919ca10b404d80e319be47cc20f89868003001467c8001009e11346544001800600040298d04800703c469d80011a860ea48b687e30fde002a000c0f1001e000469d800b0fda1f842a7807d1a2632e40a3818b1901000600783ef002600043f187ef00060e8c6bc934f1ab5000e3ef87d300121f8c3f784ef09d6000c28683d2801347ec6b14001801e0fbc2b884ef09d613b45ca854f036a0e8c1c2838300120004285836f0fa63dac1ea8c870316345204cc7090d9e1022009c23d001d002e007840107de35149a78d34800b003c1fd800b000a34ea005c005001e002c40087e10a9e02640788cb91a26051c0098c8122da00f402e868d1a8503c61fd800e813320043f08005009e115403ec54f1a26004c8b681631a85004e00783a1075601f4640400b800a13bc27584ed2692026c216842b001614441c487e30fde03c410d800f00860eac02784551a4202640098c80843707e400740f1801e03c40fcc3fb197106fe8848cac81e3013c22a8d210f1e107c8f9400589de13ac27681bf074607e4216842b000a03c20fcc4ef09da200440287e10fb20e0c1c2850b1aa506fe0fc87d30fbe06fa0fcc4eb09da086c9a4809b085a10ac002850f06de0e841d3800f009e33246468d2500863e0c009c291002607e210dc8010fc206fe5ca854f178206d60078c8d1a2e35dc0c5c3c900f903c6005850f231a0e12007c00f07d62f94078400f992e062c007853f1951062e26a80f189d613a4078818b18621bf40da81bf0de6086a0c5c4eb09d20e34078c4c9050a0e0421183dd01e21bf40da81bf0de613a41cb839103162b144f38adf17c22a021cbc44906ce0f749bb4391801e325c6968e17072e34ba1c0c0f107420e9401483808317003c0c58c96850b11242d78367050a100a0c5c185031633321c0c00f0702325a142c3dd05090e0666981871afd0a16007844906ce2fbc22c40f1801e03c41fe8b3881e31384078841b08920d9c37e84eb036a06fc37984e908060f74618821b98c629745f08b4681e303c427584e909de312c10d800f08920d9c1f5843308b103c627584e909de312c0b6821b09a24db2007c28501e211241b3804f08a6113425384a90e06070c45d800f1f650a1614280f1009e13ac27483e31176318c02784eb09d2297422684ed18a63dfc5fe8c3109de312c4da838118ca18841c8801a87c713ac2748285071b13bc20d8c4a850b013c2298be481e303c4083804f0c2613ac0da86f309d211342de8f7f17ca0a14207937108ee11e438581cb09562ff4632925b0836124c618428581e20fb4027844d0b7a2f947bf84ef09d613a45fb8c4b133a452c3538c0f071a0a143a4438d809e150c25e428589d213bc078804f089a16f45f284eb1896452c60783e30d4e26747bf8bf70a120e3c1c68945117a34ac142450981e22f9421144bb8a121c1425d45bd97ca13ac27684e904360f7462944bd809e13bc27486350c5618bc142cbcd189a0a14627441f809e13bc27584ed09d2114c226914b1efe314c622841f184d112664b8ced009e115422783e9089216f427584e91abe330425e8d588b7b4d343f8880519520e5c9a48d688a7f34041cb8cf489771c0c2de43db883a307a1d2c4ef09d20e94210841b159d0e9627784e9157e1074562416389de13b40b183851902012401f868c846b33b422a804e81e3114c027409b8bfa03c48cb4053874a2f54029404f809e0f6c5e58ca70136343411a8c9f0886329436a83e9193908d668684eb009e0f6c11a8c951ef6200c3f7804f17960f6c653809b07d2) (ReplayFast.packedGroup 6 0xb1e0a38da2852b19fc80b886f06e60d1c0f482950cfe05a42a184df0c461cac3838a2d0eaa259406a899f256215842b182e3058e43d40e281d1026203fc00a927f08360f9a14ac77d052a19fc27190168efb0d1c33f85430b12079c14a867f05c60c645b591db017e256214ac297052a02fc93e4033806638623bdc5cf0e4217a23bcc2dd1fcd169616e85a48ecb031c4188757265a053406f44d384a2134c3d9475b818e43023a4c1250565199e31f82d50ccd1d0e4b2831f02d23fa2307c1e50d8e2714307473b83c6123c96d4739868e09020d3c1a7108620e2393c2b50d45155e54f8a89155227742ab8aa68e3327644ff84b914091c2651588f30e3227c438487268e3323cc00c88ab13e21c64393cbcf14511c665108a2b087e281a384c01911d224e41648a1d024a484c3d48a208dbf0b243c48c850e5e0d4c0ec864d0e3a1b7c38084b90e06408c84582d116b51c0e1688a1c8e030b445d946df85a22a72326c2d11769178601488f30baa23a21adc9f1160e29cc4738b11161217841ad8b0a85ff0c4c438409983b6078c4b5400b8e4e002c97492eb0c9a0264343400b803208ec17f800a8db7171c27186271f490ca61948fec8daf08646ca45d38bb2149a2e6c72f0dad16ae39781a28a9300f456644f5819217341ed439d87de106218cc1e70b5503663808b4f09ea04a42488701169e03645ab8549113620b443a876709ea04a438f891512224b245868cfb1646096418c8b190c7e225416a87b707391526541854906722c322a4c1e70a921fe4591454989ea04a406c8b570c2a1c045a784911402079434a830f21e612cc5618b4889eb03645ab8701169e152454184e1158602fc99881e70666259c79c8f3516922c347d68b2309ea12cc58c830f1de9152606c8b570e022d3c25c908f10563ed436d85490ede2c8c18d83651692132474c454981b22d5c3808b4f211e20bc7a5872f1402079448a891100322c342e9832d05c22c8c1a98afb0386031c46a80df0b7a152236dc0d916ae1c045a7908f105e3d2c38f8a0106262c341e786db15f62d040bf87648db728049e98afa81b303640aac5c7066a1eb206cc19f161a03641918a830e022d3c094849106c2431c36d869f16462d2425a86de81b3137c3808b4f025212441b08a01165e1524911882d0ece067c58689c701b205548a280a71506041c3f347018e0212c45f2470189aa31ac6d784210a91184632586108dff292c61e8c41036e2cca071c0df1e96038a131c52b04c608b20cac03f00f606543ea46fda32a44040ca858c8de72edc5d98a9d10362eaa376d01b0fba1d340c29381001a406236ec26f0db91b7e0f185031f6e26e236dc4df0052259236cc3471be10f3e327862d0e5e0f3a1cec2d5073916ae05f8fe284e724c42d582728c7718ec48246d7914e1a2a240c2d90251109e1a3887886fb17dc86a824a86b7077c38f8505105220644498427105e3d2c4158853105a1d9c0b08693218a120483a812706fa161c03a80ab018a05441ad81852209058e43a81628dab250c62146d388460fec1e543e587ca3a7a354c22f05451a363ab82ac89eb13d44804685926e05ac09d45078142234a244c30d0a0d07b618981ec836f15e40db437d89120df2338c72112b9194e09b8d068577072c15d463b92ae1b62315c1e90e3111be329846e8a1f25f4287422b8d5208aa19fc5c7067d10de0f484368c371cac42542858bbe0a120dcc1e5037117fe4bc8e8a8bfb150c30d45bd955e22b22dac26f107d0e261c4891a8b5709d41408e12874b3a341d28edc8b53385471282171c1d09ce7148e7b04e624c22d2ccd7054111d60e281d1191504a60188fdf16a100c601884f9025219c45ac8a8508ea2c945aa8a030d2a057c188905320561dbc05385af06961fa41968a3488eb2bf401884f9025219c448e89190636280c2888b548253280c23a83290d422d5448e891915fa04a481184b1257511d65928031150a057c27c836116aa0cd4501819f218e137c1a5869f061a2d2c23a864920a6041c0538d608a9f1a7c26588ee89b312cc26c403182f6247448c832316b21c7c5aa833314062bf40f28345018e173c5618b4b096644e484288d723924f3c4148129006214d43cd8fb910322c947e285a102ca49b404580b1009a01f4076873886730ce44f2432383ce1cac1914549940201d4597447988f24d0c582453f86724b3229cc5c714a512be29185a3095d1446094902288cb09042ee9004877716942d4846483ef18840fb422b84560c0a001c3bb000500d601a8da5006237ca287cdf3006e3862286c651113d102631085d9081101a6875806924cd142e7ed8e848a13123c59492228a0f057c87c44ef9c2e39f41398e6889db108c1ef8418810302041a544eb81c61e8412544e99ca24b921eac6cf07a9134611685dc897b0a9c996400b8c4e002a25dc0530ff912ae0a38da08097012c35244a984de0b8a019c03b0065129e26184ba890f078c24387230a0e20b440692410ece18f481383ad103d12767a2852888f301e49a242f783ae0bdc389400984de002446d407fa5fe42c403f4449a1ce4bfa216c77f0a0d10ae56c8422883f31749df8c7087cb3a6435e8e9c827724dc0b6813a87c711ec23b813713490f6e0f28ab687ab1b5c0eb40138026308a159c1fd0bee1bec15943d38ac2))) (q (q (ReplayFast.packedGroup 6 0x23ec9b8861112c20412089c9631016044c3848a2f13e228ac50e8a070e3a173c10e87930bd1044e258810709c2135400a822d0336044c5ad8bb506ea2eca0cdc0d916162bac47588e70a21044e0f08125029e1d8c3b38fb90f6a20b41598b6716d223dc54440d181a2068c1708005008a21642ad81690dd619e439784030b46044c0f3831910f206ac24e80a10836162a089c72f034619e402282e1000a21642ad81690806168c16f8457035e481c0f487d5002a0e6c0898c5711f610e4208411397ca05a43758107084609d40cd40d183460b84002804510b2156c16f8457035e2f940b486eb240e041c0f485190a3a161421182751146330c0688403081e0f7c089819b833626dc75a830884eb05a443c83dd24fe100a0d1c005008a1cbc3c48353040e070c0d1858508461eec4a6905f072d087e03c80d883471cbc1a981c3000a01140f482070f76253434381a308ae0e5c294864b07c20dc20cdc4791b5e190418483810ee61c9430740fba5b61bec2e7847315e9029674b899912e1011627380a5008a481c3978545078a0fec1fc83e90f8a162c1208bf90a52001437580fb0f1210ac1a940fb800a146c16f82e117ca108c20c81d11e824c9c82c82fb05de11e45d68d8506b603ec2ab40a5808a029433f8443070905d66d18d95050636d20b7c0731615011622880a507f6011209bc34d0f3d0296397854503d200140d183c50a3501165f28045240e15c40b4867f05be0b84375824108960eec1c9834d0c0e139c7f384070faa4dc40e68f4102ea0c140b78d7d08ce11e409b80a51b7a2db40fe8bb682df1bac07d81a7026e0c4c1f2413788f200846d7413581b2029657589f1238a2c2a051ce7304ea3b4a02bc07301b1001600c92070a86015c6cb806b0b1e4e441e2816f0146001416089e3043e26a2002c0570b1e106c0b7806b026a1e2401492070a86365c2b880051d0a08fc46c8e9701b236dc768897b0d860e8a002c01900ae4e442c783c50a8616242af816f0146106c002806b026a15c43c491731106031c9258c590b9e02948614005a40e015c002854307c6097422689a8814701ac0b781350f12015c2a185890b1e0f140148571016e1d6405182410442107c56b40a380ae05bc80b8135016e163c13783c500520e841208e97014622ec09b416f80ae150c2c4855f0b1e0f14014939121be00646cb806b0e560cd42fe899f0a523fa43c481d9038a251c2b4816f016e2b5c120416f80ae163c1e292070a86365c035857108360f9c053816f1d0a236406c839f12f505be62c888322e6492c2e780c7014a037209ac057065a405a098c9ed03d6108a02bc057033601ac0b78789026204d416882d7234504d603587890c5a0b3202bc06b0cea45242b8854300d613740b787890cf60d4c0ec81c700ae020c946858b0ac207144a38135033604c431683da826b03644b8872525b636dc2e7841914e227bc57883ef00ea2b8c3074057833619ec035816f06a6071c0e181d90f12137400c81310cea184c2b881350c5a16f42d190cf03ee0f6c06c8057029a0f4a1edc2d105ae1b7c5db40579b6e015c8e4885f0e321d9427a8af287a70e7c16882d70de50e7e6db92da86eb173c06383da83ef175c495419b8c5a01ac742867b02de0d4c0e2878909ba19d42a1819b0106162c6d0894708f203ec8a4806b1d0a069c1898e7c833701ac742867b02de0d4c0e281c30f12137400c81311fce19d42a185710b0600a40fb86270b7a433c8b183751c2a408422684530faa09046d084af08f6029c20d839f0336073c74384fb07021dcc3d28073110a2cd21bac06b1d0a051c1e48da086d709dc73342f797d22fb48e38d671191073e37a8d7a82df0c6c1a4823b04720cd433d8543039e05bc196823b047201ac26e801902623f9c33a867b0ae216f42d1842105da0efc1e4841b0962111423b809905ee03641668db723910bde46c82d705a22ebc380416f847608e400c82f70cf619d403585831d0a05bc1e483018956385217bc335047208ec18d83490cf6150c0e7d28d0b16127426489ed07a60f740e681cf080504d633a806b229104c603586750262160c09a927b0c0a23ec316867500d604d4302867b05ee0b140e281d106a60c6c64542f78cea19ec035853106360d4c0e190ce826319d4035854303920b1409881c5126619ec946862d05ee0d4a14ac3751351087e1488d7282df22f42d188ba814b1d3c3ab8fb910be039402b8d4680d70a5414b826f00d621bc1a3816906e602941d08e9707fe04de7688ea71bf6388429e86ec814b19fc2a18589043e21bc1b9834f12b60a5486f8297051601ac1d0834702d2116405284a505da481c1188e971d9a3a9c2f5836b0fae3b443ca8f6912ed02961b9834d02d212740528ffb039604dc180816f15ad02961b98459014a08c456b421f8c660a52035c86f0cfe33741a38295272210843d7821f051605a42b8850706021ce40e581cd00d605ba283d3670836141c319837304620884201841f8962111432b924b22e6316444185cf1f8a471c7dc841f10aa3d5a312ca69092229ba10fc67f27220a544378421052e0d1c0f4867f02d20b242a1857106e6189431985330f0a492c8b98073069e14a424e84c908b2129417680a701b6087c3a94785868e07a42a186250a6615842af8633223a0d3c24e477d9c2e) (ReplayFast.packedGroup 6 0x3aec7298ec90e1e39e2042cabd2429015e37f8c4280a307ac563808518160144620831100ad014602880f0810b2e0c0288bc504b22fc4070824718820d140428c3303d62b1c0b08fdf1872077c52380c7024a01f43b680ed093d091e319885080a307ac56380e100a2091c0e18057062631044b282332279091e02881eb158e03843a18c410626015e12380851fbe07ac98f80e100ae291a028c247010a3f7c0f58ac7187230cc605830d0562093c1288bf10aa630fc1b18050856302147ef81eb158e302c1868c3318723e843e3877506c9091e0f58ac71fbe30e419a831b065a3104605876f178907ae0f380e11fbe30e40428c3306661fac19381191816291c5e28323188212cc18780578106015c6e840f1833e2f12076cfdf187202146199221090a07b461583cf178903867ef8c39148e07940428c3309be3104349871f1322264c211913909c21014414882f106a2b1c7dc88191e96058446f93b9112621b45c18345018e091c02980dd01be092c02680ed015202ac2e883d6810b021426181eb14c203c2042c423099202146208c391322264c0709059158e4ee46054085866a153c5e28337158e1cac34f84cb0eaa1fec3738169187e3fa40e18085021a0b642268e14841f00a404181fb21ce07a6014816901b216bc0f483f90b8a171c2df8da70b9a2bc44fb8abb230500c60b48e510b8e0ff401480d902d216bc3c4803115e227dc59685cf279e14fc4c5403182d21e24158820f00620b3c57c403183ca00c2107c1690f1203642d786f10df61be42e78af915fe0b1c107812904ea12342e584ff1d350b1e0f38a7120560b1c83a42b181b227bc2e782b0859f031c06c85cf02d216bc466858702521d5c314885f16a61c748a942c7830a098a018c0d902d24b5c01842b181b216bc4ff87250bce217c41886c6806335d4018427b85ba24da122c1250c86013c2fd82b0843b17d42fc804e84072fcc673400380060fe474e40039d2e2b246d182451d2a080c1d583b507f63a4474d8df1270e0fa41fb865d00063a4c74c840523561fc4002886704f63a7a101c20308aa385c74b8ac9058d080e1228e9506e616bc0f48e9f07ee3a6437586bd132e080c2a283e91d260b3c24c854d117e30da101ce9f07ee3a6435e82451d2e0dcc22d85af0dd63a542f88ac91b463a6c01585371886218c43286890fbe1cdc96782031d22391c2b6821d20c1091674b8ac91b46112c0a38e16801b00340964235830a2ba20bbc6bf159505b605389be817705b424d90b9038a02ea078d2c703d603c443b8c4081e330cc39880f11f3e2b1a078cc3f165e291c0ee81770eee2f14196936917e22e0c1a1812503fa44ac06380f0813f0aec04f81d282ef07ac398815b02be05846058c3306361aac0bb817f1a16163c597808325d905de0bb823502be302c18d91bb046237c20bbc1eb0e620c2c3c48169165e0914620831306222f1460582e102ee020c4a0858f04621c9c3374235948e07742538c2b024e08d45c1439f868a13aa1b5ca2f145212cc513427189de09c41b58e1487370c4c32443978242048c39f40f18f7203c2003cf59000d0e1e01c89ba85eb0bd40e943858a4a158c8e64371856e2f621adc2750cb10c165dc836d1b110bde2e186308583125c9328847096a2a1a15ad12f0c3d09ee2f88c7684eb15dc2bd812884d71cb43288005228d099618e860c84c701d4307421da162112c8f641f786e60c220ecc4510dd5071e1318d1f04d5069e8b58f5b23e9066e15a834d069e1a8a0bec2b522a9052e1a380448263022c86991f681f72ef45548be712922f7a06dc27b02f9034644490ff204502968b293a304c9011607d872f01b60d4c0e3878903d2075421180450a822fac2e94045808a001405280db01f6020c0688ad304810346354823111b6034207dc0db005203ec2a98fe70e5e0d4c0e18305000a029431d82a10bc216140e38c850f1201140f485710f76253410384610b5612c4098822122fa07dc903814a826316b41fa824081f7001407d813112c64592098c005014a011422e40fb81b600142c285830e5e0d4c0e180a5008a07a44b08307137a117206dc169026209040b482e101f6011400280a508c212c42ea82df0ae2029c2db92bf115e36340cd807303c2036c7a5882f211a2f7c5d983d916cd066e5148a2b140e078c8284131808a001407d81e9077623ec052872f08ba106c49f40fb85c20b7c0528005008a0e1c17080a5000a03ec177808302d211e46da8da31b66044e6cf846d1b3903ee04182e102d20294002804504620bbc068c4791b4636cc6da8da51b0e20246ca40a5800a044c068872f12c6081c1a981c7129a0fac0cd8131083241841bd83fd09be481c0ec87890ae202940d380d912e22c547688ed301f61afc5a941a791b24c140d386bf034736d49818e8c8337034408983fd09be1e24002894d07fe258c39786870c9616d43dd8529240e0d4c0e18207190a12c42b885850836133c1208b1b1fce08840a5cd1911b2363417b86df039e39f2089c0d107fe011400281690fea481c17082c901a2258c22384b10cba07a42b88035069a090411083bb0726044c0cd84791afa31541d8814b00e6036457881e10b9e3f148e48fb9165a215426b8f571665052e1d88a0d13ee291c2e7814b23924d6c6b881fd024a191c961419b877e)) (q (ReplayFast.packedGroup 6 0x45849bf80d72179025611c802d817a137c16c8bcf0032002c35786eb0e0e28b4991862f0c46001407a82e30e5625944cf834d01aa00b413d8095036603f420a80d2812b02dc1ea402d85c60d3400282310032066c87381c5041243d404a802d16d6047422a8da7079601447ed8ecd0c0604ac2bc8f2f1dda3cac2cd8dde823b35047ed89ad08f228fc6ef40f5816e0b649e08bcf00324c8c5168231001607d407a811d21ce1ae434b411d936609c45808da11c2a164c74381891cf903d635d811d0faa03d4161820a83eb00643758613264628b400581a3113e04a492781f516023684180802d060e09c407a83b11d090c1e23c8b0b080e1efc583430181b21f541388e1515d6239c47589f11616051c04842d9979e006447080051892353402f88e109be18bc112c6230e5609ea061c0c701860892163c53d06d200ec82442c5a24225ba00ec01d04590aee97c86bf13090ace4b685a4836706cc16e871284db28bc0398b1082db189c0b6426b9242460207dc06d04d500f601c8dee806308e46d0826906ce0acc1ff8e85046202fc624805b010635344eb852107de006401e9093014e09ac15d81c306a20b14403846f064a019c018870b0e2228b42d683ab0a9618d4226830704da09c41a580fb081e15e474442c59d0a368404183a1003209a41628a4507a50b161b380191d5a492c1b485ff1392263c3eb8ee70f2a25da15dc521010600641a98fe90e0a1cbc03383b1056a17fc4e486c3131d0ace6358da0855309bc3ea42878d7e0ad2135d2071b4109a673f8ac91b4100de0c3803722c1099e34a8f7884bb09bc659806880cb019444f42539c2e40846d141358ea61d3c3dc8fb9056502462e780c7068a079491f82cb195e471409a8829106a01bc0388fb91f8a17dc2cb808b039602440c78286839707e403e9109072e1e320c7c0c702be05741be416d8052002c9948363178d034606883cd02da0bb2007c3cd001d04c62a88836818b12e4811882b10a63ed441487c1106a1c7c1a0917b098e057c0c786950fd202a436485f3067a014c03e80c50261068609381a08017072c3d68169001508f686080d884770a9c28242338bca2852107c32105b107d619a826683d30c7418c41db807e43920e2c1c50575072e014862a802f09bc00b41bd925e0062000c643000106860f08690832f1b3c34e417185162232008c0710021036e29d80da82b3122c8c2411b83b60562034cd271b41015603a81bc8063196c034401b8a860f7a00cc01700aa08cc11e80290b7e171404183c3023600c400d8435246200649394031847600a4041823d002e05c4018811b00aa08cc2b6933f0032108a0b8c0170052020c08d85c50b7e08ec11e823300aa05c42ae8561128e09740e884ec82e300a400d846524620064154405580aa005a09ac25322250156014808302d208ec2df85c50146163c7ed8ceb00a9046e08d82c6814718b4397804506f1015611d823d041d00660e5905d066d005e01480170b1e005c2a0801902d2009628d83e4803f028c7424017803205a4344801704763ccc4d340198476171c1fc816900aa001400f80250e1618047ea801880ab05a4014892f010600142a380170e5e18dc611865516020834694401f82d2005c497823300aa00a404180051e9e0d4c0e18025080a0ff420083ed095a04d46d38413127a075c677864f003e1f543a04135832e0c2478f8eeb1c061b3478a4025925e00a42114017804a04d400b82690a4a0832012c135002e09a429292a502d200940d08688804b24bc09a801704d214940b48029010640142748b011d09005e00b801f026a082a00bc01701f204d40d783f107e5005e1fc823d026a05c407c81690052020c00f8025002e06bc0f481f51ca208ec3a587890b8a16fc2e383fd05820f5c1f383b31a7a142a0fac0290b1e08ec02241e981f205a40148083026a32840e4c3011d0904d6014813502d20724396826b10ee16ec1d181e9038a07d4162426b826a05a40e4872d0f9207a60b483f907da0ff420e8399199507260b4826b0b1d04d620f81690b8a04d40e484db21d6072c0e281d119fe163c4a68526826b107c0b48689026a07ec11d808302d2439c0f4912119d504d60b486890476020c8758e5112e2142c06c812919322fec2bb8134883f151c00285c7272e35ca165c2cb2659083e107803088330d1c6d1400380063a3a16cd27911aa0b62208d215105a21d43dc84910e460b5409292110eba1ec48a641638e3618f424581631081103e5818b1114e625245854053868a031c0294409966601cc52543db85ba082a13dc70707b500ce2f580328033006413d40bb803202ea0e3c019038d101e00c842e87d300642a443e7803217321f2c0190b5501a600c806887c7006446343df803210221edc0190add035600c80d487af006430b4173803205ca1eac01910f50f4e00c85bc819f006406743c3803231ea1ddc01912890ed600c847e8763006437b43ab803210ea1d1c0190b810de600c890684bb006412e401b8032006a1b2c01911790d8e00c88aa866f006442b402d803200b216cc0190a650b3e2668878858f0de44d442c185822d344238b468347394400281a285630f0c2ad427b8a8e442c2ec83d4848f0f440ce41eb869a09ea04fc98305ba0d341a788732616027a078c455253d03b6039808481c3) (ReplayFast.packedGroup 6 0x3145178145144e01fc8c540c581720d2c0758021016a277405d908f00ff20bc42d807f140d02e60758021016a27740ef88a9114a02ec3928155145e12e48478949105a20a44178a1f0f723ee442d831b140e01144f883450b9e3ea481f85350ae616c49cb8a1d0e0609140fe8fa70f020924065879d044d02d64718021014e281c36d81e706661cbc7d6813b059e28744f8836b03fa138405f8e00814f0d2c01080bb01d6281c90a882f10b601fe33889f08043029c010807f018e02ec0758b1104da06dc1ec837505960d2c5db85710e5e0b7c09640a780fe03ac05d8155069606dc05d80eb11d6239c248809080ff008405d80eb16da05541a581b715d5008607580bb00422bac03f81b7069501fe05d80eb004201fc544908f105e3d2c416876709721cbc5758929124a079403990c3196e3dc40dd8b61014e49740a882c905a206140848b5b018a194408e8b5c814f123c20d8b5e80ff1cbc0108aeb01d602ec392833309ba011416482cf00e626342848b6503722d8c5af84b3084a193c99991ed0172195c2ac845300fd008607580bb0e4a031c0108333014e23ac47384e1017e16446a48091090a3ce405a8b0509222c1c1c793270695029e01080eb03ca02ec392908b265a44e44e980bb06663eb416783d91761008605380c70176173c07581e50e4a29cc9928021153e1e8c42f85f71f4e03942f48219042e2a741a582df01cd029e07581e50176173c06383450e4a12e4847803b210a009c9e78829106a422c05580a90b623ee447588e7031e072c2fb4021817603ac41887570f9e408c84793d30962008405380fa821f0d1499691c5105a20a414288751ea903ee00c80fb05da2a7a07dc3cd07ba03ea085cfd5000a1eea076c0ed1e510316811882b1f6a0794062810b01e503b631f8343204620ac429882d10ea1ee43b388290e4a124416a9211275a407c33392370be603a40388575040a1e343c5875f10ce1eac087861d04b60a148bd40bb81d602ec1a580ed145502ee51580bb018e2da205dc0eb02aa2f9c51581e5047a3d2c41785172272423c5f480bb17b504d60928134828b1a7c26592ba817702ec55440ed81b207944e380ec81a3032439280d0827f1b04336412d81d60bf42488807069503ee4ee8aa911122a82075c0eb05922c2c380832b0e5e194407d811d8636011434540fb81d62c2c195815517c61c043288a29025a2a9c08e82c91776073c34a815f01f6031c5b340fb81f6430a096c0eb059213741958b0a823b078451440fb83161d3a075cbdf14522c2c0758b67018e0f648618bb30eae0b7c42f8671069503ae0758da102de28a2075c00d01f603ac0ed86fd190903ee00688c31d0903ae74281c900da00341348bc3075e3a2407d81c881cf00346d040db9b42003404140c388f20c4c56840b18f1e4954485407b8296163a020c57d023900f60e883708077173c14c4037814e05fc2ee8221073d00c616b864c801b01b400680311bdd00360368269007a38540148e8b00760e8429e836f0fae1f4c7b387dd0e9a3a1400680410c26001474480371cb2338c03d808780760e8429e836f0fba1d34036812d015e02240438145027e038a03dce15030a08bc73e40378f2a14f401d85970e6a3e2401b86a5016245fc2dc85df0306030c13340419c2a3a2c0208e59021a1a92020c22f11b50036014803d07423a2c006806d04d2275c0758e851c2a14f401d836f0fa61ffc3ec88671d1a010474188091cfa1f7467181950866036c2cc807b1ccd036e7428e150a7a00ec1b787d30ffe1f644338e8d00823a0c06d8e151d1a202473e807b865a0d9c440807b2551036e70a813f028a3a3401d853d06de1f743b080e70fb2219c3e987a71ece338c1ab829f1cce25445ed8a27077217cc30580db25e2172433186610d2a030c10d41959d063a346718e1506ce13142188439053e399c2cc8bd081d73a1470a8e8d06ce118c26285ed09164b82020cc69091645da006c02900da09a44eb803d1c2a00ec1d08e8b0a7a0dbc3e987ff1d0a00342228e8301d640640c28e7d0082399c6c183c11d01010614791db008201ee17287351cb100360538e151d1614f4743832f001a06a201ece8500da09a401483a1007e09ec29e900100f6017c7228e8106d21f4c3ec87d70fbe219c41287950dc609fc741844d1d1a0b0c01e845f1cfa065414684471cce11ac74342c38472117c73e427f807e01ec02f8521200201b413483671d0a09bc810867d032a05ec0c985391e661ab422b827f035e0f44260850d225d09ee0148e8a84e30b44602425f85a228ea112c33111c1082672086e11cb102862d1841b014104ae0398a6480af006c573857d0da9006e00d8c3d00ae0b245568bc905ae2cca02bc057149601445998209003630f420e812a80af020c2048da0803710240288a4b00360b2c52580c7170d006e02b872f1086193c1e78225059224b4103868b073204e495b8045126a006a112c0831b422ccc0288a4b00ae082616f8bf507b22e1a0fac3dd0845015e27c805683671c948c5882f1e9620a47dc883502c212d40f283450b9e031c2d08fc527a6009c8e3808b0156072a0c4c7250a1104ae12f8c42823b09d406c40078b2a45bc003888a81fb0cd411240f585ca459206bc6bf1d3502f65dc87d70f2a1f743a687d31ece14ec63a838722be)))) (q (q (q (ReplayFast.packedGroup 6 0x2a645618b9c81db053c042857101da2e942c78073036e2e8427a841b171d06de07684210b1d03b67ef8045065a00840c1814b01da020c119821a81db0114196802106360ccc0aa81830296020c10e81b701da086a10ec11d04370b5c6d041b78e3e1dbc0c2c14f16f60b5c284414f810a285c50c8fdf142a078c0aa8a1b030a053c0a5804509ba0c6c4ed80a71415061625c84b313b62b0c509414f810a28647ef8a1503c6061450b87250a0a20b43b381b7090a4e5c5088a09079e04941688021029e046c08387eb13b506de0428a19142e3f7c50a8725036e2844093898d13360b240ddcd75004106de50b8fdf142a1c943978807272e0b249228a08830b01e4506806d010a28647ef8a1503c6055408e818514262b0c076808514323f7c50a84b903060dcc1e584c9089106160428a19030601b450b8fdf142a1c9400c872f030a051c2428a110c9e4ccc1b983cf0d3600841b2839b0b4605444ed4185810a28647ef8a150966060c50b87250e5e140c416880d030a28444039397069a1e64487418586e64e5c1e58b311411060e0a5810a810b021403c8183046601cc2108a0c83071974042807909f2081c0f18183030a12444d8841b141d06160398085830a19740428057040d021620d8085030a06ec0f18491036e26c450741bb942a33545c54085830a285c5cf81e505b602120c2c1850cba10840dd41858cba15f42108184840f2e145068051036e2e020ded3c508a6073a0a2c373037a025426f814515ae1ce20cacba306262a520c2cb850af201420c1c073142d04760398a1a81db01cc4ed40d1896e0652057c0af1fbe2be2057c18314e2034409480ed004202bc9648afe815f060c53880d90e4a051457b918b10563ed425a80ed004226e40578aee81db13e400c80ed023a2bfa076c26f01a204a40c18a7113de079406c84b9014e2bbc12c80ed15d9060e0f380d102524854416887506720084065824315da060c1918afe830700840688129250e2bd43fc89c281a306140688333059e060a068c15515fe03440c2c9ef03ca03643928af102aa2bfc1038a71014e2bbc18d808320ea01d413181851b45081e0aa8aff15e227bc26e82c900a9060e57b89ef03c2060c577820702aa2bfa103c1650d3213e400c80d90e4a12cc86283cd014e0544538418383062bfc47180d189f200644f780d903c229c425c908f105220bc3fb8f4b01a2106c5794117818e4f5c3d140658052001403283330ee1019608b810b00ca08bc09640658d6632cc90682f302d63d3c0f3870504520192085c045043600142c28029004a042c117894d0e5e0f94103852b0b5a0f848e083eb08ad086e10d8005004a02e407d8321077e06749b890f522c9086e00280fb004a0efc1234217878611f2012c3c50a8a001401242138abe11d41c2402580f600942c74205840a1af43618e9e840b3a6435f8ed883b7036416d827083a3368c3628da502ef36d46c381771b65035e00d805101ae15e401140d7a07a035c33641cf85764bb20e3c5791ff103e607c81c70ab617720e4cff90251015e7ef80418742015c02081c90b1e020c52141c980ae087c03c924f00ea27fc10989ee8377020c2c78db083730cb4010407f80fe0ce4065407f8742020c02b80410b1e124c6ef807900ea0364927889113fd01de53589eb14ce169c7e14057837204a400c83a10b1e01dc0f38333010601e47ed8da3244209d46f184e106460c9c19c8de113861b0c02b40778742488403f8129091e43445d08a6715c20d142e7807703ba4e6c06f8be118061d3c377871d18e2072440c8a6703ba0584250807d084a11a47bf8c5a80ff04a41d0858f037609d403f41bb98da2b9425a84b918ce0514639407f803201fc39284fd037627ac9928a9883771c9425884b50972073c99281ba839f29bc15792ba80ff12c400c90d11742299c57085cf03ba2f8438e8c71066a259474d8c17061a01fa0e4c14518c906ee5d48145173906e609481a904ea0e842c7808300f2377a0d4c01918da2e9453580c700ee079406f8f4b105e10b4280872b066a12c4374869f18ce12d41918ae480af04a46398c0900ae31c45378f6d1751062e2428a5681a303446b38fc11ee215c41bd806d0315065634988931fa61094309895e82a302fc0a8418f867200820c5c3f70795060e18f800a82df1064073415189c20bb2020c65d008104b614e8f330041046608c8020823b18cc112410987760082009c5190a46158c2b3856b07ce004a07dc29f04e60082075c0b9069e0d3407540ef94d229bc2388a5a81d70024159802081cb0a8401040cb80420cac24040c5808a35d205dc0450b1d02e646d82a3004102d612c8020815f1a8486340a7a11e20ac4298fb510521f0425c869506221dbc26380f31fa6008412781070c260cb4150407f833e00867ef80a7004202d44ee86db00fe2b0c1b5407f80fe078c075407f804227c407580bb1f8620a440c807f004202d44ee8a070b9e1b6c51780af0e8e40fc2d885b323920d1445488a50e4a15cc3c188e31586087450f926d144d02d601080bb01d6281c4f885cf016a055451784b9211e472c41485710af63ee45109397143a25fc20d8a22816b02ec0108a070b9e27c407581df069619c42bc885525b6472416980ef096a287486d8a2680ff02e41a58021016a277407580bb0e4a) (ReplayFast.packedGroup 6 0x1c741d08927015202ac03f809b0eda215443f818d0bd2454c7e9888f028615442d8865f0bde20da04dc0c70b9e0d147dc881900fa3f1425181210b3a0df203fd24f01b2037c056874f0ea2041c40c885301a101be06385cf068a1c74188806f01be1d3c3a88fb90f8206d403e8853049a048c0514075818e0d14486924f01b201fc590895500de037c3a7807500f901be18880c70b9e0d1438e806f01361e8c3e38887055a0934051c88f0445026e3ba809b027a03ca03fc0c701b2173c927831b2376088403a839e8023031c7ef8909121a493c02083a101b205840ae815f168e2c8418d91bb04121e8c7dc875710aa037406f915302fe00443ee8bb90005003e06380d90b9e05ec927801909620b0420d8b3700ea003c0af81811642037418d874f23763ee4104400f818e0d14205800f054901d60928127162e436c59f403b874203640538085211e20bc42d8f4b10523ee425c871d0b9e00ec01393d3018e3f148a9824d0a6a15548af87970f0e1cdc884858105aa18fc248810e80833f7c927807f030a028c03a80408147036459689f7003629e447a88f9211e029c0a88b1e80eb061406c807516a61c94098407581e201d403f8083030a036438e81311502028c16482e105be00844d58b171b46049418d811b12aa2c843b187c10911028e03f80d90e3a04c454080f100ea1cbc00c8083027e0cb405d8da306a60c440e180a3164104fe078807500fe020c0c289ab1b460c6c03f8a810042043403a80db059a021495b80c7167e25c40d0413181e2081c6a440f18e5e493c00c807f0106061406c8a0513fe276424780a713ea0c6c04280bb0b9e1cec06b8131027e008418982ff127603c440e413f86361cbc1a981c30147433c3168377014504c60c28a05091e035c06c871d0d8e20b440680db05d20eb4010825913e619141e789fa81af0b2417082e9004101fe06c8fdf01ae27fc4fb833300fe13747d682c913e6049429781070fd5035e7ef924f0106061406c83330176035c6d18e9b00ea2cb400d88f511f2008c392865d266213747d6808500420b2458983450b9e0b3c0928001165644e4349906510620ab42d885b30261035e1998fdf030a036406b933109ba3eb404282c9027e08740c48b52843b031c06c85cf0b0e1d3c7dc824b04420084199830f00aa2c840b58265017e2b7209fc02103ce061400d830f0ff22c7a06bc0bb030a036409492e500ae2cb400d8023027e035a10dc10b1ae908261108fc5010903561718bcf003214e42718095067e188c3178a2d12b20352103c0c70109067e540841114e906160cf8184838304a416a849101b225a40dbc8f111da02420c2c323179e06145408155019604a41b08021021a493c00c80d9010a173c26f896513aa4aec59086130d1e0c348c381c1167e270c58b4185979e00644e5832309be055409480cb09220cd40c282e3036e07660ca8084836f2f3c00c8707145a267c375861301b21c94010924f021a461c06c8085071a2cf44fd890311fe06ca0cac0d913b223144608090830b04a424880cb1d09054618d82a7010903b616e802080732b7c4f383d91561004e0098083078e1cbc041868b0c720e8411c830b029e03b4117820901163f7c00c85ff0b2e02140368ead09ee00e411b8387177213c444581dd018e037c3e985cf0e3a1d3c7b38382829f1cbc02e85e280270cb43978e5107224e5c009820c823b0b6c63640ed8db2252a057c6330041021604280ae81432f3c00c845503b102160428fdf02aa02845d181e3029e0474076815101b6055416f8b79024a0b840108fdf17462e9c392898d172e142400d837308362e447b890390ea60dec3b383cb264e046c2ac8a9a82a302140aa80a105a20b5c5bc820700410286042814f00e6086c06d82df069a0d1c17081551fbe087c33b80a116ea065411280bf09c249f479c89a0814305441b98151029e01cc10d80db010a087c33b82df069a0d1c7ef80ed014208a410e40a181b60b7c0f080a1083604945b8823d16ed05460a7821b00aa1c7c042807301b60b84010834d068e020c6d18313061e2a343fc81848143036c170802103c23f7c00c872f083608cc11e81b7158602fc2708151014206aa0dbc021151e0c4c0db423d819240e446b837b097212cc99383cb223a1564549423383c22e347b887531e961d9c417811b22722a5c5618b9a845304940a7821b0e3e01cc4c6814f00e6086c02a871f0452036c04282e100420d1c0f08233020e22dc20d876906aa2e22119c7eb05fe2a4210fc085029e01cc10d80db05c20b7c1a6834702aa3f7c39780ed26660874112871f00aa08a41b9821e845326345bf422580422e4c0ca8ac30ff22df45cc41958042065454a421f829e086c38f805501da02143979333029e01cc06d82e100420b7c1a38fdf003226345bf925506b20f8c2db8115005e14ac33e9021084e228a10ecb7716ea2dcc38e898c8437053c0f080851fbe006439780ed05920b4416b84dd00420cb41a981c3040e2ddc5458b75014e2dbc867862d06ee0de2103c08501da2ae20cac195036f04341294085810a06dc5d0808500ae10845c241b7810a053c27c81b71752015c19182071532086c25884b525761a7c5ce421b80e6021410d8ba4836f13e40a78085174a01cc02b8207036e086e46b841b21d906de04284b90966)) (q (ReplayFast.packedGroup 6 0x14e041802913ae01c42c6404f9476003c51b403b9ed23d92018ced71c463aa47318ec3009e212200cc2e105ba10f2008c00103c60214013803b0962409421f85cf0e4a003c27c80191f8647244148fb900220b2404284f9003207f410c898d0e72088484e8031149210f452c931314a1013e04987d30fae3d9c3ca8227061e45ba01dc4f90032100c0428001004e173c00781e30076010402788291f861ce400c917d17a625940f4807707020b8416f8c82809f021401385cf09f2006401d8fb90023004412440418a2a1d6a01dc4f90032009c04281e3000200ec3ad874f1f7200447e2403b804e13e400c8001010a07f420183cd087e00ec16f8a31083628cc0b68a3d05e2277c1a3876b00dd00ee16480270e4a13e400c800103c60214007803b131a07ec20183cd087e173c524843d14b2106c16e939f027244cc528806721421fdc4148855069a0d3c0b78fc30bce034c361896514dd00ee0fe84f90032100c1e6843f0e4a01cc10c8fa910be1f3c85080311492106c528403185be28c420d8a32804f009c007808503c600040188a6b0316295c0aa803b14da3a1406b82e105be27a40108a39066604bc3de82cf1062136452f4031810a078c00080730062055401d80db05be013a01dc00105920b5c01bc021065a0312018c085004e003c0f184f90002317c62c812700620b2406581db04b2306c01b8ae527821dfc839875a806f031c1a281e302be01f43a7875a8063009c27c8c59001e000462f8127010a01cc0f181570ed23d2c3ad40278076193c04281e30002055439789c10062010401b82e10042013c5368a3902961c7c0fe86830266261c01389e90ede04341cd8a411282297a013c2e1004205545368333059e297c2698a41004e07a2027c75b1e9620bc09a8c072272423c5ff8ac31565010601d80311382055404280010106014403c848f01b60d343cc8dbd03fa28e402a8c0680632704397864f00020b2401880370d160cb405d403b810a003c00081e314d61d6c3a987b90e9e3ee401d87f709f243d41bd906d18a20e2c91081a900a100ee535800103b61d2460240378c9e042c397868a801f003c04281e300020b6c2488103242a3a144178f4b0eb628e416e8021006e293c01d8a5721ea4c4c1bd83b700a100ee90a882d10ea20343b384910e46121c093898d01664a1c9208051074e01b42b88a6d06f627a427283ca806f040c51c921510521fdc7dc882d10ea124416d872310c241b41bd90f514ae18f4339898c8023088439c400f83c602142e780010af2124496d400180823f7c00c8075000201040078011006e04a424881d8806f1cbc16f865102161a2a008c041009e00dc027803b000200440078fdf00820614042801900a601d453a40538042014c24280d900320e8403a89d902ce29dc53e837304a2106c052811514f601fc0448571021601ac6b3921f058102263978347100d01fe32e80451dc63bcc74d8201108901d61998071859e01be19980bf09c225ca029c0d90e3a065426e82c900a6049445887ea80a703640db89f2809f00040948491009e032c1718e84809f04a40078fdf065a0ce40cf403b8002003c042803b02520704248819503ce02fc193881709623a1408382e302a60bac08f8b15088e3e6201dc041006e021418d800101b2004438e800f1fbe493c0c288e313b22304462823b0962320c16040278e5e0c6c022864f0d0605ac86781e706be114c555400181b2004438e800f1fbe01040c28a8103ce0ccc01393310e5e13740c18fad004202141648b17068a173c09280010ff2036404285cf162e008432e8909121a1c7400c83a11642255409d830f04a243c474d8b3f014a3be477185b10b66080441b4027801e3f7c5408011030a04a401388e312aa0ce406c80850b9e2c841a0802102c6270c59f40279fbe06140078a8103ce0ce43fc89ae802306147ef8b53001e2a1c01d801100a6281406c902310523ee441a891f1246493c0278b27068202142e780c7210a009c7e285f72392022c03881ca80a70364502891f1246013c593816515862d32027c5110109004601d800f030a2a1c0f384b103d22c9c1a0801102b6475a01dc185001e0ccc5434011830a3f7c5a9803b002204a201dc18501b23f7c5a98725001e2a1c9278041008a3eb46428b1d0592049401d806d0ab249144c083c1264d00ee1b98a0501b20f2c20d837b1676032425d8fc080230364502891f124612440488afe801f3f7c020818502f6003c0088b270682057c01d8fdf030a003c5a98a0501b2408c41a8011164e057c48f8923249e2bfc04880530282009a01dc37301b228145a98725249e0b0420d8b3b01923f245a288d1243e1a9c7bf8657163a0d940fc8129106a4852008c185001e3f7c50280d916a6247c491831b010a12f40d98981112e2d32007c17b1fbe493c02083a1030a036400789ff0e32423c053882b13ea3ed418d8085068a173c8e4903f00220dcc01d8021032207b4883808921b227f42648f14807709644f98411025200de170821a802303642d985b1211e20a4450889d0e3a0c4c35b8021009e09642a889f30822190c41b400f81b21c740bd8fdf249e01040c2803b121a02142e780c7001e004403a8b470d2601bc590831b00fe26ac12c8b17024a00dc152407f81b2493c486869300de031c2e783451212) (ReplayFast.packedGroup 6 0x36ba019c009003600c41a3800300663b4474e83130f8500ce00d8051068e09bc164800105c6008c01990f50d861122011c051003600e474d8e9700660d6c4268023090612c40ef9025010900e61378081062618544f08ac5158207943df40339d363a641ad84b9109900c61a7834d206d00560488db280130054001826f068e00c4029834713ae0b3c1a6826f0012312428f805f03320f1c3a0939f07d100261a38521102e27342bf81ad09c60d3c1a6834704de090426890910e2a09ac0044031802a000c1379021068e00541d0800304de00cc62482310092017c1b983ff1d5a11641f786b905361cf44e8807f06d200c43eb879500762392019c01500020d3c1a68347000609bc02e80850e720d140308063007a26b439e89d108420514008803905be00cc02a40398a1e0e8475689d106de1f6440a8011084226b400089d70a4209bc171865d0c42273c24a822d08c64d9c220841b0a1e0e8475689d106de1f5c3ca89ad010a2a8c1e0803903de019c07040559be2385c74e810d010d00f64eb803d254a0ae402a91da80cf0bfc8b7406393ae09bc17785b705724aa415b805480c30d3c1a6834704de4bd48aa817d20ce0af40e282df05de148c34083291845001e76d8eab000e3b1202ec3c7002901060f08040802b0d1c038801480b70bd46454033805e15e43e5402f98de0c4c56f4015869e0d1c00a8059000600cc02d807d0002114c017405b80660d3c1a68347002a0164001826f000211443ea82e3088e114c7bf802f012e1aec13c8395253900ce1a68347002a0164001826f00660b7c000801900b62f64952844f072a4962019c34f069a0d1c00a80590742000c137800105c64be400c805b089e0f2c01992ef00ba1abc1f5920312e901768c08c232542111413c8f7f082a018a02dd2ed067605d44c282190506383a00acbe5069e0d1c02c83a10006005416f816d00024be49e2805b00fa00bc22a8ead25de47ec3eb879500b9016e97f826f003206bc3e881f708b100565f2834d068e0164001826f00b600041718015121e4f1403082b513aa1d543a18095032d018689981391efe3fec226837701f1017679d937f12ea1ca43688aa280b70d3c1a6834700b2000c000890f278a4bb400c805b13aa1c1c3a1841b02e1016e13782e3056e2f9400782b507a24c4c1c7829502e6226409b873880334bb439e8cab04ee0062007c6f5001e1c5a02cc37321ce0f2a00ccd950432383a001c001004201841a3805d01060d3c1e3800305ee006414b8fff00be10da00cc00300420aac010806105c20d1c02e8083069a0f1c00182f713ae148402b80191892147c02f861b07fe03f200cc0210e7218cc00c400380420d1c001877104624b2a001c02100c20b74170834700ba020c1a683c7010a0d144eb852100ae01b416480590462000c08382971ffe13cc2a5805b00be056c03380110842106c04c930900de06fc03bc0cd1499019e2968217168605e2001c02105ba0b8404183c700da0064309828b00060044210802b810a106c04c8039183207f42b28bf718064f4460040038a1e08847568085068a000c74e8e971c2e39a46f88e4706ae2894074808703e6061c0ff81fd0fa61ccc3d380a904ae10f43048a3c8033008416e82e101060f1c28789d70a420214150854b00ee153400c8011084200e43658c1903fa30042bc8c02803302141a28021010601b401580031d3a3a5c74d8e171d3e37c4723801920220ef47c385df010e1ac406381dd01be17bc34640598042018416e82e1068e020c1a683c713ae14841a780570482312428f804900b6016402f92bf07fe0fbc20d806705120a5c2a59069127e024c047936704560ed48e0409380563a7474f8e93129e3a62033c02105ba0b8404183c70536275c2909283051601fc047936706061c2c03380fe811f3ab40bc8497011e024c21487d70f2a026c768803b1d99026e042852d22e631641ec85791569024e7358e5d034e3a8a047ce771cca069c762407f80063a7472d8e171cd20b1c749405d80ba0f6a030c02103720184144829700fe08c404f92f90cde32ac0e789850be62b2c97782e100ae0284049407f8042018414b8289037201fc97c92ed0e5232ac236898480ff06e4010824105ba07ac873930b039a4afc1ce86d280c306e401080610462027c97c808f05160b8416e805700fe19bc97692ef17721f743a687cd013625d48be8aa305ca1b4418a80510d961d1460c409b8cde4bb4798808d22d24e0436586d7183101fe118807f121e343c1b9844f0e1a1f0a047c061004206e404f808f121d024e1b9801a811f027c4c281cf054208c433792ed069a0d3c17082dd0202069404788b5119e1b94075809d2121023e04989131b2a199411a406183720084120808f0516028c75683890066026c16e806125de4be43948cab06de165c3e9888b1ece4f1417383f512e9018695f811504164c2c873842300c20e7204dc77d1d2d023e0dc809b011e368a04dc02103720a840cd809a814706e41fd8240811f00840dc82a11b6636c46d68db51b3a199435f8597011e18642b9886310d60d743e68dab05ba03d418b409b921e024e4a9891281233b440a38e26811301e4000407f889e4ea203ed397016101de080820f15a901d6359810b03a901be1a280c701c5015617d82f903ae074c20b929d0fe5))) (q (q (ReplayFast.packedGroup 5 0xac004807300ed009e00581070592041402991c103a23fdc0138721013201cc037402b9b4a05bc3628176801b00341a3800700d60bbc3599391069a0d3c25482b7057200ac11882ef004a11741df80548057001c01280290482011c02d82610d02033c17d85db03ad0036003806b068e03b4359834d001a02fc019400d800e00940358ad3000e00940428011084200a41a382410442011c010806b01ca000407682c90ae211740ce8a7f0ca60304004802b02dd00260138ff70b9e1e443bd400780c6001c1998059007e01c47a7819320021484382812d113e00f40c7400780c6001c0248058800f01b403180590092018c02c8029037200240069001000217fc4c78081000e02bc22982bf13921b0c11f40818bfe0e8435a866b074a1afc30c88690fb60f1c1b484f680c701c402c800d0102018c0a780010b52004c13e898e80c701c402c800d00c6020603881b9000201640068087016a020429090671a9a148c268408780024554040c5a90292237202cc0710002016472840278002009c095407f8002009c08e407d837202e2038c029001101be0ac8a5480db00a400181ba80b709bc02d40218ef20082032c26f00c9019e137821280c709bc065406184de0ac202fc26f0ab50176556802080ab09bc35c405385260082024c26f204100f613788fc807709bc07b403984de2fea019c111004100c613786ba805f4e64010402384de06c200cc26f1965002e1448020800f0a4401040038012020c1a380070016000c003834f069a00647ef82df000202246d8857b010a1a140138d9b03fa300200cc057000d000e00383470006002e00580568007001c1a380031fbe00040448da3081a0056013802e800f0d3c1a683470006001c00a800b04de035200ac0090036000c0038347002a00041a6834f05be1a140e7802308a609bc00c90fd17b1008e0048007068e006c00a800105be0d3c1a681e902764f1200ac00709c20024003801b03d20d3c1a68347000609bc00082e3017e09049e281ab1e72209c94b82bc800f00c400a8023068e002c357800907fe108c1fb83eb0022101432c800680470d1c00a800b00620d34004800304de1d543a1869f00020b8c1c68fdb1d9e36b47669321039100561a783470012000c137801b0066008c16f8001002a1f5422981bd154a084200ac0230002002416f8033003600c40288347000600542d983ff08460fdc1f5859f12ea4bb433792ef011a0c4c11b40238066002400d8031069e0d341a3800304de0b2400082e300463dfc25f8727088a073a019c009003600c41a3800304de00cc16f8001278a00e4184842303ea167a01cce990186) (ReplayFast.packedGroup 4 0x19a435f8c7100220dd43124021800207ec65d83ff08ae1094010917301de081476840218b9e010200ec10b044200740d188d90cd2008412f802f22e5008608b8fc4803b158c831820d016a0072007c007001200a401281b9001d004600080730c49002e0048011000e002c00080fb00ea02e41d4831b0692008c10a80671346383c1408e548017002405c8085068a002400380250ae200a4117823900150046004807c801f0e8473f8d331cfa3a2c74686bf0a25003601a87f50742039c7458e7f1d1a37bc72c83051c8a0d5c0f88735017a022c3ee804d04a9002e1d080e71c2a3a2c73f8e59009637ba004c0070792001c0a5834d068e001c035802500520e843fa800d001210840058231008602fc030805f007600c492c88591016315404a840507ea0db400787d31ed60dfa005c009095200040068421068e001c035802904820e4c4058d7d097e01cc8b9400980520b24003806b001a002c0048231005602dc21080bf00860214010800101da009404a8109002201cc90f8337071e4d74013402b9b6636d4089816e804f0e0402781fd1c9d004600880731b5a36cc6da828702dd00468b9804f03fa3932004c00d023200a41a382410442001c042800d0016000407686b327220d3403582c9004a15c42108011004e487c56b84470836)) (q (ReplayFast.packedGroup 3 0x1044f0400d80f21032002c003000e002400b8001010608e411780130636009400281d50fea003403c82d700e637bc72c83871cfd003612e83a8801300040038083000600242c780571ca2002c101805d21ce0b12005c0510b1e000406d81c71d11002601b800382d2000c03d8007800e0f2400380050016003c004800700ca01d40858029001a1e2464c85b50dba00049c588b505520ad483181a313321afc982400d8016003c004800700ca01d4083802500520c6c11782390032007c03482a920c60534006400f8012001c0dc805d010a042c007807f00024e44012857100520074120802d0042068c4cc930511b2) (ReplayFast.packedGroup 1 0x180070012000402b8039001500060048001000e020c00184dd02aa3f7c0428005008a39444ca81fb002a173c006801b0626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27553 : (runProg 6 (evenMask 217) (s27553,get4 s27553 0) p27553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h18 h76 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R (R Z4781 u72 72) u84 84) u120 120),Z935,Z935⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5647 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2943 113),Z6928,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3874,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1304,(R Z5069 u84 84),Z1304,Z1304⟩,⟨Z2247,Z5991,Z2247,Z2247⟩,⟨Z3115,(R (R Z7229 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R Z4230 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u95 95),(R Z5222 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2476 u40 40),(R (R Z6219 u18 18) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),(R Z7638 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z680,Z4500,Z680,Z680⟩,⟨Z1783,(R Z5469 u87 87),Z1783,Z1783⟩,⟨Z2671,Z6703,Z2671,Z2671⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z4816 u72 72),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5763,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u106 Z2994 106),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3983 u72 72) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1339 u82 82),Z5107,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2318,Z6080,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4250 u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u86 Z1531 86),(R Z5254 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2529 113),Z6411,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7721,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R Z4638 u120 120),Z715,Z715⟩,⟨Z1818,(R Z5504 u87 87),Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4846 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2135,(R Z5787 u120 120),Z2135,Z2135⟩,⟨(R u63 Z3030 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,(R Z4121 u84 84),Z300,Z300⟩,⟨(R Z1389 u95 95),Z5151,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6139,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3196,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4360 u87 87) u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5300 u84 84) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6556,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3326⟩,⟨⟨(R u15 Z741 15),(R Z4710 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),Z5546,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2796 102),Z6790,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R Z4896 u72 72),Z1273,Z1273⟩,⟨(R (R u106 Z2188 106) u108 108),Z5862,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3074,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4184,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1433 96),Z5188,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6184 u18 18) u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3222,Z7294,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6616,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3420⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4758 u72 72),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u102 Z1905 102),Z5582,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2880 u40 40),Z6878,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z963,(R (R Z4800 u72 72) u87 87),Z963,Z963⟩,⟨Z1990,Z5652,Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6998,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1317,(R Z5088 u87 87),Z1317,Z1317⟩,⟨(R u12 Z2251 12),Z6000,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3121 u108 108),(R (R Z7235 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4237 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1499 u95 95),(R Z5230 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2503 u108 108),(R (R Z6227 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),Z7683,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4508,Z690,Z690⟩,⟨Z1791,(R Z5482 u87 87),Z1791,Z1791⟩,⟨(R (R Z2695 u84 84) u120 120),Z6719,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1057 86),(R Z4822 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2099,Z5775,Z2099,Z2099⟩,⟨Z3004,(R (R Z7052 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z249,(R Z3995 u72 72),Z249,Z249⟩,⟨Z1355,(R Z5112 u120 120),Z1355,Z1355⟩,⟨Z2343,(R (R Z6103 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4315 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),(R Z5271 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),Z6448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R Z7736 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z720,Z4678,Z720,Z720⟩,⟨Z1826,(R Z5508 u87 87),Z1826,Z1826⟩,⟨(R u113 Z2744 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R Z1151 u24 24),(R Z4866 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2170 106),Z5826,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3042,(R (R Z7178 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z309 15),Z4134,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z5155,Z1394,Z1394⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6151 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3200,(R (R Z7281 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u12 Z581 12),Z4370,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5304 u84 84) u120 120),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩,⟨⟨(R u79 Z746 79),Z4716,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1863 104),Z5550,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),Z6817,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,(R Z4900 u72 72),Z1285,Z1285⟩,⟨Z2193,(R Z5867 u120 120),Z2193,Z2193⟩,⟨Z3087,(R (R Z7216 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),(R Z4198 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,Z5192,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6191 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,Z7436,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),Z4450,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5428 u87 87) u120 120),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3436⟩,⟨⟨(R u79 Z788 79),(R (R Z4765 u72 72) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5586,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6901 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4807 u72 72) u87 87),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2006 104),Z5694,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R (R Z7038 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1324,(R Z5096 u87 87),Z1324,Z1324⟩,⟨(R u12 Z2261 12),Z6019,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3125 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z491,(R (R Z4241 u84 84) u120 120),Z491,Z491⟩,⟨Z1510,(R Z5234 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6243,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4577 u120 120),Z697,Z697⟩,⟨Z1808,(R Z5487 u87 87),Z1808,Z1808⟩,⟨(R (R Z2699 u84 84) u120 120),Z6727,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4828 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2108 u42 42),Z5779,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3009,Z7098,Z3009,Z3009⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4028 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,Z5123,Z1364,Z1364⟩,⟨Z2348,Z6119,Z2348,Z2348⟩,⟨Z3182,(R (R Z7257 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R Z4338 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1539 96),(R Z5275 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2538 113),Z6527,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u15 Z727 15),Z4690,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨Z2755,(R (R Z6761 u18 18) u82 82),Z2755,Z2755⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,(R Z4881 u72 72),Z1236,Z1236⟩,⟨(R u106 Z2180 106),(R Z5835 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3051 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4166,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1402 12),(R Z5169 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u102 Z2383 102),Z6159,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z587 12),Z4401,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5308 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2596 49),Z6587,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3393⟩,⟨⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z5572,Z1886,Z1886⟩,⟨(R u63 Z2821 63),Z6835,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3858,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1289,(R (R Z5058 u84 84) u87 87),Z1289,Z1289⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨Z3094,(R (R Z7221 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),(R Z4203 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R (R Z5212 u84 84) u87 87),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6199 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4460 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5435 u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6669,Z2647,Z2647⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4770 u72 72) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),(R Z5614 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2920 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z4811 u72 72) u87 87),Z980,Z980⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨(R Z2988 u42 42),(R (R Z7043 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z3923,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R Z5100 u87 87),Z1333,Z1333⟩,⟨Z2300,(R (R Z6036 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R Z7244 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4245 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1527 96),(R (R Z5244 u84 84) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2525 113),(R Z6276 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7697,Z3264,Z3264⟩⟩,⟨⟨Z706,Z4586,Z706,Z706⟩,⟨Z1813,(R Z5499 u87 87),Z1813,Z1813⟩,⟨(R u49 Z2712 49),Z6744,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4835 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5783 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z7119,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4038 u72 72) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1371,Z5128,Z1371,Z1371⟩,⟨Z2364,Z6131,Z2364,Z2364⟩,⟨Z3188,(R (R Z7262 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),(R Z4350 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1543 86),(R Z5290 u84 84),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3321⟩,⟨⟨(R u15 Z732 15),(R Z4698 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),Z5522,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6766,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1259,(R Z4892 u72 72),Z1259,Z1259⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5857 u120 120),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4176,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u12 Z1410 12),Z5181,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u106 Z2387 106),(R (R Z6172 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3215,(R (R Z7289 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u12 Z591 12),(R Z4409 u120 120),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6607,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3399⟩,⟨⟨Z758,(R (R Z4751 u72 72) u84 84),Z758,Z758⟩,⟨(R Z1896 u38 38),Z5577,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6858 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3863,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1295,(R Z5063 u84 84),Z1295,Z1295⟩,⟨(R Z2237 u108 108),Z5959,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,(R (R Z7225 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),(R Z4215 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R Z5218 u84 84) u87 87),Z1490,Z1490⟩,⟨Z2454,(R (R Z6211 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z7586,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4476,Z669,Z669⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5442 u87 87),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2665,(R Z6683 u108 108),Z2665,Z2665⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4776 u72 72) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5639,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2929 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z937,(R (R Z4782 u72 72) u84 84),Z937,Z937⟩,⟨(R u102 Z1975 102),Z5648,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2946 113),Z6988,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3875,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1307,(R (R Z5070 u84 84) u120 120),Z1307,Z1307⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R (R Z7232 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4231 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u95 95),(R Z5223 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2477,(R (R Z6220 u18 18) u82 82),Z2477,Z2477⟩,⟨(R u127 Z3248 127),Z7639,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4502 u120 120),Z682,Z682⟩,⟨Z1786,(R (R Z5470 u87 87) u120 120),Z1786,Z1786⟩,⟨Z2681,Z6712,Z2681,Z2681⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R Z4818 u72 72),Z1038,Z1038⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5764,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u106 Z2997 106),(R (R Z7049 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3990 u72 72) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1340 u82 82),Z5109,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2319,(R Z6084 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4251 u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1532,(R (R Z5255 u84 84) u120 120),Z1532,Z1532⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7724 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,Z4644,Z716,Z716⟩,⟨Z1820,(R Z5505 u87 87),Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z4862 u72 72),Z1141,Z1141⟩,⟨(R u106 Z2167 106),Z5788,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3031 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4122 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u95 95),Z5152,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2375 106),Z6140,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3197,(R (R Z7268 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u12 Z576 12),(R Z4362 u87 87),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3327⟩,⟨⟨(R u79 Z742 79),(R Z4712 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,Z5547,Z1854,Z1854⟩,⟨(R u86 Z2797 86),Z6807,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R Z4897 u72 72),Z1274,Z1274⟩,⟨Z2189,(R Z5863 u120 120),Z2189,Z2189⟩,⟨Z3083,(R (R Z7198 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R (R Z1444 u76 76) u84 84),Z5189,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u106 Z2393 106),(R (R Z6185 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3224,Z7321,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),Z4432,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5425 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6623,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3432⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4762 u72 72),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z1906 102),Z5583,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),Z6881,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4801 u72 72) u87 87),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2001 u40 40),(R Z5669 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7028 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1318,(R Z5089 u87 87),Z1318,Z1318⟩,⟨(R u12 Z2252 12),Z6008,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3122 u108 108),(R (R Z7236 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4238 u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1500,(R Z5231 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7684,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,Z4568,Z691,Z691⟩,⟨Z1796,(R Z5484 u87 87),Z1796,Z1796⟩,⟨(R (R Z2696 u84 84) u120 120),Z6720,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),(R (R Z4823 u72 72) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2104 u42 42),(R Z5776 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),Z7057,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z258,(R Z3998 u72 72),Z258,Z258⟩,⟨Z1356,Z5113,Z1356,Z1356⟩,⟨Z2344,(R (R Z6104 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4318 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1536,(R Z5272 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6497,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7760 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z721,Z4680,Z721,Z721⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R u113 Z2745 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),(R Z4867 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z5828,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4138,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1396,Z5156,Z1396,Z1396⟩,⟨(R u106 Z2380 106),(R Z6152 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R (R Z7282 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z583 12),Z4384,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5305 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2593 u82 82),Z6579,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨(R u79 Z747 79),Z4718,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),Z5560,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),Z6818,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3603⟩⟩,⟨⟨⟨Z139,Z3849,Z139,Z139⟩,⟨Z1286,(R (R Z4901 u72 72) u120 120),Z1286,Z1286⟩,⟨Z2197,Z5868,Z2197,Z2197⟩,⟨Z3091,(R (R Z7217 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),(R Z4199 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R (R Z5208 u84 84) u87 87),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6192 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,Z7440,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z647 79),Z4454,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5429 u87 87),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3437⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4766 u72 72),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5596,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6902 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R (R Z4808 u72 72) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2009 104),Z5696,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,(R (R Z7040 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1326,(R Z5097 u87 87),Z1326,Z1326⟩,⟨(R u12 Z2262 12),Z6023,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3127 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4242 u84 84) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1519,(R Z5237 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7692 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R Z4579 u120 120),Z702,Z702⟩,⟨Z1809,(R Z5495 u87 87),Z1809,Z1809⟩,⟨(R u49 Z2701 49),Z6728,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4830 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5780 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3010 106),Z7101,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4030 u72 72),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R Z5124 u120 120),Z1366,Z1366⟩,⟨Z2351,Z6120,Z2351,Z2351⟩,⟨Z3183,(R (R Z7259 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z551 79),(R Z4340 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z5276 u84 84),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3317⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,Z5517,Z1834,Z1834⟩,⟨Z2764,(R (R Z6762 u18 18) u82 82),Z2764,Z2764⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1239,(R Z4889 u72 72),Z1239,Z1239⟩,⟨(R u106 Z2181 106),Z5853,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3056 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4168,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1403,Z5170,Z1403,Z1403⟩,⟨Z2384,Z6163,Z2384,Z2384⟩,⟨Z3210,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u12 Z588 12),Z4402,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5309 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3394⟩,⟨⟨(R u79 Z753 79),(R Z4726 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z5573,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),Z6836,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3859,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1291,(R Z5059 u84 84),Z1291,Z1291⟩,⟨Z2214,(R Z5872 u120 120),Z2214,Z2214⟩,⟨Z3096,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z429,(R Z4206 u84 84),Z429,Z429⟩,⟨Z1478,(R (R Z5214 u84 84) u87 87),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6200 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z7578,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4462,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5437 u87 87),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2654,Z6672,Z2654,Z2654⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4771 u72 72) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),Z5615,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2921 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R (R Z4812 u72 72) u87 87),Z990,Z990⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5705 u120 120),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2989 u42 42),(R (R Z7044 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1335 u82 82),(R Z5101 u87 87),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2303,Z6063,Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4246 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5245 u84 84),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7704,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨Z1814,(R (R Z5500 u87 87) u120 120),Z1814,Z1814⟩,⟨(R u49 Z2717 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4836 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 Z2116 106),Z5784,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3019 63),Z7127,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4040 u72 72) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z6132,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3189,(R (R Z7263 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R Z562 u76 76),(R Z4354 u87 87),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1544 86),(R Z5291 u84 84),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2546 49),(R Z6551 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3323⟩,⟨⟨(R u15 Z735 15),Z4701,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1847,Z5528,Z1847,Z1847⟩,⟨(R u102 Z2787 102),Z6767,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1260,(R Z4893 u72 72),Z1260,Z1260⟩,⟨(R (R u106 Z2185 106) u108 108),Z5858,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4178 u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u12 Z1414 12),(R Z5184 u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u102 Z2389 102),(R (R Z6175 u18 18) u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3216,(R (R Z7290 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z618,(R Z4410 u120 120),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5418 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6611 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3403⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z4753 u72 72) u87 87),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1897,(R Z5578 u120 120),Z1897,Z1897⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6869 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3866,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1298,(R Z5065 u84 84),Z1298,Z1298⟩,⟨(R Z2238 u108 108),Z5960,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,(R (R Z7226 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4216 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R (R Z5219 u84 84) u87 87) u120 120),Z1491,Z1491⟩,⟨Z2466,(R (R Z6212 u18 18) u82 82),Z2466,Z2466⟩,⟨(R u63 Z3241 63),Z7587,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨Z1765,(R Z5444 u87 87),Z1765,Z1765⟩,⟨Z2666,(R Z6684 u108 108),Z2666,Z2666⟩,Z3462⟩,⟨⟨Z917,(R (R Z4778 u72 72) u84 84),Z917,Z917⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5641,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2930 49),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4783 u72 72) u84 84),Z940,Z940⟩,⟨Z1977,(R Z5650 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6996 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3876,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1310 u18 18),(R Z5071 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u12 Z2249 12),Z5996,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3119,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),(R Z4232 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u95 95),(R Z5225 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2478 u40 40),(R (R Z6223 u18 18) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z7641,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4504 u120 120),Z688,Z688⟩,⟨Z1787,(R Z5471 u87 87),Z1787,Z1787⟩,⟨Z2687,Z6713,Z2687,Z2687⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z4820 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z5767,Z2083,Z2083⟩,⟨(R u106 Z3001 106),(R (R Z7050 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z244,(R Z3993 u72 72),Z244,Z244⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2338,Z6087,Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4313 u87 87),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1533,(R Z5256 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2531 113),(R Z6431 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z7727,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨Z1821,(R (R Z5506 u87 87) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R Z4864 u72 72),Z1142,Z1142⟩,⟨(R u106 Z2168 106),Z5823,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3036 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4123 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u95 95),Z5153,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨Z3198,(R (R Z7269 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z578 12),(R Z4364 u87 87),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5302 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6563,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3328⟩,⟨⟨(R u79 Z743 79),Z4713,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1856 104),(R Z5548 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6812,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,(R (R Z4898 u72 72) u120 120),Z1282,Z1282⟩,⟨Z2191,Z5864,Z2191,Z2191⟩,⟨Z3085,(R (R Z7199 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4194 u84 84) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z5190 u120 120),Z1447,Z1447⟩,⟨(R u102 Z2394 102),(R (R Z6187 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3225,Z7332,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z634 15),Z4446,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5426 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3433⟩,⟨⟨(R u15 Z767 15),(R Z4763 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,(R Z5584 u120 120),Z1917,Z1917⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6884 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z965 u84 84) u87 87),(R (R Z4803 u72 72) u87 87),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R Z2002 u40 40),Z5671,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z7031,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1320,(R Z5092 u87 87),Z1320,Z1320⟩,⟨Z2259,(R Z6011 u108 108),Z2259,Z2259⟩,⟨(R Z3123 u108 108),(R (R Z7237 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4239 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1506,(R (R Z5232 u84 84) u120 120),Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7687,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,Z4572,Z694,Z694⟩,⟨Z1799,(R (R Z5485 u87 87) u120 120),Z1799,Z1799⟩,⟨(R Z2697 u84 84),Z6721,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u87 87),(R Z4824 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2105 u42 42),Z5777,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3007 106),Z7095,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4002 u72 72),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1361,Z5115,Z1361,Z1361⟩,⟨Z2345,Z6107,Z2345,Z2345⟩,⟨Z3175,(R (R Z7255 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z530 15),(R Z4322 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5273 u84 84),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u113 Z2536 113),Z6503,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R Z7788 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,(R Z4684 u120 120),Z722,Z722⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨Z2750,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2750,Z2750⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z4879 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2172 106),Z5833,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1397 12),Z5167,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u106 Z2381 106),Z6155,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3203,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u12 Z585 12),Z4398,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5306 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2594,Z6580,Z2594,Z2594⟩,Z3380⟩,⟨⟨(R u79 Z748 79),Z4720,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6829,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3604⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1287,(R (R Z4902 u72 72) u120 120),Z1287,Z1287⟩,⟨Z2198,(R Z5869 u120 120),Z2198,Z2198⟩,⟨Z3092,(R (R Z7218 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z421 1),(R Z4201 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1465,(R (R Z5209 u84 84) u87 87),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6195 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,(R Z7480 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z648 79),Z4456,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u38 38),(R Z5430 u87 87),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨Z811,(R Z4767 u72 72),Z811,Z811⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5611,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2912,(R (R Z6904 u18 18) u82 82),Z2912,Z2912⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R (R Z4809 u72 72) u87 87),Z978,Z978⟩,⟨(R u104 Z2010 104),Z5697,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,(R (R Z7041 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5098 u87 87),Z1327,Z1327⟩,⟨(R Z2263 u42 42),Z6031,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4243 u84 84) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5241 u84 84),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2520 49),Z6263,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),Z7693,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,Z4584,Z703,Z703⟩,⟨Z1810,(R Z5497 u87 87),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1110 86),(R Z4833 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2112 106),Z5781,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3011 106),Z7107,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4034 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨Z2352,Z6123,Z2352,Z2352⟩,⟨Z3185,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z555 79),(R Z4346 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5286 u84 84),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩,⟨⟨(R u15 Z730 15),Z4694,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1838,(R Z5518 u120 120),Z1838,Z1838⟩,⟨(R Z2775 u22 22),(R (R Z6763 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1241,(R Z4890 u72 72),Z1241,Z1241⟩,⟨(R u106 Z2182 106),Z5855,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨(R u12 Z1404 12),Z5178,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6164,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3213,(R (R Z7287 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u12 Z589 12),Z4406,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1659,(R (R Z5310 u84 84) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6591,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨(R u79 Z755 79),(R Z4728 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R Z5574 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6843 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3860,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1292,(R Z5060 u84 84),Z1292,Z1292⟩,⟨Z2230,(R (R Z5886 u18 18) u82 82),Z2230,Z2230⟩,⟨Z3099,(R (R Z7223 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),(R Z4213 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z5216 u84 84) u87 87),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6203 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3236 63),Z7584,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1753 106),(R Z5439 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,(R Z6676 u108 108),Z2658,Z2658⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4772 u72 72) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),Z5616,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2926 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R Z4813 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5707,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2990 u42 42),(R (R Z7045 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3981 u72 72) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1336 u82 82),Z5102,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2304,Z6071,Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4247 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 Z1529 96),(R Z5246 u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2527 113),Z6343,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z7706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,Z4634,Z709,Z709⟩,⟨Z1815,(R Z5501 u87 87),Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4837 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2125,Z5785,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z7133,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4042 u72 72),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),Z6135,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3194,(R (R Z7264 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u12 Z567 12),(R Z4356 u87 87),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1545,(R Z5298 u84 84),Z1545,Z1545⟩,⟨(R u49 Z2547 49),(R Z6552 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3324⟩,⟨⟨(R u15 Z736 15),Z4704,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1848,(R Z5529 u120 120),Z1848,Z1848⟩,⟨(R u86 Z2788 86),(R Z6774 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1262,(R Z4894 u72 72),Z1262,Z1262⟩,⟨(R (R u106 Z2186 106) u108 108),Z5859,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3071,(R (R Z7192 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4180 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 Z1421 96),Z5185,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2390,(R (R Z6176 u18 18) u82 82),Z2390,Z2390⟩,⟨Z3217,(R (R Z7291 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z619 15),(R Z4411 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5419 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6612 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3417⟩,⟨⟨(R u15 Z760 15),(R Z4754 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),Z5579,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,Z6873,Z2860,Z2860⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1300,(R Z5067 u84 84),Z1300,Z1300⟩,⟨(R Z2240 u108 108),(R (R Z5963 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3110,(R (R Z7227 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4222 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R (R Z5220 u84 84) u87 87),Z1492,Z1492⟩,⟨Z2467,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2467,Z2467⟩,⟨(R u63 Z3244 63),Z7634,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,Z4494,Z676,Z676⟩,⟨Z1770,(R Z5450 u87 87),Z1770,Z1770⟩,⟨Z2667,(R Z6688 u108 108),Z2667,Z2667⟩,Z3463⟩,⟨⟨Z922,(R (R Z4779 u72 72) u84 84),Z922,Z922⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5643,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z6913 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3704,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R (R Z4799 u72 72) u87 87),Z941,Z941⟩,⟨Z1989,(R Z5651 u120 120),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R Z5072 u84 84),Z1311,Z1311⟩,⟨Z2250,Z5999,Z2250,Z2250⟩,⟨(R Z3120 u108 108),(R (R Z7234 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z459,(R Z4234 u84 84),Z459,Z459⟩,⟨(R Z1497 u95 95),(R Z5229 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2479 u40 40),(R (R Z6224 u18 18) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z7642,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨Z1789,(R Z5472 u87 87),Z1789,Z1789⟩,⟨(R Z2694 u120 120),(R (R Z6714 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),(R Z4821 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z5774,Z2096,Z2096⟩,⟨(R u106 Z3003 106),(R (R Z7051 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z247,(R Z3994 u72 72),Z247,Z247⟩,⟨Z1343,Z5111,Z1343,Z1343⟩,⟨Z2342,Z6095,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4314 u87 87),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u86 Z1534 86),(R Z5257 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2532 113),Z6436,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z7733,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1822,(R (R Z5507 u87 87) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1150 u24 24),(R (R Z4865 u72 72) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2169 106),Z5824,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3037 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4130 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u95 95),(R Z5154 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,Z6148,Z2378,Z2378⟩,⟨Z3199,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z580 12),(R Z4366 u87 87),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5303 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2572 113),Z6568,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3372⟩,⟨⟨(R u79 Z744 79),Z4714,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1857 104),Z5549,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6815,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,(R Z4899 u72 72),Z1283,Z1283⟩,⟨Z2192,(R Z5866 u120 120),Z2192,Z2192⟩,⟨Z3086,(R (R Z7215 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),(R Z4197 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,(R Z5191 u120 120),Z1452,Z1452⟩,⟨Z2401,(R (R Z6188 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3226,Z7426,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z645 79),Z4448,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z5427 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6656 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3434⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4764 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1923,(R Z5585 u120 120),Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),Z6891,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4805 u72 72) u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z2004 104),Z5683,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,(R Z5094 u87 87),Z1321,Z1321⟩,⟨(R u12 Z2260 12),Z6016,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3124,(R (R Z7238 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),(R Z4240 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1507,(R Z5233 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7688,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,Z4576,Z695,Z695⟩,⟨Z1800,(R Z5486 u87 87),Z1800,Z1800⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6726 u108 108),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4825 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2107 u42 42),Z5778,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),Z7096,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4010 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨Z2347,Z6112,Z2347,Z2347⟩,⟨Z3177,(R (R Z7256 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4330 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1538 96),(R (R Z5274 u84 84) u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2537 113),Z6519,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7846 u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z723,Z4688,Z723,Z723⟩,⟨Z1832,Z5515,Z1832,Z1832⟩,⟨Z2753,(R (R Z6760 u18 18) u82 82),Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z4880 u72 72) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2179 106),Z5834,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3050 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4158,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,Z5168,Z1398,Z1398⟩,⟨(R u102 Z2382 102),Z6156,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3208,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z586 12),Z4400,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5307 u84 84) u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2595 49),(R Z6584 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3392⟩,⟨⟨(R u79 Z750 79),(R Z4722 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z5564,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6834 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3855,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1288,(R Z4903 u72 72),Z1288,Z1288⟩,⟨Z2211,(R Z5870 u120 120),Z2211,Z2211⟩,⟨Z3093,(R (R Z7219 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),(R Z4202 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,(R (R Z5210 u84 84) u87 87),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6196 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z7567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4458 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u42 42),(R Z5431 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6667,Z2645,Z2645⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4769 u72 72) u84 84) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5613,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2914 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R (R Z4810 u72 72) u87 87) u120 120),Z979,Z979⟩,⟨(R u104 Z2013 104),Z5703,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2986 u42 42),(R (R Z7042 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3907 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,(R (R Z5099 u87 87) u120 120),Z1330,Z1330⟩,⟨Z2295,(R (R Z6035 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4244 u84 84) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5243 u84 84),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2524 49),(R Z6275 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7694,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z704,Z4585,Z704,Z704⟩,⟨Z1812,(R Z5498 u87 87),Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z6737,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1111 86),(R Z4834 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2113 106),Z5782,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3013,Z7117,Z3013,Z3013⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4036 u72 72),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1370,Z5126,Z1370,Z1370⟩,⟨Z2358,Z6128,Z2358,Z2358⟩,⟨Z3186,(R (R Z7261 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z556 79),(R Z4348 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1542 96),(R Z5288 u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2543 49),Z6540,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩,⟨⟨(R u15 Z731 15),Z4696,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u40 40),Z5520,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6764,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1256,(R (R Z4891 u72 72) u120 120),Z1256,Z1256⟩,⟨(R (R u106 Z2183 106) u108 108),Z5856,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,Z4174,Z364,Z364⟩,⟨(R u12 Z1408 12),Z5179,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u106 Z2386 106),Z6168,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3214,(R (R Z7288 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u12 Z590 12),Z4408,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5311 u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6595,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3397⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4732,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1894 u38 38),Z5576,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6851 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3635⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨Z1294,(R Z5061 u84 84),Z1294,Z1294⟩,⟨(R Z2236 u108 108),(R Z5934 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3101,(R (R Z7224 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R Z4214 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,(R (R Z5217 u84 84) u87 87),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6204 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7585,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5440 u87 87) u120 120),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2664,(R Z6679 u108 108),Z2664,Z2664⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4774 u72 72) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5628,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4814 u72 72),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2061 104),Z5762,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2991 u42 42),(R (R Z7047 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3982 u72 72) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1338 u82 82),Z5105,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2313,Z6079,Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4249 u84 84),Z512,Z512⟩,⟨(R u96 Z1530 96),(R Z5248 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2528 113),Z6348,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z7708,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4636,Z710,Z710⟩,⟨Z1817,(R (R Z5503 u87 87) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1122 86),(R Z4844 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2128,(R Z5786 u120 120),Z2128,Z2128⟩,⟨(R u63 Z3025 63),Z7167,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4046 u72 72),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1388 u95 95),Z5149,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6136,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3195,(R (R Z7266 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4358 u87 87) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u86 Z1546 86),(R Z5299 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2549 49),Z6555,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3325⟩,⟨⟨(R u15 Z739 15),Z4708,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),Z5545,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6776,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1268,(R (R Z4895 u72 72) u120 120),Z1268,Z1268⟩,⟨(R u106 Z2187 106),(R Z5860 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3073,(R (R Z7194 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4182,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 Z1427 96),(R Z5187 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6183 u18 18) u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3220,(R (R Z7292 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),(R Z4412 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5421 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6615,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3418⟩,⟨⟨(R u15 Z762 15),(R Z4755 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R Z5581 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2870,(R Z6875 u108 108),Z2870,Z2870⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3873,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1301,(R Z5068 u84 84),Z1301,Z1301⟩,⟨Z2241,(R (R Z5964 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3112,(R (R Z7228 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R Z4229 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1493,(R (R Z5221 u84 84) u87 87),Z1493,Z1493⟩,⟨(R Z2475 u40 40),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3245 63),Z7637,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z679,Z4498,Z679,Z679⟩,⟨Z1782,(R Z5467 u87 87),Z1782,Z1782⟩,⟨Z2668,Z6695,Z2668,Z2668⟩,Z3464⟩,⟨⟨Z923,(R (R Z4780 u72 72) u84 84),Z923,Z923⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5644 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3697⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27553 ok27553)
