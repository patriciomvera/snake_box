import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s35808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 990868890009763852) (lf 57349)) (node (lf 4362346513) (lf 1135026965952036954) (lf 8117513257211776352326) (lf 4362346513)) (node (lf 16040714439) (lf 9297996782744185028662) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 129755190755364) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 117660831105059) (lf 8707709960891962720276) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 927851479636181008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 119854284357696) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 990895278490615868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677893651) (lf 927848736091652124) (lf 118760543928356) (lf 1677893651)) (node (lf 9224227824150620029082) (lf 9298059816646293913624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 122607492284424) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1062964973599031378) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 102265520652346) (lf 990899676335603768) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 9298140883638609985564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 81370236092436) (lf 15638257865) (lf 15638257865)) (node (lf 3326259) (lf 846774590507466760) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204359) (lf 3342691) (lf 8707709956493916209164) (lf 1204359)) (node (lf 160535408844834) (lf 900803493189845008) (lf 1062977069904658536) (lf 160535408844834)) (node (lf 63228026183699) (lf 8265069186607118663734) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986798679) (lf 118760074952742) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944059559941) (lf 107214597963792) (lf 8560199058696801173524) (lf 15944059559941)) (node (lf 31339772796951) (lf 702645109048705048) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 8265123239698251857992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484317) (lf 990899676537126980) (lf 16980484317) (lf 16980484317))) (node (node (lf 3691175955) (lf 100060054863918) (lf 118758396330022) (lf 3691175955)) (node (lf 16980091067) (lf 9298167903037351002136) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 14967046152) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 1062977068226936936) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 7305793462074738245692) (lf 85837127663781805736230924)) (node (lf 15638012103) (lf 1135007169977434158) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 909832138022010900) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 882808885621522440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 8560280119092047478796) (lf 4630683653)) (node (lf 1400875) (lf 1116978477548142608) (lf 1400875) (lf 1400875)) (node (lf 186923151294484) (lf 1008908577555349562) (lf 186923151294484) (lf 186923151294484)) (node (lf 1693423836756623416) (lf 1004423674591936554) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5301739535) (lf 138549404860432) (lf 882798990016725028) (lf 5301739535)) (node (lf 1107989974220161190) (lf 83570400280600) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890977949) (lf 1008919573745631310) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 122610043633734) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188949) (lf 113262784528430) (lf 972885283060613162) (lf 31338296188949)) (node (lf 96718788228421268288241696) (lf 819740898383806492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 860278797688422412) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 846758097832804360) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 138549404860480) (lf 8560235109484052758588) (lf 778273)) (node (lf 15772278987) (lf 138546787123246) (lf 15772278987) (lf 15772278987)) (node (lf 1941739) (lf 1062930883168428052) (lf 1941739) (lf 1941739)) (node (lf 3342663) (lf 945864778902454280) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 7231925398996240449556) (lf 13355901063)) (node (lf 1941693) (lf 963870381587218448) (lf 1941693) (lf 1941693)) (node (lf 123709622509769) (lf 9298276008120105762874) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255332443) (lf 122608700391480) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 981891931351760920) (lf 882808885621522468) (lf 3422724115)) (node (lf 33539064422427) (lf 837753101091291160) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 105014501302310) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1004423676739420234) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378251) (lf 138549404860462) (lf 8117450195821876772914) (lf 1946378251)) (node (lf 13490495621) (lf 85769423683612) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 909804096918732812) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 14495809544) (lf 3326247) (lf 3326247))) (node (node (lf 1564827) (lf 1117005970372755534) (lf 8117477227315245695044) (lf 1564827)) (node (lf 1941701) (lf 1117010363385823278) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723052) (lf 122608834625572) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227987) (lf 1062977062656868360) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 846753699786588172) (lf 548869)) (node (lf 15100813469) (lf 1117015865977405536) (lf 1062968272603676742) (lf 15100813469)) (node (lf 1695945) (lf 981884780365217846) (lf 1695945) (lf 1695945)) (node (lf 2072819) (lf 860285396503117862) (lf 2072819) (lf 2072819))) (node (node (lf 5033517067) (lf 136352529055779) (lf 972885281584218132) (lf 5033517067)) (node (lf 12282388627) (lf 1135017065582231568) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1135030259721961536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025499227553884) (lf 891820484734795844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182728842672787832836) (lf 981891931620196380) (lf 118761349333028) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 927825093638864920) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 107758515421192) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 120960775348316) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 927843788759089210) (lf 118760543928376) (lf 33537051025429)) (node (lf 1646665) (lf 1116978477548830748) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 860280997248581652) (lf 16712016073) (lf 16712016073)) (node (lf 3178809) (lf 990889780730806280) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3342697) (lf 972885281047347212) (lf 1335443)) (node (lf 1368103) (lf 1008889885857349648) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 8265105215404137693238) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1044926379995160614) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094170578948) (lf 13086752784) (lf 8560235087493820203028) (lf 1206980094170578948)) (node (lf 65424767508503) (lf 8264843990133075312664) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057755) (lf 1008916275210747976) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 1044957722250641476) (lf 1056891) (lf 1056891))) (node (node (lf 10268893319) (lf 102259078152238) (lf 8707709970787567370278) (lf 10268893319)) (node (lf 16980091037) (lf 819740897712652316) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 127556167467016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 76968229961736) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 113260637044800) (lf 8117450201319434911804) (lf 121506840682645)) (node (lf 128107668906181) (lf 963872580610506798) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 945837291984273428) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 118759872757768) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 81367618846740) (lf 13221666949)) (node (lf 10994736881380318601250) (lf 4295344144) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12617996332616565440534) (lf 8265042167208377647162) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130793) (lf 882803389875388466) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301985295) (lf 107212584632344) (lf 846774590507466788) (lf 5301985295)) (node (lf 35737953558553) (lf 819738699360550936) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 9150566962934502342742) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 1044943978019749958) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 119859854393390) (lf 8560181056392919564330) (lf 10330320810210796666888)) (node (lf 565315) (lf 8264961085922410414108) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 860285394758287372) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 945837291111350280) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 981894683016511560) (lf 1062968271932588092) (lf 778267)) (node (lf 15772246155) (lf 109958679560238) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 105014769303588) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 118760812396552) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40133315338247) (lf 3506559) (lf 891794094777892884) (lf 40133315338247)) (node (lf 61026049810471) (lf 1135007169977434128) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441666201) (lf 1008916274136809536) (lf 119311441666201) (lf 119311441666201)) (node (lf 8255135803) (lf 122609640030264) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 1134996726496591896) (lf 118759872757796) (lf 5570256915)) (node (lf 67623924883483) (lf 927825091357048856) (lf 67623924883483) (lf 67623924883483)) (node (lf 1585320401457348640) (lf 76972189384712) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034785) (lf 1062960575552520266) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127827) (lf 878304194132918326) (lf 972886383109128242) (lf 6107127827)) (node (lf 47834057990151) (lf 900805694897848348) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454243913) (lf 118760074739724) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309867) (lf 91263223513096) (lf 3309867) (lf 3309867))) (node (node (lf 1826967) (lf 1008923975214694486) (lf 8560235113882099269700) (lf 1826967)) (node (lf 1941645) (lf 1117012562409111598) (lf 1941645) (lf 1941645)) (node (lf 7986896979) (lf 115461539381284) (lf 7986896979) (lf 7986896979)) (node (lf 3490133) (lf 7231790286609372577804) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3473761) (lf 990868890009927692) (lf 155659)) (node (lf 303139) (lf 138549404860528) (lf 1044953874362597450) (lf 303139)) (node (lf 15034073288) (lf 1135007169977516086) (lf 15034073288) (lf 15034073288)) (node (lf 2072805) (lf 882796792805621798) (lf 2072805) (lf 2072805))) (node (node (lf 13624254603) (lf 83567380201488) (lf 7453376399873705295892) (lf 13624254603)) (node (lf 133603213598867) (lf 1135024762163740688) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 7896134315027861192776) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050138345532) (lf 1004413780731969604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86321931657349) (lf 89620667564060) (lf 127557845188644) (lf 86321931657349)) (node (lf 1423172670715281436) (lf 8265105198911463276568) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990885) (lf 122608834625544) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 129756869156972) (lf 3211529) (lf 3211529))) (node (node (lf 51129237020685) (lf 1008908582051905594) (lf 118760812396600) (lf 51129237020685)) (node (lf 57729259970569) (lf 100059853537326) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1004406080929234964) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 107756703383560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3285391) (lf 972886380558991372) (lf 872488965)) (node (lf 10847144907794593103878) (lf 85764994203664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 1008906379606097974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 882810541734133802) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246853) (lf 117660831105040) (lf 1062968269248233492) (lf 10537246853)) (node (lf 65424633159703) (lf 819738698689396760) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 1135017065582559304) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 1062972120760156228) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 4496818222) (lf 846770192461004842) (lf 14429642899)) (node (lf 516155) (lf 927827290380156956) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 129749620613128) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 891789696731021320) (lf 3375385) (lf 3375385))) (node (node (lf 8117288054694580748428) (lf 119857706909760) (lf 7748524327043827548220) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 1135009369000722478) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 122610043224084) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 891820483057057800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 945837291111481364) (lf 1543577607)) (node (lf 15772115115) (lf 119852807602192) (lf 15772115115) (lf 15772115115)) (node (lf 135804250415303) (lf 7896134307331279798330) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018073) (lf 118760075051058) (lf 17249018073) (lf 17249018073))) (node (node (lf 9346855575561) (lf 83567178965016) (lf 103358120001572) (lf 9346855575561)) (node (lf 1405158271937331224) (lf 8043600154838469885976) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1135030266232520860) (lf 9150593986731289870426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 1062972120894373958) (lf 2023663) (lf 2023663))) (node (node (lf 119307817394325) (lf 123158389325870) (lf 8707773023381373927466) (lf 119307817394325)) (node (lf 1614019) (lf 7600896313666168111132) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 860290892316508172) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 1062930883167813640) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 1117002671837872200) (lf 7453376426261984362564) (lf 86441664369572614215221262)) (node (lf 1810635) (lf 981897974504865838) (lf 1810635) (lf 1810635)) (node (lf 7449960495) (lf 14965735460) (lf 7449960495) (lf 7449960495)) (node (lf 3260747) (lf 118761349333000) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852209157) (lf 107212584542232) (lf 1044916484390191124) (lf 40133852209157)) (node (lf 11142328850567594852366) (lf 1135009369000722448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136904298930329) (lf 963883575726948416) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980598971) (lf 14967046200) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 891820483057057828) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 1116976278525181976) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305049) (lf 122605478772744) (lf 15101305049) (lf 15101305049)) (node (lf 8657838145) (lf 118761349439570) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 882808885621522488) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 8265069172313467502620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 990868890211549196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 846770192460890120) (lf 3440943) (lf 3440943))) (node (node (lf 1318945) (lf 1135024764781297750) (lf 1062968272469459012) (lf 1318945)) (node (lf 1062970471896088716) (lf 1135030259721961518) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 14496292900) (lf 7718199347) (lf 7718199347)) (node (lf 3473751) (lf 8707529812508821061644) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 7305757406889440149516) (lf 1204357)) (node (lf 1368227) (lf 83565970915344) (lf 8560280157574954451026) (lf 1368227)) (node (lf 5839151123) (lf 900819988549009462) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 909832139229970470) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 10939121680) (lf 8560181044298291658772) (lf 13624500363)) (node (lf 1548437) (lf 1135030259721961488) (lf 1548437) (lf 1548437)) (node (lf 120410684874907) (lf 9298086864632337252424) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598973) (lf 118760410701892) (lf 16980598973) (lf 16980598973))) (node (node (lf 702645114753925252) (lf 1134996726765027356) (lf 1062977062656868388) (lf 702645114753925252)) (node (lf 1548475) (lf 981868289167409176) (lf 1548475) (lf 1548475)) (node (lf 1990887) (lf 115461539381256) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1044956066809110620) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 102262098124858) (lf 120960775323704) (lf 85837127537679366701088780)) (node (lf 13490512069) (lf 981884780365135918) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 1004410478975811604) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 14495973384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 8560235083095773691916) (lf 1409392645)) (node (lf 15503515783) (lf 900805692213133328) (lf 15503515783) (lf 15503515783)) (node (lf 6241689621) (lf 9298276005921082507318) (lf 6241689621) (lf 6241689621)) (node (lf 2039929) (lf 945860936517435434) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 123158389325840) (lf 846767993437601828) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 927825091356901400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 9298122896727891165262) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 945864786217418822) (lf 974943) (lf 974943))) (node (node (lf 7896026202252887867526) (lf 109955995164718) (lf 118758664765482) (lf 7896026202252887867526)) (node (lf 1564855) (lf 85769423536156) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 1004384090159480844) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 1044912086343319560) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 10939662400) (lf 8707755018878469062716) (lf 8117414157133615890572)) (node (lf 12175328513094792527882) (lf 119852807749678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868458) (lf 1044940126843371540) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 990899676335603720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 765693304271880212) (lf 4765048839)) (node (lf 1400973) (lf 138546786975760) (lf 1400973) (lf 1400973)) (node (lf 8191327264458147414166) (lf 981886980865081402) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 1044932977064927282) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 900827138058944536) (lf 14495973412) (lf 1224996691971784712)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1117015860944175200) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 118760812568650) (lf 1958079) (lf 1958079))) (node (node (lf 118757994471574) (lf 136350381572142) (lf 8117414167024857743410) (lf 118757994471574)) (node (lf 1613893) (lf 900805692213428252) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 891817738975625228) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 107756703219720) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 1008919577168183374) (lf 8560181070686570725444) (lf 1564833)) (node (lf 13624713357) (lf 1135020364117164078) (lf 13624713357) (lf 13624713357)) (node (lf 131407344877774) (lf 107758515421220) (lf 131407344877774) (lf 131407344877774)) (node (lf 3440975) (lf 127557845188616) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205143286557491204) (lf 107214866432035) (lf 7453331363877431509012) (lf 9740205143286557491204)) (node (lf 32439284424723) (lf 123151745286160) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117015867454570648) (lf 1135020364117164096) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846250171) (lf 882808887433527356) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 107212853215260) (lf 990899676335603748) (lf 12013756563)) (node (lf 138001260109979) (lf 8043681219631762702360) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397716005191840) (lf 105014500835336) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304157634784) (lf 1004423677276291154) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550627475) (lf 100066497790006) (lf 1062952873400696888) (lf 12550627475)) (node (lf 118210990497927) (lf 8265105201110486532124) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044872) (lf 1044957718492545036) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162419) (lf 118758664650760) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 119857707090010) (lf 972888583474593862) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 837769590544482358) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990835) (lf 122610311200804) (lf 1990835) (lf 1990835)) (node (lf 3391835) (lf 882782497342259212) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 1044912086343516172) (lf 90117)) (node (lf 6509830161) (lf 123156241973344) (lf 8560235114981610897478) (lf 6509830161)) (node (lf 13893165199) (lf 900819985864589366) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 129749620613156) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 119859854393379) (lf 7305793440084505690132) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 1008916274136809488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 1117012562409111616) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 1044957721713770556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946329107) (lf 963859940924637212) (lf 990900775847247908) (lf 1946329107)) (node (lf 9224227824150619963546) (lf 7896134288639582126104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 12818251784) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 1062964968028889170) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 107214866481210) (lf 1044942872669356088) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 1008892085954936860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 122605478903828) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 882803388063301640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3178857) (lf 7305793435686459179020) (lf 1597575)) (node (lf 1315106069256880132) (lf 927825091356721168) (lf 8707908158857985982556) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 927841586313281590) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 122610043371558) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887580933094851559428) (lf 102265520603152) (lf 8707773011286746021908) (lf 9887580933094851559428)) (node (lf 65424767508531) (lf 7379400274593406222360) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 981894677446475848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484285) (lf 1004423676336767044) (lf 16980484285) (lf 16980484285))) (node (node (lf 5838659603) (lf 107214597963822) (lf 7231970444888118886438) (lf 5838659603)) (node (lf 139100906021021) (lf 1116976278525575192) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 120959097602056) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 1062977062656868447) (lf 3408145) (lf 3408145))) (node (node (lf 86322065875085) (lf 109955995140131) (lf 7453367414664683094076) (lf 86322065875085)) (node (lf 128107668906183) (lf 102258876825646) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 891816085010481160) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 8707854071681992327180) (lf 4630814725)) (node (lf 32438747488267) (lf 1134992876326060048) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 102262098100282) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484920) (lf 1044940128319766570) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3154239499) (lf 138551552344080) (lf 909820588183601188) (lf 3154239499)) (node (lf 1107989974220161174) (lf 1116976278525034520) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 9150593980134220103758) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 990900782491205702) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 117658683621422) (lf 8117450191423830261802) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 7379517370382741323804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876165) (lf 747674510333100044) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 882786895388639240) (lf 3408159) (lf 3408159))) (node (node (lf 221207) (lf 138551552344128) (lf 8707809062073997606972) (lf 221207)) (node (lf 13893197963) (lf 927851479636181038) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 1062972117538930708) (lf 16980484325) (lf 16980484325)) (node (lf 3375433) (lf 118760543928328) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 8707664924895688933396) (lf 13356032135)) (node (lf 1941645) (lf 1008906378532012048) (lf 1941645) (lf 1941645)) (node (lf 136904298930391) (lf 927851479636181056) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332411) (lf 108864469516344) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 891816085010481188) (lf 5570207763)) (node (lf 67624059232299) (lf 9150422813661565763608) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 107764958093380) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 1044946177043005514) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 138546787147822) (lf 8560172053591711318066) (lf 3959660571)) (node (lf 1026930679425286276) (lf 1116978477548437532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 945860934504169484) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 120952453365768) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 8560199085085080240196) (lf 1826971)) (node (lf 1613965) (lf 1135024762163740718) (lf 1613965) (lf 1613965)) (node (lf 1657395039200723048) (lf 111063492804644) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293523) (lf 666609713080860684) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 882782497342423052) (lf 90119)) (node (lf 15100813465) (lf 1135030262339436640) (lf 8560280150977884684358) (lf 15100813465)) (node (lf 1843407) (lf 1008906378532094006) (lf 1843407) (lf 1843407)) (node (lf 16980582629) (lf 105014500982822) (lf 16980582629) (lf 16980582629))) (node (node (lf 9597722763) (lf 138549404860483) (lf 8117450179329202356244) (lf 9597722763)) (node (lf 16308953267) (lf 981897974504865808) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 136347495825472) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227553852) (lf 1004411581708681284) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86321931657363) (lf 1008892084880695324) (lf 990907372917112868) (lf 86321931657363)) (node (lf 68723839311931) (lf 9150512885654113337368) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 122608700391432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 122610312216668) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 963877535123947578) (lf 990900775847247928) (lf 33537051025421)) (node (lf 57729259987013) (lf 1134992876326748188) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 1004396185324437524) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211577) (lf 1044932977064558600) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3178861) (lf 8117450174931155845132) (lf 1597587)) (node (lf 30239724199943) (lf 83570400100368) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 963870383332311094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1062954526560845862) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094371930116) (lf 109964249595920) (lf 8707809040083765051412) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 702645112269930520) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 9150593976835685220424) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 1062957271447273535) (lf 1056887) (lf 1056887))) (node (node (lf 12282175639) (lf 107214866432046) (lf 972885282792177702) (lf 12282175639)) (node (lf 16980091037) (lf 837755296490569756) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 127550328922120) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 76969572139016) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 113262784528448) (lf 8560172059089269456956) (lf 103914386137229)) (node (lf 15638143177) (lf 1008908577555300398) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 1004418175557320724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 990895278289027080) (lf 3522881) (lf 3522881)))) (node (node (node (lf 107762072780933) (lf 3473785) (lf 846758097832935444) (lf 107762072780933)) (node (lf 10994736874783047434250) (lf 109955994992656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 900822187572265018) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130777) (lf 891817741525762098) (lf 16712130777) (lf 16712130777))) (node (node (lf 13892706443) (lf 878301993096364056) (lf 882803388063301668) (lf 13892706443)) (node (lf 66524816023607) (lf 7379517368183718068248) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 9298140915524447191126) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 1044943972181205062) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598996) (lf 123151745138723) (lf 972888581595545642) (lf 10330428900450345598996)) (node (lf 581699) (lf 819740901605031964) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 801717705861644300) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 118757188075528) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 1008916278633300040) (lf 8560280145480326545468) (lf 188431)) (node (lf 129207314800843) (lf 1117002666804314158) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 105015306240036) (lf 7584211047) (lf 7584211047)) (node (lf 3162443) (lf 990902974870536200) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852209159) (lf 3539327) (lf 909808493555810324) (lf 40133852209159)) (node (lf 61026049810447) (lf 102258876825616) (lf 61026049810447) (lf 61026049810447)) (node (lf 136903762043033) (lf 109958679560256) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599027) (lf 14496030776) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 89620667023388) (lf 990895278289027108) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 981868287690801176) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 122604941836296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 1062960569982378058) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 100066497396790) (lf 8560181060790966075442) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 9150485866255372320796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755017) (lf 118756651819020) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326251) (lf 945847186716147720) (lf 3326251) (lf 3326251))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 8707809066472044118084) (lf 1564815)) (node (lf 15906611397) (lf 1135026961187029038) (lf 15906611397) (lf 15906611397)) (node (lf 7986896947) (lf 115455096930340) (lf 7986896947) (lf 7986896947)) (node (lf 3359063) (lf 7305577262904345001996) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1044912086343680012) (lf 77978150488493595035746308)) (node (lf 319523) (lf 138551552344176) (lf 8707908148962381332554) (lf 319523)) (node (lf 1728595) (lf 7896107283534492270646) (lf 1728595) (lf 1728595)) (node (lf 138555110080740) (lf 1004410480183771174) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11476787339) (lf 107212584452112) (lf 7748524305053594992660) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 1008926169741606928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 8043708267617806041160) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498287898684) (lf 945863686705791044) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10537345173) (lf 107212853608476) (lf 129756868476964) (lf 10537345173)) (node (lf 1423205656265465914) (lf 963853890657894424) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876163) (lf 111063492804616) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 129756868477023) (lf 3227913) (lf 3227913))) (node (node (lf 51131384569877) (lf 1008913531397734458) (lf 1062960569982206008) (lf 51131384569877)) (node (lf 1477237857281687620) (lf 900819985864507438) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742763) (lf 882786895388991508) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 108856349229064) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 8117459182130410602508) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 819740897712504848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241804357) (lf 9150593966940080570422) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 882798991828877354) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 119857706909712) (lf 8560280123490093989908) (lf 10537246853)) (node (lf 93696104730989123407855654) (lf 837753097467314200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 9298276015816687157320) (lf 8389402717) (lf 8389402717)) (node (lf 1007727) (lf 909835989198389318) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 13086752814) (lf 882798990016839722) (lf 12282159239)) (node (lf 516151) (lf 963856087935991836) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 129757338238984) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 945832893064773640) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939732) (lf 119859854393408) (lf 972886383780216892) (lf 8117414157133615939732)) (node (lf 50033081278475) (lf 109955995140142) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 990896931314827284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 909834881834975240) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 118757188206612) (lf 2617319431)) (node (lf 15771984011) (lf 123151745138704) (lf 15771984011) (lf 15771984011)) (node (lf 119311441649815) (lf 8265069188806141919290) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016089) (lf 118759201955890) (lf 16712016089) (lf 16712016089))) (node (node (lf 18143082815497) (lf 89620398735384) (lf 107756703383588) (lf 18143082815497)) (node (lf 1405189058732695606) (lf 8264961083723387158552) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826911) (lf 9298167939321234718810) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 945866978798223434) (lf 2023647) (lf 2023647))) (node (node (lf 87971199107220) (lf 10939662382) (lf 990910676686569514) (lf 87971199107220)) (node (lf 1630403) (lf 8264979100320919928860) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 882810539720867852) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 93461307228168) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 1135017070347386952) (lf 7748524331441874059332) (lf 1319067)) (node (lf 1941707) (lf 1008919572671741998) (lf 1941707) (lf 1941707)) (node (lf 7449731119) (lf 105015977410596) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 990907372917112840) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 89620667195420) (lf 1062930883168108564) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 109955995140112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903761928345) (lf 1008919572671742016) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846315739) (lf 129755190755384) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 909834881834975268) (lf 14161191059)) (node (lf 103916399648923) (lf 1134990677303099416) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304993) (lf 12818087944) (lf 15101304993) (lf 15101304993)) (node (lf 17249050873) (lf 122610043732050) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 891816085010481208) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 9150512887853136592924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 1004423672578670604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 882798990016725000) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 8560280149878373056580) (lf 2214830105)) (node (lf 1695823) (lf 136347495825454) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 14967046180) (lf 2023667) (lf 2023667)) (node (lf 3490135) (lf 747674506507878412) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 972880883000770572) (lf 1335429)) (node (lf 1400995) (lf 819738698689216528) (lf 8707908153360427843666) (lf 1400995)) (node (lf 7718264915) (lf 9150485880549023481910) (lf 7718264915) (lf 7718264915)) (node (lf 8121147447) (lf 909818390569893926) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 4496670736) (lf 8707754996888236507156) (lf 7453250302387237781643)) (node (lf 12617924756) (lf 702645107840745496) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675210) (lf 8265105225299742343240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050861) (lf 118760409915460) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 6936741474914936373286) (lf 1237015)) (node (lf 12685107357) (lf 9298140881439586730008) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 115455096930312) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 1044957723861254236) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 107214866874426) (lf 127557845188664) (lf 85837127663781805736280084)) (node (lf 119310502125765) (lf 1008906378532012078) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 891817739512496148) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 120952453529608) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 990910674673303564) (lf 2483134469)) (node (lf 1035927981061849222) (lf 981870486713761808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186923151409220) (lf 900822184887844922) (lf 186923151409220) (lf 186923151409220)) (node (lf 66528440295481) (lf 118760074985514) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973579) (lf 10939662352) (lf 118758396182564) (lf 1140973579)) (node (lf 100617327796375) (lf 963853888912736280) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861148) (lf 8265123242996786741326) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 945864779774967878) (lf 909407) (lf 909407))) (node (node (lf 1253401) (lf 109964249595950) (lf 8707709972986590625834) (lf 1253401)) (node (lf 35738222010401) (lf 1116978477548290076) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908965) (lf 105012755988492) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 1062926485121237000) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 13087146048) (lf 8117477222917199183932) (lf 270363)) (node (lf 12175328519691862294538) (lf 123151745286190) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 1044916484390510612) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 1044942872669356040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 7231889370199221420052) (lf 11208351879)) (node (lf 1941675) (lf 100059853537296) (lf 1941675) (lf 1941675)) (node (lf 9076798002144061571222) (lf 9150566947541339553850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 1062954527366152242) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971768328) (lf 927848735823216664) (lf 120952453529636) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 837753097870065688) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1135030259722092640) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 122610043666506) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757994471572) (lf 136347495456814) (lf 8707709977384637136946) (lf 118757994471572)) (node (lf 6778593349) (lf 927827290380304412) (lf 6778593349) (lf 6778593349)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 108856349065224) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 8707755023276515573828) (lf 1826977)) (node (lf 15906611403) (lf 981902372551442478) (lf 15906611403) (lf 15906611403)) (node (lf 62129856946281) (lf 122608700391460) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 129756868476936) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205143287027277828) (lf 13086752803) (lf 972880883537641492) (lf 9740205143287027277828)) (node (lf 63225878470707) (lf 7516717072) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117012018962432152) (lf 1008923970718318656) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846119099) (lf 909830485197799484) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 900809546141335580) (lf 1044942872669356068) (lf 14161240211)) (node (lf 138001260044443) (lf 8265042148516679974936) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 91265840758792) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1044950575089516626) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 107214598438966) (lf 891820483057057848) (lf 14698111123)) (node (lf 127008023109831) (lf 9150548916650155622428) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 1062954524816015372) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195187) (lf 990885382684229640) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 119859854573658) (lf 8560199086184591867974) (lf 2214797329)) (node (lf 13893198023) (lf 7379535399074901999670) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 127556167467044) (lf 16577880275) (lf 16577880275)) (node (lf 3473755) (lf 891789696731217932) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 1062926485121433612) (lf 155653)) (node (lf 6510092321) (lf 123158389456992) (lf 990910678565617734) (lf 6510092321)) (node (lf 131405532717255) (lf 927841584031465526) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582643) (lf 129757338239012) (lf 16980582643) (lf 16980582643))) (node (node (lf 2885902347) (lf 123158389325859) (lf 7453367392674450538516) (lf 2885902347)) (node (lf 92487031319406406267060242) (lf 109958679560208) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398212635) (lf 123152819290176) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889492541) (lf 1062952873400983612) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946361877) (lf 963877533110681628) (lf 1044943972181000228) (lf 1946361877)) (node (lf 9224227823600260169882) (lf 8043708241229526974488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 14965735432) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1062972121699680338) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 900822190994817082) (lf 1062957271447273528) (lf 1286173)) (node (lf 8486466154191170060422) (lf 9150593952646429409308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 860278798225293332) (lf 16712016101) (lf 16712016101)) (node (lf 3424567) (lf 891810587452260360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3211625) (lf 7453367388276404027404) (lf 1204363)) (node (lf 1315106069256880132) (lf 963853888912556048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 9150512902146787754038) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 990896932522786854) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206973497100812292) (lf 107214866432016) (lf 972892978165727252) (lf 1206973497100812292)) (node (lf 31339772698647) (lf 7600761203478323494936) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 9150566955237920948296) (lf 1810525) (lf 1810525)) (node (lf 16980353213) (lf 1044942878508122180) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838921751) (lf 102258474074147) (lf 7453331373773036159014) (lf 5838921751)) (node (lf 1548445) (lf 1134990677303492632) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 120952655151112) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 1062977070374420584) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 109955995164736) (lf 7748515319844572790844) (lf 121506572230805)) (node (lf 14564270277) (lf 900822184887795758) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 909830483788398600) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 8707908114877520871436) (lf 10000375941)) (node (lf 58827831894059) (lf 100059182383120) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 1116994970222854202) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259417144) (lf 97862910672946) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723147) (lf 878287699444989976) (lf 118758664650788) (lf 5301723147)) (node (lf 1107989974220062870) (lf 1134990677302951960) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 9298167932724164952142) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 990900776048754758) (lf 2105567) (lf 2105567))) (node (node (lf 31338296188937) (lf 117660831105070) (lf 8560172049193664806954) (lf 31338296188937)) (node (lf 11806492703664705568800) (lf 7600878299267658596380) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1004393985764278284) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 891794094777597960) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 927851487487967304) (lf 990910677894529084) (lf 221199)) (node (lf 15772377291) (lf 981894675969933358) (lf 15772377291) (lf 15772377291)) (node (lf 1941733) (lf 105014500835364) (lf 1941733) (lf 1941733)) (node (lf 3424585) (lf 990900775847247880) (lf 3424585) (lf 3424585)))) (node (node (node (lf 891803995751956615) (lf 3441023) (lf 846758097833099284) (lf 891803995751956615)) (node (lf 129754989936780) (lf 100063074762768) (lf 129754989936780) (lf 129754989936780)) (node (lf 123709622509721) (lf 963880277192015936) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255266907) (lf 122608834625592) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422740499) (lf 107212585173016) (lf 909830483788398628) (lf 3422740499)) (node (lf 32439015923739) (lf 9297996766251510611992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 14497079391) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 1044946171204460618) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 138551552344110) (lf 8707746006181656166450) (lf 6107144219)) (node (lf 1630279) (lf 7600959364060951412764) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 945832893937762316) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 127550328438792) (lf 3195179) (lf 3195179))) (node (node (lf 1237135) (lf 981902377450422358) (lf 972892981386952772) (lf 1237135)) (node (lf 1941725) (lf 1008926169741606958) (lf 1941725) (lf 1941725)) (node (lf 1657395039200706664) (lf 111057050353700) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3391829) (lf 666609714423037964) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 891789696731381772) (lf 155655)) (node (lf 123156108116120) (lf 1135030264486920288) (lf 8707854103567829532742) (lf 123156108116120)) (node (lf 15101190345) (lf 100063074844726) (lf 15101190345) (lf 15101190345)) (node (lf 2072825) (lf 860290894061338662) (lf 2072825) (lf 2072825))) (node (node (lf 10403029131) (lf 83565232717840) (lf 8560172037099036901396) (lf 10403029131)) (node (lf 12550824083) (lf 1008919572671741968) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 138546787516480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227422780) (lf 909834889686761540) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10268876947) (lf 1008895937198424092) (lf 1044950569250865188) (lf 10268876947)) (node (lf 68723570860061) (lf 9298086838244058185752) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 108864469516296) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 127557845188703) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 981886984287633466) (lf 1044943972181000248) (lf 18143888187405)) (node (lf 40136939708425) (lf 9298275991627431346204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 122605479067668) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 1062947375842476040) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 8560172032700990390284) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1116976278524854288) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089988771729391762) (lf 8265123229802647207990) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 1062972118746890278) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 113260637044752) (lf 990910675210174484) (lf 10537246859)) (node (lf 65424633258023) (lf 9150287705672744402968) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 9298167929425630068808) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 1062957277017636932) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 4295344163) (lf 972886382303821862) (lf 14429659287)) (node (lf 1564735) (lf 85766202310684) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 127558314950664) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 846753699786227720) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 117658683621440) (lf 8707746011679214305340) (lf 121506572181645)) (node (lf 1044953874296258756) (lf 102262098051118) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 118760074805268) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 1044938474622779400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 882786895388770324) (lf 1105927)) (node (lf 10994736881380117200906) (lf 113254932529168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 9150485882748046737466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456473) (lf 909832140035276850) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706439) (lf 837759151089598488) (lf 118759201587236) (lf 13892706439)) (node (lf 66524279136281) (lf 7600878297068635340824) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 1117010363386036310) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 1062958376529264710) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598984) (lf 123156241842222) (lf 8117477213021594533930) (lf 10330428900450345598984)) (node (lf 614467) (lf 9150404801462079504412) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 105012756152332) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 990873288056143880) (lf 3178789) (lf 3178789))) (node (node (lf 778263) (lf 1008916280780783688) (lf 8707854098070271393852) (lf 778263)) (node (lf 8634058124478159274122) (lf 1135017065582231598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 122607492284452) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 1044946171204288520) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13745036271621) (lf 13086515216) (lf 118757188370452) (lf 13745036271621)) (node (lf 11142112669538808283150) (lf 900822184887795728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136904298930377) (lf 1117002666804314176) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980599019) (lf 14497079352) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 107212853067804) (lf 1044938474622779428) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1008889885857677336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 105013292728328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1062972121162809418) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107127819) (lf 107214598045750) (lf 990910677223440434) (lf 6107127819)) (node (lf 98530627489893313900199942) (lf 9298059818845317169180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 122610043158540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 118758396182536) (lf 3359023) (lf 3359023))) (node (node (lf 1826959) (lf 117660831318102) (lf 990910678431400004) (lf 1826959)) (node (lf 14832672909) (lf 123152819290158) (lf 14832672909) (lf 14832672909)) (node (lf 8255332435) (lf 122609640030244) (lf 8255332435) (lf 8255332435)) (node (lf 3408215) (lf 972858892767887372) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1062926485121597452) (lf 1106053)) (node (lf 352291) (lf 1135043458626453624) (lf 990910679370924114) (lf 352291)) (node (lf 6107619411) (lf 8043681236124437119030) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 891817740720455718) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 89620666875920) (lf 972886381095862292) (lf 11476885643)) (node (lf 1548467) (lf 1135026961187029008) (lf 1548467) (lf 1548467)) (node (lf 121510733439131) (lf 8265069196502723313736) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599021) (lf 945863680263340100) (lf 16980599021) (lf 16980599021))) (node (node (lf 10268876933) (lf 1116982328255512604) (lf 1044956066809085988) (lf 10268876933)) (node (lf 1423205656064114716) (lf 9150548914451132366872) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876131) (lf 111057050353672) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 129757339123820) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 102262098051107) (lf 118761349333048) (lf 51131384569869)) (node (lf 1477220814650114056) (lf 927841584031383598) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8255266891) (lf 882810540257738772) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 111055640920072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 8560181039900245147660) (lf 2483101701)) (node (lf 12282290311) (lf 837755296490422288) (lf 12282290311) (lf 12282290311)) (node (lf 6241804309) (lf 9298167919530025418806) (lf 6241804309) (lf 6241804309)) (node (lf 16577650871) (lf 909832139498405930) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155205) (lf 119859854393360) (lf 8707854076080038838292) (lf 1155205)) (node (lf 93696104730989123407855638) (lf 83567179055128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 8043744299713359953998) (lf 6510321693) (lf 6510321693)) (node (lf 1007711) (lf 909835982755938374) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 109955994992675) (lf 909820588183715882) (lf 14429642887)) (node (lf 516143) (lf 981870486713909276) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 860268902083624972) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 118756651139080) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 123156241842240) (lf 8117459208518689669180) (lf 8117414157133615939724)) (node (lf 12175328519692063694914) (lf 113254932676654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 990873288258060308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 945863679390810120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 990873288056274964) (lf 4764803079)) (node (lf 1053944578863022218) (lf 7516569616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164807) (lf 9298086856935755857978) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185305) (lf 990896933328093234) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1224988445433233416) (lf 83567380529176) (lf 108856349229092) (lf 1224988445433233416)) (node (lf 1405189058262908952) (lf 819738702581776408) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 794719) (lf 1117012562409291866) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1004418179181199434) (lf 2023615) (lf 2023615))) (node (node (lf 972865490711134356) (lf 13087146030) (lf 846774590507515954) (lf 972865490711134356)) (node (lf 1663171) (lf 837755300114546716) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 882782499154460684) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 3758391304) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 963883583041880142) (lf 972886384317087812) (lf 1319063)) (node (lf 1663117) (lf 113257214492718) (lf 1663117) (lf 1663117)) (node (lf 16040943823) (lf 103360468844580) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 1044950569250865160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 13086605347) (lf 7231970434992514236436) (lf 9739988966106397196292)) (node (lf 91277957943849737030778894) (lf 113254932676624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117015867454570696) (lf 113257214492736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315707) (lf 129757338239032) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 945863679390810148) (lf 12013723795)) (node (lf 102816351084699) (lf 7600959361861928157208) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821465) (lf 6375637000) (lf 17248821465) (lf 17248821465)) (node (lf 17249050849) (lf 990907379560972370) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 981891933365026870) (lf 118759872757816) (lf 12550643867)) (node (lf 118211393167559) (lf 9298086840443081441308) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 1044940126306500620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 891806189405683720) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 1008926174237950042) (lf 8707908145663846449220) (lf 2214830097)) (node (lf 43435743043599) (lf 138546787516462) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056435) (lf 120959097602084) (lf 2056435) (lf 2056435)) (node (lf 3539287) (lf 76969572335628) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 8117414146134136815628) (lf 1597573)) (node (lf 1466531) (lf 837753097467133968) (lf 1044956074325377116) (lf 1466531)) (node (lf 6107586579) (lf 9298059833138968330294) (lf 6107586579) (lf 6107586579)) (node (lf 7986896983) (lf 945860936248999974) (lf 7986896983) (lf 7986896983))) (node (node (lf 1155085) (lf 13086605328) (lf 972888580119150612) (lf 1155085)) (node (lf 1499191) (lf 6715317487938654404632) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 963880278936961096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 122610043617348) (lf 17249050845) (lf 17249050845))) (node (node (lf 3691192343) (lf 100059182383139) (lf 6936777503711955402790) (lf 3691192343)) (node (lf 16980091067) (lf 1008889886931681304) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 122609640030216) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 1062970471157170268) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 1116994973108994106) (lf 129756868476984) (lf 85837127663781805736280076)) (node (lf 128106595147973) (lf 100063074762798) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 891794096455729172) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 127550328602632) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 1044953870201847820) (lf 4630618117)) (node (lf 1908903) (lf 1008892084880637968) (lf 1908903) (lf 1908903)) (node (lf 186923151409172) (lf 927843783054721082) (lf 186923151409172) (lf 186923151409172)) (node (lf 70926621024313) (lf 118758665084970) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1140973575) (lf 13087146000) (lf 93462246801444) (lf 1140973575)) (node (lf 135801968418983) (lf 981868287690653720) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 9150566958536455831630) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 1004418178912763974) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 113254932529187) (lf 7305793452179133595690) (lf 13745439023113)) (node (lf 11806208975238779568160) (lf 1134992876326207516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 76972189581324) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 81366276538376) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 136350381572160) (lf 8560199080687033729084) (lf 270359)) (node (lf 99740291233317385788735498) (lf 7516717102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868452) (lf 1044957719029415956) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 1062957271447273480) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 7453250299084138692628) (lf 13355835527)) (node (lf 15906201741) (lf 900819985864507408) (lf 15906201741) (lf 15906201741)) (node (lf 9076798002144061472918) (lf 9298167921729048674362) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 1062972119552196658) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 963859940656201752) (lf 127550328602660) (lf 1204243)) (node (lf 33539064487963) (lf 7379535382582227583000) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843423) (lf 1135043453861691504) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 990902981514461258) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 136352529055790) (lf 7305793456577180106802) (lf 1269787)) (node (lf 4899512325) (lf 963856087936139292) (lf 4899512325) (lf 4899512325)) (node (lf 16040911015) (lf 1004411577950584844) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 111055640756232) (lf 3227943) (lf 3227943))) (node (node (lf 1269911) (lf 113260637323342) (lf 7748542345840383574084) (lf 1269911)) (node (lf 14832722061) (lf 1008923970718318638) (lf 14832722061) (lf 14832722061)) (node (lf 70926084186217) (lf 108864469516324) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490127) (lf 1044956066809085960) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 10939293760) (lf 8117414150532183326740) (lf 1138699)) (node (lf 11289668611578869858322) (lf 136347495432208) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1117015867454455960) (lf 117655261069376) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9298289549712696230074) (lf 118760075132988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 1062957271447273508) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 900803495874592792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 122606686879752) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1044950569250971730) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 945863679390810168) (lf 12550627467)) (node (lf 118211393151111) (lf 8265123215508996046876) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915977) (lf 1062926485121916940) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227955) (lf 1044928579017981960) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 1117012567442522202) (lf 8707773038774536716358) (lf 4362346521)) (node (lf 16040714443) (lf 7896044233139708969014) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 127550328922148) (lf 16577880243) (lf 16577880243)) (node (lf 3490139) (lf 909804095509135372) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 8707628891700623392780) (lf 286725)) (node (lf 10805813401) (lf 1117015863829921888) (lf 1044953874094161990) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 963870381587300406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040051) (lf 860280998456541222) (lf 2040051) (lf 2040051))) (node (node (lf 5033385995) (lf 123156241842243) (lf 7748515297854340235284) (lf 5033385995)) (node (lf 12550856883) (lf 1117002666804314128) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 1117015860944044096) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 891820491177246788) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677893637) (lf 981874339434151964) (lf 118760812396580) (lf 1677893637)) (node (lf 1548349) (lf 8265069170114444247064) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 107764957872136) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 120960776134748) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 900827140340645946) (lf 945864778902454328) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 9298167905236374257692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 1004393986301149204) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 118759201587208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7748515293456293724172) (lf 1597579)) (node (lf 1315106069256880132) (lf 981868287690473488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 9298086854736732602422) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1004423674323501094) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094371930122) (lf 10939269136) (lf 8117513229723985657876) (lf 1206980094371930122)) (node (lf 65424767508519) (lf 8043483061248158040088) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321755) (lf 9298140907827865796680) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513899808129212) (lf 1044942872669577284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893331) (lf 102265520603182) (lf 8117414160427787976742) (lf 10268893331)) (node (lf 2072765) (lf 9298275989428408090648) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 122610311200776) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 666609712007053320) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 109964249595968) (lf 972885284268572732) (lf 88521223348365)) (node (lf 15638012101) (lf 927843783054671918) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 945860935041040404) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 945859281344233480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 747678904554389524) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 102258474074128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672326) (lf 8043681238323460374586) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693423836756508728) (lf 882810542271004722) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 3154239495) (lf 89620398587928) (lf 1062942977795899428) (lf 3154239495)) (node (lf 9076653868811560468630) (lf 6863008534118911098904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 8265123247394833252438) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 1004423676470984774) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 119857706909742) (lf 8707746001783609655338) (lf 84626873552489231146975240)) (node (lf 1597507) (lf 7896026204447548293148) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 860280996711710732) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 909808493555515400) (lf 3473695) (lf 3473695))) (node (node (lf 516123) (lf 963880284506996808) (lf 1044953873423073340) (lf 516123)) (node (lf 14698504331) (lf 1008916274136809518) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 122606686879780) (lf 2072813) (lf 2072813)) (node (lf 3457353) (lf 1062958370958917640) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 882786895388934164) (lf 13745036271623)) (node (lf 25841409253391) (lf 1116992771199516688) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043081) (lf 981894675969933376) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255266875) (lf 111063492804664) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422773267) (lf 1116999920173121560) (lf 945859281344233508) (lf 3422773267)) (node (lf 67623924949035) (lf 900803493190172696) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922204) (lf 105012755791880) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 1044957722653294666) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 837769597188259894) (lf 7748524321546269409330) (lf 3959644179)) (node (lf 47834058006599) (lf 8265042150715703230492) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1004418175020449804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 129749620129800) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 981902379597906006) (lf 8117513256112264724548) (lf 1564823)) (node (lf 1810573) (lf 119854284357678) (lf 1810573) (lf 1810573)) (node (lf 1990771) (lf 122609103093796) (lf 1990771) (lf 1990771)) (node (lf 3424597) (lf 6936642381429482881036) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3440993) (lf 118756651499532) (lf 548871)) (node (lf 1335331) (lf 136352529055856) (lf 8707908146763358076998) (lf 1335331)) (node (lf 1843401) (lf 1116992771199598646) (lf 1843401) (lf 1843401)) (node (lf 2040037) (lf 882810541465698342) (lf 2040037) (lf 2040037))) (node (node (lf 11476770955) (lf 89620398407696) (lf 8707745989688981749780) (lf 11476770955)) (node (lf 16308986035) (lf 113257214492688) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 1135043453861691456) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 909834883244310596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 120960775323684) (lf 10537312403)) (node (lf 68723839311901) (lf 8043744270026546003992) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 108858027065352) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 127558315868264) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 981891933633462330) (lf 945866977925742648) (lf 33537050976269)) (node (lf 57729259986953) (lf 837769590141796398) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 846758100181942292) (lf 8255283307) (lf 8255283307)) (node (lf 3326265) (lf 103358120001544) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1089541) (lf 3342701) (lf 8707745985290935238668) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1134990677302771728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1089990970752647314) (lf 9150566945342316298294) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 860285396771553322) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155211) (lf 113262784528400) (lf 1044953870738718740) (lf 1155211)) (node (lf 65424633258007) (lf 9297861658262689251352) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 1117002666804641864) (lf 6241869853) (lf 6241869853)) (node (lf 1056863) (lf 1062957271447494724) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 10939269166) (lf 6936777505910978658346) (lf 12282159251)) (node (lf 532543) (lf 900805692213280796) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 129755190755336) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 882782497342062600) (lf 3293461) (lf 3293461))) (node (node (lf 6936696433977169445004) (lf 117660831105088) (lf 7453376421863937851452) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1116994970222805038) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 118757188689940) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1062952873400696840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 891794094777729044) (lf 1006706695)) (node (lf 12550758539) (lf 117653515911184) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748167) (lf 9298059835337991585850) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018089) (lf 909824987639660594) (lf 17249018089) (lf 17249018089))) (node (node (lf 113259295359110) (lf 878304192119652376) (lf 990889780730806308) (lf 113259295359110)) (node (lf 66524816023577) (lf 7896026202248525037592) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 1008926170815397978) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 1062958370959122502) (lf 2056383) (lf 2056383))) (node (node (lf 119307280507029) (lf 123151745310766) (lf 8560199070791429079082) (lf 119307280507029)) (node (lf 680003) (lf 7379535384781250838556) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 122604942196748) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 1044916484389896200) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 109964249923656) (lf 8707908141265799938108) (lf 778255)) (node (lf 1663173) (lf 963883575726948398) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 12818251812) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 1062960569982205960) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133315338245) (lf 10939293712) (lf 990873288056438804) (lf 40133315338245)) (node (lf 11142328850567594852390) (lf 1116994970222805008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709622395033) (lf 1135017065582231616) (lf 123709622395033) (lf 123709622395033)) (node (lf 16980599003) (lf 14496292920) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 1062952873400696868) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 83570400428056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922144) (lf 81370235961352) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 118761350226002) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 900827140072210486) (lf 1062968271261499442) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 7896134290838605381660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 990896930777956364) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 93462246801416) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627507527822) (lf 1117010368419266646) (lf 1044953873959944260) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 1117015860944044078) (lf 15906414733) (lf 15906414733)) (node (lf 8255332403) (lf 14497079332) (lf 8255332403) (lf 8255332403)) (node (lf 3424599) (lf 8559955859918876213260) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 7231970430594467725324) (lf 1138821)) (node (lf 417827) (lf 702645106632753168) (lf 1062968273408983122) (lf 417827)) (node (lf 7718232147) (lf 8265042165009354391606) (lf 7718232147) (lf 7718232147)) (node (lf 8121147495) (lf 1004411579695415334) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 107212852920336) (lf 8117459186528457113620) (lf 13624369291)) (node (lf 1466517) (lf 1117015860944044048) (lf 1466517) (lf 1466517)) (node (lf 138003407855819) (lf 927851481917931592) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 1004418178778546244) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537312389) (lf 1116999920441557020) (lf 1062970465587003428) (lf 10537312389)) (node (lf 1423205656265465884) (lf 8265123213309972791320) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925351) (lf 122609103093768) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1044956072647655516) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 102265521045562) (lf 1062964968028782648) (lf 85835946946058649289785356)) (node (lf 1477237857281687560) (lf 963870381587218478) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 115454224302088) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 8707754992490189996044) (lf 4630585349)) (node (lf 15503646887) (lf 85766202163216) (lf 15503646887) (lf 15503646887)) (node (lf 5570600981) (lf 1116992771199991862) (lf 5570600981) (lf 5570600981)) (node (lf 9150697582724241866934) (lf 909820589593149482) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286285) (lf 123156241842192) (lf 8707908119275567382548) (lf 1286285)) (node (lf 93696104730989123407757334) (lf 900803493190025240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 8265105228598277226574) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 1004413780866187334) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 109962102112302) (lf 945849385739550762) (lf 14429905047)) (node (lf 1564859) (lf 1008892084880785436) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 666609717040283660) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 990868890009567240) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 123158389325888) (lf 8560181066288524214332) (lf 8117414155484147122316)) (node (lf 12175256455500754599946) (lf 117653516058670) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639371844329750628) (lf 1004423673115541524) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 118760409694216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 1044916484390027284) (lf 2617434119)) (node (lf 1548459) (lf 136347495284752) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 8265123232001670463546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186392) (lf 1004423675128807474) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1224996691971784716) (lf 107212584779800) (lf 115454224302116) (lf 1224996691971784716)) (node (lf 1405189058732695576) (lf 9150404799263056248856) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778331) (lf 9298276025712291807322) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 118760813355082) (lf 1958111) (lf 1958111))) (node (node (lf 118757524684948) (lf 136347495284771) (lf 882803388063350834) (lf 118757524684948)) (node (lf 1728707) (lf 9150422815860589019164) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004410478438940684) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 103358119837704) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 981897981551394894) (lf 8117459212916736180292) (lf 1319055)) (node (lf 14832722117) (lf 1117005965339246638) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 107764957872164) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 120960775323656) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205138888510980100) (lf 10939293742) (lf 7305757411287486660628) (lf 9740205138888510980100)) (node (lf 1466419) (lf 117653516058640) (lf 1466419) (lf 1466419)) (node (lf 1008925627905540248) (lf 1117005965339246656) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16846250203) (lf 882810542942093372) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 89620667170844) (lf 118760409694244) (lf 14161207443)) (node (lf 138001260109995) (lf 7896107267041817853976) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272225) (lf 14965571592) (lf 15101272225) (lf 15101272225)) (node (lf 17249018081) (lf 990907373118521426) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 1008913531129298998) (lf 990895278289027128) (lf 14698127515)) (node (lf 127008023060679) (lf 8043744272225569259548) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 1044912086343999500) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 909820588183601160) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 1008926176385433690) (lf 7748542346939895201862) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 1135043453861691438) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990867) (lf 120952655151140) (lf 1990867) (lf 1990867)) (node (lf 3359067) (lf 846753699786424332) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 8560136003903971360780) (lf 1138823)) (node (lf 160531180961796) (lf 83567178874896) (lf 1062970472834891868) (lf 160531180961796)) (node (lf 63227757748243) (lf 7896134305132256542774) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 1004418176765280294) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944059559947) (lf 100066497314832) (lf 8117477200926966628372) (lf 15944059559947)) (node (lf 31339772796967) (lf 6862891440528599253016) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9298122893429356281928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050813) (lf 990899682979577924) (lf 17249050813) (lf 17249050813))) (node (node (lf 5838675991) (lf 100066497314862) (lf 846767993437749286) (lf 5838675991)) (node (lf 12685107357) (lf 9150593950447406153752) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 14496292872) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1062970465587028060) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663780156267462668) (lf 1116999922454822970) (lf 1044956066809086008) (lf 85837127663780156267462668)) (node (lf 14564270279) (lf 1116992771199516718) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 1004411578487455764) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 129749620293640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 1062968268711362572) (lf 2483200005)) (node (lf 1900710) (lf 85769423388688) (lf 1900710) (lf 1900710)) (node (lf 186922480205844) (lf 981886979388473402) (lf 186922480205844) (lf 186922480205844)) (node (lf 1693423836756623464) (lf 990896932791222314) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3154255887) (lf 136352529055760) (lf 846770192460890148) (lf 3154255887)) (node (lf 855784546461073558) (lf 1008889885857529880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103322218715) (lf 9298140911126400680014) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 118760544133190) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 113254932701230) (lf 7453367404769078444074) (lf 31337759301641)) (node (lf 11806492703664705601592) (lf 6863008536317934354460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1941733) (lf 122604942032908) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 81367618715656) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 136352529055808) (lf 8117513251714218213436) (lf 270351)) (node (lf 14698537163) (lf 136347495432238) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 1062954525352886292) (lf 16980484331) (lf 16980484331)) (node (lf 3293511) (lf 909835981346619400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 8117333085738890510356) (lf 11208417415)) (node (lf 1548429) (lf 927841584031383568) (lf 1548429) (lf 1548429)) (node (lf 9076798001593970114710) (lf 1135009369001164858) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 107764957872184) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 129749620293668) (lf 1543675923)) (node (lf 67624059232307) (lf 8043618169236979400728) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 122605479125012) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 990902975072010314) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 138546786975779) (lf 972885283597484082) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 1008892084880932892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 909832137485139980) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 115454224138248) (lf 3309863) (lf 3309863))) (node (node (lf 1269903) (lf 113262784806990) (lf 972888583340376132) (lf 1269903)) (node (lf 1810629) (lf 117655261069358) (lf 1810629) (lf 1810629)) (node (lf 1657386792662171752) (lf 108858027065380) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539279) (lf 1062970465587003400) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1812045835) (lf 109964249595939) (lf 8560136008302017871892) (lf 1812045835)) (node (lf 11289920815357227327522) (lf 138546787123216) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 1008926169741606976) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 118759873044540) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 927831143905607708) (lf 945864778902454308) (lf 1220629)) (node (lf 9224227824150620029098) (lf 9150485864056349065240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 105015306240008) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 1044957723190165586) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 1135007172595253302) (lf 118760409694264) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 981870488190664732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 105013292859412) (lf 16712016103) (lf 16712016103)) (node (lf 3277107) (lf 1062942977795899400) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 1135026963804553306) (lf 972892981521170502) (lf 6509830169)) (node (lf 13893197967) (lf 9150422830154240180278) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 127558314950692) (lf 16846315731) (lf 16846315731)) (node (lf 3539291) (lf 118756651335692) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p35808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1c0442f86ae10ba22bc4e108ad1166270845889f3137427c44a389be128a24fc4df093d127626f849c8943137c250532b86a64caa982c46926094bbe1ab92eea4eb138493a47cb86721f2a998c14b265f203c399c8490e651d0e3a181d08fe720543f9478590921e12996c06307594cae0318563070d4ca610e86710cd60a4a993c3390c5604ac161532589aa1bc427553238de212d4082930b25564c72990c309263d10b61ab842ca63f12d498b5305825a4c1298ec1f706124c6e0b1819a837b1ba426c9315082a1fdc3fc886110b2202c3f684eb037a112a98cc6e9096a4c2c0fc881703361cfe3d6873ea62f0814981531582de19a420a848ca62719c417f5051a0a243d4826843521f113be26a84eea623138426e8474a61f0ce409582bea61b203c423c849108d4c2e26a81f9096a13aa640cc7d082a3202984d3092616064c0ca8f26a6173d340c78f36a6133d0479681911f5510b6301842ca60f05cc05681aea60b1384318837708b910b607e842ca607135437884eb253a0d0a980c165082a122a97fc3550b5214a2180c33706014bf60e981dd02a54bee2c980810a16092c410876b8f3e1daa97cc1db03d2054a97bd2e9040e07740d952f581e610ba979d109086643da978c4e109ba11e2977c4df09c210a2976c5610aba1b6a140c21705014bae21b8fb6a5d3081c0a952e786ae03cc21652e58ce20c02971cfd7086a3f42828d2e320a210cc82a52e3887210dc88552e186ae10b296fc54b00aa15dc03c88270e2b202438a526f8bc61db6937876ca5bb02fc139470d8a9e17ac156850b04661c344104303866e0c0a96dc3370ce20c0a96cc17503694b5e36f868ca5ab14bc2bb52d3842a02041265207a40e47bc1c791d4a46f48dc1d6520787220e3490352d1a01e050c7f646bf8d921afc32b52cf8dc21a32966c12d08b5497e1a6859724be4b22965c3370bea17e417f52c9842a022412647b590121ed2963c1d303ba0562397c8090e5d1d9e28b85190cf91c9e10186ed09aa173c19a80bf05b2202c408886110761d043b6885f0e4e20e4962827301ae03642f085e30482153402980810062164c296824d0ed21d9c40488410e0e20743ae80130a1608cc090861f03a21af40ae865906054b162e78335017e09c2961c5e12583215c42c8834a57f1b941a044ed89aa1bb427652bd8a6a164c10a8081044e092c95dc7630e991bce95286f30db54ae61a984e309c20e1a3bcc0890495056e428877882af055c0ea815aa56f03f421842b586660ad295ac7110f614a6e197929aa56700dc1af52b18f424abe430876ca55b135427681992557203439cc8590e714aa60968158a54f178c93787d6a54b19b43358528a54716842ec52a182ca123a94fc5cf0bc54a763d48813902a204a94dc20506894a66334816f05d906e626f83370cf61b6a0dbc1b703a606e2946c50b251a16ea112c53104494a5e2a8805906e14a56914929380ee49f63a7871190a61c42384c70924f94a464168750a51f1ee43d7528d9056214440c422184220882113c2110076089a945c5910b6d4a262c985b6a50f0d7c2dd92818f6620b6420882c8e1314ac2a190d922fe0d24021928725021d5438487b506bd4a0686c854322fe010c94052878a8645fc1c88f98a50b1ed438492838eaa48a2940c52b24511f2e31a813705851bf63e586fd24ff1d34914527d8a76466a93dc7cb10a21eba93cc191015149de3e588510e99088e01e82150a6e088a93ac635026e116a939c1f903a213ac3a088611015499e06c885710b21c8a396c75310621cb2923c0a9200b1f2c42887189ffb192432786da9ff7191432ac735102a2132326c66f093d16f61d5858b0c9a195436d45b98b7a13f42dc47d38b2216ea1b1c35107520d8a077c67905fd03b62808574801303bc07681ee8003000400483e3001200dc01a8ffc801300dc01a80312009000605f80c100020f8c01b80350012000c9338593000e1da438487d307aa491a3b0c12b02a51c3638687608f7f20243df400180de030401b8035006200bc00480030002493c7fc83510a863fea938c6bd0bc6217c937c861106549b642887ca8f731bf43dc526b8f72214441150c38b261644861476390a21d8a7fec26321f93fee1b183cf07323ff47fd85910772152c1b787bb0f9949862c99260800f001c0018593049544fe09681ee8f1f1c343c748258b26164489f47898f120b523bfc54b06dd1c0638088248e0b1c143bf47bb8e021eea934c40b08f9499e12c90c0a4cb1f3c42087e0a4c70d441b1475b8eb6214c3bd5261905616ea92fc3b924a61da2927c037006a00c4017924f1ff2400c92ec351074e0d8a92dc5bb24b31f2c428882aa4af1b842f1525590a61d6a923c3b9248d40167fc83e12009494e38487d2a4a31d6c4298764a49f3fe429e90028eb321443ac524d8eb221443c4524b8efa49264208766a48f0f8c87952459022490e41d8726a48304c409a802c825f04cc097802ca47f04a4093802ca47b02fc06c4343865e0d0a91dc09304a948e68bf8433232948de1c28409070d48d60ea81dd036948ce103923182560562917c2190046146c11d522d83ae077c0da522b87160e447e152298422088a913c05b00be07ba7f1d227245200c401a8fe2a453489c79e803b1e4d489e0198039007e3ca2912c2050681) (ReplayFast.packedGroup 6 0x4eae9d587d8a81b1d143ef540b824a189492f54098e7a1e5aa03c5cf04522102a02c7330e81500e39f868ca8030594246481b8e02206a9e2c3f907ee152c9e283baa7ff029438f87b6a7fb093402987070ed14fee38087b0a7f31b3c35353f78cf2094418153cf866e4f3a9fac7330f4a0d129b7c66f26dd4fce0bb84c103694fc60c08300a7df04140cc53ed8ff220329f5c343033a4fa639e87a8a7cf030406b53e582e205cc01653e3823a05329f0c5f725cd4f7e92187468d1320c434453dd906617829edc6c10d921a9a9ecc71f105d4f5e12a8264a7ab1bd433886a6a7a718b436d53d18ba60fda9e7c675060217f62fe86daa79b174c13853cb8aee4f26380874ea78f1ea440984eea78b494c3a453c38b4e09529e0c67906054efe33784bf0d4d4ef637d927ea6f30c3c9bc538d861a4e329ddc0bf01ad4ee625b93b78dc64cda9dac30f27214ece0fa84b526054ec62a19262a27f138489f53af8dca0d0c34793ad90621e8a9d5c7ef08994ea623292a8a74f01cc06c53a5840a0c1c98153a381fe05229a2d3450bc14e862e7937f8dde4dfa392c7330e494e7e3ab87b6a73b01cc06d939ba48a13ba9ccd2af0e414e5e0f28152a72b082c27c539381920fe29c8c1f7096e4c0a9c7c67b09454e3632f84b70dc64e2e406938990621a329c3c12b0585188e0ad88190502188c2e5881ca6a317349a8538581820fe41c785e2a70702fc9c0c34326ba035a9bfd361268e178239fc73f10b94df609582c4a6f70efc24e53798dca0d0a9bbc17709414dd62e683f6a6e7158c1c253718f92216a9b7c3bf09414db629a936ba6664da694885baa6ab07e49aa5357a6ae0fda9b3c83d0bc54d961df9363830219ec25045e5820a066a2efc5e50d5a177a9b0c1f726bf1bbc1a1535d8e521ea29adc6f106854d6604e9357875e0fc29aad335255606729a9c8130ee94d4606083f6a69f490c06c534d9072178a9a5c66f09414d262e6836707f14d1e3d5883ea68b4cf427753438e6a1ea21cbc367072d4d060b2865d082a123299fd337267b204c41e5225a44a036299dc5d304e54ce606c9315a44a178a980c65d09194bee0f28158a5bf4cd496ed24501b14afe00c92e0a5670d7c956c7b50e911dae3b5874aa543047c0a55295903a202a943c70b101549ce3838748a4bf0744410523d81ae1784912c72b107d0dd61ba845c90d7030406c47998f32205a393c3370e4d21a610a92fa90cf1354939486586924a1a0dec61903791c36109870c90c30e3c96f485983f24ab242bc0352529214e26b930089d71ba4275485189ae4c52424c08924bd210619a92dc90770cbc95f481586924aca3bcc5970ef1202626b92a08eff0d2c3bf42258422089213ec21704f9087e108821e868b0cbc1a24271866a09c2124c2150491093610a824c8497085412543bd869a0ef23fec20124790dae1a5836a86e30d2c1b842b786660ada119c213046508c61098230845f084c1174273866a09ca136c33504d90ee61a683b885730ccc15c42b386660aca13ac33504e909be19a826e848f08541234285842e0a12141c217050509fe10b827e8f5b0cbc9124341865e0d0219fc32f067d0cf6197833c86bf0d241af436d86960db21b7c34b06dd0dce1a5837288470d3c211448b89ae122a247c4d7091d0fde26d83f68913135c24447458f5a1d123d5c7ad0f551e663d687988f0f1eb43c347778f5a1dda395c7ad0e55074640a81d08fd320543f4473d902a1cf23eec8150fb91f2640a87fc8e532054394479f902a1f2239ac8150e69004e3cf80128eaf1e7c3ab471f8f3e1c7a38bc79f0e2d1e063cf87808e0f202438348059012201238ec8090e391f8e40487e2907320ec41c47db90761f6a3e3c83b0f8d1dce41d87728fcf21243f347ef90921fba3e2c8490f8920c642c88568ff321643fc47e590b21f923c9c8590f252076430881c8e17218438547f790c21fda3f5c8610fd51f5e43087d68f2321843c8478390c21e0a401c83110051e76418879c8f1b20c43c647cf90821f3a38dc8410e351e2e429878a9033214440c46fb90a21bea35ec8670d79218e43586bc90bf218c35e482190d21af240fc8650d79207642f86bc8a172074285481b9036142a40cc8190a151d2e410850a8e93207c28541d18e9207423a3c74703a11d163a581d08e831d140e8470b8e820742009c70b00251c1e38380128e071c0c00946ff8dfe004a37dc6fb00250bc619882f085d70cc417542ed86620bb2177c33105dd123626b848c888f1364223444b89b2112a224c4d90891113626c844c87f3136c1fc43b7869a0eda1ddc34d07750ed61a683b4a66f135427544e789aa139a274c4d509d14c961029324a6270cdc989464d89be1932966c4e125994bfe10d92fea5cb0cdc97252f586ae4bd299ac20309d94a6e378929aa593165c96452b78c064ada999c535044d4a661989298a52f0d2c94b43638a7a0d8a077c33701dd101e27184068937137c24d43cd86aa0f32160c33905810b1619c82c4858f0ce4163442986ae10a2182c33706090bfe19b82fe85fb0cdc17e423b843208ea91dc21b247510c61ab843088570d5c215438586a60e1222fc4e108bd1176270845c88b7138422d42bf86720afa161c33905850a4e10e829284ab086c12a438786a60e1a1c1c35307050dfe1a9837e8703)) (q (ReplayFast.packedGroup 6 0x1bec1b885e7083e037422184311bd153d67158dfb0a5a539c6eb944b1bc6020c1ef8df504ae374c0ca868729e702a49ec87d2a9e3341c02a8e86a9df539c1f08dd6a9db341c1c78e86a9d7005493154e98ed21c74a4954e79c5637ec297827b19f252d41af87b10e021edc38b87af0f720ce46ee8cf31b9e01542a5948929860dc4a69863902760b3c2218def1806103c23c4ec99c5609ec67c8391071a3b22a72d27d28ed538e2fb92e0a9c31a1c31154df808600dc67954dd98060b3463654db8a3e0952a6cc6530b15535e07080e31b96381c6f454d58102020c718944b1d19534e01b87b70f621c5c3808079059a4b52a68d4d10a6214bc6eb54d19d4a14dc6fd54cf8f0a1d023f8c7db0fe15296a528828a99b03ac37d54cb866e0ce40788292a993047ca2686558caa052aa63d47f0eda2102a62c491085152f602194bd2451530e02a8078a98300fc0a1946ea97f08842b9d3c90ae552f63a78701291152ee2fc82929d7301540a180789b373ae421b8d9aa97310dc6bf54b7a95a48a2a5ac38b07223432a59c08f04a952c604080a4a50b4a141af54af8a2e08eaa56c38f0eaa1ed440a54ab806a1d34112544b866e1dfe2d4809904a917be2a58055042e164c914874d0eaa1d3c3dc88190e2a1c043bf83710be217bc2f580790aea15dc2e694590dce1fcc410481b903615da9e5c593103138ae11e827a9c4b165c1dc4e219ab2366c0c88ec29c3b14c49e582249c33136c06481d09c1f1eec37f4dc594360b2c50f4d858fc61d526a0c7070ea933e619c86a38ac6018c11d46238a6a48a494887d284f71a8c707827b1c4a371467c8d41007636143a687550ea249b438e882d07c20f3c7158e190a6a188c3e98e158106512c0544d859b8a33e46a086a31c1e4ccc1f08e2a99f31a8c1f18e0e8d473714021853704f638943518d850866388470e85f7290e385491487550f6a0d7c1c68cf8a9531d5c91454a78b6e20bca52c757044109ee25286a304f637141ef83e507ce0f447078e2b1a82386429b80430c464ccc041874d0eaa1d44936871d105a0eec05485bb02ca07dc187937929474fa40cd54a18ca611d2a4dc5f7290d382e0418e098eaa1c74054436b8a960daa351ce091b8a00fc705949b1c4a10e470786a30eaa1cbc084819107c63502a4dc0ff07be383c21b8e1d1c0e0a6c352949b047d527e04485970775527604180a8a92313c423c4e0b9c16050c67c4e0d89e211da351d4771b890c5e5c882cd156909ee11f827b1b8a14d4715853707c2383a13dcdc504f600fc91487530f3a5274a4886a3062e0c9c70646a39b8a00fc9148751105a1a8c70681931c4a1a84a4f46a38d46527e71586230b75527633f9490a93714ec21b8e211c3a194ca4ac5f70c255246710827b0a76194c30985190bee387421b8e0f0752162a704c0e301c238747048e07866e0ce4670c0fd0c060a4a13dcd85053209ea342c4f108f909ee13d82971c110d8e02483628c47164ca488e0685bf087ca4680a48547000c002824d24960a0a13dcdc519f200d4706827b04b2098c7038e2b05b614d4914874d0ea61d8c3ce92c90626386434383dd1c4909ee67c8e0d1b8a338419b832d0672350413d8bf91746188c715826526665244120875305be1e7418986830d0a52641518e0a8c470cdc5d185650b5a310c2e78a6b10821db42ef42df9b8a0b769998751105a14d42db427b9c1a1594705827b0ca6388213dcdc5006a087c3a8882d0ea61e343a682db1c0e0b7c16e833904f6188c645cc8b059a3032311cdc504b62bbc71581130a6a52442da830d16c109ee7038dc504223384196825b1c5614d4a48949505ae0b4430d86e704f609e4a4c89311032188c2e588330bc552662e7826f292f1ddc4315495865a04fc0a29497059a2efca4a8a7ca92f0cb419c8b9114b6525605f92c50ee61d1aa49c0810151524619b858d0b22095404c8e18a91f164c969548d8e361d42a45c38f0a9601541b854898716152c96a5487889e4b9aa42c5570709520e2fb92f4a9034914a2e547f8b9e1782a3ec3310cbe2072a3dc7830f4151e6377938184024e022fec6010bf951de01f821ea8eb082c09684f928e71b0422e54718c3218fa9e8c0c927a151be03c946da4fa48a2a35c1810cf6127a9c5c6e3271551a637b9460a6bb4d741a2546782c6197c176546589921bd42e383210d4d518e37184a9266d518610484f8a8bf1bc4a2e53e784064f9aa2ec20309dd516e3128125056d516608f86190895515e097802d05120b0aa2ac5cd0bc11cee41c873aa8a7064c0ca8feca8a304dc22f544f89522abaa26c6190c8103de07d80f703dd512e25883baa89305d418d81aea88f197425692cea88b05dc1e284a0a7c701cc9f1544389664c5aa08c125282151062c5823ea87f0bbca1ec7930f454d6e102935aa87705d49725439899a082496c543784024b14a1ac6ef255e50ce3d08344a7bb20749ee53b9818207d49dc9431a48a035aa17d3df01ad4a1e26a811f250e13baa16c053046550ae039814ca85307e49dc5409a812066aa13c7db1021509605b831f25b1508e05b81aea84312cc0ff938aa83f20f42f0541d826e1172a0dc8310edd5066096845ca7174e2c99b4787856a1e1c4315417818202fc5eb541586ae0d5424e541382ea06caa08c6250569503e1e3817f0941) (q (ReplayFast.packedGroup 6 0x37d4250944b1b9238e414c86a69c730cdc19c82991ba61a1c16d8c009c6b097c14d4e218a060a02091ce070246375c6f482972971369e1d0858a87bb1d6411841239c0e048c29594d10a6e14d47498ead052e17e46ca84351d3e388474c41239c0e048c14b83dd1b4e358c21b8d349b4f369c71a8e07086e3bea71ace351c0e10dc3298eee9c6b010c703843708723bd429d85f90c2619fc35092291e021d4441685bb0b1a164c3878e389b731464288858a9b4f36e42fc80432452098c6df82591b12164c29d8751105a16ec33f8da71b5938be2ab858a9c431a846d3c6530c25356629c858a87bb0a5c6a983dd1b29351e029814300e90f761318ead07ba097c73b43dd807e381c74992290e9a1d543a887630e5e20b472f8d4703263a7c1ee8e8d1ab209647184d598b2616ec18692c89a8f038c08481431a0d34a616582cf15611c3e19b94b28b3f09ec043422380a601e2091c2970246381c1118da71a6a10cc1f38db287eb159413dc229047d088e0918e07044610dc6b142239c0e10dc21c83e71de9048e1108e071d260d3c6a980870a9a084c3a682631d5a096471885931032179ca658d95086a0f9c74f40e7866e167ca5940878e1e34a42988d59006a351c07382250eaa1ed472180871aa5039e6a38d5901ce1c3c694853104f633e40918e2128960fd47258e471c5e52b411143f5824638841e9944b1a8e1c3c6ac80351a5214c4108827b19f2381c112874d0eaa1ee43da8e431d0e53c4a7694d51d5a3a4c718834b0a960dc4383859307e938866a3870f1ab200d469485311d1a0e4471588149aeb1d5c11241239a8e1c3c6ac803501ce34a4298827b19f2020c0918d751c9652dc7234d75869a351c3878d59006a34a4298821104f633e470382250e9a1d543dc87b51c863a1ca7894ed1d5a3a4c2a583710df616441fac41f1031048e041834d1a8e1c3c6ac803501ce34a4298821104f633e419685ad044a1d343aa874f0f721c543da87011c86391c7438ce329e253b4703854b06e20dbca6186fb00ee15d42bb8e93024617341fa81fb01d21b9c0e8941e9a8f1c3c6ac803501ce34a429883e107c60f3c1ef8d471cb635247268e550b22020c914874d0eaa1d44936871d105a3b8a6a3c3df079e0f8c1f0870f1ab200d4694821104f633e419b83391c0e08943a6875524da1c742fc94cb0526037401280210476145c12a8d471aea0d340418707015201547104d758e1e0f841f183cf07be381c6ac80351a5209ec112874d24da0cdc19c85f905260094010823b0a2e09546a394cb0eaa1c7471a8edd1d8636826a3cd7b1ac6357c6b78d470b2202249cf4d599aea35647038d290e1e08943a6926d1d4a0f8c1e783df1e2e3c8468c8ce71a26348ca54c083273f12041dd4f218b22344a78bcea507c234ba761c191292535660738cfe8bdf4a442db40e781ce0f8c2f747f5a95220ba2f7c7f501ce35d43878d290a6209ec67c83cf07be48a42f7874d0eaa1d446ac8eb31d8649b438e8e15905a3852771c3bb015212c43e945ef8fea35d43878d290a6248a42f78ce70ea220b43aa871d0e9a49b407383df079e35d43878d290a62348c6898e158fa6164470a45ef8e1e35d4694853124521d3c3808751105a1d5438a874d0f72152c1a580e707be0f3c3fa832d071e0154a61857706e204ec31c844309b217bc7718f071dae38ec3e982570d0e39f2771c0e7074a11ea3fac7f501ce35d43878d290a6209ec67c83391d9a152c697838f00aa52ac91487b90eaa1d3c1b787150e0201dc2bb85750dce173478894c7074a2e4c5d982cb1ce51fd61f080e79dc635d43878d290a62084413d8cf9065a3c5c914874d0eaa1d3c3dc87150f6a1c047218ce31d0e354ca7894ed0696152ca6194d506e201dc2bb81fb023e1bec06880e701d61d143fa94589e2f35d4752c70f1a5214c49148d750e1e34a4298827b19f21d543da8ea51a0d3b8e6ba8ee31a0e021e694827b19f23a1c2a58ce3013a1c3c298832d071e0154914874d0eaa1ee4936871506e20dbca61807703f6047c06083e907aa0f9c7568e8d1d3e50bc2c88485010e0eea771cd750e1e34a429892290e1e34a4298827b19f21d543da8ea5a96a0d7a715d39f044935d638780350076010c68383e319cd34a67158d291aea3b8c78b8ea51c861edc3ab926f0e1d3c5e1f18d749dc71c3c71594d10a6a0fbc7904d759c5635d47908ee31c560f84a684ee39c5635d4790870f1a5200d49148e2b0eaa1ed472183e11d493b2604183b89c871c3c01a8ec89aeb38ac6ba870f1a5200d429a94df1c863b8c04194fb0e9a1d543a8926d0e3a1ed441683bb015216ec2588f1707be3a94764cec906bd53ee38794f98a6a49be01a92289c8738aca6f870f1aea14d469480352896390c91480810e9a1d543a887630e3a20b412580a50b6e16ec2e786e124de2102a6fc5930b22390ca258ee28e1f537c3878cf3006234eaa7bc2db0545537e38794df29ed539ea7380370062354aa73cd07007a339a387c70f29ce53de1f18dd6a9eb351ca258d5ea9df0e949314dfb8a9615d2387d4ef1a763804a738dd71c5637ec13d8cf91bba53d46e48593079e378c0f086cf07be12846fa8081042a14b42a5833919e6373c02a838f29ee1c3c38c88231056530ca4985770fa60b3c16684b1181153de1a587b91032) (ReplayFast.packedGroup 6 0x367c9958d8704260d340d5940d0a5e00f42ba835f0f6a0f946e185910e92179c977841b1b5515d61c88cf089a70f7c6cc81ab19e200f429784e309c2367c9958d870426020c1a6940d19be134c029839106be1ebc3d895070eb249b437d87011b5608cc1dd812101d615dc2ba94d30b2a1b9c2e8540d89c2138c2a6854b1b0e4cac6cf43f7a81a0fda76dd39b01b13b5627084e30a9a152c709932b1d15388e26e84e30821385627084e31c464cac7604d919c4e4cac763471b8356364438d8e151d4614bc01e8d2707220d7c3db8757245237e270ace15010602741f88edb1daa10cca8b8d0b0062020c05484330e321c749368755295213f49148dda9dab541c74b852f007a545c76a4edb8106541c24084af1d2e14bc01e8ed581521c7c3db835f0722347270ad5071daa3b842198e908e3706ac2a1804924c60e241f083a507323b6ca83834d01063c2c7798f151a423b042968591006201542a594a90e361f543de83710832546c009471b8f9e1c6c70a551b842237caa8bc4dd09be12d425c85c719a53646a83809d03b6078c6db8da5036236446d54f1ba5f236f26c8c4811b22370c296859129521f543ab82271b05364678d819504c2364278dc4dd09be2df425985c717013c3e29882269d530b6c9644dff8c7e211c40f41ab9e1e06ac78d8ea8835737fc29b804303564a121b7c0590aa20dba0d5c1ab02761374270838908ee3c3a78dc1ab027636f626e84e11b793bfe27084df08564bbc0108519257136f61d284769a5b1fbc3a041ab83563aa46968f1b1dfe34b478d81ab1d52540c21c8dbca48f491c1dd550b8f6e1c7c05454ef8b2212041da41ab83563c3c97c93cd8a863c9602494ee9dff10cc77f4ee789a2061405444318a3e10c2741c4df09c616a604c85a9079935e635284d0954f19fc26841ab954e06ac7734aa787a22a9a0d5c1ab2a0e3bfc9e68ea91d0635e426e84e11e1e11dc1c48aa72a160f94792550b810600f4299859106be1ebc936841507754f361ef8aa69d070f9c5534ccba75a1a2a5bbc4e109be4ada58dc4e109be138c1bf83810a2e007c1e64b1185860b141458adf846e14a2553cf1b09ba137c56f8b11154e2ddc58b84b716352dde25584b116412c4626e84e116212b7e78d86cd09ba13840ed81e316ee3a0c0d9829706022b7c588c60d08f23c3a56fc4df16222bac56f830b16352dde26e84df06522c4458b84b316352c4626e84a7095a2c82587c0c9279906ae26e84e109be34b478d8b0f0356331c97c95031dfe12042198ee7079e3aa20d5cf1b0d9a1b1427084df0966129c25a8ccb16ee2c441f183e91d521a9ca8b81ab1b792c462708f1b094e137c25a8b7703b6078c08981b0961f137427084df161e129c5884d2d87be3aa41e883e707ca3b9c79285331af2020c6968dff007a48a43aa87150e3a1ed4a8580a500d20d7aa8cd33d266d332e27084df094e332aa8bc4372a0e3bfa389c71b0e25545637785cd040254341a255138dda4cd499ed33d0bc5544638d8702aa1f1bbc19f550da69a1e9aa85c4dd09c601e41c48410aa134eb4346407ba8da01eaa81c4e109be54026aed5031aba35e2a83c5f725dd54163aa87b506bd5406079842aa56f0d5c95b4d5daa0214bc1af87b70eae48a469f4d459aba4cac6a25503808634faa80c39119d553fe37a84cd28c153f633d8181060553ee187830d15b54dce0319372a9eb4c34320544f863a4b92553caa7289e2aa2a78c0f725c11e1e02c82308ba308c411985d10c361e1aa76c55707054a0e38e9282a9bf19bc24d54d187e60ee2a5cc083014952d61a780e900fe1beaa55c47d0c5211daa28c54d00a608c21dcc0830b220ee2a1cc54b071e01541b7541f8a9a50b29f5c54b071e15da78bcf1724514e7e92a86fea4b718d4a284f018106164492d83b89deb0c8ca1c4ee3807600d47974705849e05f417e44ff81d60a0c77a922885470a8c27f82210e9a1d8c0ad8ee2854709fc15187050ea6087a6a8cd491e020a646a84f21a45208cc78bd2550e9d3c06021853724521d343b1815b1e0253d49368759010e353414f8f210502141428185e70be208cc6b1800b1e2d3c860438011001a03ac1198d630a0217dc78bd2f508fe0eea780c08705b63b8c14f8d4c9df717dc24892f49dc709fc13e85050022093274fc6eb068230043204e359c6a3a7c7714ef582b61d32771c25f1aa53a7e71a80e70246021c021853704be352469a80e11d3e3532761c02504a93a969bc870b0f413a7e14f92290e9a1d640ad82810a0608cc0298ce69d3307dc9f54e878eae390e29b8e39808648a271ac123053537a614f82d49b930804378939c98031eac42740e78246375c0738dce8efb0a0c3c0874a8e1f1bac320884f0f560d12073cd3b04be039c6e58087053e0cdc19c8dd3053609646e482db180239540d68df504c61a1c70040e78e1e372c043829f066e0ce412f8dd30536039c3068de917fe303c21983091bea06b45a640e79ba6372c19b8339053618345ff8e3905b6039c6e4470f8c7238d41318dcb010e0a7c7008e391bd217c40758433050237d43be81ad105a390c14c8dd31caa0b6c6e4870f1cb7143c28f86129cab0cdc19c8bf918020c3c59f4e438a6619fc7218dc91c9b164c2dd4e438a661c3c2c685ba9c73380436786c703c203cc2fb842f07ce)))) (q (q (ReplayFast.packedGroup 6 0x4c0a9a0c4af2681214e257885289d7135427552ef8a6e4bba711c1331c453b8e0218ee2a81b1194a3a53fb861a519a9f9c67128c94f7e2629444a6f307dc9bc53cb84124fca9b7c4c326dd4e1610593a88ef308543bc47ad8de21eb2977c04306bd4ae695c92ef13420c2448c52ef86160c3c47952b99302270418688f69ceb14bc73a52738102164c1254f1b894e4c92785c63528393bfe2a985550db50ad630d82b49dab4cdca1383f89da337ec9044eb982ee127a75bc51b0a26162a748c6731d213ac60ee81d503613a460bb8425098a127a29cc5990a7214a2745c4c5085d389e2ad838280bb01740f74e23846a0b1270bc33d2562210203ad46d00e935466a88d5291bf07f40a548dd91ba237c2944e1583ee08040fe8a169c0b173406087a90f4e1ca43ee8839270a03626f6c5d50a51379e05f94312669373606085cd07f134ce2fc86129a2f1734a894d0190a24fb4274477d83f20672310c2cb05922c7a1b4c44b089218841b492728aeb1ba4a264417882e15d4a83877d1ada3bcc1ef856509a610d4785477d87c615d620b8cfd06ca15941d68e22882f15946808575082e3ac470a877c882f34042ba8ddb19fa385429882112a0e3a5c2b284d31aae0f547488d0b006a089402a838f0b220d2c688874d0f72206420b83708aeb3b542a185651e4a15d2680cd011a2e33f42978565006e385426994b71a7d345e2b28e1719d5340667e8d011c2a14bc2b285752a0637b40219229295a3472680cd0119fa38541c5852f09ba13842b2877d1c0a010c91494bd0eaa18e438a84790276530c6994d0199fa159470a85751a0200dc0218cf69a030e2c297834b1a22345c6f387b91a0220641088217052e3732680c38b1a22105c2f8837100aa0a5c6804de78f5e0d7a68bc52f0b1a164477f8de7245252b468b4e1f8032498a70bc4d31c2b541c7138e1519fa385c74b84351d46387c74e4e17aa0e00fc29884371c2e3bca713ce271cbb541c6f64e179cd203fc68e92f91c2d389e70a84371bb5387e70f852d07ca3ac270fcd0b006603fc97c8e611c2f4bc40a1863910c138561ef80ff1e36541c78584351de5384e0198eb89b0f541c07f84351e363bca67eccfd09c2138c6c34d45a5764b2267eccfd0aca134c6a2857509c2138ca818e1f1c264cac70a8e8b08660f9c7634e158aca134c1f18d449c2715942ba95031c3e134c6a280451c2a384c21983e71c4d385670b854324c60e6c70a4cfd99fa00d429884e109c63854a838e1f086e10d472e932b1c260e6c2a194eb070139767458ec707da0f5c1f58d451d6e3b4491480830b223972942c03504493c1601f92289dab03fc78d4ebd81c20a02688c54b0a9a38542a6854b1a222ddc78280ff25f2387c21b8dbd1da9387e27084e31c3e4cac75e4f059a22159414b85749b3f137427080ff25f211e26c5c4dd09c211da688cd1125f2137427084771a2250346c5854b2a0e3af421b83a51da9362e2a6854509c2137c271932b06fe4ae41cd80211daa10dc2158e1e9a2307a436982c30a9a152c27d85450aca03fc2698d8b1a8a367c09d8cfd006a48a43aa87151a22385c94283911e094a1603c804d0475344627084e306fe4ae41c4804d00f133f627084e31a224cac67e4d9f8a9a152c2b280ff1b16134c6a284dd09c211dc6cf8043006a3b541cd8d109b3f0e2427d92290eaa1ed46cf8f0587c63b526cfc4fb06bd351627084e31a89362e27084e31b3d1df626983e90ef934e601a805328dd15d66c184d31a7206ac6c585750a62010ca8282249ddb010c94245758aea3bb42a18d989dff137c271809107993bb61c485751b32371e02392629b170f8c6cc4d5d842a14b49e5477d9aba0f846ab471b81d617c43be44d389a60f4c38d47b3832a02a238dc4d303561ecc6e38eed1d06362c29683d71b3200f42ba871b06bd3bb66e384d31b6e3bb4a8384331b551c6e2c98081007a1c6a773d3fb25a92c6e01888608f67381426981ab0f663b9c2988b1b007648a43aa87b506be0f3c7584b1b87122c6c768838f1a653b9e6e384d303563b9c776c3cf1b313b9e01d85311c5a15d41af4e2d8f6e37863ab93329b8f134c3d98e83013a369614c82648f670f4c269427f82b609fa38dc4dd09be1eca269c71b09a636946e381ab0a5a378477380830b22397477683df1bb638b467b4e5d89ba137c3aa87510e3a3972776c1ab1b8e378429692289dcf37840d58dc70a5a379c91481ab1a2e1d543da852d07be3a4473ac39110291ece3db87b30e3e397641680a90b762a9e0c28aa69c5b06ac38d84d31b4a371c2c880831bc214b426e84df0722205443287b70cfe1c7c7734de1807600f41ef8dda9b8f3bb4041834d2a063c140d584e109c639d414b8e051cba084401d8f0f01d617c43a686fb02b60a0414f8e2d26563b4402a8d329b870e44a694da587ca1c6a6cfc54d0a96361e6e3932b1bc1337e10286f1068a4a7499244d38e36369466f84d299e34f7c06c4cdf87be366401e81ab0a5e0e2c1af83e51b86020c3d9882d09ba137c66f818509a219fc3e94cdf9b3200f40d5852f07161746a85835e89a7369438d81ab1b3e134c2e88d9919be0fac6e14cdf89c613849958d8719e2014c0188eff1b56084c041834d281a14b42c884210e9a48a46c144218df6108440c45d18e36369426984e309c2) (ReplayFast.packedGroup 6 0x1f645c655fd8dde0d12aefc5371dd91f66aef82cf0fb10ace30d82b2abf707f40a44c3198620b2458e53c7a78e4a6a81ac38d206957e63769344a7df07cc9f755f7840a57d637884ef253a4d6aaedd34726bd2c46ac68b1095bf563409b95352ae22b7a630c6ef0bc131761a9835107592d4eae481fd03ee2aa239fc73f06160c3c5a9473f98ba0c245c3468f8cbe058c39f868e98672d341648aac97ff18846194ae395c60b245ff4b8dabb6239a5abcb8d06160c3c5ab4b8d971a0c2463055f3964e0b2461c45758dd2534c2ba55f1946a29faaf7c1dd03ca026c91f4c019802190a535c0590465179625c85e4872f01cc2b88619023e0e5a51aca35146e0c3453555dd8dd6577251ac30b061e28d2af6c46502a957ae0fe81f3146d57a618c8302987f197461f55e7840a13baaf2c24104e9578e0ba831f0601170e2e18528abc303f421755a982264ba2915c6cb0da20c646e2c2872b520c02147c28f0535299e30d82cb24550dce02c837294b7299c6e282cf059a296a533ca7d145a0b2453352ab86fa0192530c61914c12a7655082cb15392b6e0b192aa958f2b6c1658ac6abbf1f6416588caabbb1b7c64455db937e0b244be55d986320a1c38255d7849e026a1a0c6eb068157565af8c41061a322262ac30918a9574e0798118969f0c2c5a755d18dd21bac642522b8dd648aaae7c03100663fb2aa4c05510ad2b5656a82cb15dd322eaa48c8aab9b0154029912cab9731ac65782cf15f930ae30c861b1855572610281f903fe2a82ae3ce2328ad1e663cc82f0ab8b47b47eb95c3871a4812ae0d1c7234e0e447d455bf8b460952adec53b2b0556ee2ad837e988732345b0830d188556e657d82cf195556de902921d071e3f5a609c11f023a304a323d5750c8d56b657681f316bd316e37586ef195d1b660b2816318b51b5e36c86cb0dae1b0cad655b58ae23f74ad9d20b071a47caad8c08d011607baad7c015002e033aad6d2ed04751eb625a87acab3748fcacd802cab57270c4d589af11f2260c36f84db0c32562a97bc11325ed513e143944f2b53077416155a787223cd2ad2c0250231568e10d821d136254a44c055a1859e54b2accd5990e61567e255816510cd549e25e946aa98f0c6c14794c6a95b186ca9347d991ae0b344b647c5856a1e0ca56439586ce047c9c987d90e661f143f78149072a10dc224551b8ab6546aacec36709de509c9c9559b821a054aa92c1f7061e20ec6009524ab33059438555978a32147c2ec552d820a07f418784b910761e943d487330e7a54b232ac11d0c361952acac1631c314fc614793f0aabf12e4aaf5593873e117a38dc2170e3556460ba831b2b1f0a1c180558d84320874160552daa5a052aac5d47d0cbe0c3442a868cab1313649a0865d2b0f1fe442f540989724fec18681632811561683684f120dd560e2a9858a9bdb175c6f65581851e0c02abfc4b5020a13a4997d32f029155f68449095071a3d2aabdc571015555e602281188eb71d6c141557788b6115c09a8382aaeb0d5c1a98456aae708741ab86030a5101de2c48656809f013c03b557185160b0a055c2cb015555be1459386a66307fc082933126154416882838d21f555b606093aa8c8f490422e46438c8e1aac321556b9f7e47ecab4c39123a1559e0bb81b0aacb07e451b52aba55613a2ab1c0c9275704949d555618cba0594aafc68d0e7f1cfc0cd53ab86ce18949d5555d823e0522aadc105033d55660bb84c50941131e2639376aa23544405446558caa1902aabc6e909dd55560128021019d554e14387caaaa304dc163554f824a112a955d2ab0ef95536371954b89664cda9d5d3ab07f1552616782c9186d54fe08f953eaa8f0a1ca27554583ba0b1aaa1c11d05691bfe38886feaa83128424d817b25c154fe1b386190899481e37684ee9fb3481c7ec50f187220e3c878553d8a963872a9dc009027154e630d82cd0c8901ee01a807a86e715441b95537830205e421751fd871e47f2949c035250a0e3c02a9292aa6b04dc162553388c6195a1eec3dd0e991e7e3cf883caa63411479d838f206d483e1c691489fc33f848fa838d241d001e415882f0ec61d5c00392288f0f15443c3535790261f7427384ef094a06fc9ab552f83ee0c3c41d54b18ff21e8a941c3cf07be128293bc03b250652c2053c03b2506029a0ddcfdb23e20e3490441a1a4ee0eea0cfc19f03760682a96c1c3033554ae6358c1905922bf2a94c18106093fee30d8ffb27c548ae1a08c010c893f667ec922b1f6d549e4238640aa4b1b7c32055238c36047492f55218dd2547e0ff84eeaa3b1c543b45251a4a208c23dfc75f0f7e4a5aa8dc40100c60e0a3e1cf6121ee0e34880439786ce0e5c22687eb0f85545e0198f58aa170d9c2265505871e0e448ed47ada64a4a743d654f182c6219a055c61b0c89029e0558003014d53ae01b8077256b4ad440a54d3a61a13baa63c175060152f64238836a96f164443254ad9086190203ac03500e91c6e1a7871aa94f14d4a5344ff8be213faa3ad50729e14a1e0ff9286a73b07ec9ce48658a66219270bc2011c2d35460918d509a03129c680546d81021ecaa33c533295951962e794c6a88b14bca5e54218dc650829f1c1fb27c54e0e10093828a73154c29c4de78406379aa0ec5330fa5386619a8e18a77708049dd53038406)) (q (ReplayFast.packedGroup 6 0x2dde5bb8d269b23194cb064d73a7fe20525bbcb7709c2138c02980551b212dde6b992511dc23a0c72080811d8e3a8ca838ef9069e4fac5bb80eb1cae36da928cd73069a020c7638ea327d62ddc9284e57852e395a9f5c03b0422137427187070eaa4a140d583a7082149462a18d731b6e134c776c04924b93b1e29b8eed071213842718391071a06acb628ec696ef038c0708e5716ee3be21eec3dd09fa13ec928824a87bb48a41ee874d0a021d8c12553c98a624a149e493ea87bb0f74914529dacf64a74afe56d382ee082426081b2ada312b442856cf80e60522a00c4af28015b3605f942ead9718a422b56c98ff21fb2accd59902955b1e14a87caad8b155c1bf56c38986503a0bdc17f02f53a06b5d868a9b1f3a0473c84391b1d1676b56859d09414eb62a18612981310cc77e4ad198120b3c1658ad098132bac1668c0886831a349d68340ad830964a7e43cbad5a14a41e584a0aa4b0b2ca924eb98bea17dc75c56bd83024e3c21696bcad7f0604b5ec67b06015aee42e87ab06855ae678184371d5d5ade187940286eb18a423383748a4f14542938612a80712e4a0185e4ad6b150c931801b0a515ace29d8612ad630d542a1926300365ac22cec3550a7e16720bdc17b00591096212862d2aed3fee1668ffaad630f0429456af8cde128a9c7c181271d5ab633986770a515aae2338cc2ad53012493156a7803600a408c55a5802e56922cec59d0a515a963dd836aad4700f41db927b06bd5a862278eb4ad3f136c26b80890b2e0ef292cc2611cf116ce2c883b524b216cab4ec02102315a6e26b84d5098a132c65043b789b6135c1db569980424b821dac4db09ae16441da436b89b613641b543b781060edab4bc7b929155a5602a836c810b1d8c042824d02ce1beab49c5f105015a462c883ba9b87153402987af1b861d64a16565188d659c2151c0c92ca109fe14f821f05461d34282827e8ed708543b5460b8c0a182c6f6568f867218ac36d568d83ee173c37780bf253e20f4a86872903a2062c9dd568b80c65a2a913d2270475483e1c8920ea20b44f48a2838f1ee53d6e7ad90f122095a2e2b183829eb73d947ac838b1eb55a26318845c8bf717fc2fd86da8be717d42f986daa6770804b3e4e7181924cea736ce711cda07ba9e3c6f1278d5a1e37793c7840a4f1ab42c34503961e94399942aad07080416493f527c5170e2e788408b7f16fc2e1535d84024d72a5ed4bd15a55a06095820b264e0a5c0aa53398402030437785cd267159fea5c900507714d769ae80d8acfb1864387542b83f650aa9a1d3432bf959ee376945cacf31b9ca2e880f1022211c41c863f2cef1adc2f15675859e4a6ab39c09d1c6959c6314845cacdf011cb35c53d24c5147e28b851f2cd559b608b80b3036d59ae21780210705157e2af86daacd33bfc2c556678b9a173c5e156658a82498ab31c6f708e213e2b30c2012c39597e2e78ad2acbb08041a1565b816e132cb2cc3252cb158fe2b885cf2c7e51c2b2cc113036d595e10086ef1c0a0d0ab2ac5cf04e61db456956538b9e17843b6827295a71b9c56956518ba64f44b1d8272a92f136c19a85d3292e09cab27d35d01ad58c62b896308e5b00fc914872d021159361008bfeac9747cc21a91e8a883086428e8515288159262fb8428ac8f14642c556458b9a5872b21c0c128f158c6b1885e2ac830d9c8d8563fa97a178aab6c5cd2ad93c861648f20971b1b9c5c6563d961e4f44b1dc7dd0ee9105e20b81aaac7308440298d419a82087ab1bc55329b130f65ad8c3d061a31e2aeac30b17151cfe39f95d4991b1bb43718c8cac6b12d42538b7eac6732b4634830f16cd58c6a5e863e9a8f00cc6a341bd894e06f2b15c24f2c5558862d19620a23314dc88c5613835a584aaeec6e92bb957ae0fd95eaaba31b9cae855718c5e55c2aa1c2cd2a854fc633d93f0a727174c9c9556f8c5e55baa63c675298d131e33784c6aa6b18d4a9a53df8cee4f7aa1dc32328751bf629a86fc88430d3c21043f789b60fdaa4cc335293148de62e9236ac5f04dc23b5603ac06481a713c4011c4d4cbe0ff932e85bf00ec16f562d93da10544fd433da34e577c874414d829a4d0c19e562b82fa57a2b14cc6916ce0c246244c2998ee4f445df4779823a047c614476b8b2e1dac3bc562793360c24489533f8dda4cfc2f05625abd24c4c14b92fca68f4d1cafe5623850e4c4ab10c55d0bb144d62c885932269587e2ad84010bb158769a3935eac373cac1c8900aac33183423e4f399e620e2c79c5347a68e3182712c0891c49585e7d08fa3288a3eb288cc5330a5e4462b0ac5310a6a14dc8fa5613808a574ab08c7af24da0eeab07c05300e9583623e8475025a117aae4c3092b9154663769518959b0b2c566560b8a6a14b488852a3a0a6050c86c4405880a4a8ab04d089028645faaf0d23f02b1180e30195e085bf020416f5607807e3d0ab02c535245146b67d791cf21de46b4715c0371c5639d2600c30913252d4e5a98c00ac071bb499e4adb83f22b6aa86c6ef2a1a4d82b00c3ab047d57fe65782cb183157260b18e98988f054c0ab812d08e930161668c04986705940b18c468cab0b3432a4a9d953a30caad6c1fd059e57f2600d5c92b592ffe3758c0106892a761678a9c971b481c2b8933c95a715c42f146218c422ffc1678ad28fb3) (q (ReplayFast.packedGroup 6 0x558eab188fc90ab1fdc42a92ceadcf04b422c56e588ce18a4aba56e386a60d5c30d861912da496c4d756e1aa7626cab6fc659094547068e091cb086646aab6ec4c12a755b6e1a98357025a11a422c56d98416598ab6bd349135d5b5631484632ae95a4e2408fd4acef1314a9d5673930619749c789b2ac2b0d4c1ab95d50716575e9008437212d575690c8437216556061a88357242a47b421b90acaacf02dc1f85563918a0d4444b80732a8655447dc9557886e3d32aa8c43508663d0aaa1c35106ae3d247e984391f6954ee0bb9414a9d30d441a991f31f7253861c791d6a9ab0d441a991a9236a0e347d554cfa7ce4e64587548d850e08c2a25d43d253150fe1039566a7ff194437c4dad8db6125c6d653f582fa575a2ccc5990b361b6a9f5c5c50b8214a262fc325036d310e62193eb16aa0c3c62f53eb86125752326c4c30c994f4e87b9109086e414a9d5c5f7085d446636886c30cad43eeb0a911921fa14b487d41318262116a9cfc62908b54dae699829aa67b01041af52bd815a569293fd0e90532414a93bc12d0c5211ac22d52318cc25002788c0c126923c1ea13967a9df707e425593369ddf080caab4ee78c6a554276bc3911cfb3b9c73a4e55a9d2523a728c055069e1ee437d841f291538ee2b187cb047537be1fd968a9b5b17ec2174d6987f60e0a672c47302ad1fd610592308f6718ac9be46cf896a337a282c11d299e550a248c30926c109fe164934684bb1fd472640e5816e06d202bc0e51ca2015c14b8dac80af015c78380e51ca2381c21a8eee80af015c1ef800481cb37bc072825d04fe015c00283eb07da099213fc27f092200ec6b4449181ca39f412e8e3b05b6015c002808703ce1b3c0f586c703b207841f786a71cda02dc72a427f83b2039473e825d1c760b6c04381e703d6078413f425d84ba00ec12c8d6884bb0cdc3bf8ed704b60974788432d81061eca12ec0e51cfa14d4a7092291e0e1d5438e853500ae00141f68d6901063a8c99e8dac81cb098412f8d691bde3394043832d1e224ccc3a6876304ae38ec04092bd291e09a4072405780ae3c441308def1df63944021853700ae3c4473e825d24fe49dc914874d02b61d8c04082db049a13fc96485051dde3b5c14185f709220374217425d9bde3bec7288e7d00ae3c44021808703ce07ac0ec81e11ad2097471d82db04ff09fc736527f9e0e37bc02185370d9e0784914843308721d547778dad0e3a520ca3684a1289638ea93bc25b1c75015e02b8e511df7381c14b8eef086e36b202bcdef00ae1d8c3a68e398a6638e202bcdef24ee38ec299804324521d444168057013a0d6471a8e4d053239f416d868709fe4b247838eef1df63b5a02bd2771c7635a46f78081007a164c2998ce5010e079c0f5832d03b2078493f8763291e49cc17282e704d24ccc9b587550e3a02a4736829f00ad49de93b80431bdd49de12b8e7d066e1dfc76b853324ee09646b48def267b020c2c8933326d61d343aa926d0e3a0eec054847f061a520c27f8eeea4ef095c73e83370efe3b5c1ac8dad2ce614cc6b48083031e02a438e8755245237ba72ac29f1ca9494627093d285d7058c17540db99162c8a06ac0d5037e036a90bc6e70f4a1e9c42388392cee19128cac333023a1d1277cc1dd06013b1e99b84410fca2032756c6e502ca12c474c4e938ce21bd477a832307d21a9a247d33727da123a746c30926c2058ca1f4e838cea560273bc62b0cad397e2e78e478dda4cf4b3d4e31892610a26ebc60324b536563e5847a9aa707f49fa4d5181d65a4a683c53104411e063c0882899c717349d545858afe1614294474b8d920c022dacd511a75153ea9d81ee8a0f086c13245038a3a14542c542818a6e14c48c140a3807648a4a4680a284fb45fc8ca843720d9091e28b850f0b1508c631582c282834f940d74123a73e08c2072c03b043e1d5438e874d0ec649cc17282e704ce039415682ab0152164c29a803b043e1d4441687550e3a4db405281f525120744370882081cb164c29a803b043e1d5438e80a926d6015e01d821f0e9a1d8c93982670b2614d43a8882d02b61d643ab821324ee4a240fa86e101ca08cc00780571d8e1d2a072c5030a9e0a0441080e503a100160028e7704ae38c41308ead0b26097c6a994d51bae4ccc3a68763049a1d4441687530f1a056c04392bd04ce09a429a803b064e084c671832d06720a5414c8e471b2a397c17282e701c20a7c14085070bd61bec02b8123031a0504396412383a21ea4410812318224d7c2da41238dca1b7c16940059bae021c19b80051c621dfc12d82591d1a3ab46a985910a6a4ccca6a803b26d61d5433f871d1d4602a46ca8185061a0a5c72a8e831cbd00166eb8087066e0ce400282db1c8e33840918e9329aa00ec1a782971b2a038cb1c8d06800b0ce419b80051c8e3384749834f1bae048c01d94d5010e084c10f874d0eaa1d8c123827d04561c1c06e94ba84fb048c14b809d060e0cdc0ec81e1067236540d7818f167d00160028dd704fa00d4683427d843e375a002cdd7010e1d340ad8e5f053e09fc002827c9dc3523c3b1874d26653b1e2f5925e9d4700e40c780a89d070a7c7234e57a16247c421b92169c8307f41008a289bf3174cab14db7a7b2524a5bbcb771bf1349e10a80810df52dde6938ea307c62dda693cec71a4d) (ReplayFast.packedGroup 6 0xdbc1a886fd1fb21f0c11e8fb71eda23e429b87168f631bf41a8835306de3f643e1823d0f623edc7b688f910121d643a696048f6314d41a88035071a44ac38bcf1710111bf61a8835306de3f643e1823d06aa0d5c7e191f923aa47fc01b95cd0f62482437e903107ce0d4c1a891d506ae1c5c8ff46fd84220d1c04193330dfa5a443a6841d0df51ec61a9835723fe0d448ea83e50e2f10cc902436f92da577c4b6836f053a10841a8835306ae440486c84450e2e205429992f322260f94887471780aa00dc3d787b70f621d6438b870100f20b3ca449111047a202485d49ab850e0b0415f86c91df10dbe4b6836f0843577c7b0436f815625b44b7887f0a4a00ac1a9835506ae00dc4d5823d2b9a577c8839109220242ec86c8551053e433414982d92dee120488783e5222614cc2c888150f5e1ee41b784209357008c28d89a7847608fa4c1cdc31ce925b61a8917f088a0d4487b83511f6e0d4c8ea80ab006a087c3aa87151c26530c84482c9059e25bc4e893c90c5647bc11e829705810dbe1d9836e9267271c20a96f691f300dc0218f6091af14cc40a48a98b9e257243dd2b500f102ae207844506a60d441d6887b140a159437895e7101e205c42387ab26b6162411e8a0f015659d44bd88e5261e48cc143962690f70d4c1a883ad10f61624b77487b86a60d441d6856510f622e4454838906ae11142c4823d141225442e780bf0bc620dc41e883f108e1cf439487ab0156035c06c95fd12ee00c4ae682cf00f2238c3888157261e48cc3a780ff050e243c10f92f3263a264a454c201088921ee376887b2bce111243dc6ed06a60d441d68565102220e42f185cd0b9e10244a048098aa229aa3edc0890b2e58422a6c4c32dd5111622289c312660cd445480bf1376153404e87db2dd626cc26b8809136e21ec47c81f502ca102c20780d7285e26ac4d3872127da1f5cb6b487b816e1532404c44513861f6cb7589b30a9a02744dd89331152379c25580b711f11f6e2a6809d137622a449984a50fb6379c4db454d888a270c2a689b709925c0422285c713851f6e22289c3097e26cc26b89bb126622a405f8335094a133447c81f502ca035ca1787210e464fb495787f70e7226bc962819d10a2049412083071306588c4b6454d937622a449987db094a379c22289c30a9a130c4d9454d915226ec10189330b9e129499f88d7266a1114a89852d1e02202c95788410a9a4b142c987f7138621ec1a384cf251a23e433088088fb726ec22289c32dd65c044d985ad094e1f6a46bc8a9040626ec37689330b9e02fc22289c310f60d1c252933f266a544c76a880b102214b42a592af0fae1fdc92192c526ea0364040859700624a342dd84cf098620ac47c89b31ca248c242fc35506ae5aba424c0bf0f27080c06b444590921e4c4db844511f2129425496e090931e4c4db86e3126622a405f8203266e20449218849013a035a424c793136e1b8c8fb88a904064cdc40688310d1a0c1c40592af126621242d689bb258a09041324849909226ea42ac20328624cda424c793136e212425287da90931e4c4db844511f254ec4d984a90fb724cc2e796fd11511e4e22288f912661e4cb2d87db11ae26ec37088490b5a22a4a3f883d081e1ca49d389a69093111447c84cb016e5c023c9c44511f2596c46b81fb1151111622281f511511116ac48445137e1b7c8fb884912660cd4b718855136e598c42f879327f609dc43181630fb60d541ab874527da26bc08f812511ae25b4ad589b3097a126c3649386ab5724cc19a8445137e5b8c36f91f7109221544db966310c656240b187db0e8a5bec9f682d9030a19fc25895aaadf7215420589b6acc7136c20589aaab1321544db966303e6235cac489af2ce704b4b7d5589888a26fc36f884912660cd4b71835706aa260c9c795891365598e8fb835706aa260c9c789b302ca11144df86df2dc624cc19a884909ae218c42a89b70fb61d149f69589135d4fb608d835306ae496cb7d896d023a235a8fbc35506ae197cb394855909211144df86df2dc624cc19a835506ae13540fc84b7266e202c409882128fa59ca424c9330b9e26ea3edc933017e22a2222c445136e12dc0fc835506ae1f6c9c78983061a197c9c547db888a26dc25b81f9030a19fc0158351003a0d4c1ab89b309a21d0c4d7925b0c5249dc4b6957511ae046408e8467020a425c84589a7071a55fa3a1c4b703f21b8c9a093ed266d11164dd96d5135e12e43a189b3088a22a23a1c1852daa26bc015801d06a6102c25e89ab282a074cb31840f11ae04644d3810506ce425a222c4b10cba059426b81f5126602fc2e786e1066a0d4c1aa835726821054ac487fb0ff221543a187730fb60c3422292c51b9a21248fb44bf897e5baab81c4772956117ab80c35106aa0fc2b7fc35106a6243c47e891708da0eb2b7ec203267d31762c48c5cadf70d4c1ab846508b15be6470938f119d5bde1aa8357130e4e3c4e456f586a60d5c08e811f2de725dc92d89eaade3228492d88b0aa731ba427354bd917a22ac2b888af0b9a0d4c1ab920b06ce22c492d94bd281a1042a5ec8a1115615c43738893297a54e2905c35106a60d5c90591d90866480ab77d6ef14121bb450756ef8dce1ba4502552383f6548ab76c8f124b62412b75c35506ae537a9c6d38d28515ba625c84b3121d))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc1cb84c9081e3adc4f089fd2cb6244c47e89050ae20d9c90549fd88f602aa4f0c3f70662198c33488e7081e3adc264816f09ae0e5c1a9835724b659cc4ae89e113cd27be37385711ff5279e4e788ab12de1b9c2e680c12a4527861f98331297a03040fd807313a225ec08e82cd280a4f8a4e8c35106a60d5c2b895b51f7610cc7ea499f86a20d542e3956692bb135c1cb88e51196236437385cd0ae249c2473c3f711ce102c480c397120222bcb2d840f29fe11ec46d89c513be110c37385711ff625c2473c66307ee0e5c1a8835311ce12bc264840f13be3adcada89c491cf102c1fb48e18c2a1902333c41513a9198e1cb89fb0dce0fdc1a983570992103c20588b51d6e27244eb857124160d9c4f3925b2ce625d47fd88e089cf1b4422f43f7872e0d4c1ab96ef07ee28144fd81bd094e27b492d897b09ce203c42384450c2f186c165864087ef5bbc33f8331072e0d1c30b888313ee0fdc26a8949116a173c101967b1cbe202cafc85670ada207433186672519185eb778331072e0d4c1ab84d70cd205bc30b96112462207441088330fe61f24473895d12ee496c4f5841528b2500422588e3121e046cad4495d89ae5bbc91883972c2220843f98863122e27ac45c84112b565b6c47181fb2329245e20a954e91cf48c42048ad31399185eb7786170cd2135c1988397037a129cac4861b117e20744059538917f173c44e461782de19a419882031a020e5cb3d880b0fee080c26b867f094e123c246841b117e220430b861b103a173c4a24617acf6204441c880b068e239c40e85e12a26185c2c8856d251922feb3d88171016080c1a98357117e239c40e861508be046c3a280bf2945239e2e794a2917f59ec405861b103a17342e7967b101e211c8fb957b088922a62e685d312a92226165929a87ef0d4c1ab86190c364ef21cbc917072e282426a8889068e0d4c1ab8a0f2dde22a4473880b10224abc3eb924310720fdc40e861512ba22fc10192c528fe02fc72f85930156036429685492c1a0e24204857713c2208c9c987b910321874a4543f787ee27f4334899f11ce0e5c50484a7141e22244ae8445262e0c1c45f897d868e1c9a48bc33512b9239e1cb8a0907ee27f425396ef09cd0fde1fb9677122d0fde1cb8a090a9a2854259835706aa4e3c4cf865f03f20c349c54397881e1494289861313a212fc4fe840b13c227bc1cb84f101550e5e25f8eb713a2283c454835306ae0fdc4be925b072d0fde47389d106a20d4c45f807307ee3f167dc8fc507163f721fbc8bf03f6030408e8333097e27f426b84af122e3a4c4cf816f07ee1c2c24087312746550a4f7c35306ae59cc4f78367082a47fc2789201095e596c48b56af92de01cc4504783871a478a15ac8b92b56135c95a87830e165abc15a816f04ee50ec4c956af921e4ad445c81652b561c2ab49c331066a24aab1fc6e72c7d232e29285130a42146c1a983570c32186c46e925b11955a3610192dcaceb54249bc566386320a1c14d559d8ba65672b08c35306ae186430d96f2a8270c6ca09556b89b2135c4f3439786a20d4c1ab956b2c220d9c1cb96632d1a01cc45e9675117d5a361a8835306ae239c47296758ae256d42409202acc70d4c1ab8fc509023f021cbc8b513f623841cb89fcac231494289852106a2146c1a9835711ba27bc45889ed13ce01cc2b896932b6955ae29285130a42146c1aa956b06ce23744f788b113da01cc2b88fccaad70d441a983552ad556ae05f8950ab3f0d541ab96f8a6370c3498d497186a60d5c4b8925b13a956261a983572de156060b49300aaeb0e3c8e954a386a60d5c491925b128950f61a983570c32186cb765431acea11129f6c0b718bd4ef64f3925b12e91a26344880ca63b1bdc27c52f38de21b945064ead861e3ab2600cc01121d29ae2f88a6aa5d707740aa52bb8dca4d7295ac33512a1492e1b39392a4671bbc2f152318b9e25428fbc941081224ea8b4c6ed0b9a20844098efaa25b528cb2e50a58a4a144c3094f798b9e277a78bc98b271e279a77cc1f702ca066a6f4c65d0dca1a326e1d43d27f5351e1a883571a8e560421a843923c9351e1a883570f61351631582c08ef70a7c6a8877b24aa2022535c0eb05b60a0c92592c8938705d417e49bf81c61cb24ddc4d909ae108a4dbc6391bd126ce00987d5077926be108803b01064ef24b6c0590aa208cc14f829722bd23e638c926d29511ec685690890866429238bc6e32b3d1bf61f9841086df050c84440ab86a20d4c1ab836f1fb208f437e80ab231247548ff912d053e45a421b8297212902ae37e829d06a20d4c1b78fd90f8608f4292802b06aa02ac0dd87171f6e3f247cc8f6d11f214dc14f8f8705260b6412d92291a8a3de238bc29d0a4a00ac1a88355006a0e348ef917f22560a7c8af829305b21c5c95d821e8e2f096c964914081571bf4199829d06a20d4c1b78fd901561f0c11e8eb70c721594292802b06aa0d5c38b8035071a3a6c8f2917f22560a7c152915f05264e3cb02874d0eaa1d4c3ac872f0e2a1e343c38649052e55d4844962d0286351c07182d72d1a042238bc35106a60dbc7ec86fd047a0d5c7e88f991eda0a7c7c392eb052e3d2a37ec6fd06a60d441b78fd9047a0d541ab87b103761c5c1c691df23ca44ac1f2880923da1d7c2409253293e096c8a0471786a6) (ReplayFast.packedGroup 6 0x13ae35586e50896105450044bf845209ca1fbc2b5088a0b240a5835306aa52340f2832307ee25c2223c32f02ca3a921fbc14b0c56513c4f1894106ae0d549c789d7082a12b418c839782960a1c6a28229291a077417e824104da1dc4b3187e701fe10f215ac44503fa0b240a582850c560e5ca2782b4872f02e41a98355017e03041918940856b230c14280b906a60d5444e88bd117e0ad4191d22b080d0ad6372814b038a0d5c1aa938f0192275c4b8948d050e07746a28229095a105498087fb0ffe1dcc3d5826f0686090418382fc850b248c05f88a084eb230c38b8f78836718ac162414b872e09d425f835706aa052c9c7832304ea0ad40ff83970dd206cc1fb943d050a53d427543f782964294a1d82770ce20d5c1aa938f04ea0ad40ff839707ee564422389750f52129c40984ea888f0ad413a9431072d0fde374861b023a1f120a5c32304ea0ad40ff83970dd204ec0d990a507ee23d4223854d099e263c25384eb101e1ccc4238595029603fc6a384790886278430d86408b2b09d41cb84bf859e1112223c27507ee047408f89e086470e5c13a8445059e0e5c15a86e904ea04ec0d9835306ae4c2c40788472662046c055847911c2117a15ac445036622e4ad5827503f642942a689f707ee264c33896f5072e4ad437582cf0646243cac88977056a50ca191c4d7097d09d68528667214a15340d98275050b0a1425384b512110a1648784af13ed09d6852854d064606cc1cb8275050a4ad4b0888e31172243c4fb95ab0b2a05940fa84d7082a111c4bb8917024a34b2223d0a507ee06cc4c9831d214a0fdc0d989932c4609040d98353214a0fdc4c9954703be0d54a2786d1080e276c97e895101fe2c3c21e843b8fca1dba142c6e909d64c2c101889684eb10ec13a828507ee10547bc81b3214a15344fb8883063a25244be89fa8877203c423832307ee10ecb6d84471e2d10ee1cb81b30646165437485250a26148428d835306ae10ea223c39703660c8c2ca86e904ea0a144078847214a5b6c458890502ca111c07f844525fa551c30b8972888f06cc191859504060e5c37488111072203439c880b0fae203c3f38389214a19fc2208199014210244f689d5018217342f094b726e90a16852854d06460fdc4c788cf082a5b6c4c5427590161fdc40787ef214a1534191838903660fdc1cb827510f2264c47a898f119e1ba4a0096db0d621984332898b088e211c3f38397068e21d213ac80f108e0c8c0d983970a4a144c290851b06a60d5c13a85950dd20a1421dc8dd1196496c3ec8640850b0e5c0d9832304ea1654374880b0fee203c1c483f72db63c5c48294010d6219843328881108e1f9c1fb8397068e0d4c1ab863f0c8210f421d852f020601041af87af088a056c40c82cb050a152c4b9828722cd165647196db13d509d640587f7101e211c3f387ef214a1534191838903660e5c1a38619088e09d4442890f13ee214ca0085950d52198443ac63f087a10ec2a5852f00824aca13ac27507ee567c852854d101e1fbc1cb8619089604944ba87e7087a03fc97e9546891700dc43d427586460e241cb8619101e211c37487ef088e18fc2a5880b0fee112c0e1848d0cc21acc245859503964abc3f38347087a10ec020852f06be1ebc40c8213042a09d443a4667899e267a191c1b3064611d40554323864606cc852835306aa0d5c096845f0da21b2420884070cce077c0eb832106020a5c0a9466783660fdc1cb8993130e266c4528a0f12550c8e0d9847d015506ce85283f70056007433396730646233cacf81b309920464462840f1d6e12bc46c961529d10c8e333832308c202aa191d0a509920c8a25fc1052b310c8e85283f71fba199cb39801d0646429425f839700563adc49981b30232240408289c513f622f425780731e9927161a883530ae256d4219908c92670fdc1cb899b12662292191c6672ce642941fb83970992103c75b83231d26261c4cd88a5119e24ce03989d08647199cb39801d214a103c75b84c906a60fdc1cb802b06a2046448083232b3e23947fd88d8920300ac00e81192ac50c8e1fb835106a60d5caa181052126421c853838d095e5bda0d9c323099a50ec1048175052e06ca333c9330cce429425f839706ae102c4e284c9081e24044eb89df1d6e12bc2b892188ccf24cc85284bf0816199c4eb4933a14a12fc7ea84c9081e27f4b168eb71266596c1cb857107ee0d441a9920b06ce3c5c4828ffb895e56d2499c3f712653f567ea90a507ee103c7eed3f3130d3f5685283f71faa0d9c9f9898a9fab0e241a9835723fe11ec1ab835323fe13c49008389214a12fc1cb965b1d6e480c2b889fb095e244a7bcc35506ae22d49c788a49e2f0d541ab8f16942b12cc66f4a0f8ae2397a504c41513cf112c0e19300938b103c20589c493c30d4c1ab898b24b625a2454c8a91ef225024aec9172d925b42473c30906851bfe27883f087ef149428986130a9a0fda331c6ff00f10fde1fb866311ce0e5c198866913c2103c264816f095e25744f3866909ae0cc44e789c70dce173430c958710a1279e19883f70cc619a447389e1081e05bc264895d095e3adc222830913ce585414c94d493cf0e5c1a8835723ce47cc2b8962c92bb12bc75b818509ae0e5c0158351003a0d4c1ab925b2ce6257408c810513ce585484549e191ce)) (q (ReplayFast.packedGroup 6 0x81490388111072490cafa83070dde05b40a5852106a60d541fb85e30bbe17242e788bf0b5a101c05c80d7013a1124491862b264e099491d82f71b89112622282b5040a481c40888390dde0fdc2f188bf24860d4c1aa85c9080e02e406b81e502960d5c0b692770b9e251440595f509aa0cbc092870b2b52062c47643f7890e09d42b785650046052c31c835106a648bc7ad829d07ed0ad615a80ab029605b4238923106ae49dc4f584450dde254445c929f106e20cc22487ef255e27dc42082290f6625dc25fc625122d0ad6055814b02da11c4918888506ae49dc4f584450dde09d41c48639068e0d441a983550aca15a44a888b9040256ac20883f3047e08a413982b50eea01bc0348ed7071e1ca48e991d101ae105420c808313661644a324449907e1eac055814b02da11c4502844506aa0d5c9c78993092259dc487416d888a008c47286ef04ea0e2446488930b9e112420888db02da1dd441e8e7109130fd42f144878aca08fa224c3f30816111401188930402239446485cf0dde21c413a814b0c720d1c1a8835306aa238cafa95e71cbe57e418388110ad215bc3939243119e1ff49dd830b1dae0e3c78091d082db03040a596d504ea008c29285130a42146c3ee934902da237220fc40708210fde110839780e20b5213ac02304ea236422288ab029602ac23889cd040657d41cb860d13a50e5e183830b061e261c47e811302ea081ca114275829609d42398c5c84eb008c4498445004609d447188e52cf6204441c924310164abc37682032bea0c1c464947f258a4eec2d6839584820d7604e826484eb09d40a5416d88e202aa013d6e50295008e2228027029602ac2c4846d08ce0e24011863903fa0d740b6839511725bfc600860d02c604149798a0d2dd244b21cac1fd029657d4991830b0c1a246a1aec8a513261bc4277880b255e24ac4cd9407047d0c8e2e784be82db07f40a5816d13d61834afa830b13e505b60fe814b02da22e430692f3141a0c2c32f965d0f521e8c3e488312da227dca9d84a50d1905b6afa8d01061605b4306814a82db59dc500406b81823b6a013c13b0156008c1a983572d2605b492d802700d6261c455893b138e0d740fd80bf09b2047c678406b86a604ec0358027029605b41ab925b01560c8c0d98477088a08a414e840b03fa22a415a9589072a22ba191c1e903ba0d4c09d814b02da0d5c92d80230a4202ac292851b0ca2183423b84f1282a19f4b47840b0bb10ad63fe9399108101c63c5874e80d7009c0b68023125622740fd814b06a60d5c92d813b01560d44222806b1eb601c4118814b0c720d441a9860d052a2594185961680e32554055814b03ba18344b28477061613c49af94150f46252441884ad1bd101ae329814a804f009c44e80731275009e15a816d064601cc01380230a42095445e85cf053a562443688a500d601c40a2834706a20d4c1ab8397048608f47ad84450dde087c3a686fb07ee178c630838f072215a46ae841f23a50fde0a5883f0f564d7c185860d11850e5e11e835106a6483c882436987224522191c2b5045204fc0a2835306ae05b492d80232d26261c45589c709b20c8c4e7435d82de058c4e488fd2dba11da191c0bf0b9e09cc3ba881303a259ec0b78163139a2724b6e88fc856b052c05582858ca608fa0b6c44500465a4c16489692d5e228449182850ffa07f40a5872124862044a2f89772daa25cc26c811f0e1605bc0b189752dba23c2011c44505920ad40b688a11246008c4bb86f106465abca2e92450ff90c8e1ab8355271e25d416c814b1e36129c407880b0fde4abc3fb80ab08ce25cc08f84150896112435886b70912210413888090eba49249644023829609d422282c902da052cb6a897306460d5c1aa938f12ea008c28d823b06a20d4c4b784151ed63f047da80590aa20d741ad8f211ebd0c8e0a596af04eb11b4055416d82da052c1aa8353291a079413a8323115d09d60b6835706aa4e3c45a816d029618aca278275095a230a13ac16d029618aca27948d088a0ad413a835306ae496c03b83690592562444e8897082a0c6c1cb436982360d5c1aa938f2ad607f4197836902ca1d043f783f713e6274c20a836708910fde0fe811b088d0da6015813b003a061408c835706aa4e3c16c835314023c5cb7b84b9020a0d9c84a84f1212d09d61ab8355271e22d40a582871a8a08a4a4681dd023618aca27832f05b2230c44e88b90952174c13a9325112e202c18d92af2bca0bf20b6c3f706ae0d549c7835324b655ac0a5862b056a11140fe82c9065e0b64a468287289e046c6a2822902da528c78b89f31ce2111c3ba890503a20c6c2568397090e0a8a0b6c14b050e3514114862b289e07f41ab8355271e05b4979836928ba203c40587e7255e39c44a489650952598c07f841508790da60a5862b289e523408d835706aa4e3c1a9925b2ad627dc4a88a0d088e243c18d8415095a0e5a0b6c14b0c560d5c1aa938f06a605b44a4841500ee24ec03983671f8101de37b846d00ed05b60a5862b050e3514114948d03ba046ca27835706aa4e3c1a9925b2ad607f419782d9068e0d442e98e710ee21dd495787730e661fbc0e887a1106613acb2e83071b8a0bf432c86bd0c3a02acb31846d01fe194c0a4807300da096cb7b89d310fe273c87d816902da51542d7841506d1) (q (ReplayFast.packedGroup 6 0xbf40ae82ff0cb20a6c03794830d22000419a802900360464293869324ee15343c581f7061e23044f880bf28151e2e0008335112a240c05f820128151d76488830f14211d063d092af0f520cd405f820110820ac40e8454d89b2135c4f2428581fe087410c822f0226228c4cb88cd0a4e08046a2896705920474afe87a50e66051c039823f0b1226120cfc243033e08bc4d0852728860a144c8419f8486087414d80ff033e284446089a112321bbcb2e806f0f5227fc39e84af1df1067e13c87a90f461cf4418854d0972086c1a9835d033d1536479891100de511c48342798dca59749bc88948487087414d80ff0002086c2a689c1142223042e786ef04021d74b2e87a90e7a090c48c8163032e027413285ad2c39090e000854d118228444e086ef043a0a6c3ae965d0f424abc96282430b9e02fc13987a50e66080444580ff0432044c47485271a8a25fc08e82c922aa43440a382790e811d764e08201000202fc16c8335043a086495c811311d2149c6a2897f023a0b24a1b95fd05b60b843d48e4503a1153616c821d0536000410d875d114e26e42e7878b2572044c469852703f602dc13285ad050a15344da478b8eba26e4370865f043a0a6c07f878b11ee00ac0b1955e8f17087414d811311a6149ca1089b5050b132c142475d843a0a6c07f86e506161d743c5885d0f5659741a1889503fa044c447478b843a0a6c07f875d06161b9432f821b0d1616b413280b7013a000418586e527062252332c2ed0cca0bba142c219050a51a23aec30b0dca197c10d81f726f2058c3d487a30e7a20c40cb835d0d151d0601a96388d2708744bf829b02261a4a38bc21d04323512386c03d29251aae2f894f709fd1a4e4b5830f11dd1a4610e821904360bfc17e86c92a89199e2d6826486bb16b41ae4665848a1c32320c12d2ca1177e37685cd262a4f9a156c8390432173424385e285570b9c15582ad24bd165648683091321154645388a3061222522a6c4b3267d149610095fc8a430804b22451b86165972283d6c910a10fde312895c800324bc000896107ee0c3c18588eb045e249a1fbc9530002258449786ef0a0e23ac1178325124e0fdc32f868b10ba1eaca87892f043a086414d8113118e149c1648d45123d141e0008961125e141c4a3844507b9141e497895300022584377806f124e197c25c9674888b21743d5937887bb12c46f4422f843a086c18f89c280030c9c2898953113223ac49784450dde59743d487290e7a087410d9313124e058c0fb867f10ee08642e38507013a57240cb84a5020a4f6c463937d123e51e406a80bb017a00041ee8033043a086410d80bb017a08bc88d912f217e0384b1c422f843a083c2c9824b045e1da441587071c9a09e429a90c88a270cac275c5c7016e141a117c21d041e086410d87630eb21bec125911b225e09e411743dd8432086c89490ef07ba44ea222c92f043a086c1839313124e0c24475860d12b2111446381130535111649781fd059e226494e933b2c9a25344a1857129fe118449b4419864e09921fbc21b0b5a0d5e05b826480df06040374355843a086c18e931286a71a4c354869086a30d9c3eb87eb07f21adca854347889e4dca182c64b0ca21b6a13ac6e52a120cfa0a5c4af097212d466940ab83f207dc0fa8a7880df087410d867b060900ae0fb81f5114d008e0118fa1071e46aa011c38d07163eb200ec01d088a1bbc01583550046052c1a3835106a60d5c0559231139a254445c94372b560804afe935d0f521e843d3806f00e61ca4957883911c6035c42085e324ee09d404090f113d61064b1c40ab8156052c23884eb0ca6008c0a5863906a20d4c11f82290a260fdc7ad9183279245ea289c44506aa007401188d9127622ac0fe85cf286a2102275c0ab0046052c31c835106a63e447c98f55288a194c7ce4355805602ac0a5846d11721114055814b08e611b447181fd003a48c401195ab2bfa1e849578589047e08a41398950850307f49a188de82db55447a6402b80561112013c38f22f5007600e89cf088a05b4013828107ee008c05584f11f3610cc13a428180460d4c1a8814b22f6009c8c1854b0c72434c14094be804f052c32980aa803b02ac0a5846d140a052c2398027003a008c1aa897b13da239409284450de2337c99884b3094e244c50984c713f505b6502802b80464f1a00ec8bd088a008c00e93c7140900760b688e501560d4c1ab925b0046052c0158351003a11b44e7827500e658b47c896dd086e10cc08c958488933e4c1c58f9c87ef008c1a98397871a0e448c6416d82da111215ac4712d0105b6095814b004602ac2388a052b5205b43d6891284eb008c1a8835306ae461c8be838d1f2d05b6095814b291a56a4b134023829618e41a88353004609d422280ab02da11c415a8a0512aa22f4a2f881124861ff403783f712f61ecc11e8f5b072e087a1fbc353056a09d422280ab029605b42388a050de208141ab927713da2554ace89df06aa0fdc2e4840703ca077c35b88bd28be203c3f795f5122e27ecad4938f10be310a1fbc0ab029605b423882b5140a111445e945f10164abc40787ef12aa02fc378820506ae49dc4f684d9065e0d5442082290f6625ec0928625122e1c2c40e89fb02ba5b7a15ac4450dde0ad41029207102220e422488a907ee178a224c2b5088a) (ReplayFast.packedGroup 6 0x1bc4cb865f02c626e445d891103ea00042e984db00360c1c19a821d04321b9413c87a90f42386440e811b0c2a1d041638978888f22ec48881f5000202fc00d8307066a145429181650cba26e43728279088e1e8408d881d0c2a1d043f28978911f0c9c00d488b864a006a442c3af2c790176030805c8b07160c2be85289107060433d83192b1d22060c0867b28d610b4180487f840e4bf40d7487b84524bb42ac841690f30334016487784a218442944875816202b439b487384064b7a438cb2d16822d6c6fc8b5c90df1974254881d10164eda3dfc2111a811c4e06c80d700aa00c404180790e2602a22bdc1fb00e6489456945798f7e202227dc57b09f615e22afc55b0abd141e28384be803b00749f545bf803a16fa2c2c01d0b0921b600e96b48b3b00742ce43cb803a0f2a42fc01d2d5905ee00e817a828300740a04853803a4f92305c01d0c151ffe00e95e08ff70074af747e5803a2c423ecc01d15bd1f1600e95c68f670074acd47ad803a37b229cc01d0a711e2e00e94568de70074379477d803a4a92097c01d025d1d7600e923e8e6f0074920402d803a00b2294c01d0a511a4e2b894708d231adc31f468f8ba6385a0cec21d043206744b545e5843a0864987414d83fa05322cac2010689146e372851a87bb0c3c1ee45518b9e48ca275c0631c75109628c842487b3081494e435d8a7658da18ec6f12bcd0bbe2ff8e3085d311bc3fa42a18a623c12135c2051c8109a63788c8c84cf0c74b114245861a1a3a121c1f32afd08be2589560845b07cc2f2422b8dd655ea003c535000d01d62fb9474803701d4275801a83f30b3c9e3419faa420b34a56880e818f1bd49df4075803601d4306840f288101d6063807511ee087410d801b262626d44dc80010b8e099404e8551096a379a063c21d0436006c98980750b2a031c00081f90612265c2e78551033e2224306899c83f301d410e821b00364c4c00089110b9e16540638551033e22243068914818f07e406389b483f3031c4dc80c700ea087410d801b262625ac2a8821d04323b9c4d6821b00364c4c2a686ed00020cd405f9287033b4c3c46940c780ea08bc10e821b00364c4c00083350432165426a81f90de2031c47988ef12220b8c2e792071016207430a82c0818f087410d801b262601d42ca86f103f2000418489970b9e031c2d69344818f087410d801b262601d4184859504ca12d404e8001132e379c2a84075833a090c03a896b0de2006c000821b0b8e099404e9383113d01d612181f9045e087410d801b262601d4479822d1302000406382670de2087410d801b2626171c132809d2702228a063c00126b608ac3d481c5017e031c061873d06b908b610e821b00364c4c00085cf132d01d612181f909aa08bc0008335043a086403a911d05ca08b42e7826b13724d6c3d481d10542447a116c21d043201d488e822f05ce0b940008245048607e426a8335045a09cc17787750ee6074415786bc845b006c2e38219000208bc06490b9003619fc10d8265225214d42dd882b105e49b43ab8e251c8644941ec912284574d6c958827280eb08bc0008245048607e426a801b0cfe0cd410e820f04d2099c116869121921a4c378935b0f4201d40b182e90b8e21cc40e915b0c3e14d49464075a6b61ea4000822b03f2135400d833503a204742e3821d2192456c29a821b04ca02743788f81270201d2349c21d0436006c98988f70a9a229c4dc85c704ca027425a93548d230004133826909aa0cd417282ef055507e610281f911ed0bbe37886ed1371090e1218001136a22dc50180bf28f1090e00d821b013a171c132419d848626d4486821d04323b9c4f484d903ee086c00d93131322058c00085c704ca027445b80bf033a1ea4b2e86eb1a8a281a0cec01b00020cd410e82190e7a07440ce811b05dd090e10e821b00364c4c121815d0a9a171c132809d26b61ea4394869111e622540b793e7120e4dbc47f469182ba087410d801b2626058c0b288a3131a4f9c9b789888a9b26040b188f68487000412180bf114e000412180bf112a0004117824326b61ea439e82670186031c05f81bf06bb086485c821d223a006c33f820f0436171c1329129013a164c29a819710de16ec070803f105a1c0a121c01b0b8e087410c801b0436099404e835d094a090a1aec35d0a9a23dc98188948a9b135410e821900020cd40fc870b02360afa1aec7370f421df41ae45278b9e58721aed35b11ed0bbe16384a527b50a160fc84ec845f08bc14289b5121a000445b8a03258a4ac42484285845e000410d8285114e23dc4dc80bf03ea1bb49628775255e1ca441980d706ba51fa142c001043608141428895122202fc2e792c50eea4abc394883301ae0d7463042858036000410e821904360c240b1911b225e4d6c3d092af0f220bbc359866904e202fc4599131053e171c261889f04874f6c160422f843a086c00d9313000223cc4c8898103f2228c05f89970b9e4b143ba819f10261ca49ad9335032a035a0cfc7a710721ea43948001043631841ae93ba8053196432e865f2b45006e0008335043a00a410d801b0536090c0cf89c1114e26e44c080bf0b9e1b8403782ff05fa1a4411789b1290619640ae896b11ee135c015940b135a046493b8526833f090c10e829b0002067c142875d0b9e1bbc10e821b2572)))) (q (q (ReplayFast.packedGroup 6 0x577c68541e383b61374270838906c60fb423a92f90ca603fc269848719d5076e0d5854d03b60a0caef8e9c83b709ec5bb83e703c6076c2a680ff089a144c2698d5683b709ec5bb81e903b6054c1f683df04450fb626e84e1071211dc14142238356577c0d581e31d3a36642418143044506ae6f981e903b606ac07f81531b7a105a0d5c4471b060fb432981aa888f137436985230356111c6cf8d832a060eacb06452383d2137427081db07da054c23c43ed99ee078c2b2827b16ee03fc2698d3f07da144c6ed448784f60f9c5bb44179bb610dc72e4363850634846f9803504f62ddc1b1853707ce0f941af8d6d1c5a3c521b1c27b06c62dda1d9c74f0e0237ea141cd2104f62ddc14181ab07220d8e1ef8e9c8507153424341ed8be20a0a0f1c1db03d20d8c07f815303da078c1d98d8b1cd90ece0ed81e906c603fc0f681e31cda0e94730848301fe0ecc0d543639ba2341401a81ed03d2137427081db03c639b4291847508f20e2409d83631cc2088c2238e6529861c443a78e42844706ac20b822325090d8e6c6827b16ee0d8c1f684d31a9d148e31c8653006a09ec5bb81ab09a634446a78e1d07da0e4473044e38b0214a21d9d507076610dc68e43b38082076c0f481531a22137427083b30722148c23c863925aa209c38a8079028610dc73444878712121c2718ec08a9b09ec1ef8b76844749f41114523886e3bca111c035044514561c695de89c734841c68e9c89bf0b6c355443188620f32243c4e109c65b12223c4e109c60e8cb62427984f22db213dc4dd09c2137c21a844704f6121c1d494a0890f150c7768db0888f137c21984350d9a111c36284a5090e1a9c14c8d9889bf1b3422386c5094a121c353950709be3a5c21c82991b55144e0d58983082d137ea8385431b0e36ac0249263074e0f8c2698d66890f171c223c44709ba137c0a58487094e12b45c3448789be13740a58b8109662df2242c0510cc5120e0f481db0ca6054c978427b84f6105a226c65307564c42223c325094a076c0f180e48767014c02a8cfc8763132ca3442c78c4a50440ce844d0be21d6c3c342b189721a32157c0b7036d0aae2eb85d500dd09e65a78b58841f53ec54f830b15410676312954e80df183c303852880570a4c14a94fc80531f6c9774001800200ac00d83270052006c183840b2bee282a014c01b064e2702000c02b00360c1c2058001116e229c98b84b7064a2252000c0010402067403740018002280c00d8307064a09e448840018dc200a4409954b0002173c00d830704320c944868487136900a600d83070f524d7c4da801b060e1ea49af8001017e173c3ba8273258a1e5c37084d5000202fc19a801b064a0c6447b80291302153422393fb055625aa0cec20303f626d4b2d88d280df080c0fa890c80d71bb42f14059817e21ca015c01b060e01bc015819d1e0e57dc0378059033a26a401582030002173c9a88dcd055e57e400082b107620ecc1a680bf041e01ac99a88731bce345c405803100aa14b42a587f70b764a344158661010a3944246406b80020ac410184ab0906121403593e724862044903406b869a080c00080bf0dda13542e7801b060e0cd472f920700d614b4405803100aa4abc3c8881d1caa199413942b18766080c05f86ed0b9e4b14a678775255e204c39488331df60364a3f85e3006214b4a7942af833a01bc02c89a926a200ac00086ed0b9e0ac43ba883d258a51fc2f1852d055d0ac6409967a855f527c936926080b300ac00d830700b2510c453405980de00ac00085cf04060abcafc89a9000202fc02c84b710e6173ca14880b255e09cc029879104061bb440985b109aa006c18383351daa0d2c01488210a2a058c33240598002173c05f86ed13520ac49b38001017e173c10182b10eea09cc96285af0b621bb426a80590fbe1cac06c80d700a621f41634059800202fc2e782b10eea09cc96285af0b621bb426a8335041e4d446e6834d01120164289838f058e4f9c6f3872109521a0440e93c50c3e18742bc451384061bb403542c78f2e006c1838001066a083c0188e552926197c38c8821010a1992158c5af0406204c39487dd28c6036406b803126a2020c92342af8056006c156c3072bed00ae000806f0b9e006c1838335041e00ac0ce80bf055e0ab44ec8887136a282c26d86ef2cc251e4100965d2cae16bc3d487a10e521f7495787fd26a2373496282730e2600c402980830e8202a415881d0855b0674037802b00360c1c44582ad11fd0ac60428718855f00ac00d82b1055e0cac47f42b180360cac48642af833a01bc015801b060e144c156c8f72cae103c47d419d8056222c44a402b800201bc2e78523033a22b4451888f11821b840b180010192136c00d8307043a086401588a706861ea43d08e19255e51f408d82730c2a0ac4163889e833b006c193806f0a4606144498981138226a42a684db0dc2197c0fa8001017e173c19a8897055a06743ca87470d7a0abc9fd489789b6000405f8335112e25ac08e82ad0e8d225e26d8001017e0cd410e82191dce26b4156811f0e8d224e00d806f060e00042e78219090f121ca864741823a047c2bc45238632006a28ac01b06322602223c001066a087410c8ee70e2e26b44de8619252a3bba13cc4b7262e26e2037c88b13ba223c50889110002174c26d844713f2) (ReplayFast.packedGroup 6 0x436a098c29319c204c22f7c5350bde48a24eec2772811276e12895e893af094429446618cc2469a4eacb3717560c245dd49d3a2e2577c86848f7819e0022107c20f11ee2bcc1848ae493072d5c4c1407185ae01c491449d18b4e19f24e7c543292927362ab84069393086c4d6806e938f164c16e49c583ae4bea4e0c62b1b8926f686c95df22fd26e61f68528936b3d841c7910093674f04294436f8a9a577c1b78fb693630054b4e49af8c5e0b024d6c5a30b4e088a4d4c0f5052526860c1805c933f0124b35499d84ee1f2a4cdc5cf2bf1265e7f9818f208d0d16afe83451327574466c4387829612cc1c34983930631141868c8e92ff25fc1c248dd91ba095cb5f44a7894e12cc6534991931a30f24c7d1090be243324c6c30f18a9262e2e785cd1661262641892ce930f430453590f2930b457c8f291df14d645024c0c9812056064c7f4498396ae2d8a4c0c195031e422a4b5c96b245125fe3b3851292a707744a948e18da22382493cdd708f103d607a892692fb1bdc73b46d38d2e19bc36983f08b4b565c22345a18b4216924bdd3ab273d25ae021896a92f31acc9d7497783ae101a4bad03b031e42b217ac2f512e7536c14949718c561e2a4b7c4b509662db24b5c03b007e3fa24b3c9670efd25a61a5854b0b22085c9464967ad7e16a24b2c531014d25861878c3a92bb093c0164959a4d652224aad1ed2bbe443a122c4b90489254e0ea81ae884b146421249518dbe195213fc1fd04fd050600d8140929b07f4b3e47d98a6a393230bc6eb0c2d00ae2fc802a8d271b9c34946358c6a1f62300c6e926150be630082f8929314442174947800200b243dc22910f525160fa912c8247084c091494383e6500a4a0c6e52d6d24ee01b8d72926f0d344d7493389ae45a2282c3330a0914262848e5084ff173c13f4085842a02123b5c34d0ed51e2eac6878a852305e414848ef91de086415f43418dbe0d02497ccb316020b3c637492ba302462c1c68f9a915f0b3c1658ad88c431884457443b88761102181cc1715f60b24634429180360a44181492781f2078a491c10d02a9247e14682fc90771b94665883a852309441488300922b24547d5491b8e6e116a48cc309189d245e9c68c3a922b472c87593c92369244e5a1830f18051a263718689266d231646281e892231b2c353490f821e045c016490d9eae577c7d0433f8dd60cfa484c115021a00b2483c2952c5e08c243dc08710f524167d09171028641d20bdc17b093904be0ee809b025d134e42984d285f30be407c8292920714fc30945b58b6a38d22b9c0c9292d08962b98224829b04740a649018012046247fc287270d23f622386128ffb1ff482b4387894e2e02030c061025a0e1a47dc50d0a32184a476c8ed0ffd23de1078aae91eb23cc57f8acb05962b9a479d4dd05920b3c60d48f196022b9c5518ead15f123be31782c291db01140ab46458dce1912475c53b0d32121a474c2cb1725239631a87c491c719d433c858491c31b242d5862e91bb19eca9448db8c4e08ea46cc7cb26e5234e02e8384919f21ec20b48cd8c365492465d5410851231e4638f39072240d2464cfdb23e20e4491048c7a04640b41c78f2e918b49443188528913b227464748af981622bc64348c383fe287a460c6790a51226644c8fda917f4b4479a48bda16e423c1c88f5091773fbc79383911fd122e645c908d1e9e0e3484c48b991720e441c58f4491733d0c1c790828c5f18cc3178528916f186c56745a58b4a07a245ad32f2a3d22ce7b09111072243da458d0d321b610e48244887a03e221c80b48af859a2bb244bc8971f5122b67c79171071a45ca455cb9f05922b0a454cfe12a0a3ef41c58fc686d3441445483691ee922a61c5838d1ef916662cc9178914f053c0a881e2911f008c44791a0914b40f4ad390289147586c80948a19132467244fca65059229ea44ecc11059a2bca44cc1432161225e0a1907a8b3316648e74895886a469231bc4730c6d224e2218478911f46dc1c88fa29117081c89f488787223cb2148c2910a5121f687683911ead20ae5d98ab7059e2f2a413c0f100591ff621a91148fbf0f2404d47db90be1b4a3cbca5d150e0b2c53947958e6e117a3c3c85f093504e607a81388eb700e40c880830e83382410f40db99162b5406d42c598ee0b2461241b383660b142aa858a8e57020c93c4713a8d61dfa388cc690596305a379c03b29711b6e3149576834316440d042f385e60bd413246d38b4a0f32366c85f09411b1601d86228d573fd486d8191209105f60be866582f200b2330cfa9071a46ca30fc1d7272d18560658410892b53f4301442586fe10942d4449387360d1a22ac455092612540f4805d1c4d17f637a84c909f117ee25c92d68be7082c09695ec8baf0fec99545d5873e0d1a2dec05f00b6078a2ccd0811f5e46e42af87110e9e0a84877455f80aa0e3c0a1803300f1153e04a81e28a9b4a8c7b04523ac8e184a0d5c535044101760d5805c8a2706ac2af430583560c12270c1ab0b3113760d58dac89a706ac2a74487835659a2241c1ab2b6111360d585fa888f06ac2f944178356489a1f6c1ab1dfd0d8e0d585fc81ef06ac07b428383564f3a13dc1ab0de5088e0d58ffc83df06ac2de4009835600220f4c1ab0db5078e0d581ee83b7433414f90ba8357076c0f181ab0a9a)) (q (ReplayFast.packedGroup 6 0x1fb43f787f9103e071c98043a1874253b26edc2610035375e2c9824c8ba300f42e84dc39b864de26e8d5db0aa11e5631487949b7b06443a04db1a4724662488c6c3122136b62038daba90a30126cfd24501a935a62ab83a11ad1366601a946e8dfb1bf41dc4d8d8ca60eac2914d8b899e06da6c3c37b08b92816199832f1805067e374819e88a735042298a049b0711f4ac9847898274e4cb1d8b0e92eb2a8c1878ae68ab7156ca2989748ab741ec80d8191238910162ad84048f3f15c4569879f0725274688a838f22050d8e1b189d103d12bde041808122a12b2e6098af7024a2b2a6b9c4270ecd248e1298264824f049c4914645a61a19126b6c50d2d51359e04196909abb15c43214d579bae1f2a6a7ccb318de0b2c60e4cd5895e335244ac4391129351e11f8d418432018c0164d3f8a865aa2696d5751f69348611480870ec24bf420b4cb78b9a4dfa251c67b0945230e5b395f716b1128ea3583d109451b1e368845e81df03bc46144998d8e4fe2218cf7325923eca04bc0fb012e126421849a7a33e41c40c890128a231464288858b134d30169b9823e9717467c7cd838f23152d4e8a991c522da487c887921509bf164c26f4b418ae2485a461d2cb0a51078e0f180f5012909ae13588c2959b09ac56681fb14f1298630d8a60959b09ac4618aec916f186445b48c38406230a045c08b019d2a7670a8aa094d72b345744a3ba58e271404d4a1189aa136426d8cb6801309840044a0f90f608ea4e1c62b025d0a46012829104a924362568a3a91ef2dfc2568b8a8ccb338411b957285f30bf4382866480130f84004825b05f2171c29f8d33292a0e241e989848cfb14c4a52857685f316240048001047e0eb42b18607003900261d280088273569447b8118801319f41f2826304b65804114808700120bd462e853f141e184a004d6010452021c1d5839f0b5a0e24000863908ce11b423986510c962d4c10684e10c1a01bc2a2887b14e208e41e9840900120a6c7f1842d05f204e40f180cf00fa2434665891520a21d04aef8980801308345a980872b4a4f8414b80cf0012046401789c3121b29ac50891c1121a387476b90e094d712cc25a8b411715270e48a8a6b153a577c76b91148cfb098c1f281b704b6000414b89c30a7e580411482f5010e19f43098c5d141f10242d2467d8452021c29f84670ca2192c30393e109c214a443d83d314de19f24edc081010645324a6d2e70535227e44f8a2a8e2f179c21445bf8e2e01ba162cc0505890bd610c85be812b025417a48eb859e253243cc4e510f1112637b844890ef19e44ed4827843a209a163c125058d0b3616694ac90df135c437469f8d3e23aa291c53b0a450d561aa88768b3b14fc2ce494183fa25020a6c2c902990e1e1c38a0e8fcb0e84032462f8c5e1f92602c2cf180922ae4558bbe95bf07740f28ade9a3b342c0ca81931fc91d0601d87409a23214c0da4d0ba0ca45dc0c890089a0b1f2c23c4cfd899606da0a0c209028133de05a804a825f04bc16147e5825e1f92368c6c10da133c6101956499d704ac666c62f0fc9332e819904120024f2479b4c8f847a54d2538c581046e08fa51ad5f1146a29c41848a42991b2c94555830f15dd322e1cc83a51e1529f62598ec693f727ec53e4c5d89ea1be262bcdf5032235fa62ad5a52ba6246a502c095140906be10481ae986f0e2c7c24bcf9f7e3f341c58fb28a0f2e545d38bd10a0e2f3a615c309174d1a6e34a869b090d2806500802c984b077c2034c1b8d664cfa269c11709a5305e37385e09823082426594249817132c9f648c5918a43a2600c03700823cf25c0c0ad016200b22dfc6950d3618242df4b77a6e649d43514961a5ce540428c86cc9233077c0eb81ae84f309e448c896105b20c3413c4b5d98d632c41878b6896af15c4b3c4b4f8b9e20825a0c98b2bf121e6aee86e30dda33722ecc5d903d1032e0658878930b0cf446295df13092c9e0c790569623186c3874aff985630dc3128ccc8b7f21ec2df4ae5835206940f145d990f6176256fc09b0e6d09d6185827495b32bc4593830f15592a7e9848a9f13020e448598ad5831e4102567c46d08c60e0245dc193032a22ea54fcfab23520e448e54a6b9fa63e247d58f7b14d63f2a54ed1612286479c53591e0923324646374a87a1d6577c8d44a7ba9fa180c17f82fd0bfe54da537c1770939284e18584ad18ad284639f94fd0296283e5c384ad16f9107e1e9841e941b0cd4b6648c5a21243148838a6b21991b560088ea28da31b2436886d51189125624a8ce0941743ac82581911fed27ee53783091481278e14388ff0d920bfa2dbc9e30b6d21fe4fd887e9343217c25147118e2232aa4bfc97f003e00844d04a0796860b2c5b549d7a7be3a4429449b38dd2534c374863e85070a0c4eb89b2940b01740f180930059280e19289fc94031d7403249ff8c5e4df24fec11310fd27ee05880ad0eba4ba22a7c0930a9d26ce14189b293f316e494881aa889318a4a994397859a2fe2013c027072e11224f6cf9913da45fa4fbc07304064b74a8f49f398de2c041648c1c93e31b9474049d185ee2742066c135019927b61c69188819b033495549ebab7231a24f4ca87059e28824f2ca9d16822a841668b62804f460c0138f9093c74a041af412f83ca04ba4f0c03700863d524efd1812bbe) (q (ReplayFast.packedGroup 6 0x6c31589ab1b8a08dc30786071181021e0fd93432855015e19a8b4e800b00142cf40119aa6237a002c1f3058a14d419c805726661d54397871d066e001400880871b6606846d040878a6a021c0c88d231dba014c0818936802300ec0548e0b0022399c6d08acd1a2500161e7800480af0ce40f982c503d6015c0028d6f1a9a038c4cf8d3481c707ac67380350a6a00140a180e30e5a12e41e786231abd038e07080e31a92381c6b1433987be001219bc057133e0012162c1f303d6001429e8057058a35ecb5483cf07be36fc774875b1e390b161f0800483e707ac2b28cf3249e021c679805303d634ec002853d00ae084cb5483cf07be35fc62b8de329ae0d34041951083d7001429e80571b8d079e1628a6b1615078629a8d3883b3224ca454057800a0e9402b40e783e657ac54e40058b3e015c75280051b9e039c4e38499075607642788499138e00140738dcf1d4a07640f5841107a214ec15f41d99b72374c04381e7066e07640f08339036a37d40ca89e502a6532c6e5829f16862d2c59f8a3316522d3416d92c50eda597a073c0e7000b12642da853b11e600140438d031c861d343ac8ea52bbe0e246dc858b0aae3434404829f19fe381ca658d19086e33b2697c0e1021123ce00280870a6e0ce4697853b1b1239cc02b86530756162c2ab8ecd071a23cc69c4d8980ae00143298537008648a43a68759075635646dc85572bbe0e347318d891c0e532c6cd4d89810e15142ab8e3b285934be00283372666577c3a88389071a015c4168d2f0efe14ec329858b0a46155c33f941d1d6534be2d689c709320992693c9b11ad1271e14c89c7000a021c6bf8cf31b9e014c0a182611c0214cc2458389071a015c7408ddc938f09840028e350932539c0ec81e702a60c1c2b289c704ae36224e3c537044e1d4441687550e3a1d343b18349010e1c344e38d2f1b7e014c0818d26938f271c939948f0fb2173c32f86e1097238fe2f192c1259d36260028d892bbe0e2402b84390ca61a1471f4f058d2e1a7443d4e9d87da195a6ebc44f29c5361e84d8191206d2b5656a90811fe2065485a4cf183223f7a675c2db0112375a56acad50326063c8214ad5a04206448e64013813e019c0094a95952a064c0c8901e952b2b548e54a43987a2dd41858b50927710d48e145a987e210242d447f1948612bc54a45b78b224282139c7f12a7d06362e7827280a3020429983490b2606340c3803110ca16dc40a893b0dc21ebc068876324e6173c2f1883d03a2037c0288d2689bf14d426f4acd828604224e6c01b1d390d3e1a789cc834314d40d0491f8a664a2a318c5e519d507fe25981fe84d718c46c3417982f2247a07ccacd09ca09aa04ac0f9012931561028cf0858f0b1ca2d44d38226134a1a2d29b068904beac6812e94275a9c62a46d38966284a2dbc5330b6d0a0e00d82828d2b1a54369486f8dc621ba688c01b1a213bfe0c0867b2bd134767fa95df2015236e37b865712fa236a0ffc1ff276d161e19986df0c361af2271c58709c507ce0f981f503ee287a685cd1d1a1640440c7906e82f7086ca35877f02f532ae30792628de31bc437486eb18d11bc665586f118d9392e101939b1c953beea4087929ddb0e442978eec9deb06543a041a181064ccc0d085911c1612c49b64d759aea1f52779c38f1dcd3bb6a75800b12753b9e02a80351b3248a442b93c9076607ec3a686e729925a5a31ec63d2479383e02a8e0f29153b6e0ef81d7036133e629f80630ac60e142288cf90432194427085290bf213aa76bc7370d8d273610b94cc857f560c4e6858a826704cc15f4ec18b261a1c4324ea391c24e1a24cc3e71d46021c114823f04be098c24c8ea50a453ade32985229d4b194c02b4ea387c60e24002809d2bbe039a716d4af04a90c4e37086ef062527fe294869b846e27fa18fc53f0d35055629688608217081c089810b02aa081c000831f28924c1c058875c821705d419b80011c5a042c1038175063e508a716c47308e21042085c10b022238b274ec17d25b53a5e0f99594954f4ccc3aa871d0e9a49b401d859101060eec9b680a908fe2a9a749c2d90efd003600680670e593a4627593729d03155c73bc53b29b1112e3f981d1296a112a1d9c531250a0e3c1d94e6d8a620e3c02a8d989cd30e3c6fd4e658ac6018c275839f0709398629d865313725aca72ec39f08f939469a992c49c8b116c43ac01b10ea254a0dec4cf03790cae82490d3086e435a0dece45016e171c267829728760cac0de82651b171dfc1f846c58c22182429441bd8b8e02dc1958d8b009202dc26782970a86498c1e793cd07320cac132824127b648d422e84c7099a19fca1d860d02260b0c362862101b6296cb3d880b255e4b144558d2915a22e8c0de8bb68d8b467486c91910d8a403a725c0d70f262b3266cc02d046a0a4a54bccd9190e2a5ca1b8bee8c0b18142c249b98d3a1a5c22389b89c8b0cac1574e418c1a11ea71dc29f1c9538c620585a89c5b032c45344cd8b8e0cac26694ff09ee02dc0da81731dea1bd4353866d27ad382e01d8e0b044d001e00387d89c2b524c9ec8e4c9c1317342e78bd69be7045c0254deda6663d525a0cb410a49207e40881cb269d15ee05f85cf0af51fc63f8924a8ff307ec03986eb059e5a149ae47ed818221ac1a88720838f186432e841528b2) (ReplayFast.packedGroup 6 0x39e43528cad07a23a3c1f283b71d5e32a43ea85b11bb21d5c4b541b1ad3625dc26d84d709aa075c0d88ca1192a272c75c817707f60dec2ce83f0836313f426d84d70361075e27e84db09ae075c0d8c209036205dc69c41d792ee3a2427e8eb10846136c26b84d5194232544e58eb902ee50fc0d881d7079614fc29d881487970f2c3d6851704d6101c363847d092e0c124bbc4fd09b6135c26c84d50a862d9469a84a5079e34ec69b8ca1192a326c4e58eb902ee0f2c3d681b106f625da69bc4a51d6206dc1cc83a51a6e34f62048a109a6f150c69b4d3b96ca3ac426d84d709b208240d881771a760e641d2840d28c251cc65a4d3b89b6135c69cc40b192534de22c96710652525269ac4fd07be2d940c284231b6a00e41e78edf1a570edc691d00529392d9621183e1079e0f7c5b289590322346678f8edf076e1f54674c757266637da4acc4db09aa2564207840916e12d965b283df079e0f8426d8db51b82368c1db87cd0f76340c6ce839912b212e46c085351e012d9667783df1a4a06444ac83a51a3d256626d84d516ca102c5b344fd884613f44dd8ce912b2348c68c8dd89a47136c26b84d5192612f464a4d1989fa26ec1fd8e8f19ce344e1f28eae92b3108c27e89bb12b23abc6ec8ea126661d5440287e1053239e24acc4fd1376376401d84fd13763a84196c959076e1f5438f832d24b133a621184fd13760e7c74d49bb873234fa27ec4fd1d1234fc1e783a71d6a3b2c68783b70faa1d5c9428dde8fc3135c26a81950d0e12ea27ec7e119d21f043ab89bb09fa3aba674cd031a1126ee3f08372902b205475744fd89fa25661e98e8e89fb1ef43e787c10eae136c26b8083077a13f468948159d4e0dac3e087570a5a344a3f0cd3f079e0e9c2f387c10f7a1d5c3e783b71dca34549428de48bcf0dac6818d2a8847348c69b84231aaa0f8469f8d7d079e0e241cc83a71ac2356c6bb8d19076916ce2f880eb1375108e6b584231b1a35dc2d995df1a7916ce1c88ce8884725646be84230c2216ca211c4d709b2179c2fb85f91aca352c21980eb1ae2108c1e887e11a7235822d9c67f12b235f46918d370b6635dc14c8d3d0036010c72189b90e9a16343dc85290ab2155c6a180971ab516ce33f89591afa14cc26d84d709aa20546b284331ae20f4427884c30d2e35844fa8cbb0b6610243d68ca1060a15c4668481592b235f42998d231a6e521c6ad838b06d61ee43d7881519d125662e3853f1a4634dc6c68d7707ca35c42198d650bee5254a43863912b2356a691c0ff1a4635c46b58d351aee0eac29d8d8d0ca610e46aa83cf0d3211f4208861f057d34d66918d711a6a356c69d84391aa934ee26d8ce907c20f3ca1c8d7d1ac21ef469cc7cf076934d66b58d231ae20e7c21a84391aca35542fb844f257e4ec2691cd2307be3552691cd6b1a4635dc1d5853b1b1a194c34b869d088d348e1f283d11afa35841da926d0f5e39d4674459b8b3607ba681c4db09b25a52048c39f00b9023e048808f1a053466b5287cc86e74ccc6ec409789b613641b9405d889e0fec1c08a11012e13dc02e4d13844e3762686ccff19e1340e719969f1d1d25661c5895906d533fe947836a99e700f4678c53306bd33b626d84d900aa0e341b64ce789b60ee46f087d4891b1f5c3fb83f90d66123222ac465259a506410586f708aa5b62392c0730eda1c940a44c3f8cbe30fa66ac00904a2099202fc05f046a078a62bcf912bbe3d52615c2012c9d2d3e1929306969701741c04b3f83961db2593c5850d7d2c2e1f183ac95cb0c9cab7835513c52b362d38304953b152415b469987c61a62535ccd517111a662e384c90dea0c9c35393f30a86103c93180170d3127266c3920c938f16448a549b98a6a4da491446998cda1a649eb49ad9e5206447b149a99ea233c479d42ed82c60bb24cfc58f1d1925fe8018b2721d900160028e9c92bb00144d44901800a240218fc005063d153e002854e926f00144dc48fd800a3982229c00508a50d8e002836283c700140f14139800a04e2269c00509a5176600285d891e7001457248df800a25fa469c0051391233e00289ac81eb001407a48c1800a51d22d0c0050b41169600285a4914f001447e469f800a1a7a449c00511a5222e00288a68b7b00144674513800a222a22ac00508a9138600285bc80bb001402e44dd800a144a182c0050609121e00284e08907001426e4447800a121a20bc00509050fb6002844684f7001420b4075800a01d207bc00501ed088e002827a83df001411141e9800a07a20d3c35d000a13d433783ed0a7607ba0d1c0050346243c0d3805c870f0304725427d8f6209f40a192e28297052c1c3480980aa122a226c0052b2e11323cdc53504b91db60fd93a68eb7050c081467584161d822dad6632bb224222cfc2c91075126618c80e28673030405f8b31185630f2126c4710c25086e10d895c83e70b6c29a86870b260c543cd879d0ec61d4c12680032451040e82581f320ea040c84083e3079e0f7c7f39079034241f20f9c1f31e810a4600d852904aa19d4148433788c61042162c6e1269907ce82581f31c5641fa0f9d07b075614ec329858b0aae145483b41eb871a5522081c10320fe412c7a092850eaa1ed41f08e7520e9040e1f090751e82040c1c4838d20ee41ec2ab86531ab1040eaef904a81c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac0cd834316bd0f2e0e486af09aa2e1c54c894519110f1e0e68583039a17c41bc81b106b20dec1f882450bee4b9c1b984090002044436484d5078e1cfc21181b1007a34ac73d437b8be21b240e6837907ca4d8c12280010bee0a640d8835906e64b9c204811109aa1162088c0f30bee13140bb811107e214fc14c859d246a48b41bd83ca848b1b242f885f725ce07341b9837901fe06c41ac86b509b6070426a8cc50e4a4d8c1f8829718a616b43e58c21048a2dc40898c73160e25dc185883a848b070435782448e4b13541b984db039a03fc35a81c903821abc2628b71078e557c18385828d9307341bc81b106b2130c2e383f08223144c08880ca8be30de41b981cd271e13542f894df14de0a6422cc73f08b117c60e68379271e0dcc21181b1007a13541f284c3098a0f1c4ac890b170e2e0c69581b106b60de414b83491da63bac72785b30be216bc76c87e30e9236342b48ee4878f073426184a506e603fc35a81c903821abc26a83c703361ce439e87a310b61a3466d936119110f1e0e684c509860dcc26a873e839b073426b84d506e6136c2048cba839b135c26a8373078e2c5c07f81c1039a073c650872515250f1e1b984d709aa136466394830d761ae4357927719a20f1c2348ca12c62333a1e3d48306f2108c14b8ed91de2394c1db92650b650dce26d84d709b20f1c105840b06e64ea465a4583852e5afa1b9c3c704160dcc2fb93a925cd13f62a7826486e70de41e3840b01fe12f49c7965b29be126c1b986c908ca4b3222ac62908a90f1e26d84d7081e102c1e384f1097a2c146498a8b00e6347a1e3c2990816103c07f84db09ae07040e681cf078e2c14649872515150f1e1bc81b106b20fc420584db26c64f2c22c83c70b8e290a22cc1b1084639ec6ea83b71d0e1f521e3c5c713210de61bc840b06f20f4c14b80ff0532116406393cb2d7e0dcc1e39385136235a422488fb081e0e0a1e3c0ff07a60de414c8459018e4f2c14b96bf06e60f441e3940d13610dce35a84db0392070435784d916de32e41b98c5088b338c413243c7852e0a64b5f83d306f2031c1e883c701fe1ad426d81c903821abc27e845916b631e461e955e89fb1ad426d81c903821abc5528b0d041e557a22cc29706f20a641e883d3078e031c22c87cb2d7e06c41ac84db09fa2dd4613840f131a0b244568c9889fb0a5c1bc829907a20f4c1e380c708b21f2cb5f81b106b21ad426d81c9128225645a88b4506160b2445644598d6a136c0e484d916de31c4581894119710f1e14c801b09b6135c26c940d12120f1c65a4379902a116426a84fd09b6135c65d83c713b2125c1bc890909b613f426a8459092e0ddc4018c2109ae32ec1e289d901fe2c1c037880688b3135427e84db1006308426b8cbb07a20f144ec849701fe06c41ac8815100a11642fb89cb160e201c2c183ac93975064368853b075925de26d84d5059231ca40ac4fd0821201e26a84db198607043578654900b136c0e086af09aa11a42338b070caa330a401c4970fa30a5c3e544fd89fa0efca4144fd877e0fec1e8849701fe06c426b81c1039a073c26a8409078232845498ccf09fa117c0968725162d13f626b84d5194227d41ac86290da2334429d8571181256d222cc4d703821abc26a84572d961164b7386c903ba127c6688655162d125e26b84d909aa28441df8cc686e70c34aaf41d7884606c401e838b1a1906c621181b103ae0dcc1e783e1092e0e2469f84fd0e3f368c6e08ce71b0113f61ef85430712498c00c8d19086a13f43e885f725c21f84227871f071e34c46738d148fc33b646738f128fa33b4c6738f028e3f3b3c6738eb489fb33d46f88deb071e17dc970844f1bbd125e7728f2319ce37f21b9c1d7079e06c41c481d71a7e108c1b9849707be13f46e08eeb15aa00e469544fd87c2075a24bc37303ae06c42118543071234fc1ef8497047a368c76f8e7b1c3600e40c987e11002201c3dc871f012e524c75a8e370aae234c2c5437383ae150c0d883891a7e108c26b84d51fc60dcc1ef823d092e368c76f8de51c360644999874d0eaa1ee438e8805012e10d4a4984bb1d6a3b4c71b867f0aae234ca4a449789b6135c26a83b919ce1f446c08df71006064425d867f1b1a37c21b9c2611e26194c34f8d8c83af06c41c48423092e3a840eb8ea70a7608f470883731d1e0edc3ea87cd0e3e1eec04b8e890aae162c6ec88d3007613f471988151d5d0dce750897706e60984757437386e600044e54373847a38442ab8e89012e0dcc3e049cb8a760e242c5864f0c92168403749779cf20f4c75787e1100e0dce3ab837283af075c74781b11a1215941c4838f1d120cb66f7823e83af108c19681d71d5d0cb624b8ea108463424018832c902b51b492c4497892e344a27ecce71d1d125e21183d11d1e075e6738dd8836306c42048815084613f44bb81b103ae125c6cb86b909b6135c0e081cf0d5e135465d8a8d098a06dca1f8307160e31ccb2e87a90e5203640a18e9b1d3e5aaa40ac40f0361125e6cb840f09b613542048b71031e1ad4357819109b613547508e790d4a3314346885d0f564de463941d78362103c69e41b189b6136426a81b11936102c64841b189fa25dc6cb84230362075c750819112b1075e26d84d703ae102c25e8c9283af06c426a897709fa365c2118b67031e) (ReplayFast.packedGroup 6 0x1746eb8e2b1e190176047824501e603f472195df0ea60e443c68f0d1b7639642ea805d028626dc714408f82e20ac40e48ea1011e3a5407dc5d5047d023e0b882b11d4e09146ec84351b2e023c0788e490b663614942408f82e20ac46cb8091008a3a9c1228dd9250a1d34936808f1a8d01760e4839f0bee113c6eb805d0852008407d934b11f60e12158c091008e0e6c9d84245848a000c68f8d0f0392349421984391a36526c6774245800602446878d090a860e646e341d787c63a220d1c001008a075cb0995d309f2068c360864683af082c10495d2839f0f9c76241cd91ae49ec1da41b18a76155c6d34171848a3a6a001c003048a3a6c04883d50222000c0b887bd0f9e3c4c1da8ed882e3000c6768d1e812f14e429d8d590b3614a2001c1cd056206c41c68003063e0e240b88cfb012e1ef43e783b51a2905c6329853b02e106c608882451d5e0c843ea8757039e3422001c2b10122000c131824506d5000e18f824503623a3c0eb87c10f7a1d5c3e7800283630ac418f838b1dca0ed43ea87cd0eae1eec0d841cd848a0734158838d022234c21b5c3731d5d0d6e04882631e050ac612282b11a12340c3e0875702223abc0e7d4f91bb1000e26d84d70b220ef40018dd9039e48a2190c09107d20f5475783b51d1d0ac615887bd0f721f3c3d792ef0222380c1da92ef1bca0c7e1ea8090856333b404b85e7047a33ea122c3e30121075e26d8ea7287234220e7c535039b044475741c987ce02420e0c3e71e1106c667681111a6238e467a41718ab2162a088c3e9012305c41e881b1022210e478484371dee024476281c11e320e2c1b587c10eae0a846fb41c18362044421c8f09086e3bdc0488ec508460eac3298d8d063e09140e08ce90f8107066768d24822304440d88db51b5e10cc6d480911b3a07246dd81c110021ee46768cee812302440b841c9836214bc211803d071633fc1af41c1822206c46da8daf06b2135c26a8d8d0cfe12ec15883271b1d05c60b881110362070476f84391b4507060b881c108460edc93687af022206c40e481cd1b7639d467741cd82e206c41ac81cc839305c40d883590872072478c81cd9b1a0eac329831f07e107260b881b11cea34920e0c11103623c2421c8dae82e305c425e817109e2108c0d8803d06f605c408886b509b6135c0e486af09b2070418386a5081632fc65a89430be62c120e0c17109e204446d78423031e39fa0b8c1110362108c26d84d709aa05c40e08b7d064232841ad81cd039e0f946bc84d10cfe075c0c78da31e0237020ebc4db1d0a3c0473d41cf839a135426b81c102e22df40d8811106b20ac41f882611b1d07360e084d709aa06c41908ca102e22df426d8cbb08460fec1e881cd03223b141c68d24839b070426b84d503620c8465083d102220d640b88b7d0562363c26d8cbb07820fec4fa8d9d1b6a0e2c0a58dbb0c0a1a7a0e0c1cd07ca0f4408884230e3e07040e683e507a206c41ac84232d7210dc7698ce71bd507060e684c307ca0f440b884d909aa104c19081c116f225641bc83fd1d6e075a0e0c1cd07ca0f4408884230e3e06c4211818f078e0d6c19081cd09860f941e884a5038204440d88359084625ac3f0874d1d6e49b41db8ee5072234520e0c423036200f435a84db0382073c3578de51be2380cb3f8eb71e0237f4346839124cd0f1e19081cd09860f941e884a508461ad435784d5195a0f1c0c7868d10ba1eac9bc8c68864305c408881b1071210244ac95df064237c21e3c1110362108c6d18dc10a665a8a190c4d509b628442348b07020a3602158c1110846063c0ca8db4839b05c4088842309b613540e683bf07a62dc4660841118e60e2415883211b82064478f432189b61354662817116e2044421181b1007a0d6435a8cf110ca1edc2c987571d1a314c1908d8f031e065472190548563136c26a817116e21ad43579379061e1e8c41882b0839b05c40d883590d6a1abc26a83f126c616b42e3873f039a0f1c66d8c85088a1a2a1e3c6bb26fe1aec35a86af09aa3224961868a839b1aec26a8a3d170659845af4171822205c41f283c682e30734204818503620d6426b84d909aa05c41e884c5099e5a6c66383cb086e0ff46c681d71e465ae41c5844f1d9d075e21181b1007a34ac7728ed303ae5a821fec423036200f41bd43cb8222108c0d8803d1a56368a0b8c1cd0002102408881b106b2135c26a8eb107e20fec1df8497078232840b8845d0da214ec7ec417189ae073426a83bf199e1024650849707f60ffc1fe81111d621aec35c86af079605c4213963119a1109e31486510906117a1e5c4d7039a1354549840919421abc2898b1718fe5a0c6ab8c2c878f09840db437b9a563b621bcc11103620d646e096b9084e3c4c6eb8d8d1d9e0dce1c58f22839b135426d84d7197604440e683d1036e0f4c50881b1048a0dcc6da84331b5236bc2138dd71b3a0ca40eb8d8d1b750dce26a84db09ae32ec08881b7142206c421c84371dee3c242138dd706523b146c681d71e31091608881b11b8210e478f41cd89ae135426d8cbb142204440d883590d6a07042638cc5098a0fc40db943f0b5a0c1c58396c718e6167c6104111839a0dcc1bc80ff03620d6435a81c903821abc26a85f10bee4b9c364824508120004088837b07e212941e3830707961a3442d885d0e7a)) (q (ReplayFast.packedGroup 6 0x4e2229c34b1c1d071e25681c6843b087466c42198432114a251c1810945208629d893681df006c07742f980360be240ec3050c25205640a90b3211a10cc8544815ac9610e4aea480788de055a402c9792c3918ce3198ae4810f01cc95d81cb010d08b69bc830f27d208b21aac5710c7e1adc56942678c12513c133863306a9200ea5893789003012448047f1817e0c8e72f967b0aca0c8c40547ed817e0804377965d1ba21e842b28323a55e0c8c11f44898b9e1c8439492af107a12240c647e38412132c96c46678482199a3f0c34326be1c2a3edcb89059e2aaa3e0c34326be264a3dec6e128c91e1e46c8d448e8f30ec56e82c917f51c269b98fd885ff094417f45f19fc6164c2048d3e8b2717c47718f5900623fe229bc5f711951016000840508211136226842e81ef555407b44e78dca5aec6f444d98e6e00b4065837d09ce101a246c1a121d91096470812e883b10441e18406880b032c26c43f58ca60ea473b85570aaa23ec34c960c878f3c1447d43bb83aa079491a890083d711f4042416998aa02ac5af40a789e202167cc80a7010a466c0b4966f014e0f9c0b48709010a466c8bf80a7137a0e348c485570b16436429b926f0e9a49b48cc8db1087217dc28a88d325ea44e41ea847f293e46420b4c747078e098c053d00f0062029c86c83e122fe390c3aa871d04c245d412d9139201e51b41f29198814f0f1c8ce917f06924364108900f006202148cd8709266626f43a687550ea20e241c6926d105a08f48c4912100a6029c06883f52322164404181a1123e50741dc83bb0e0e173492b816903d50fd62ab858b00020fec6b48405003e1f6c0f741eb883a123441940a7a1b2403c8ce93330eaa1c7429a8031010a466cb0794b9027646441e7917f03d6029c0829189030a349c28a43b3884a4bfa042ce6b0f7a46741fa83b30bba1e1c1cc9189010a403c86c803100aa08449429293279239b43a680d101a61ee4a458619023e0e8c426944c810b0fd43c38399231201541a587bd233a39ac04e825921b244e401a9285252639b42c9874d03f61ee404294392916030408f831e87670ecc3c34747871226f21d9c3f5073246241d990d887eb1ef48ce83f522421c243e0838f07221d1c8c4917f23225a2c6e383f3201e0ee40188d7521b11f063de83c713791ef61f08787a2fe0e444de474787220f3c8bf43c787be0f3c1f183c68e8b14f492e4725879e0eb238fc463076101060218c00807f010401f95168e1b1134973470b8dd61b9466e46d182864662364c03f29ca01e2360c44327c1179e3f884b912190e5e1cb85e68d7b258424e46bb8eb2056c710942c88af0ccc197833117f10e8622d8457026a0e8235cc8b715ae189458a46b588d64b8234ecdb725111a5e29a8e0a8a2b145434b83df20cd1a5e79f869720e20e4434e46979e7e1a741c6869720d11abe3bb81cc8a2b145483486af0d2f155c34b8e7720d91abe357906720921ae483845158d5e419c28a90488d5f1ad47f2904920de0f8483981a1079e41aa34bd0491e7e1abc83383a720e214c41c483a707321a5a35ac3e320ce1ad4837826320e60e2412f82592092419482c80431d811ad6824906d07c6419c35a907120920f8c83386b99c563cfa35ace770aae41a428ac5151e7d18de23486368d37000428685170d351abe1c4869dabbe412234bd0691dce41c2345c6490b4201722f8c03d006e010c7944397958e0b3c1cb45e795c631122d9c6970d3a07a2099c23502650c5e4558d29062d167e08f81fb00e61fb22cec8e30d7d166e13b96be8b0f074c975453991162402289c6f527291416004826489b714cc3aa87510e3a20b438684b91c9913661e7840689af367c77744d58f8600fcabe408b80b6022a267c2450f4112ee01a9606892f02c402543c5878a1e1a02fc05b00bd120e0228235026e1f2c20b882688b33cd47e48f611fb606847eb444b8c6a18c423d44458ca60d741238db911f9109e7d08fb903263d0a200c4012b75108e7dc95511f690ff689a89b8879713dc10643c7a1b246648ce900f034246421dec89502050ede14b81b680af4914b3d40038006015a1dac0030b0d01460018050838f000c0e343a38006112a1c5c00314190dee001925e86f3000c9ee4373800614121b5c00324e10d6e0018dfe865b000cac54329800651f2190c00329310c7e001942e8563000c3a341d180060742122c0030e15075e0018744839f000c35e41cd8006218a0e4c00310410706001881c82e30ca497b4111899a11f207dc96f195a12e45b340919f6e3f5c21c8f4a80bb14ec1f685288007017429d80030aae02440b886530746162a048c0fb0122070407d80910222098c7894111800603ec02e85570222234c68f8df11c7a00dc2c989b908721a1c6d782991cfd044600181b100b903ee02e8003011f0e8c74040038006377c0018091039e000c048805d07c63a240218ebf02223b3c329808f1d7617dc18f96b31d6a19fc311408f800602441f184331d110176001809100ba075c001805d1d9609141c895df1bbd0176047805d01f637c477884371b5e0a5c7298e431b0a16ca07dc0fb00ba3bf404781c908663c6207dc1c9073e0174047824501220e4419680fb1dbe07341318f1e81f70e442198ed3039a0d6a02ec05d01f637c202ec05d01f639ba02ec08f048a) (q (ReplayFast.packedGroup 6 0x155c04b80430b1609cc0ab424d8086055c0168293049a1834ade424d805a0a4c1b5829704990dae123866d03dd0936149809700862714963802d00021814410869f0a260932149c02d05250d6e132829f919e01ba149c04302ae148c2bf809704e7234c6d2424da5ca10749eb41119f0e3f443bd8fc2805b044408a810d0002010c11e89c5049a02bc016424d8002093402189c50c12138c11e809702220454086827304ca094c016c75d0fca00b2139c2990221093608882990a7604442c48043258e044c12684a50c2652542fa849f081e052a126c1110b12093411e8097071204ec13980430222162496385810226103c29d9495000213441e889a084e73eac89391cd03c243aa126c043258e044c29d85650c263a0c6218a35049a1724acb9513081a1cfa126c53b0c260fb420786f88223010c0ab40f5960e131c58f408f803620849ea4065861a0c2444e40438756194c29180650aa6194c6dc82470a761594266840b00862dcc5b58b8914822d8c99c941700e62ab42f2846511d9010e3298db9011e14ec00084450aa6102c04b869f00ca39dc2ac82470a06159422580f500862364057809d018e4f5436c84cd00020a6c27b80ff008a04e476b813b022227ec0fa883b0e461ce40cc84af194a2fa46648cbd1bf230ba088c11114d612bc704950d190504467d5912722b246fc075829e81eb4f54149955501e9010e04b85530ca61a7c000844527aa19fc123850307ea023c46c94b307aa010c49589de808704448c790d7232e45f40218622822310cc89990d322e2461426f915680cb154c3298e7700ca23ec08880af11b10446329808f0a7600042a98e7711f61bd42058447048e140c1fa8ed7016a1a52032c5530222102c03241a78912035a088c001088a39dc329811127d901962a986531b7214ec2b28065034e0934073827317fe0b3c5848af5157258fc58141a78aa6000422286531b72091c04b853b0aca1a7c37a80c727aa111c32c81a71c8109ce6318a75176a31d42bd8ae8834f179422b81a7151e31d461182cb2c99069e47e86e706b6173c4c58507095e2f42032c553000211143298db9012e14ec0328273034e093434f93d4834f154c329853b0aca039c27a84470cb2069c47a80db062e296c37385cd066a15ec35c836a834f190c5ff884b034e20e426342739cee15643298247000214ec14389ae80cb39dc32980650d3611ea0d3cc7d18d62ef41398aee80cb154c73b85550a76194cac1856500ca069c35486b10cb218fc0f4884b0dea20e41f78c42834f115c0d386e70b9a131c1ad883f0c3618643d58bfd180e12445a341a795fe069c63e8c6b177a37e460641a78dd623fc1ad8bff0ba60b2c5ce406588ae154c73b85590a76194cac18db90a06023c2b28961049a082c34f86f5034e111c32c896b12ee23fc03288d891ff08040fb8a3e80cb02740008565015e02d447f875d00ca02e44b5896f12ef320463e964118d525be375938114ce29924b5c6e70b9a0d6c30d861914c2301c3f68b9692c3194c23d48fd8c36186460f44c78b9a131a476cb89169a338c5bd45539cee1554281808f1b2114762e692a726e9146624a829a807f00fc82645038ca614eca4a808f0756560c34f81a70c06520c14d41a78756069c20883bf184a4dba0c1c88b021a060a088c113022223ea26dc5cf098f1b9c2f143b3800223b2046c08506ba02347958f910ca60eac73b82470a3214742a9809711fa3e7c7cd83f1076637b426d8f6e86bb0f7c1e78f9b12c23e52046c0850756194c1ae82471b72140c47e83d51f223e6c4b58f2b086610e40428f970a2a08f47408d8d0bee011497a80f30002131c9a5957903be0234500496b813a025c1f8496187c60f847958f9f03423d5245ac5f70b4216121d9c3d10a760f3c7c88f9b116a0ecc3298db9086610e47cb85150efe4bd414b88dc87670f3c1d989ec916b22d41e98f9e87670fec1d948b59f2233cc3db87571bd903d627b80f4903f131415746b3877e10420cbc0d1032d1506101951f103e22d229ed36f0c050fbe35486b30bc50fae1f7854107d614f21bfc44f06fd25665d993c7178d25065738dc315b914f6b5481b6873b14f41ce8e2e91274b1c44949378f5a107a3c4c2d906291aee35d8c371f151aee1c6839122d5025e00485c71bb6025c2bf88fa812f356430380968767155c1d9429f853e1aec3c4491f8c76152470e40b1816202b44b8490da962146a485c1630459240625293a491ff000405a80af0f65212637780bf09122122471c30f0fd9236634c84c911974fcc2e38d8b08310e56957839504e113f620b84fc916f31b41878b6a915b036492182b0912f29d451182c914bd19de6838e4328ee4232339c6730cee2c9a3edc7db16c10e0644b917486ff0dfc1c085192d3122ae2ab8d588cf311a4216444d863626acac882370cf216fa13ac65f04e90b1e2629364833b50440ce80eb058d03de07b844c90e721049fe82708487090c0e5887290ff044c43f474b82263392333c0b714050ade2e7877310724b143338c6082fb0c6414396632bb204cc022817d0e961e2a091c123056d22562fc895c8d7b000435e93050d99218e1fd83f090bb0e94858483ba82e035a319c63311fd209e0948152800b189c00245e58bca27fa17fc67905fd1c2e377870a8977010c25d41399362) (ReplayFast.packedGroup 6 0x5442a7805f0f6503ae07581ec857f16442a5834b0a5a206402a834b24da1bec28495812d210a4e9e181e884fb1d9c40e424d858623bc11893db1cb5091e19f87a5108e185a111d351284e4cd20f7c6e11139076e4a4926283774dc46f441b184c6402c869825b226609848b881b11e1e006c8c141b18eaa1c7401d946d07ca46020d6c3a3107903d61cd837e812319c4193801b047e08a413782412c49023e507823e80bb128c268402d8782101a00dc01b074e025c1c4805d036208f40218085011e573401690f72202444c29980910a9a122a048d0bb052e43340ed877b0af21b04884402d80ba08f40d8804300360e2404b83a7010a023cae68035005a1d343aa87590e2a01e40a18091211247544b6912a8123006c1c495de811f10847db402d806a390cb0291f08037023c021808500ba025c29d9583048e03d400d802d036208f42918821053606b447a9535135610b40f78e5727a602443d885352b9a53020d6c05d0a76560c07a801b048e148c4108043010a00b40de808f012e162c2a281b1047a06b414e89ab037607be1f18745002e4f5a0ddc4d52afa1f0c0dd96050e9a1d64ae284391f6e50b489541ad93ca156c1f1957d0cc202440c995c323d9023e021808500ba025c29d9583048e03d400d802d036208f42b28d3f0a460a5c33f81bd135e569447a80db0f8606ec29a81ab0ea220b452d83171cbe188404793d704aa1f642dd83d5138d04464a08b0081eb01740f781ad00ba08f401680430aca025c1d380f52a6a021431080db14b61bb420481e71a2e03042ef84a526b2147207ac4090aca00b402e81ad049a0e9c1c48043060e03e407a811105320dba07ac0f901ea20dc41e883f108e204c3d592070f8231ec64386192ba218fa07ac0f901ea173426396030bc61bbc64340f581ea31cc63b967914e903d6afb8cc3059e03d20f7c69f0a4506b6193840f035906ce0e88775031906b602e852282232c745918b130c3226ca077c66f2d850176000805d008603bc04b824d11321534088857f00de1634a5340ef822201742bf823d0b12025c324864f005a010c29d8d3f0002088c306860705320a5c037826505fe0b042d08045036606b407741b39362310c5099175070a1984a9541118366088c14c809704ca0f9c0d9802d012e0a641118265008a0a5c29d857f0b1234fc3278649000201bc2d086070c1a017411e804301df03bc97a95d30ce64dda077d2bd008a03bc000891b1b6202dc4d88111070a19844c24111936228d413c838500e604420d9c64f0c9215fc000806f0b421634111805d047a162404b80430a7607bc15f931d03aa06cc14982650a320f8c13e42938b1208f429d8043263a00042bf81d30d9a0174a3495eb012e093444c854d03561d4441687550e3a1d349368535060e0a5412f8fe3117e102c1f885bb2cd61b8400a801929da4eac1498357293a524c82e4357897208bc4ed9691213d0afe02180970b1209342a6860d0afe193c1ef82bf07ce099414a8319097a13cc20580f70db6237c149957d2bbe4222149c143022304447b641ef80ba010c04b8589049a22642a681ab0e9a49b432786490afe000403785a10c1a10441f982ab03de19cc14983e709a20a7e192826485274fb40a58293213e389482f42938da23f5a126c0430109088e000857f053d0176000805d09ca15fc2c480970c9200b429d8411044609345928a2b15821b8c05f8aef05264c5c42a8307013a0d6a149c53b0c9215fc11184b31649093602e84e5005a093407c8565005a28642e79602849b162402e84e5082214ec324857f0002088c04b802d008615941018e5f156a2b149da8a9b016e580c2e481ef11a619cc1328abd060e12a427342238c16088a02ec02d049a01741838b1d15da28a43f68abe80bb097c15f857f0c92193c01680430a761594205800100ba4c740e98357052619cc36688b5093d0a4e183829315de2bcc5508aeb15d21b8432e84b10b9a38fa149c0e700020a4a1abc001012e192432786050d3216841f84293860e01bc2d0835705261b941a187a71072374492b85cd15710d5e5928dd11589017615f840b060e16240168565094a0a6435283df09e612f47f1805d0b92039c1ab836b072a2c94a868aae872b1b9427383431632289c7028b0486d72bbc5798aeb24ae4b04a23405d8002193c2bf805d0b1a010c0f78659060e162404b8639005a039c07b86db2d8a0d5c0dd87c313da17bc4dc85350dc24b3cb5d807086af2c0457c84e715cd0afe02183b0849b010c12683b10c9e19242bf801b00de1684467860d0b12025c016804304ca59bc1f3931d03a60afc9e0820e857f027400d802d008614ec0e984f30d9a23c4330840b016a02bcb62851f12350a4e5928aef03a608242798aab191a1b3425c84e7163109ce05f859518560e543d0424d803615fc04b824d00de233c1ab424d805a2aa458e8a29049a1834590424d95da238c55f402d8086055c0168273052e044c12682590002010c2bf8097057e0a4c0f78673290649dc12f889307ce082c29d80010c92088c327868b0086052c90f88c50a6a2d4a15fc2bf052709cc016824d00020aac14942bf84e600b4126857f008600044e2864f0d16101c149c41107ce5b62139c02d0a7609340008043048e560c29189c51042144c20883d5057d093629d802d049a)))) (q (q (ReplayFast.packedGroup 6 0x91e0de8cb109660044635952b262e0c2c2268c4a845f00442ac8c6a8023091c5b48c6b002208bc65486cf263e4c842a98090802332bc63586eb048e2da457e95cb020a23ac0088515193a04743e88c18845f091c5b48c6b03ee32bc11780911792155404e88d919622d7425c937909ce1e8c65188311106149a117c24716d231ac0fb8caf0dd616d407f85c9099212f46588b5d045e328a2e4c5b5048e2da42e48cb116ba12e414c91768b9332bc6358a85041617f4232933b193916d61238b6918d607dc65785f32cfa3272123c2472cb616d4229c453195116d60488247067f081c0898760848f572c6578afd037a32c4042847b08fa31ac0fe870f048e186c1858c192aa6312a123c33f048e1e8460c92af2a6a08a42058c971ce22f222c5c32516d20c9c18c8cb11216312a293c53b1895114e9e38c6a888b328c5b484b10cfe2a140fa8b5d09ce31aa13fc4b92ab506fe22280090b5a173ca32965314e628840df852704fe4d1c52e89e901c61834536830b1511111600486ef0dc21b9c637860d18d910ae1f083e506d2231c7ad850701023bd21d4c01b047d0cde2228b5e842717a42f681c08223044455140f58a864daa070d0e901c20f8c7fb40e1a79a0f841e783df21d63d5c04e810301c210d487340e1a1de43947fb808301c20ee4b4880f507e611fc24683a92cd60064217842b066e36e2070c4531fee439404180310f9a1f3c3dd821301c243242168443089e438ca4580430919114e02980552172124c8714213a1ca0d343818213042e42e48648493085a438c221948b047a123207ac59101060d34296803107725a441f9847f01ea180c87190c900aa152c10b80e10e0e114c3a484430e2d0146040853300a21742246c48d238d16063db87d519e60e2437e448d8b16407c2c0848d235600ec08190ed0872472c27883d1154e46f22c5c3e70b16472a2cac4390205162e01d8103091a10e48d54581a39e00ec081848d23560f9421c91ca891b12341f091ce891b0f8c1ef91cb203e0f3c24691bc83371bfc208403ba1da066c01d83e507c246ac2c595de8337098c0cd858107c646aa2c0c3590b02162e8e095c12936223a2c0d5df21d9066e1f3803ba03e03fc87691cf00760f3c8d595df111e57041e8949b238100ee9998751105a1d5438e874d24da14d401d91bd0342020c2c894b9293a0ee494585bb2d2207d40b285cd03361cec92b457d886e486a2bcc571061e0b5a2acc55916d215e43068b5c8af332a498b84b70c1a32c22accca9021618346258cb10aaf0c2cafb4555950a061462d809127060c242a9cb5d0c66312a2a0c1f711cd14ee32f85fa849b0a5c308824c8a3f02444158bb32bee04acad48bb30a3a2cbc184826717491476183827907eb26ac1bdc23502e300042da40918a3e1e5c1bd820102e202443788711266e2044aff851d10920ade04e82b681230244264851282e30c9c28940918a260c9c1bd88f50a2605c4503851f01221a649f98a8706120fd2048c37b11ea144c0b88a070a3e1e5c10086f10e224c5c99b830910160fd495795ff0a3a173c048451f8a260dec47a84a50a3e05c4503451f8a3e12d4388451f8a260dec25783270b8e031c28f45138a26353a28fcc1505963292289c79706f614742898a07061e1fb4aff451d91d22f2a289c37b11ea02dc28945198dca08041a187a90fba1ca42e696430a4221ac6e6950d014216c4430437b976631ac47a86670b9e31b43738c030c36268c4d288f50f2e28142848b5906f630ec18c85191a9e147c633851d0e221c9ca14451f8cba05940e6451d9dfe060433d84bd08160904250888518c50dee5028797180631b430d86e70b9e14245ac8163039a197c63783270b8e1e5c05f85cf18da1b9c601861b140a14245ac8163039a19a463380c706461c420e6c0bf039a0dec3bb82a510811466636800118d6300c43f8b591766173c2e380910ee21dd43f788130c0231a49c280c718ca12fc6334513acb627f4b2c89010e2114260fa820116b1141e7e28503ab660e44a7044e39c86087c683803b2059137e0bc8d72844b14c411244d594d229fc1648a2e898f5a2c254c8ab047d116e275932a88af11e404244478592516a1e4cc8917e230d454c8cc516420b2434743a79a7e0a6a094cd3f00c2081c14b854302a203fc0e981f107be5b641ac86390c1a0a641cc83a7079e1afc35e83010296245439f82691d8d01860948ce5025211cc02480610792000495487ff0e4a0f0c995823e879304a4030804908e600042be87ff079201ba030c1290b120124094847300021024223806f000205643ff80611616094c51d4447825211cc3a582990c0e183435f80ff088e0f7cb6c83590c724c1400295410dba052c96383010732245451a873f04063b1a094cd3f02ae11ac22b8153025236aa22bc44707be5b6420883cf0c3e4c9c20386c30d96010c04793b0888f0a5c0ab939707be5b64000846b08e610441e793b10a8617e400a87ad1b59023e00a808e888b2d241648aa888430f9c9b1440d82c607421facc3b189a0b2c5fd43ef88ea02120e4c61b03910eae60d86888747360c22d409b8c2a026a1cdc1431f750e561648ba086ff2c84afb8af286df164447c94b886d740c48fc9205034244021adc8f5191e11ea1abc01b12f90b0e4da9110858301cc2a041ed829e) (ReplayFast.packedGroup 6 0xd7e1d68fd900210d7614b82311a090a869f094832ba616d42628377281e154a084c18f0e5e1c7436a810881fb006c09d848d22ee040c14d90eb0bf20a843a6926d01fa4ec41d48023008e39b480e91b50ac65a2c43683f32d62163476491ba81fb006c24682a10eaa1c548d48437238a46fc07e8dd7236a157c01140a7a016228c1ac8d1c807b00f41ae8f90811b064401c9492807b00f47cf8135011a0d7c0538f9a86bf00f47cf853f026a10e42198515010a3e5c9f084632929023601e85c71f3d00f601e8f5506be3e6c1ac8433010a3e5c046949b004e577a1afc35907ce164a01ec3590a2a00f47c8851507ce10e47cd42ef84be008a01ecf2b1f2200f42998437087202147cb8f9b011a17dc177835f0f5e1ee493684010886113c7c992971ed215fc7aa44018852531423f8d671f290bbe1c4802709e2113c1f782ef08020c122c9cf55075215fe7958f912bbe4ccc3a6926d047a0e240138def2d1653447ca455587723eca29dc87700dd14de2bf86270cad144e01880672a21137e2c48660895302fc0b1815f10e5128608095108937391c90386b70c89120e00a801f1362082c2ac414d94f2298c0a68a2880831bbc02043bd953e22ec1de445d827e219a103c2072cb6311a222c87d0d15107e18c867a883b0c3429d43eb801233e21edc20108890abe28782ae802701b40094339867228d2148c02505210f162419534838f1b7c0e342af8a2e0f12154c41107c60f3c76d840684e72b3403742478c2a10720e4c3e307c20f7c1e7903d2222488490e81a1242106ce19981c882f30cd415382a9036504d600d800907c204d4131823f045217142e085c702f216b431a82af0de2004428981b11a3a112462b8eed28ca256209ac261047e08a42e285c1026a091c2e3817908d60f6c00880fb0c6a0f9413981bf150e27cc597830f17650f6e0bc82af84c6098411f85c50b82096c31a86a30856223a139c3e513bd04d600d800902f209cc09b813503ca08fc11d85630aba107a139c00902f209ccb44845d0c5a0072139c273055e158c031801d2ae21442157c4a904e7006c303823f0ac60072123c17904b6098c00482610b820fac0598247003608fc15782732ce2158c037427382f2096c131826100120fac05982af003608fc12389fd04e633e4b8142af8bd20f6c91a427380120984131801b047e1704123806f0aba194443d8cf90c0e096c2e3817909be3a2c916841e848f0984131800913fa11f42e285c102f218d4352405780ae1e4a0efc115009505e600d8009047e4dcc2e285c104c2098c12d83e507a60f840bc80b30cce48b43178477083e44643524179855e002420883e107ca08fc9b985c504c2096c2e381df0296141c1238273259605e432742af8012098c1f0859307ca08fc9b985c50b8209842e381df26d60abc31c806f2c92052c2a285070cdd091e12384d104f22a1a139c247022e0454268847712a905a687c91f32a7a475a059c0b31be502ae055816883bf0f9412d800904c217042e294fd003608fc9b983d304e6077c29b849a83bf077c365841e84e7128424e85ff0cca25320b4cc5504e605a20acc20b0aaa0562354c23700391a9607c85ad010a036c18b899b0c411a7eb46967a8d2b21640e288548d1f0654276464f8196193a345c0e121c1154e31485528d130d8467b467b9d0621dc260467390ea117a337d0511c3a2052330c15702520eb2329d52f146100b62608527005912ee19a80bf03ad09ce1008a3c8083173c139403f808212ec01f4029abbe430c4324001800200a2317c0010c5d07b600081ec8c9f000449b464980021b120bec00102f9109600084248b3b00042ce43c580020f12323c0011701190e000887e8c170004487460580023a8a2fec001121117d600086c68bdb00043ca45e980022b7a2f2c00111c9177e00089c28b93000466640cb8002032a269c00109a516d600089d68b4300044d0459580022382037c00100dd0aae00082aa803b000400e4585800216122c5c00110bd160600088528ab300043ff455580021fea2a9c0010c8d14a600087c48a4f00043d6450980021df226cc0010eb9133e00087368983000429444a7a16240fc0c8921e881b0c1cb608278879b0cc4206432d8e2638c2113c5a108160f32014c4d907821b1a011c0291f42008c1f08fae804700a47d083cf1f4a008c79682271f5606847ab422780520f7c7d040f383220cb2014cf5706b2008c796801b091a089c3ab95df111e57040148fab07ca0f442788faf0b023e92014c4330872129a011c3e707c63eac7d085951eae09647b883e71f560f8c7d083d51f4a006c2198fa91f4e520c0798dd708fe008c01444a78206526c7d3434986924ab467940239f460f8c01142278a624a141138f2c88a715941ac95c1067905de35d916322ba0e3c7c140e5841205dc260832501c9112686e95df2305111610181fb0a1231a4b2d8ae6848f129c65084ad195908be00d84488023114c57e8c6b0b16114c57e822f18d607f41978247196200442228209016e132c38f840b18222a140da8c9d192e312c0ae811f0182133c28d4445845e31ac1238cb108a62bf45b48b5d097208b42228163097a312c9b183cf150d114e11780112cb65b641238cb1097a1112123c60d002108be2298ca9002208bc1238b6918d654ac99084991895)) (q (ReplayFast.packedGroup 6 0x28dcafb8a3c854f218c20841bb88162f5a0dac6b326c505ce8eb8fb90abe47ca02dc05b0475032630c8a088113022451381b503761bdc0648413082a2894205862908c60e8432b40c9837604c45178a1f02e603240448a27142e05944019300837728a40da8a1f02e6285c9da860d145d06d65168a1f0112289c0b98a17036a28bc0988a290c02203c3f793210376287451284bf04ce286a0ddc131145205cc50b8601102e1eac9908a1d1112554c50d41b582e6285c50f830f0112289c07384e7019302245138173142e12ac2588a29026228ba044ca2b036a28bc3708a190b9e11fc0b98a17111a22440dd8a29143e039c1879379274237443d487a10b6216bc3ee92af0f22102c51180c9161e4f4412080891dfe4f1450e865b065217ac17641bb836a28bc0b98a17276a287a0dac1311452183450f8173142e1b3c9908a5b110628720b9c173037a28ba0b9c491064a02dc50f81310412132c3f193cb145e06d4b368a1d144e06ec0b984ad0e3e09d42f28a5a837712a450e82a7143e289405b81bb144e0c949e541bb895a06ec42844a9982212461538a1f288628a2153ca2b0dc2124409a8a2901f212cc05b82a714464cdc40592af053e09045878a18854f02dc2488a2901f204d450f830b143a0cbc51582c7144e28642e784091442481cb438b8d10de202c51692af089a0a7c50d8241054e09ba248ca1f0616304450e445fa4ea397492d43b581824f121b8c0c10b9a1bbc100832f0f521e843d387290fba20e443583f928aa019c2a585b10b5e206c2bb865b104607043dc861d06e10e2e2f5886885c7006c35f42e1817e08142e7831d0d3e391c4cd8057101600c429692af1c2a4b12001c4ed10164abc40988170b9e4cfca8c86ed1bce016496288410062395417082e30976000c0bc813f0c760b54926941e830710540c14379908e18fa0f3d1132bbe47c20c1c7eb0fee279a0a9c5ab29c5031e35080c68263132406340f78cda184414d86352651031e07b86990b8e0c9c06381a304ca02d405784d9026213dc9f9840b099a054c045c18301160ea207bc327026213dc2e393db0dea031c205840f0c1a11ec0f380af016a133c1d4968b01ee117a0f3c699119504c619385c7018e1a6409881a39c6209641f841318dea0c9c2e386a70cda1924193860d0a1a1bd427c81d5099a4e542e386a70cda4fcc205840f0b921064057809d0262039c04881e701b627941cb8a5b062e17340b180c101ae0e2c39092430e524abc3d3883d1082124456982a5181d04c637a9395064e171c353866b27b64fcc20786990c1a0de46d8813103460a6a1bcc47b01090d2e7ac8f5f08663d8a191c0db0b9e296c05f833506461c8439492af107a06342f181c1054e18ec607432394b602fc06d876d01220c8c0e6c40f0c4105e62e780bf066a05e40e6416193ca039c06d85cf14b602fc19a88e315e22b2446a88d10696186c1da816106f2490c3b985af01ae036405084a88697036c2e78a5b066a2bc4564861b039908ce20781ee842b227445795f283df304404880db062e173c52d80bf01ce27949f9821504e2090477f81ef013a0c7c0b28ad11906335c1879478842b173c05f8775255e1ca4419876d15a62b643f68af083df296c4f2862d013e02849f980e701220c6416c80db062e173c05f8335259609942d6801d081615140f381ef107a20cc39487dd255e21ac9c993d104e20634034834b0b2e4b2410a84a90eca21cc1229255024208ca0f7c0db0b9e178463081ee8c5b4fcc4f280e701220b6406d83170b9e296c05f80d70e42102c95787d703ce09c49e8824125923bfc3b4831f24a60594a4f431f8b9e02fc19a831f01ae1c8439492af107a063456982a5185e303c7568c388c4f112c048404f831a2104027461584760ea22ffc435095a44dca4f918e8bef0aacb1043cd879a1dd22f4c3df1fb115660ab81150ab1170e10584710dee0ac429b93851126018400d8fd888ab11c422a812d12f50ade2ce962a85630ac458085b5195a082c15b847118de14740088a892cb65b640ab89c50bfa0f9c1e893f5179a09e43f6451d802a007c2ac42b78b6a32b41588b0118de0adc008965b151202445e6851d0fd90ade6378a89002216d465682b72a2a102c64c42b78aca31bc54480110a4a1e849578a890022170c11f42b1856217dc09d892f093227ca158c5f7151207ec09d8011189e0ac45b68c6f13e609e424887a50f521e8439992af0bd2041464f811f032e57ea158cc4f0b6a32b42fb813b125e08bc64f811f18de0cc454481fb00220c940728bcd194e02fc0b782b124860adc9dd45f798de17dc6598011179a173c54485250f424abc42082290f4a211c4758c9f2a6a185c60e45f79512004429287a50e6607ec2da8cad010a118c64f92a101fe04146058b6c8bd32a2400895350b8708a42e18bcc8b6b2a2400887f11799065e39e8163032e0f320aad429102220e492184b70dc2173406093b91a2e3b544359455014205522d5c5431c3d168687e916509fe47aa1b9c0bf03f60dca2c5d0cb21ea261c34545098a1216ac26043ff87fe555224fc40924d10f5e2c5849f07ae16822c9c9d11ec515fe34590e7086e040a299c0bd01b1113e8fe8fce8853080406a80d7277601cc0608ab887db0fb49d64421956a199c596440187aa10821bbc78323f5) (q (ReplayFast.packedGroup 6 0x55c97e829b08d219e45998d010c9a2cd219fc2cd03662f045fa81f9158a0f64afb82cb17420ecc19f8b3c87670c1c18483f517610d26b3d880d0e7212d49f7824301a21172166ca570366296452481bd1462088c52282672642291a111c2050c360b2c38741b38366295c524822301120b3c50a42238366088c3338a30844706cc9da8a488367088c33381b3177e2fcc11183d92bee0c5c1858baf057f0a1caec96630266182a0d9c3b303662b040fc8bbc83670ecc15f8ab52a42202c3c8880f0fce24b411182030dc60c941668b91096659e41d585710ada159c2d785db016e0ef407f8a7d087a577c1a48ba30e3606cc14390c886930d641988329042618ec1a48d1c877b0c942728135016e0994120892d1262061414d9663103e09dc5d18c3f02ce0bc21d9c6670447088c59d8b39165a0afe19782030dc6553425993c72bee0eacb3c880b0c761a0c2ed81c08447088c9da8bbc84474ed45df8b57276a12dc99a880b101a20c41d98ba30632204441c92430fee1f5c49682030dc62ecc2048bb528aa21ac68b8223277237342d8803101060afc3a687af0442235c34581b3a66a202c3fb880f0fde2efc40982030dc60eacb3c86830bb606cc5c8955311062edc0648bb8876712dc371865f061a1a321d0c409174d0e76185965686470c3c25c84e682c30c8c0b04393825200ca10cc135150600441818c6900822f1a0d4c9b1047e06a41e3823a8353524409b835c813713c404d823f07ce14140d281a909c2182c12980930a9e086408981bd08f204dc47d823a843306940d484e108ce134c53885be813706940d48117021e044c1f3823f09c2182c34284f108220f44706809b05560864123433babba1c2c43c8c8686732f5c598841d174d0c7e1368b0f04de02fc2e78a8e852704d413284790c1a1344ad282970ca2192cb5f95bf05250bf624887130b510b868a395df218d0a9e87d84492bbe3bcc8bd40cf8812033a103d2291b321d4402a882d227a1f648ed41f388c611b49b983a883471e1c11d417fab4a01144b8823a81173d6c4598389011605be2358c04811722cc0a8814f02263d6c1c4808b047e10449b980632a36100c228888b0bfa105c0bf82a70b661342053c0330712006c07e8157040e08fc0b780a71eb61114228951b20a216cc37c84d103721cfc4c18a3516ae310a0b6c18f1a460ee2053c389270a04ec019801b08220fcc09a90fb047e00fc110874d0eaa49b40b680a7117a22e48438def210a53bc37e908b07ce3fa2053c389027600cc9c2801b007e04d487d82210eaa08fc0b681a30e9a49b420883f325fa04b4ad480a726f607cc1ea82e1029610d433f91eb0c464772170d1e11c4a09648a141f387120a9c1de89bf1a59029e09a90fb04421d349368755071212941f383d1014e04248d686fd2345029e87d82210ea220b43a9878d014e221c2bb9027204a26fc2c8928b0af216ea0d1c48d211a47a40848435205a0f9c8f9416d82da0e44246881507ce0f440d18109086e40e20d1c135117a42845538fee82db0e2409a8023034622f445c8f491bde05b41d083e7154e3c9a0d1c439021210dc7e983e71e6505be1c484750e11022e0b7808b071213c4205820b02624e149638b4b0a4617a2045c08b04ca00cc1f881a30efe4e14440408b815e07cc1f3808a83e703f4205820b270a0ecc27a870c82df0e2420581310066096c1f484c70a4610ac0b7408b826200cc1c4808b0a4605ba045c20b01fa00cc1c4832d0816596c12c808b13c602bc2ac8339270a02740988043052e0bf4602815d1eb6009c0bb850711520da42f3868703e6001c170831f13f1022e01980fd2cb60cb412c820b081602bc2ac808b06734e141c4840b2cb604c4a358043075205bc60282291306310c19c8f5b0a0e22a41b496550d0e001a196c3f1065a0992170c33b03ea21c20b7c389111e57042328c0481fb006c1058761026223ec11f8827047500ce2d5803301ef04c407a403387124ec400c80150b560f3c1f083e31fc60f7c97b85430066006c1ac813b082202ac0ab8475074e08fc30f92fd26d609dc2fc867f12224dbc07b8407085e1a9c1b285630dba1304284858d048208ec20f829d05c203f41c9816f0f8e165c42586910f3d0b861ce82e115aa14b44dc85bb105e1e3c16a82d10ae215ac1848c59132a266494684af0836442a170c0ab02de15c41708b6282df2e0c5bf8b5509de05bc334879885c32e2459d8b8505c227ea1cecd0b073a15c454b968716c50e765c18b612c6a337a07ecad512fe2a542db89b880670f841f185ab0712171c1ef839d01c2040c0118033047e055c14d85630926150c2fc8d33098219fc07e858d137224ea2e3c0e100460f7c1e785ad071e006c24645ada37246bc80c81a1236916ae1c48d3e8b2f290459d8e5f17090a065398a5d14720b2414041838306210a153c135054d15de81783df2085123e2e8807f0106123a289cb61165a02fc34f44f9820a1332267d4bb053512162e6925681bf0344122813d01be12120b5c0bb2a21059e0e2816702d6015c289869e899b07ec59f96ce89930f7c1d644bb824617842969451153a15da091c6b70b96048a258ce512cf512ae09a83e704c912a637c88a689230e941f84281820a54b4140811f1521105609888fa836b04c426181b487433d1c1c890a085db) (ReplayFast.packedGroup 6 0x92c0eb8bed2cb6088c59c424b84962e7433f82b50599092e134824b0e962ce4207828484d309a4125c24b17e509a600886e50cfe2954100826916720c3c17886f704165b64238853700c21474252833101d2197c09386070c1e115426083850b1a4ebcae482dd0f850cc6238820b05ff0adc2ac42f18cfe0b361348b39050b4ed45f642698216596c0b38bec849719fc31c88cd03ae2ce4b2d8bec84472fcc0fcd3790f4620c452a8201064610744668be7175a220c5ce41f799be0b242268b9c818b03a437285410f4e20e43d487dd1b86085c3d0865f1d1a0c2c20581f71136292c52685cd090a32dc19485690ade16bc2f5850b0ed649249ba80c5049507de07486e50a821e9c41c87a90fba1e8418581f70b9a595c29096431b9a121419489390a96088a0fbc40b01d21b942a087a90e521e943998bc304d207dc27c8ab883ef07dc0fc426981d21b942a087a310620ce20a4c0e90a361ea439487a50e66102c0a48b30844716c432f8dc307163a320fcd6d9097a0c8c5e84149881624f449f8bc304020614b2d8ab908521db404381070291059e0eb84e5026a09a407481f914b22fd44b1895f1782088c59e8667158a547c1ec880b05921e445d0862b1c4602c414f877f02ce0a145e6416789ca04d459e81d70c56388c058829f048229645fa8667158a080c4af89630b12059c16686bf2ab22fac3348d0105e226745f142cd94b2080c272813503ae119c2488be3098a34045f542a58bee09ca111ca5906124eca0fcc0e903f2088c9c68b38844703a432f82a504462cb418684b72852262440642238966088a152ca4904874ed451841f981d207e42ab8a4883f303a40fc8557177907e607484b303f2088e185930283f302dc259933510161e4440787e704060614074865f09ca04d4134892d12620c94501829f156a09043bf816705e209dc14d801b01fe0eac16084410b620d64aef83f1098a026c5dc848f1ffd075e19f81f88397102c55c40e981d22ebc0e5833f1756075c595965b1566291c5d187f9081e2e920ebca47175a072c5d88ba3061e03a45d7833f04462eaa0e5c0e9175e04c45d5816b80ae067a074c243175618345d880e91566199c0b540e984862eac074816b96564ed45d140e9848604ec5d68bab0dda291c1018929124a06145d1832f050a2e9425981ff19be203c40888170e661f9c921807f070e0e8203fc10702920364033806d027e075c03f951101d210f20a4c1cb01a20522083c1430202041c06c80d50a6605aa142c1850dda0b046e489f7007202ec05e84a08487291c0988bb104862cacb2d8ab30e3e103c2058ba9174a167c5d342678412132cb368d1084872e8c5d68a47061e088e2078ba52cae102c5d341f983662fda0dac60d0001005e00b801f049e2732000c19f059a2fcc3768bbf037a2cec36784b526060c1c1848baf0ce258ac000851f035203fc2fe8695013a33541f441a98ce258ac344829b25fa18441d4828d083e033611c894680032efc0de8b3b17e60b3425a9303033e0c245d78633173e19c4b158307050a204492188170d9e0cbc376895b040604c40d48695013a027c050818b0066000406c81d700d2048409282a50f7e2f8406681570036029c4cb85d51171033601983890bfa022c208823d019900065df81bd16762fcc16684b526060c245d786712c56067c18386ed03521a5404e803303be13641c48633173e0a1440787ef282e07e408685fd036a2fa4a4184bf17c20df4308800083f30a6c97e853d014d06a618386330ce203fc0c78157051e4bf477d86110752010caf494170a4e107c351856104b216cc665419f83f22efc11181f9059a080c0988135177a2ad4193819f172206f40428b2d08ae041409b849b0a2a15940d4824c844707e45df81bd03f20b343748bbd165a2ad418b84b5020a099c1218695174604fc068833129e107e60fc8ac3037a2cec9e3831704ce4c8c5d741f9837a07e454d82cd03f22b04afb83d9061234a41338ab280af0cfc0de805716722ef4300880f108e185c5ce863326422eb202bc33f064e0b34b3d83bd101e202c25a87ef108e088c02b9303126224b41fa8bb70d26008c20d8ba30c660bfc14b8b9111ba12fc5dc441b896a080c198816315b64c6404f80a101bd0fd619f82cd0446015c0d984e5026a0fd41938469260a008c87491c90c9200d42c689b8844759ec40b87ab101e211c1018525010a15d46ae8bb708d22eca02bc307067e0b34304861104460a6c17f841b00ae0054010821d0751106e19f84e5026a009426786310807094c057841887eb2d5c28f4057859a0cfc18383bd04460bfc14d86090752055cb3c85710a3e19e402b823b05121a2410e4057acf215b42b884b50dd2139409a85171e0a4f5c04e83e300ae135c34a9051017a530217fc29b0c2219c4146962b0752055c97e95e9083e096411c89472cf2077c2b883a50a3d088e183829704461c1417f85fd07d30ea411c864884471ba41018307077a12d407f8ec706b20a5c30884e5026a0fa45d182230d2a2e3c04e86310266106412985fc87d31ba4272813506620c240b18859013a10643bf967907e215c431d84c317662ee4204866912662ed21dec611037a080c2728135165a59e4111857116522cbc09586330c622cac1d48235077a17f4126829704a60f4430243bd837a))))) (q (q (q (ReplayFast.packedGroup 6 0x598c5d04067810e183403380d509662cf206ac087096a019e043860d00ce041c043820500ee031427688170f56035430693030a4a0c1c24c812516522cd4164818127e22a6c9fb8585047e1a8c32081231665049606a849900ee021c30680c5276a2e845f582c903024fc456293f70b0a08fc351864117c6048eb5e8f11077e048a083c087040a01dc276880d1062035430684990632041c52c83dd1461041e062847f101e1fbc06a80770dde049459484bf2d062ccc0838a9a824b0314043847f1022490c40787ef0e664ed427c8ba1158a12fc5f18107a4ee11ac30194830b0e167418040d5810e18340b340c5810e004c0628b2f276a18342da40c58026021c30682b10966004c043860d02ce042c55b8cdf059211345c94087818a061403b815f024a004c31c8087178e24d449c965b1822102c55b80e90292599c28d8371058a1e9a043c0c500ee057c09286ef01aa253c4a58163157e021c074968309322e6a043c18500ee146c3d487290f4a1ccc10084cd020e021a0b1c66701890356062815f024a01dcb2d80d50816304455c839d01d10356062807702be049460880e90616146cb2b87a90e5201dc0af80730dde0314092801301aa02740b184cd0e661e9428d965d01d20c1c3f14163813a08240c2807701fe51240a440c5818a2cdc0b1860f02be01dc09293790f4620c43d487290f4a1ccc0098bc7061e595c5e9820109720c8c27c817b17ca2afc07483bf05fe0c640c081d52d7a09ac20f416382be01dc09293790f4620c43d487c900262f1c187965717a6058c55f846b17ba4d0425c8be5077e05ec07483192d7905ee32f92ce82c7057c09293790f521ca43d28733002613e45e340c5824a03140b181c1033a05ea0e0c16300ee057c0928013165e0674074839d0291058e062807702be049400986ef08c6058c5978b332d06167c59484990291058e0af8201024a004c9bc8105045a54b43d281c302c60b2439980e92d9e12645c940c580ee057c0928013018a11c454d8ab7061e595c0e540c5818a067637b85370c0e183c260801d0632107c128826503a60f9c98e40c580ee057c092801301d20c2c20580c51662595c597415f824a004c03b8a5302be28c40ce808908e2082c17f80c4833b28c4a9682c9148a12640bdc90b01d1057e0098a4b0762304438f84cb016e102c19280e9149e29349e5830b06ce07cc52884ad23690496306815f002601dc52c8bf1056208049af85c30f4a1ea456287330e52049427c8b3c82bf004c03b86ef0c1a29645f882b10b862b140928b3d061203a424c96831741049652c871f08162f8c2cf8bd882472cc49da8bd880ff0edcaf140138246004c3068589024a05ec0b3819d02be4ed435f89c100fe2a6c15b95e3016e0a5c14681b70d12351c264407f89ca01fa0afc19d0c1a05ec0b3812300ee057c562419d802618340bd8167024a162467292c70d7e065e14b830082f7049403b81230402004c30685890dde05ec672874b0cc203fc1b2840f17e22cdc18793790972251424688050f52071420485db0fba0fe45e9417b82f6103c55f417b881e0494009860d17e205ec04282c902862e6c07180e90616008a0bdc0130c1a2fc42c4812500ee048c10083890c721bbc197808505922e6c07180e90cbe0c2c28d89f1091a49fc3d085db0cfa15240e0412588e611b4091860d00ee04945f88ac502ce057e1ec849907290496233847308da01dc0918201002616240048125157e2f7408f823f0452057c5cd862b01c6388c074830b0a36008c3d487c92da22f940ce81430206065c9f08b370162131408b817b04c906761c483a513a5057e164844728f61492092c12300ee59ec40787850fde004c306816708ce11cc2368589093208fc114807f15622aec0928625097e0ae42cd8abc80ff12cc9da807707b20b24490891d2cf62044921880f0fce1ccc40b82010dde0cbc03f838708122e52091c60d14b2103c529816705b2048c23984670112293c0ff880f0fde1e1424c8a4505920672091c60d081e294c0b381230e9602240a3c499010a0b245224123881e294c306806784862962009c0770dde0c1c306801314b20c9418c8299146203a467281630cbe250c0444013864a103c156860d03ee01dc37783072cba1ea43ee873d04022cdc25c80131736019c55f810526360c6407440678c56388c2c48ce508e61a6c09584df137648dc1ba83651b9a2f4a009c2ad0c1a07dc18383890c72004c14c8ce480272cdc4a5894f00ee1bbcb2e87a710721ea439e87a50f0a1ccc1008abf020a09fc11682c9023a051c04f80a102be019c00981230e0e20a4a86875f097507de156840f17e106d61b8848480ef01dc5fa813117da05ae306816b036901de0fc8b39064a07dc0fc8b3904462b043728a55040201dc5f982cf049603a432f830b068212b40728be684972fcc042824b01fe2544a648b9d2aa62f7a125c20909e2504a03bc1f704462b0452a824b173a126431580e900ee0c2c00880730045092e1118ac10dca295412596830021092e20781f783f22ce41118ac10cfe2fb40b381b3096607da0fcc30f03f2510c5f641f984462b040fc8b9d059254bc3d2873314aa4f8c207801083f30c3c0fc939117d907e69bc87a90e52088c5608a55040207e45f9862b00ee00440398a55081621ac5ea42238cfe) (ReplayFast.packedGroup 6 0x15c5db8693109a211439a87c90fd220c4033842109724d0420e843d177203a4209952680cf07ec039955c80af00045de8017177e001c5248057030a02dc21089ef172254d4192823504cd015e00b8057270a001a02bc00114922cb40fa8bbd177e001c098801317822ad44f78b912aa61f2c4ee80e8802f00040038017045e2eda00bc0011492015c55a81fb000e004c00b4057800e1bdc1c48001177a29241058471056a102c28e8b910a6e2ed41c1956d0c822eda00bc11f2d9e1cc400b80c106a1004e000800702622f0407f8013177e019c55a84712db20ad42f9819d097a2e445db80e907ee2ee2009c00100262ecc003813117822ef40338421156a015c25c8465176e1a4c42688450fe61f2441880c9083a2ee407484bd06322202033c0ff0002001c0828c0b1659015e00080ff02ae2ad200bc40b1769004e2078007800e004c0b581d680270004009860d1781004e00380130cfe0c640b3401380ae02dc0008007002e015c524809d0dc62cb403380131569019e00b800700022cb4a14880f0fde06cc02b867f02ce0964000849917223bfc53d8bb924ee01b202bc007002e19fc0b381b30932001c00b867f02ce001c00b81b300ae1b8c000806701fe292455a8b9105822ecc2c481ff101e1fbc11f86a30b0600045dc9483097e2edc23396ca80cf001c00b81b300ae1b8c09a800114922ef455a8b910666047413281ff101e1fbc0338b2d103e2ee405d806d897e2eda033c10500264cc4081818b0691015e0038017036618e433f8135000204ec0b38a49177a27f41018b2d04ca05545da8057051e0a6c30782f70a4e0c140ab4057800206cc596867f02ce045408680cb007211ac0a88539176e06043a18bb8807316749638196802f001c000816b1781004e25a81050d29001e5dd8001810e004c000803900ae01dc0628067017a001c4ea86331736294c16585250f4a211c1158bc70f521cf43d08327007a005c59b82011296253c036832f035203fc2fe804d013e160c5f2409f82ca12bc0cc809f0142034433181210489001e0438013000200e402b80c500ce0c9c05e8b3714a6080403b87c10f521e8439e8791000e2f942578ef901fe0a6c13b801b25321234074857103522f1a003c013010e000401c805700ee02f459b80c500ce0c9c09a80d501d2130c077800727b60b2c3088b9b025614a4318824d005e02d42c68ad51372282a003d0d122f206ac29a8751105a001c4cf85ba81ab021c00980010072015c52982010f821e944238785018a019c193813500da01dc31996bf1736008c13b82cb056643448bc822b03c103160438013000200e402b80bd166e294c1009379061e1e8c41880c5064612e420e8be501d2220c18c8b9b059645da062c0870026000401c805700ee02f459b93790f4620c418784a502f603a433f84d1110623345cd40bd8cce00e6043806d002600e455f4087817a04c4036801315862fdcb2d8b3b061e021a05ec40f017a01b403b80d5018a2d046ae8089109e596c3d58652818b02f40368ab714960f6cb2d870f018a186c5c940d5859602f4009807701aa0c5c048965b0ae2040459440d5817a01b403b810701122adc2b881011536039455e84ad01aa2aec30c81830d2504063779379061e0402083c0bd2cb60312080c7a50f46211c418863f0d6217ea062c0c5146204049bc40c5820e146c062410780ee1bbc3d287a7108e20e40808355165d04063d18831083a03160748287026605c205ec13100da01dc3778ac514b2596c1008b3d017a0ac42b88b4105962e841d9935f2a1a1e9435b8378817b04c40368ac508de0ba45d082cb010901b605e806d026229640098bf70ff22f3416788eb17c61184042406d802604ec01c8a5300ee0004ad687a10f221e9442380bd00ce0c9c167813511d6185c5ee8b9b2aa606f43e5803d01d2275459b827700da45e4868879b05d502f6009813b007202f400080c52b422cda062c013027600e405e8a5300ee0004ad687a5108e1fe45e382cf026a02dc14f88eb0c2e2f745cd80d52aa602145f2877f098a124205ec077017a07f400980c526f25684082822d0f4a1e9c4ab895b03861ccc41c840b2d9e06d45eb40c5817a031408082cf0ff223ac042810701ca2cbc2308b32820f2f142308bda8203004c59d80e517d1031603b80bd00261bbc0628b3b02022e7cb41840f1795040600980d517c2040415f80e882032434b6840d5aaa61f2c07482770616512c28d40c5895a07f416788eb04ea1c3c074861b18222cccaa98b28817b07f40098a57059e568451880e514a2197425683410616304452340878262004c03b8a5716762fdc28c81ba80032fbc00081d680cf075c5f84039833e075a009c067010e004c3068167063611340918107040a01dc06a84ed101e1fbc08584e5026a02dc13280bd08ee031401c8146818b2ac425f8aba817b093ca63817510ee161405d811725ea182c2f68063047d02ee314817510ee0c6c14d89530c1e01bc30182f70bea13743288e44807303140438067030a01dc37782c1273a27dcb418039020202ec05e891d12425442091c10700ce021c30681670216031403b86ef14a22af4160968301fe598c5cc41078026021c27280670c1a059c163841081ab021c2598067010e18340b3810b018a01dc3778a59158a4f1c16082c901fe)) (q (ReplayFast.packedGroup 6 0x55c30782950c1a18e411f8001053a08d415e82bb06ae1724106802b0f1600bc10f87530f1a0b54072838081ab0a5400e801b047e0f8c13285f7052e0312066c04908090316132830504e60bdc2d3823727ae0094267404f8b9e013a05ac01118921fc453640a78b9e0b4c37787e10f424abc0c6884104de071452082df1d31028e09a847100b1007614b801c80ef296c31087f101b5007614a801b0752007424b80a3014e01dc1448235016a191c0a0813480ef1a8c7ec83ad00ed02d600e8497075206141448235017a191c03e90fb0cee1d543da87411fda40a4452933c814f028c00d801d014e0ec409a40a7803a0a541d48497016a183c0c290fb01421a8c7ec80a6816b0a340ba82b7019a14ea053c295099e577c06e80c50e5a4222050c2bd0141028e2fc801d037a029c481801d037a029c05a80b7052a0ea4351801b21f6007432186770ea61e743a687b9045206140008265036e24644a98241012a078c25283c71cb606bc0f8823b08fa11e419d804d003e0e24221810327ae0b6418880d504da2c3c05f80c306da028c42b8f3081ab1dd495788130f424cdc3108344816b0a5400e8643092e0ea42fc8289046a160432381af036e11e4745845e814f007414a80a7026a098c67e40a7803a0ea40de80b7014d02b684680b51f75029e14a864b0ca209940db85f7098a0d8a050c2bb0a521724056892280b304d40638902807f025420f8972803b0a5c00e402b882e248a00ec01b003a0ea4351802b1fb20eb401f805900ef024404240598bf2236c00a801f0042067410e403f82ae00fc306809103d500fe0ab82b1007e577c062403f92ea0282015c3a900ee00ac098820b08e223ec690402b852a006c00e83a90d4601dc97e813b0056183402c80a72bbe0a541d4860d0c22032c1e385170cfe19dc3a9879d007e0b6496d831504b2260201fc29507521a8c33f813521f600fc67084cf004a09541038422819708ec20f8021099d029e33b87550e2a00fc01194c301a9016697e82950712029c29e841080570a5400d813521f600741d486a300ee04ec33b87550e2a17e401f8001005623ec11d8015009a007c010821d00b2366401e80910cf2128c268814b0846555c0834059814e4eac20080ee80570a549ff92fd075218e4325860f08d610b408480e50056107c268814b0a8a141c02c4077852a006c33b87550e2a00741d486a30bf20004065813101e623ec9b58903047614ac00a804d003e008410e810300ee577c1d486a300ee04c448184f10202103c09881ef05621a1c8c24077871201da081c6770046040c246888f0b321b24a60890528ce45ca079c13101ce0a5400d86770ea61e741d48229066a18e4307846d045e10b40798acb056200442e7810904f225d414080bf10821dd40e8815d083e577c2a2867d08920e6c84641098046040c24693c9234210dc8d840f38ca2192c098888f117213c42838193021210e4079410984520b6401583150bce23dc34387bc81e728d41078073084501de0988001111e009c0f7807681970a5400d86770ea61e743aa87150e9a1ee400e83a90d4617e409a820d019619fc306961908f20e2422180f302124f6c08582d9062a577c0808193084e420ca45908c821733844ae81e50745042678284ab00be08ea079c023091a522c06a40cb841a0a5400d86770eaa1c5400e83a90d460004065847d11f60e2402d823b04f6225402f81810956052caef810081970a549ff83a9007e18e432580cb01e6039401584d10c06052c0b495d52a7a575a015c28d005617dc0dc40f3804612349e480d5abbe4682065c2950c964ffc1c4888f08ee10440728cf7055606e412386030bd900761d485f90196055c15d8237050e0a5400e8cf7017a02bc132877f0a9e0fc4279820c8197032c06a83a925fa187c11b80f30c91041e7e994c3240104068458173230103ce67b80bd04a602bc3ef40d5852a0ea406586750ec207c411b8289050e33dc05e81350276006c1d486770e9a49b41148001015e0994120877f04a60fc403784a509a20cec23f80ef2bbe0354204839f063e1dd440993370e7e008c2468e6d23410356aef827901aa46b46b3901681df04ec00d86770eaa00fc0538dd7111e231c08488b881ab09e4aef91a281970ea415d80cb04b2012c05e83cb0a9d032e06a829507520aec2fc8cf7017a032c09882f5083203a610684168197240c06582648177310c4c180bb146903966218a350fe21cfa06ac3a9046e0a9414a83a9046e01bc15e8651090e0aec1328cf7017a032e1e58416819344cc8c28ee1201502860088ae701420222062d6091f6d02f615e8528817702fc06b86e7091102d670991d881431fb4000409f83424282043cfe9211e3b8482d401785ae0b4c08e801714e6225c6fc8a7680f311c446d401783f6005a03bc983146a310c2bd820e800b082c37b8471056a183c2c3812705c644642678005050501b606d8215072e296c370865f0fda0582033c91f01e5016633e881480af165429440539cb652542fa4017866a02fc4564013817e1b84186801301b24e243914013861a02fc19a86e10026216c34640138e7a074409e931a800f173c05f96fd00b2379c99a85af0062202c957818d04e2014c969951d00f1000600380010026103c5d9401380260004003813117822ef45248017177e) (q (ReplayFast.packedGroup 6 0x1c44dc867f095218e4a9e8e1d0b5a1524341832080e300d4b02874d0f721644151943923f101a669f800a801f16ac005400da79a002e006800b001e01c403495df003647d2038c01b119101a6006800b001e1594013c8c903cd003e006800b1142007401a821f0eaa1cbc1f183df216245bc2538d2e80170ea411e800d004e00d410f8755001e14d43da933d00d201c4005400f875208f40068069001e01c600d81c880d31594034800f004e15940348035043e1d543da8e75001501a6006802700e20ea41f1806880e3050c0424069803a39b41ef83cf01860daa013c027001a0ea411e90ae804f003401a821f0eaa1ed473a9089003a0a6c12f802707be42b2013cfed03420f3c84e400d875200d410f87550f6a0034013835900864bbc73a8389115222f41a3857c804f003400e8043006a0ea410f87550e2a009c84791f5230a157c73291da804f003400e8043006a0ea410f87550e3a1c543a6876304520a6c18383e3004e0f7c1d283cf00e201a408e80110c72183470e82b104ae14042a385490dc217844198835255e0ca4418804f04920d4c8038af71b7901c682292230e56484a034c3cf07be00741f1800d00860ea41c780c30a62113ca9889c91c15009e00e83e3001a010c01a83a9043e1d5438e874d20c63fc485b853110ba4ec41ef83cf002a42d485186f31c16020c0c28027023a18e4306953d01f6426c2058ace804f0e3c034909b069e124c855400d801a0d640218035043e1d543da92ef001f0e2400e83a9006a3a4445c8027014d0036021809f0202021c005c535006a00741d4821f0e9e1c043a8882d0ea61e3414d83070422097c12b8327000202340a194c100f6002c007804d001a032431c80710fda4a2427d9144819307d40a1833511f608ec14e82d10e164e0cb2e818701be1e82046c0010a6a00741d4821f0ea220b43aa871d04520a6c183900b22ae0324899803f011a0b9c944825d031a506c9674087813e040402180350a2a423448f8d93003a418429a83a9043e1d4441687550e3a08a414d825f04ae00040438fe920b60b9c01f9289031a17742ed86ae8203027c02181010206009e31c83890a6a00d400e83a9043e1d44416829b060e097c12b80011d22231c013836905be050c94481098fda01c2081c035013e040402180a7871214d400e83a9043e1d4441687530f1a1d5438e874d0ec608a414d830704be0c9412b832700023a4401388c702ee0da401f82df291e524c046928905ce0b9412e965503ea029c370817882030e2400e804307523a4445c409f82020f7c1d283cf023a183415886390a6a00d40848639003a4ec400a83e300860ea404f953d1c3a040c2a281a2823b0e94083410980221b8401a801d0752087c3aa871504520a6c18383250632000402787750ede4abc39488310f4204240a1807b2cba01c2084c0112a1e29cc5ac8c3b07b602fc06b819102f5041e00e93b1002a150c14d83270c26396c225851081df03bc0484101803a0ea4061801d05360ea401a821f0202041c32883892762095c31c83cf002a1d4c3c6810902860b5414e8a0f0d96042e00e83a9043e1d4c3c6863905aa0a74021829b060e14d403895f70ea220b411d80010a8a042c23880890fda4a249458225229d042e00e829b060e1044203861f01121fb46184109803a0a6c1d48035043e010c080810707124ec412b8607079e0f7c00c801507c61d34936830717160ff408485ff0966054c35a87cb08c6042c36b82a882170bb40398aa88213269c0c8838f2019041e00e8043079e0f7c1f183a9013e0e3c06181039fd6425c0d09090813f027c7f7410187120c9c079d3b1002a150c62e8e5b07da112c36b40ef88960c9c72d40e99d260c5206ec01d1f1a3f3c7548f7e81ab1a1c3ec87d3229d027e00d90b3079e027a062c6a3075a0242061c3991d21029679d89a929263dfa04ac45927920dac904403f817e030c0524021851a086a00ec01d07c200840428297052a00741f182650482008401e8035043e1d4c3ce874d0f72006c11f80010a8600bc9b5867f007e1a8c04a80cb0a2e0f1c685807f05b20c54246900922e61664a1c86972c7901fe76184ce807f19fc00e8543007a00d410f87550e3a006c11f8287057a0aec2e4877f0b1a168c2d98d0b13724054a4e9192805f09942fb80c480430a540178021052e007400d823f02ae00fc03f83e3003a150c00d823f05e6032c20a8a5b01b600043f8862080ff037400e403f803a150c01f813126d500fe00e801b047e0aec2a185c9057a08d41448157045200fc023864701d202f201fc58d02ae000413285a30b4e07a436e86f90cfe06f42d98fe30036156c4dc81c90fb640fca32896480430a5c14a801d005e150c9b581310042598c1d28025812200cc23e4021852a00741f18265003608fc01f84cf004a0084716403f852a00741f182650a8600bc9b581bd026202ac33f801b047e000415e82bb0b9216342d185b3074a0f8c7f1847d006600444dc8ad513362d9a017c01d003608fc14a80d50d7e183c14b802f2cc60a34b1583e304ca0bcc01f85450472236c07783df00fd03be00d823f0d46006c1f18fe30d7e183431c83df2506052cadb8e1d039100be00e801b052e08fc14a80dd051208d4017864707be317a06ec4cf004a00841f18e2d04c900be06a801b052e) (ReplayFast.packedGroup 6 0xf041e185070532008c9eb81950d0e1e2200bc00f006a13c41f883af0816103c00e829b060e08fc11480010546005c0088a810fda318a00bc001003a0a6c12b800f1dc6015400b4035801e007414d84e30e9e1c043aa871d0e2a3b8c87d800b007a00d41c495df015a3ef47978fb11bf61774005832504ae00040558f73007e0b7c24480d8806b003c00e829b09c61d5438a8ee3001600f412b8001006a18e402a95df015a54f47d84055803a18e4007829b060e138c3a8882d0eaa1c7477190fb001600f446388a911720da4a49928905be041408440358002007414d832706320c94007830709c61d5438a8ee3001600f419d80172bbe004415880ad118602d47978f430b9e019a00bc8a9014e22e2007c035081613d427b81310a863c947f1821f0ea220b43a9878d0eaa1c743a6815b074a4ec400a801d05360f3c1ef800b064a095c08395af014a18e4231847100ea14d400780e7002e00042e78535066a007414d8307047e002c01e858d0a2e0abc2dd823b0dc20a7416987ed0686179c3d08f4d1f123f4c1098ebc802f002c11f8535043e1d44416801d0536095c007864b0c7216940008319064a1d4c3c68307007a01bc2ec855d046e09f432c810b093a057400b87ed0dde0b2426a8943146500d61d28001082208fc2a18f251fc6087c3a8882d0eaa1c7400e829b060e0f3c1ef822900160c9412b810701560aac20380b903ca187c11880a50a6a003c0c6877510261ca490380d90299009e2a1847d139e11d472d812d0be9003e944928b1eed002e00580970016098c11f800b003a0024748800b001e0f847ec835f07a6096c11f8229026a0074130829b004e06fc0004027822a0562007c23f001604d4063853f04b6003c1f580630ac6396c1308505089608ea007c00b07c204d401a821f0eaa1c74007840b026a002400884f5047e08a413080010b4a028c0df400f84b6231c1b483e52926140c0c8819511720a64447400d803a3a42005c01b001a0f8c007800b006a0154013823f21f6007412f91ad2936096474883892bbe0b848b282db0b41015601a800d07c643ec914874f0e021d5438a874d0f72027400788a92bbe46148fa91db252639a4a6194392a7a05142e680c10c79013e11d80af00ad0036006804f0036003c013404f8086013c006800f001600d400e823f21f6018c2b192290e9a056c14c949b235a0154aef918522ca47ac2d08d5105b60e7c713829d228e09cc0484055803a08fc1c48e90809f0034021800f006a084487d88a92452577c3a687550e9e4614755902f23b647d43dc87150e020154949804f1cd100360058d3f001a006c0008399071200d411f821f0e9e1c043aa871d0452003c39284c9081e40fc01f9221012a5744b2985311da1013ea6194392a7a522c06980d1123e04fc2e681ad182d003e0078071003a006c1d4804f011b0eb4996806b8ac601a62759236809f003c0348071003a006c03595df00020cd41d48229006a58143aa8715001603fc0088e910b9e013c1538773067a01ec8f785dd123e073a03dc58f0d0626e2038c069075201ec12c83e700e2000419a80430452003c01a96050eaa1c54aef809f07aa0e7c41289b9294e1b842e7804f255e1dcc4199257011a1a0c34381cf13be18ec0b4409f80e2577c00e80690752002c03d825907ce00040218229001e00d4b0287550e2a03fc0088e910b9e013c3b892af0fce20cc1ea882513721b8492b808d0d0e1102046c3a9045200d4b02874d0f7245c48d4808d123e1a042b9407b80e2577c03d839f00e2577c03d806904ca000402183a90452003c01a96050e9a1ee404f8001003a1024207896709222a9c15180c8813f00d4b02874f0e021d5438a8535204640b49498e692986177405f81fb034d01ee034826500e2002c000801d00860ea4114800f006a58143a9879d0eaa1c543a6926d02b61ee40088e91009e1dd49578729106601ec04383f30772023404f80c9a3c650e48e8409f87e600042e7801d0efe0efc16c94830626178ca1c915d01d6474a046c48d28724682043c967033501ee811902d252602fc1ed80d680e3007403480430752003c01a96050ea220b429a83891d22223c03883e704b20f54281868701aa188c1c7956880e3003c00e806900860ea400583891d2209944638071048200740bb8001006a58143a6926d0a6a0e441c68c1307720ddc3bf8967077e0b64a4184ff240501c6005801d00d20ea411482650482000401a96050eaa1c741c48e91001e010c463803f04da1dd440987710fce223c3a8882d01fe01c40348265001e007402183a900160e24748888f006a58143a9879d00f6061404d850307e21a1c074407b803a010c1d483891d22223c000807b03360fc420584d12d7e039203dc3d112ce0efc281840b029501c633f81310c1a06f42dc80ab2caa481c5c28195088101ae1c4801d047e3a447ec40698532002a007c00f001a006c11f8229001600d4b028751105a14d400e800105320e9c2a183e3079e103c20482650482588418f8775255e1f7441980690c1a01ac945921080d7173c2a8925700d63222034c001095219fc2dc89b909b615442c88c28801f003c01a96050e9e1c0429a806901da17ba034c01b000208fc114806900160034007801d053210241f182650482588420783cf0a860f7c06180350bba)))) (q (q (ReplayFast.packedGroup 6 0x42f2052c00b1e79028e0058f64813f002c7b0409d8016433204cc00b1e51025e0058ffe8127002c7ae408d8016441a044c00b221d021e005904e80ff002c7b3407d8016442203bc00b221901d600590e680db002c87f406580163d7a031c00b2215017e00590f8809f002c875404d80161a2a010c00b2229003e033804d001e013c010823f00020e941cf80b3016e017c04d923500ca08d4688820906b9017e14d8c5f09e201dc40f892680430084000840f00ee0a5c682402180c6096411f83a500020a6c03a804b04520f2c036805f004101d612c804b053608fc098861100ee11e405e82530c6901b6036840f01c9018e28280750796011403140758a0a08fc000829b00ea04c4308820d08f201dc31a82bb00561a2405e4075847e08a4000809d01ce01940be80bb00fe01a63ad802280cb103c03b404f801e08fc02680670712013c12c806500d20eb4062932d0ac601d43058093013248dc1f8813711e501d66f981bd0536050405082bd0df2143cb0f881f06c501a60058259037a03d40708185048208fc1148001073201a411a8c8b0c164f8403e809922263d8488391091ffe164401880a90e32132493694a9221d01a606d8a5b042a4b14370877528ca204c343933503990196027800f009a019c0328075047e0eb42b1932d052e01a203ac23f00ca0e2406282590536012c15d80bd0a9e103c1064065847e021c0248065026208340314065801608fc043804901c20904000806514e2150c08c8e5b0521019607380db14b6279410a92c5017e01943708775072e1224409823300ea035a043c00b01c2039c12082290002153414d8089017e09b43ba88130e52035c07a8131041a01d415d854f06c202f203ac0e701b627943478620809f003c11f804d00ce0e242828075075a03149968563016e002c0be809d047e08a400080e700fe153402283d5001a02ec308804e80ff039c04480bf01ae1c849578841031a1ab43ed8aef15c20c249c1407580ce14141cc8b0a801f002c0268067071200f486e90df010a003c12c8ff5074a434c679839f0f5e43543dc840f03b1003e005850507c6434c4f090df21a20e241f383d5001e436a026c00b00ea019c234813b071201fc0a7815127c20e9487d808704b20f9c20b85fd009a0f541a582970916162a043d0fb02a2053c11f864302760e24282854f0bfa013411c84e1046a023404b86090c22192497f86370b46021a04bc00108de4ffc72d80e50812169417d86370bb10236005802309161a2a043c5b3092101fe03a806708de0a6c33c83a500fe096400584ab20a101fe11f83a5053619e401a80010c8611bc28281df048201fcb318a71057a14a412986490e7e28d42588c4280ff002c11f83a5053619e497e864308d211bc82883c70196143c308807f07a25af4268403b801600ec229868a80eb01d41d68157047e0a5c204845a80eb0f8c0338157081e08fc96385050016150c14b839907be0f3c20486bd2c42520c254867f2222444c866836b220e263cb05896880cf0c9c14c830700ce0234192825704be0e9414a846708da0004328864b009611cc10680f9047e08a403a84a507a2102409780871ce21dd43b78813106213a41e480950ef238640ae85bd0cb21a3496786e5190902560448aa915da238c58e40758016119c82894e300ea1024aaa408d80ce0a5414c823f04be095c04683ad00961a8c27585d70bbd0236207825f064a181c14a829900161534171823f0186015e264800b0c72023488b91150a5a015a046c14b0d120f3ca0785532a81019e0338299047e08a41838319064a097c00083a5011a01b6073840f08120cec036408d847e08a4403833b01561024036c0871ce2174c3ba876f255e4d5c41887a100d9021e03d95f716e2330466288e31519019e14a823f011a095c12f832506320a640ab82950a8602140338689079e109203dcc7314ea1fc463a4071801600f486a880921a501b61a18b5f1882322420e8c8680cf0004183806c80c7102409c40578992002c7b19001222a2c6c88140558016414a021c00b222501060058592807f002c3fe4035801615fa014c975191a15c456c401780160f8c1ea83e71166005a00ec011147201045ac40178016444c88790f7001f1a1c014400da1d2002e00682630016003c00b83892bbe3ef429a82210ea220b41c495df001600341ea83e71f663ee43e9868705dd005e007801d002e006c11f8e9100163f64aef8fb6802f00741d48e91001e010c87d82210eaa1ed43a68763001a002c00b802307aa096400e80dd006a4bbc7c1843105b63dca01ac01d02ee0da46758bce802f097c006400f87c6003600d800d001208fc00e8e91001a0f8427187550f6a3b8c005803d04c2096c2e085c5004610ac9778fb11f7600d4a9e86390c4d003611f800b003a003c00b84e30e9a1d5493687b5001a0e2422d83f307f64bbc7de85551e5d0036007800d047d005e11f801d0186003e007801709c63f643aa87b525de00d60058fb6802f003c00583cf07be1162007c017047e003c271874f0e021d5438e8ee321f608a4005803d00020cd401a95df1f7a3cbc7d88fbb007e37ec48f85db0bba06343b98299039e01ec0114035802e003c00e8389006a102c14c808704c900d600788a9118e0e2400b84e30ea61e743a6926d0016104437e8bcf07a2) (ReplayFast.packedGroup 6 0x1bc058829f1be6094c4b84019802a008400d860d000a002411f810701b600640278b7705120a5c07193ab01b2207c107405185320362027c23f0d46041a01cc011006b28843f68ae6802b00240108033064a183400a4033803600ae14a80188043006c0048005000204d43068033007200ac025823f0d4600d40878117016e026c13283bb0bee5c0c06680212905012e158801100761fc451c93b514e500ee1819633017500d6015823f0d4600240028033007252ac23b81350c1a0a6c017825907c6125401a8673081a134406a402b800a002423b87cb052e00140048033007211dc3e594ab1c4654d407181350c1a00bc0588279005500e6004860d006600041838319064a017a019c01b026a002411f803300721a8c06b83e3074e104401782ab01e2033201cc03301b608fc09a860d0002038c11b823501ca02c41528264806708fc114860d00020014004830704be095c19280390d46035c019835908220f3c1ef83f3055617c420380410172079402d850d2d525c0c209803b0096227c039837f012a12dc555404b81f206343b88775255e1f9c40987a1087e481c9af814315d900ee09a807f0146024c0528099018614b4082967f0d3a0cdc3f68512807300140048906803b002423e400b84f60ea2003c01b0201001600d8007001600140948009020205bc06b40078036001a00ac00100120c1c18c805e800f0024005860d0562004400281130276000411f801501f60a6400e846b27c200e413c963305b2001c51c830f14e500e607d805f00ba013a00ec0090226183401c82790075005610584710a3a01e2005c01b0096001408a813b001208fc005801502a2015c09a8475003a01443e583c503da0992028c135047e1a8c04880c7015214b402c8062803b012c002800b002a002402b8475026a0004089813b003a0144aa9805e80af0014025800b002a053c0a8823f022a04ec004846526e6015cab782350d5213f42fe40578012024400e80c72cca06c4297806280170e4c0054015847e012c0028115021a002400a8135001a014402b812b046a17f430884030b91016630896a880af04d4963823f02761a8c04880c701520fbc29684112dce01c49b781da80a308fc089813b001200741bd8278803b34fc00e4015822604c43fa8483002a1444481404b85320012019c0c7007a0e3c0684019847e3a440834015841604ec963823f0fea09ec6b6801c800b005400d8019000a04d40ab829b08d610b411f802f07c6015a013c42d004b13c406a40198032005414d85f9003600240ab92fd047e016407e80250c2211d40138289046a112c01980af021100ce132804b04a61792013c23f0012032c35183c701ae024406f402581fa005414d85f900b2199c00c801b000204ec004801d2cc6039406d805e803b43ec11f86a301ae018a00cc0150a86038414d85f90036000400481570cce08fc019805907c608a4008826526d6173c120813104de02ac378877510260064012966309de58a200cc00100121454060818f003900560008009060e0c9418c8327004e006c14a9327002a0062015c2b1118600ac48b8c688033055c11f847108d64dcc03340158c0e183c03083df2762055c97e823f0416005400c823b0dae1ad413e937b0821009e0ab8051064e0c6419283070002002400d829507523a44013806781ae017a031c09100e1017e008802b18d21fc45394051864e082c413867511f61852015c0ab00220ac407d935f262e1e8c624883102f5008635984c507e1002600d8008801f145405480c9014e0144060400980560024033800f00d6119c9f08021016e026c13283a505f900860158009001e019c035846727c211b411f8229000218340458639071226c403d829700ea039416c80e311ba08ec0a584d10a8a034c02f802100c64b543c080ea80eb013403a8433009e0f9c149407b841a4f8407f800906b20f8c40080e104ca0a4c05c80e5048251ac136814b087501ae0158009047e0004033808b001e0b8c14b806b021e045c05b95e304ca1dfc120807b075a158c6a0825300dd01ee08b82970c1e103c171823f0452019c30680e105421024aac845b063e13243ba88130fba0284021960b016a027c04e808d012e03b403e808900f6085c1a6859101061204018836f0ba60ed2050c08d00fa022418e84810da6334a035c02b052e103c11f808b13620834050806b07590286ad289b1019e2002015c02b0012019c007823f053600bc1f18467085a015e1f380d48057003c00480670c1e0a6c11f802b00ae0eb424b80a10d45015e0158009001e019c307829b047e015c1b080a080af08fc01580b718be1a8c264402b811600240078067081e0a6c11f820d00ae0eb499685630d4601bc15d82890056042667b894680af00240078067081e0364171829b0bf208fc306808b01c2083c07186a31616015a045c00f011611cc26f83a90d460a5c993408b99ca003e004800e8017002c045410780160b0a070c00b01c1041600589ac8207002c1954101801622ca076c00b131d03a600593d281bf002c45840dd80161aaa06dc00b08890366005854c81af002c7ad40d580164142069c00b219d034600590d48193002c86940c780164372062c00b21b5030e0058f528183002c7fa40bb8016434205ac00b222102b600590f68153002c86f40a78016)) (q (ReplayFast.packedGroup 5 0x9607f801105621b8407388b712ea008432a89128047003c00b8007000a00240488021852e365200fc299001f005c001800f0536006c13b801f018e02ec01096d30c06040a010c5150012000c09880070562000400280e704f222dc014966300420c3c0c48a7306e6300a010cb5916222d0a00fc0170012003c00d823f053609dc0038003026200140489663003208240598b4f0179006613c80690221003e00b800700020cd4002800904be095c13080190aca0d6c007803c8033000c12f826104ae001c87d80190192030405384f1010203742e84019800e002400b800501225b1c23d40178036008400180170002001c002823f0c96006411486f700120044104809b016602dc9e58d11003e089c0df83f08033005c002800300420a5c11f8639000e04c400489b1003209640bf80450a8a0be413c8023009a39f424640198032005c00280030002008411f8229045e4f840038009002206fc19640218532005a00cc4f10005005e001822f002e009c14d4017800608bc12f82610c0e13c427b802525c223041ff83f0802b02ec06286870151001e00380190012000c00a8017003b34fc07b401980120054019401780360d5c0274015802a001c00d823f000604c400480f2802b001c00d823f07c600241f08015074e34fc01740158532000c0038009045e13c40a9801b047e4dcc0208015002e0e3c01f8076802f01b421a8086802b029421a8064800f001c00a80050012006c11f80d7093e5a2a00ac003001208bc00d823f26e6035a001c009000a000c00b847d002a004409a8001010a010c04f89eb08220f3c1f187f107e6023404b80312cfd005e00d801d003200340108259026a027c0568037002d008611f822900120014000801d002a006400885cf000604d4132824104de1dd440986f101f2021427789ea803b0014004801500020c1c01c801900a1005600180050012007400a801b074e08fc23e8107009e158cb45828b07e604d4004847d0086038404f83e31a7e5ac402a95cf012e05b4046401d8012006c0158019800a000c00e401580360024002800308fa0402001c009000a008400a8019001a1834158803b1956012402380d9000625d201dc01b0012001400080150032015c01d80b70c1a012a01dc057047e08a401080090032004400a860d05621b8400085cf05c6001409a8265048209bc3ba88130076000c14b95e30efe03e409a800907e2129499b82188007061400a8021001200140008019001a004407c80d918be288457d8085094a000a01dc0110c1a0ac437080f9007603ec99b4057804208fc00480150032003430681350c56388c071823704f2) (q (ReplayFast.packedGroup 4 0x34fc005800500120e9c1f18003026203d41d483e1005d001600580091a7e0c94183800b07c6006c0008009000e00442e78003000a13c411f80dd04522d6470b8a38800b002c0038009000a150c0774005800a0c940738319060e002c00480030262001c1588011000218e41178543052a181c1d48229001e2b2c3a3840b0026004415886e10b9e0a0400680bf10820f345ac400f9d2208bc0a9863901ce04c41588011046208dc08d81dd03ca0f5c016800f002728845738aa30a322bd2007c0110dc200345ac8a73187630fc25c8c330025003600883430fda1ea45368a391d2e2a02005c00f010a002c00c8017000e000c0048091001a043c14b81330c8e099a006c009000e002c0488019002e003c00080110b9e000c09882b1000a0a5c3e5800d04f225d445b96bf059e31940e38c668017006400780030dee0d5c29b801f28d208240d2800a803f0064007800300360ea424188da8033003c0428017053609dc0078007000604c40028009003e0244b318289004208d400c864701660502010c00901220a6c0989535001a09e4b6992b701d1007e117842d01d1005e14c8307001e002400380110002005600280d90069003e0048007000604c41588005002e003c00f80230176009423d85230752008404d80b70d46005491a853f00a5) (ReplayFast.packedGroup 1 0x90006002c002800d003a00240058d3f060e00240008005000e0054008400d80361bdc1ab82e3011e32aa002c00b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35808 : (runProg 6 (evenMask 217) (s35808,get4 s35808 0) p35808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h68 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R Z6913 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z4708,Z7783,(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),Z5597,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),(R Z6226 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3950,Z7126,(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),(R Z4860 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R (R Z5744 u96 96) u120 120),Z2300,Z2300⟩,⟨Z3185,Z6519,Z3185,Z3185⟩⟩,⟨⟨(R u42 Z463 42),Z4160,(R (R Z7260 u44 44) u82 82),(R u42 Z463 42)⟩,⟨Z1496,Z5020,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z5980 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z6666,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4470 u96 96),(R Z7648 u92 92),(R u79 Z660 79)⟩,⟨Z1813,Z5186,Z1813,Z1813⟩,⟨(R u84 Z2683 84),(R Z6103 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3561,(R Z6807 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3774,Z6990,(R u65 Z25 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4741 u72 72),(R Z7846 u44 44),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2102,Z5628,Z2102,Z2102⟩,⟨(R u63 Z3035 63),(R Z6274 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z258,(R Z4000 u72 72),Z7149,Z258⟩,⟨Z1344,(R Z4910 u96 96),Z1344,Z1344⟩,⟨Z2345,Z5779,Z2345,Z2345⟩,⟨(R u122 Z3220 122),Z6555,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4319 u87 87),(R (R Z7338 u44 44) u92 92),(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),Z5053,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),(R (R Z6012 u44 44) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z6702,Z3392,Z3392⟩⟩,⟨⟨Z697,Z4510,Z7688,Z697⟩,⟨(R u104 Z1850 104),(R Z5442 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z6138,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6829 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7031,(R u1 Z44 1)⟩,⟨Z1023,(R Z4766 u72 72),Z1023,Z1023⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5659 u96 96),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6336,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4046 u72 72),(R Z7192 u82 82),(R u15 Z309 15)⟩,⟨(R Z1389 u92 92),(R (R Z4963 u87 87) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2378,(R Z5832 u120 120),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z6584 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z577,(R Z4340 u87 87),(R Z7448 u44 44),Z577⟩,⟨Z1629,(R Z5116 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z6038,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,(R Z6737 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R Z4550 u96 96),Z7720,(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),(R (R Z5463 u87 87) u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6163,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3651,(R Z6850 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7097,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4832 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2273,Z5707,Z2273,Z2273⟩,⟨(R u63 Z3136 63),(R Z6456 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R Z7238 u82 82),(R u1 Z414 1)⟩,⟨Z1455,(R Z4999 u120 120),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5891,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z6616,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4366 u87 87),Z7593,(R u15 Z620 15)⟩,⟨(R u102 Z1751 102),(R (R Z5145 u96 96) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2635 113),Z6071,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R (R (R Z6759 u44 44) u68 68) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z749 79),Z4644,Z7744,(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5497 u87 87),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6200 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3701,(R Z6881 u68 68),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z6971 u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4716,(R Z7789 u44 44),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5603 u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6242,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z3966,(R Z7132 u44 44),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R Z4867 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2316,(R Z5749 u96 96),Z2316,Z2316⟩,⟨(R Z3198 u58 58),Z6535,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z480 u26 26),Z4172,(R (R Z7278 u44 44) u82 82),(R Z480 u26 26)⟩,⟨Z1503,(R Z5033 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2522 49),(R Z5991 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,(R Z6675 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z677,Z4482,(R (R Z7655 u44 44) u92 92),Z677⟩,⟨Z1818,(R Z5190 u120 120),Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6110,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3581,(R Z6814 u68 68),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z6996 u44 44),(R u65 Z31 65)⟩,⟨Z917,(R Z4747 u72 72),Z917,Z917⟩,⟨(R Z2130 u106 106),Z5639,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6283,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4008 u72 72) u96 96),Z7160,(R (R Z272 u22 22) u38 38)⟩,⟨Z1351,Z4917,Z1351,Z1351⟩,⟨Z2351,(R Z5783 u120 120),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6560,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4323 u87 87),Z7351,(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),(R Z5089 u87 87),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2540 113),(R Z6018 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z6714 u68 68) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z710,(R Z4522 u96 96),Z7693,Z710⟩,⟨Z1858,(R Z5448 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2745 113),Z6147,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z6834 u44 44) u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7041 u82 82) u92 92),(R u65 Z70 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2211 u44 44),Z5668,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u122 Z3099 122),Z6411,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u87 87),(R Z7216 u82 82),(R u15 Z320 15)⟩,⟨Z1400,(R Z4980 u96 96),Z1400,Z1400⟩,⟨(R u102 Z2388 102),Z5855,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),Z6590,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4352 u87 87),Z7458,(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5123,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6050,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R Z6742 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),Z4572,(R Z7725 u44 44),(R u15 Z734 15)⟩,⟨(R u102 Z1907 102),(R (R Z5470 u87 87) u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R Z6174 u82 82),Z2806,Z2806⟩,⟨Z3658,(R (R Z6858 u44 44) u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z148,Z3885,(R Z7109 u92 92),Z148⟩,⟨Z1142,(R Z4837 u72 72),Z1142,Z1142⟩,⟨Z2277,(R Z5713 u96 96),Z2277,Z2277⟩,⟨(R u63 Z3140 63),(R Z6472 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4118,(R (R Z7243 u44 44) u82 82),(R u1 Z424 1)⟩,⟨Z1467,(R Z5004 u96 96),Z1467,Z1467⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5955 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),Z6622,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4424,(R Z7600 u44 44),(R u15 Z631 15)⟩,⟨Z1783,(R Z5154 u120 120),Z1783,Z1783⟩,⟨Z2653,(R Z6082 u44 44),Z2653,Z2653⟩,⟨Z3524,(R (R Z6767 u68 68) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z753 79),Z4678,Z7756,(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5501 u87 87),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6210 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3713,Z6891,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R Z6978 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4726 u120 120),(R Z7809 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5607 u96 96),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6255,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3975 u72 72),Z7137,(R u65 Z227 65)⟩,⟨Z1280,(R Z4893 u72 72),Z1280,Z1280⟩,⟨Z2326,Z5762,Z2326,Z2326⟩,⟨(R Z3202 u58 58),Z6540,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z496,(R Z4178 u120 120),(R (R Z7284 u44 44) u82 82),Z496⟩,⟨(R (R Z1521 u22 22) u26 26),Z5043,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R Z5996 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6682 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z689,Z4498,(R (R Z7662 u44 44) u92 92),Z689⟩,⟨Z1834,(R (R Z5432 u87 87) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6128,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z6819 u68 68) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7004 u44 44),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4753 u72 72) u87 87),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,(R Z5647 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6310,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4028 u72 72),(R Z7165 u44 44),(R u86 Z290 86)⟩,⟨Z1361,(R Z4953 u87 87),Z1361,Z1361⟩,⟨Z2358,(R Z5787 u120 120),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6564,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4327 u87 87) u96 96),(R Z7423 u92 92),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5094 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6023 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R Z6722 u68 68),Z3432,Z3432⟩⟩,⟨⟨Z719,(R Z4534 u96 96),Z7699,Z719⟩,⟨Z1885,(R Z5453 u87 87),Z1885,Z1885⟩,⟨Z2764,(R Z6152 u44 44),Z2764,Z2764⟩,⟨Z3633,(R Z6839 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7047 u82 82),(R u1 Z90 1)⟩,⟨(R u86 Z1058 86),(R (R Z4808 u72 72) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2223,Z5681,Z2223,Z2223⟩,⟨(R u122 Z3109 122),(R Z6430 u44 44),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z354,(R Z4077 u96 96),(R (R Z7227 u82 82) u92 92),Z354⟩,⟨(R (R Z1415 u20 20) u26 26),Z4986,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z5864,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z6596,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z604,(R Z4356 u87 87),Z7466,Z604⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6058,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z6746 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z4584,Z7733,(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5483 u87 87),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2821 63),(R (R Z6188 u82 82) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3666,(R (R Z6869 u44 44) u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z156,Z3898,(R Z7115 u92 92),Z156⟩,⟨(R Z1153 u24 24),(R Z4848 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2287,(R Z5726 u96 96),Z2287,Z2287⟩,⟨(R u127 Z3154 127),(R (R Z6476 u44 44) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R Z7248 u82 82),(R u65 Z440 65)⟩,⟨Z1473,(R Z5010 u96 96),Z1473,Z1473⟩,⟨(R u104 Z2491 104),(R Z5960 u68 68),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3274 63),(R Z6655 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4440,(R Z7633 u92 92),(R u79 Z645 79)⟩,⟨Z1789,Z5168,Z1789,Z1789⟩,⟨Z2664,Z6087,Z2664,Z2664⟩,⟨Z3539,(R Z6782 u68 68),Z3539,Z3539⟩⟩,⟨⟨Z758,Z4690,(R Z7761 u44 44),Z758⟩,⟨(R u102 Z1975 102),(R Z5505 u87 87),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3721,Z6899,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z6983,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4736 u72 72) u87 87),Z7837,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2087 42),(R Z5614 u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3024 63),Z6262,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3990 u72 72) u87 87),Z7142,(R u65 Z239 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z4900 u72 72),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2339,Z5767,Z2339,Z2339⟩,⟨(R u122 Z3210 122),(R Z6550 u44 44),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z507 u106 106),Z4186,(R Z7290 u82 82),(R Z507 u106 106)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5048 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2531 113),(R Z6006 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z6691,Z3372,Z3372⟩⟩,⟨⟨Z693,(R Z4503 u120 120),(R (R Z7678 u44 44) u92 92),Z693⟩,⟨(R u104 Z1845 104),(R Z5438 u87 87),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2727 113),Z6132,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R (R (R Z6824 u44 44) u68 68) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7024,(R u1 Z40 1)⟩,⟨(R u84 Z953 84),(R Z4758 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u42 Z2154 42),Z5652,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3071,Z6326,Z3071,Z3071⟩⟩,⟨⟨Z300,(R Z4036 u72 72),(R Z7177 u82 82),Z300⟩,⟨Z1367,(R Z4958 u87 87),Z1367,Z1367⟩,⟨(R u42 Z2367 42),Z5827,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3242 63),Z6578,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z562,(R Z4331 u87 87),(R (R Z7429 u44 44) u92 92),Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5099 u87 87) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z6032,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,(R Z6728 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z723,(R (R Z4542 u96 96) u120 120),Z7703,Z723⟩,⟨(R Z1894 u38 38),(R (R Z5459 u87 87) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6158,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3642,(R Z6844 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7070 u92 92),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4812 u72 72) u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2237,(R Z5699 u120 120),Z2237,Z2237⟩,⟨Z3124,Z6439,Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4084,(R (R (R Z7233 u44 44) u82 82) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,Z4990,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6611 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4362 u87 87),Z7584,(R (R Z616 u68 68) u92 92)⟩,⟨Z1712,(R Z5138 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6066,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z6754 u68 68) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z4634,Z7738,(R u79 Z745 79)⟩,⟨(R u102 Z1957 102),(R Z5487 u87 87),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6195 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3683,(R (R Z6875 u44 44) u68 68),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3926,Z7120,(R Z165 u20 20)⟩,⟨Z1247,(R (R Z4855 u72 72) u96 96),Z1247,Z1247⟩,⟨(R Z2291 u106 106),(R Z5731 u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3165 127),Z6495,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4148 u96 96),(R Z7253 u82 82),(R u65 Z449 65)⟩,⟨Z1492,Z5016,Z1492,Z1492⟩,⟨Z2503,(R Z5966 u68 68),Z2503,Z2503⟩,⟨(R (R Z3316 u96 96) u120 120),Z6660,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4458 u120 120),(R Z7641 u92 92),(R u79 Z656 79)⟩,⟨Z1800,Z5179,Z1800,Z1800⟩,⟨(R Z2672 u20 20),Z6092,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3553,(R (R Z6788 u44 44) u68 68),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z4698 u120 120),(R Z7771 u44 44),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R Z5587 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6220 u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3735,(R Z6907 u82 82),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R Z6914 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R Z4710 u120 120),Z7784,(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R Z5598 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),(R Z6227 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3954,Z7128,(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),(R Z4864 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R Z5745 u96 96),Z2303,Z2303⟩,⟨Z3186,Z6524,Z3186,Z3186⟩⟩,⟨⟨(R u42 Z466 42),Z4166,(R Z7261 u82 82),(R u42 Z466 42)⟩,⟨Z1497,Z5030,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,Z6667,Z3321,Z3321⟩⟩,⟨⟨Z669,(R Z4472 u96 96),(R Z7649 u92 92),Z669⟩,⟨Z1814,(R Z5187 u120 120),Z1814,Z1814⟩,⟨Z2687,(R Z6104 u82 82),Z2687,Z2687⟩,⟨Z3572,(R Z6808 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,Z6992,(R u65 Z27 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4743 u72 72),Z7849,(R (R Z887 u20 20) u22 22)⟩,⟨Z2109,(R Z5629 u120 120),Z2109,Z2109⟩,⟨(R u63 Z3036 63),(R Z6276 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4002 u72 72),Z7150,(R Z268 u22 22)⟩,⟨Z1345,Z4911,Z1345,Z1345⟩,⟨Z2347,(R Z5780 u120 120),Z2347,Z2347⟩,⟨(R u122 Z3221 122),Z6556,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4320 u87 87),Z7343,(R u15 Z525 15)⟩,⟨Z1536,(R Z5054 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6014 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z6703,Z3393,Z3393⟩⟩,⟨⟨Z702,(R Z4513 u96 96),Z7689,Z702⟩,⟨Z1852,(R (R Z5443 u87 87) u96 96),Z1852,Z1852⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z6830 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7032,(R u1 Z45 1)⟩,⟨Z1037,(R Z4767 u72 72),Z1037,Z1037⟩,⟨Z2189,(R (R Z5660 u96 96) u120 120),Z2189,Z2189⟩,⟨(R (R Z3095 u44 44) u58 58),Z6338,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4048 u72 72),(R Z7194 u82 82),(R u15 Z314 15)⟩,⟨(R Z1390 u92 92),(R Z4964 u87 87),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2382 102),Z5833,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z6586,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4346 u87 87),Z7449,Z579⟩,⟨(R Z1630 u24 24),Z5117,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6039,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3462,(R Z6738 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z731 15),(R Z4552 u96 96),Z7721,(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),(R Z5465 u87 87),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2797 86),Z6164,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3652,(R (R Z6851 u44 44) u68 68),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,Z7105,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4834 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2274,(R Z5709 u96 96),Z2274,Z2274⟩,⟨(R u63 Z3137 63),(R Z6458 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4108,(R Z7239 u82 82),(R u1 Z415 1)⟩,⟨Z1456,Z5000,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5915,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z6618,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4367 u87 87),Z7594,(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R Z5146 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),Z6078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R Z6760 u68 68) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),Z4648,Z7745,(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5498 u87 87),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6202 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3704,(R Z6884 u82 82),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z6972 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),Z4718,Z7791,(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5604 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u122 Z3002 122),(R Z6246 u92 92),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z221 65),Z3971,Z7133,(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),(R Z4878 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,(R (R Z5750 u96 96) u120 120),Z2317,Z2317⟩,⟨(R Z3199 u58 58),Z6536,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z486,Z4173,(R Z7279 u82 82),Z486⟩,⟨Z1504,Z5034,Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z5992 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6676 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z679,Z4492,(R Z7656 u92 92),Z679⟩,⟨Z1821,(R Z5191 u120 120),Z1821,Z1821⟩,⟨(R Z2694 u120 120),Z6112,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3582,(R Z6815 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,Z6997,(R u65 Z32 65)⟩,⟨Z934,(R (R Z4748 u72 72) u120 120),Z934,Z934⟩,⟨(R Z2131 u106 106),(R Z5640 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6286,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4012 u72 72),Z7161,(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R Z4918 u120 120),Z1355,Z1355⟩,⟨Z2352,Z5784,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6561,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4324 u87 87),(R Z7357 u44 44),(R u79 Z544 79)⟩,⟨(R u86 Z1546 86),(R Z5090 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,(R Z6019 u68 68),Z2541,Z2541⟩,⟨Z3399,(R (R Z6719 u68 68) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z714,(R Z4524 u96 96),Z7694,Z714⟩,⟨(R u104 Z1861 104),(R Z5450 u87 87),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2750,Z6148,Z2750,Z2750⟩,⟨Z3619,(R Z6835 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3862,(R Z7042 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1046 u22 22),(R (R Z4803 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R Z5669 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u122 Z3100 122),Z6414,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4072,(R Z7217 u82 82),(R u79 Z341 79)⟩,⟨Z1401,Z4981,Z1401,Z1401⟩,⟨(R u102 Z2389 102),Z5856,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),Z6591,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4353 u87 87),(R Z7463 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5124 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6051,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R (R Z6743 u44 44) u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),Z4574,Z7727,(R u15 Z735 15)⟩,⟨Z1911,(R Z5471 u87 87),Z1911,Z1911⟩,⟨(R u63 Z2811 63),(R Z6182 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3661,(R Z6859 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z150,Z3886,(R Z7110 u92 92),Z150⟩,⟨Z1145,(R (R Z4838 u72 72) u96 96),Z1145,Z1145⟩,⟨Z2278,(R (R Z5714 u96 96) u120 120),Z2278,Z2278⟩,⟨(R u127 Z3151 127),(R (R Z6473 u44 44) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4130 u87 87),(R Z7244 u82 82),(R u1 Z426 1)⟩,⟨Z1468,(R Z5007 u96 96),Z1468,Z1468⟩,⟨(R Z2477 u44 44),(R Z5956 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),Z6623,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4426 u96 96),Z7602,(R u15 Z632 15)⟩,⟨Z1786,Z5155,Z1786,Z1786⟩,⟨Z2655,(R Z6083 u44 44),Z2655,Z2655⟩,⟨Z3525,(R Z6773 u68 68),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z754 79),Z4680,Z7757,(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),(R Z5502 u87 87),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2927 49),(R Z6211 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3716,Z6892,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z6979 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4728 u120 120),Z7815,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6256,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u72 72),Z7139,(R u65 Z232 65)⟩,⟨Z1287,(R Z4894 u72 72),Z1287,Z1287⟩,⟨Z2327,Z5763,Z2327,Z2327⟩,⟨(R Z3203 u58 58),Z6546,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4180 u120 120),(R (R Z7285 u44 44) u82 82),(R u90 Z497 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5044 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),(R Z5998 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R Z6683 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z690,Z4500,(R Z7665 u92 92),Z690⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5433 u87 87),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6129,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R (R Z6820 u68 68) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,Z7005,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4755 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2141 42),Z5648,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),Z6311,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4030 u72 72),Z7167,(R u102 Z291 102)⟩,⟨Z1363,(R Z4954 u87 87),Z1363,Z1363⟩,⟨(R u42 Z2360 42),Z5788,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3238 63),Z6570,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4328 u87 87) u96 96),(R Z7424 u92 92),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5096 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6024 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z6725 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z720,(R Z4536 u96 96),(R Z7700 u44 44),Z720⟩,⟨Z1886,(R (R Z5454 u87 87) u96 96),Z1886,Z1886⟩,⟨(R Z2774 u38 38),Z6154,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,(R Z6840 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R Z7048 u44 44) u82 82),(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),(R (R Z4809 u72 72) u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2224,Z5683,Z2224,Z2224⟩,⟨(R u122 Z3111 122),(R Z6431 u44 44),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z364,(R Z4078 u96 96),(R (R Z7228 u82 82) u92 92),Z364⟩,⟨(R (R Z1416 u20 20) u26 26),Z4987,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6607,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4358 u87 87) u120 120),(R Z7479 u44 44),(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6062,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R (R Z6749 u68 68) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),Z4588,Z7735,(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5484 u87 87),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6190 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R Z6870 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z3903,(R Z7116 u92 92),Z159⟩,⟨(R Z1154 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2288,(R Z5728 u96 96),Z2288,Z2288⟩,⟨(R u127 Z3162 127),(R Z6486 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R Z7249 u82 82),(R u65 Z441 65)⟩,⟨Z1479,(R Z5011 u96 96),Z1479,Z1479⟩,⟨(R u104 Z2495 104),(R (R Z5962 u68 68) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3291 127),(R Z6656 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R Z7634 u92 92),(R u79 Z646 79)⟩,⟨Z1791,Z5170,Z1791,Z1791⟩,⟨(R Z2669 u20 20),Z6088,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,(R Z6783 u68 68),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),Z4692,Z7763,(R u15 Z759 15)⟩,⟨Z1977,(R (R Z5506 u87 87) u120 120),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z6216 u44 44) u82 82),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3722,(R Z6901 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z6987 u44 44),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4738 u72 72),Z7840,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2089 42),Z5615,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3025 63),Z6263,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,(R (R Z3991 u72 72) u87 87),Z7143,Z244⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4906 u87 87),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2342,Z5775,Z2342,Z2342⟩,⟨(R u122 Z3214 122),(R Z6551 u44 44),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z512,Z4188,Z7296,Z512⟩,⟨(R u90 Z1532 90),Z5050,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2532 113),(R Z6007 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z6692,Z3375,Z3375⟩⟩,⟨⟨Z694,(R Z4504 u120 120),(R (R Z7679 u44 44) u92 92),Z694⟩,⟨Z1846,(R Z5439 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2731 113),Z6134,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3598,(R (R Z6825 u68 68) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7027 u44 44),(R u1 Z41 1)⟩,⟨(R Z969 u87 87),(R Z4763 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z5653 u96 96),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨Z3080,(R Z6330 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4038 u72 72) u120 120),(R (R Z7183 u44 44) u82 82),(R u15 Z302 15)⟩,⟨Z1381,(R Z4960 u87 87),Z1381,Z1381⟩,⟨(R Z2372 u38 38),Z5828,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),Z6579,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z565,(R Z4332 u87 87),Z7442,Z565⟩,⟨Z1618,(R Z5100 u87 87),Z1618,Z1618⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6034 u82 82),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3455,(R Z6729 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4544 u96 96) u120 120),Z7708,(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),(R (R Z5460 u87 87) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6159,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3644,(R Z6845 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,Z7072,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R u63 Z3125 63),Z6442,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4092,(R (R Z7234 u82 82) u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,(R Z4991 u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5870 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6612 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4363 u87 87),Z7586,(R (R Z617 u68 68) u92 92)⟩,⟨(R u42 Z1726 42),(R Z5140 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R (R Z6755 u68 68) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),Z4636,Z7739,(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),(R Z5494 u87 87),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2860,(R Z6196 u82 82),Z2860,Z2860⟩,⟨Z3684,(R (R Z6876 u44 44) u68 68),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z3930 u96 96),(R Z7123 u44 44),(R Z167 u20 20)⟩,⟨Z1248,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1248,Z1248⟩,⟨(R Z2292 u106 106),(R Z5739 u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3166 127),Z6503,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4150,(R Z7254 u82 82),(R u65 Z450 65)⟩,⟨Z1493,Z5017,Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z5967 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R Z4460 u120 120),(R Z7643 u92 92),(R u79 Z657 79)⟩,⟨Z1808,Z5181,Z1808,Z1808⟩,⟨(R Z2673 u20 20),Z6094,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3555,(R Z6789 u68 68),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),(R Z4700 u120 120),Z7773,(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),Z5588,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),(R Z6222 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3738,(R Z6908 u82 82),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R Z6915 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4712 u120 120),(R Z7787 u44 44),(R u15 Z768 15)⟩,⟨Z2015,(R Z5600 u96 96),Z2015,Z2015⟩,⟨(R u122 Z2992 122),(R Z6228 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z211 1),Z3958,Z7129,(R u1 Z211 1)⟩,⟨Z1261,(R (R Z4865 u72 72) u120 120),Z1261,Z1261⟩,⟨Z2304,(R (R Z5747 u96 96) u120 120),Z2304,Z2304⟩,⟨Z3192,Z6527,Z3192,Z3192⟩⟩,⟨⟨(R u42 Z472 42),Z4168,(R Z7262 u82 82),(R u42 Z472 42)⟩,⟨Z1499,Z5031,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6668,Z3324,Z3324⟩⟩,⟨⟨Z671,Z4474,(R Z7650 u92 92),Z671⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z6106,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3575,(R Z6809 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,Z6993,(R u65 Z28 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4745 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2121,Z5630,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6278,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4004 u72 72),(R Z7158 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1349,Z4913,Z1349,Z1349⟩,⟨Z2348,Z5781,Z2348,Z2348⟩,⟨(R u122 Z3222 122),Z6558,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4321 u87 87),Z7345,(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5055 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2537 113),(R Z6015 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z6704,Z3394,Z3394⟩⟩,⟨⟨Z704,(R Z4515 u96 96),Z7691,Z704⟩,⟨(R u104 Z1855 104),(R Z5444 u87 87),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z6831 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7034,(R u65 Z66 65)⟩,⟨Z1038,(R (R Z4800 u72 72) u87 87),Z1038,Z1038⟩,⟨Z2209,(R Z5661 u96 96),Z2209,Z2209⟩,⟨(R Z3096 u44 44),(R Z6403 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4052,(R (R Z7197 u44 44) u82 82),(R u15 Z315 15)⟩,⟨(R Z1392 u92 92),(R Z4965 u87 87),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),Z5834,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),Z6587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z582,(R Z4348 u87 87),Z7450,Z582⟩,⟨(R Z1631 u24 24),Z5119,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6040,Z2594,Z2594⟩,⟨Z3463,(R Z6739 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),Z4560,(R Z7723 u44 44),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),(R Z5468 u87 87),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6170 u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3654,(R Z6852 u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3883,(R Z7107 u92 92),(R Z139 u68 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4835 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2275,(R Z5711 u96 96),Z2275,Z2275⟩,⟨(R u63 Z3138 63),(R Z6460 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4112 u120 120),(R Z7240 u82 82),(R u1 Z420 1)⟩,⟨Z1464,Z5001,Z1464,Z1464⟩,⟨Z2454,(R Z5935 u44 44),Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z6619,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4368 u87 87),Z7595,(R u15 Z622 15)⟩,⟨Z1765,Z5149,Z1765,Z1765⟩,⟨Z2647,Z6079,Z2647,Z2647⟩,⟨Z3519,(R (R Z6761 u68 68) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z751 79),Z4674,(R Z7754 u44 44),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5499 u87 87),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6203 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3708,(R Z6889 u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z6973 u92 92),(R u1 Z9 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4720,Z7792,(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2061 104),(R (R Z5605 u96 96) u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6250,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3973 u72 72),Z7134,(R u65 Z225 65)⟩,⟨(R u90 Z1267 90),(R Z4879 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,(R (R Z5751 u96 96) u120 120),Z2318,Z2318⟩,⟨(R Z3200 u58 58),Z6538,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u90 Z488 90),Z4174,(R Z7280 u82 82),(R u90 Z488 90)⟩,⟨Z1510,Z5035,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z5994 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6679 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z682,Z4494,(R Z7657 u92 92),Z682⟩,⟨Z1822,Z5192,Z1822,Z1822⟩,⟨Z2700,(R Z6124 u92 92),Z2700,Z2700⟩,⟨Z3585,(R Z6816 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z6998,(R u65 Z34 65)⟩,⟨Z935,(R Z4749 u72 72),Z935,Z935⟩,⟨(R Z2133 u106 106),Z5643,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6288,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4018 u72 72),(R Z7163 u44 44),(R u86 Z281 86)⟩,⟨Z1356,Z4919,Z1356,Z1356⟩,⟨(R u42 Z2354 42),Z5785,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3234 63),Z6562,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4325 u87 87) u96 96),(R Z7365 u44 44),(R u79 Z545 79)⟩,⟨Z1553,(R (R Z5091 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z6020 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z6720 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z715,(R Z4530 u96 96),Z7695,Z715⟩,⟨(R Z1868 u68 68),(R (R Z5451 u87 87) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2753,(R Z6150 u44 44),Z2753,Z2753⟩,⟨Z3620,(R Z6836 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7043 u82 82),Z88⟩,⟨(R Z1048 u22 22),(R (R Z4805 u72 72) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),Z5670,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3105,Z6418,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z344 79),Z4074,(R (R Z7222 u44 44) u82 82),(R u79 Z344 79)⟩,⟨Z1404,Z4983,Z1404,Z1404⟩,⟨Z2390,(R Z5860 u120 120),Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z6594,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4354 u87 87),Z7464,(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5125,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6054 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R Z6744 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z737 15),Z4576,Z7728,(R u15 Z737 15)⟩,⟨Z1923,(R Z5472 u87 87),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6184 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R Z6860 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z152,(R Z3894 u72 72),(R (R Z7113 u44 44) u92 92),Z152⟩,⟨(R Z1150 u24 24),(R Z4839 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2285,(R Z5715 u96 96),Z2285,Z2285⟩,⟨(R u127 Z3152 127),(R (R Z6474 u44 44) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u87 87),(R Z7245 u82 82),(R u65 Z434 65)⟩,⟨Z1470,(R Z5008 u96 96),Z1470,Z1470⟩,⟨(R Z2478 u40 40),(R Z5958 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),Z6624,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4428 u96 96),(R Z7623 u44 44),(R u15 Z633 15)⟩,⟨Z1787,Z5156,Z1787,Z1787⟩,⟨Z2658,(R Z6084 u44 44),Z2658,Z2658⟩,⟨Z3536,(R (R Z6774 u44 44) u68 68),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z755 79),(R Z4684 u120 120),(R Z7759 u44 44),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),(R (R Z5503 u87 87) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2929 49),(R Z6212 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3718,(R Z6896 u44 44),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z6980 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4732,(R Z7833 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2084 42),Z5612,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,Z6258,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R Z3978 u72 72),(R Z7140 u44 44),(R u65 Z237 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4897 u72 72),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2328,Z5764,Z2328,Z2328⟩,⟨(R u122 Z3208 122),Z6547,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u90 Z499 90),Z4182,(R Z7287 u82 82),(R u90 Z499 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5045,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R Z5999 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z6684 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z691,(R Z4501 u120 120),(R (R Z7673 u44 44) u92 92),Z691⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5435 u87 87),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2717 49),Z6130,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,(R (R Z6821 u68 68) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7006,(R u1 Z38 1)⟩,⟨(R u84 Z951 84),(R Z4756 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2143 42),Z5649,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3063 127),Z6318,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4032 u72 72),Z7168,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1364,(R (R Z4955 u87 87) u96 96),Z1364,Z1364⟩,⟨(R u42 Z2361 42),Z5823,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3239 63),Z6571,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4329 u87 87),(R Z7426 u92 92),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5097 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6030,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R (R Z6726 u44 44) u68 68),Z3437,Z3437⟩⟩,⟨⟨Z721,(R Z4538 u96 96),Z7701,Z721⟩,⟨(R Z1892 u38 38),(R (R Z5456 u87 87) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2775 u22 22),Z6155,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,(R Z6842 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7049 u82 82),(R u1 Z92 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2229,Z5686,Z2229,Z2229⟩,⟨Z3114,Z6434,Z3114,Z3114⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4079 u96 96),(R (R Z7229 u82 82) u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4988 u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5866 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6608,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4360 u87 87) u120 120),(R Z7567 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6063,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R Z7736 u44 44),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5485 u87 87) u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6191 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z6871 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3914 u87 87),Z7118,(R Z162 u20 20)⟩,⟨Z1155,(R (R Z4851 u72 72) u96 96),Z1155,Z1155⟩,⟨(R Z2289 u106 106),(R (R Z5729 u96 96) u120 120),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6488 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R Z7251 u82 82),(R u65 Z446 65)⟩,⟨Z1490,Z5013,Z1490,Z1490⟩,⟨(R u104 Z2497 104),(R (R Z5963 u68 68) u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3293 127),Z6658,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4452,(R (R Z7638 u44 44) u92 92),(R u79 Z647 79)⟩,⟨Z1796,Z5171,Z1796,Z1796⟩,⟨(R Z2670 u20 20),Z6090,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R Z6784 u68 68),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),Z4694,Z7766,(R u15 Z760 15)⟩,⟨Z1990,(R (R Z5507 u87 87) u120 120),Z1990,Z1990⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6218 u82 82),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3724,(R (R Z6905 u82 82) u92 92),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z6988,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4739 u72 72),(R Z7843 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2090 42),Z5616,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3030 63),Z6270,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z247,(R (R Z3992 u72 72) u87 87),(R Z7147 u44 44),Z247⟩,⟨Z1341,Z4908,Z1341,Z1341⟩,⟨Z2343,(R Z5776 u120 120),Z2343,Z2343⟩,⟨(R u122 Z3215 122),(R Z6552 u44 44),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4317 u87 87),Z7321,(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z5051 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2533 113),(R Z6008 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z6694,Z3378,Z3378⟩⟩,⟨⟨Z695,Z4506,(R (R Z7680 u44 44) u92 92),Z695⟩,⟨Z1847,(R (R Z5440 u87 87) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6135,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R (R Z6826 u68 68) u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R Z7028 u44 44),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4764 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5655 u96 96),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨Z3089,(R Z6331 u44 44),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4040 u72 72) u120 120),(R (R Z7190 u82 82) u92 92),(R u15 Z305 15)⟩,⟨Z1382,(R Z4961 u87 87),Z1382,Z1382⟩,⟨(R u102 Z2376 102),Z5830,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),Z6580,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,(R Z4337 u87 87),Z7444,Z567⟩,⟨(R Z1627 u24 24),(R Z5101 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6035 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R (R Z6731 u68 68) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R Z4546 u96 96),Z7709,(R u15 Z727 15)⟩,⟨Z1897,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1897,Z1897⟩,⟨(R (R Z2779 u22 22) u38 38),Z6160,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3645,(R Z6846 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,Z7074,(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),(R Z4828 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2240,Z5704,Z2240,Z2240⟩,⟨(R u63 Z3127 63),Z6444,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4098,(R (R Z7235 u82 82) u92 92),Z406⟩,⟨Z1453,Z4992,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z6614,Z3264,Z3264⟩⟩,⟨⟨Z618,(R Z4364 u87 87),Z7588,Z618⟩,⟨(R u42 Z1727 42),(R Z5142 u96 96),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2633 113),Z6068,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R (R Z6756 u68 68) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z747 79),(R Z4638 u120 120),Z7742,(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),(R Z5495 u87 87),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2870,(R Z6198 u82 82),Z2870,Z2870⟩,⟨Z3686,(R Z6878 u68 68),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,(R Z3931 u96 96),Z7124,Z194⟩,⟨(R Z1256 u26 26),(R (R Z4857 u72 72) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2294 u106 106),(R (R Z5740 u96 96) u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3175,(R Z6514 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R Z7255 u82 82),(R u65 Z452 65)⟩,⟨Z1494,(R Z5018 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R Z5968 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z6663,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),Z4464,(R Z7646 u92 92),(R u79 Z658 79)⟩,⟨Z1809,Z5183,Z1809,Z1809⟩,⟨Z2681,Z6095,Z2681,Z2681⟩,⟨Z3557,(R Z6790 u68 68),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),Z4704,Z7774,(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),Z5592,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),(R Z6223 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3739,(R Z6909 u82 82),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,Z6944,(R u1 Z6 1)⟩,⟨(R u79 Z785 79),Z4714,(R Z7788 u44 44),(R u79 Z785 79)⟩,⟨Z2029,(R Z5602 u96 96),Z2029,Z2029⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6234,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u1 Z212 1),Z3959,Z7131,(R u1 Z212 1)⟩,⟨(R u90 Z1262 90),(R Z4866 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,(R Z5748 u96 96),Z2313,Z2313⟩,⟨Z3197,Z6534,Z3197,Z3197⟩⟩,⟨⟨(R u42 Z474 42),Z4170,(R (R Z7267 u44 44) u82 82),(R u42 Z474 42)⟩,⟨Z1500,Z5032,Z1500,Z1500⟩,⟨(R u49 Z2521 49),(R Z5990 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,(R Z6674 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4476,(R Z7654 u92 92),Z676⟩,⟨Z1817,Z5189,Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z6108,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3579,(R (R Z6813 u44 44) u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z6995,(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4746 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2122,Z5631,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6280,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4006 u72 72) u96 96),Z7159,(R (R Z271 u22 22) u38 38)⟩,⟨Z1350,Z4916,Z1350,Z1350⟩,⟨(R u42 Z2349 42),Z5782,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3227,Z6559,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z539 79),(R Z4322 u87 87),Z7349,(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5056,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2538 113),(R Z6016 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z6713 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z4516 u96 96),(R Z7692 u44 44),Z708⟩,⟨(R u104 Z1856 104),(R Z5446 u87 87),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6146,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z6833 u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7037 u82 82),(R u65 Z68 65)⟩,⟨(R Z1044 u22 22),(R (R Z4801 u72 72) u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2210 u44 44),Z5667,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6410,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4062 u87 87),(R Z7200 u82 82),(R u15 Z317 15)⟩,⟨Z1393,Z4979,Z1393,Z1393⟩,⟨Z2384,Z5853,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6588,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,(R Z4350 u87 87),Z7451,Z586⟩,⟨Z1659,Z5121,Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6042,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,(R Z6740 u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z733 15),Z4568,(R Z7724 u44 44),(R u15 Z733 15)⟩,⟨(R u102 Z1906 102),(R Z5469 u87 87),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6172 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3656,(R Z6854 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z146,Z3884,(R Z7108 u92 92),Z146⟩,⟨Z1141,(R Z4836 u72 72),Z1141,Z1141⟩,⟨Z2276,(R Z5712 u96 96),Z2276,Z2276⟩,⟨(R u63 Z3139 63),(R Z6462 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4116,(R Z7242 u82 82),(R u1 Z423 1)⟩,⟨Z1465,(R Z5002 u96 96),Z1465,Z1465⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5954 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z6620,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4422,Z7599,(R u15 Z630 15)⟩,⟨Z1770,Z5153,Z1770,Z1770⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3521,(R (R Z6762 u68 68) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z752 79),Z4676,Z7755,(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5500 u87 87) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2912,(R Z6204 u82 82),Z2912,Z2912⟩,⟨Z3710,Z6890,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R (R Z6977 u44 44) u92 92),(R u1 Z11 1)⟩,⟨Z811,(R Z4724 u120 120),Z7794,Z811⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5606 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6254,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3974 u72 72),Z7135,(R u65 Z226 65)⟩,⟨(R u90 Z1268 90),(R (R Z4880 u72 72) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,(R Z5752 u96 96),Z2319,Z2319⟩,⟨Z3201,Z6539,Z3201,Z3201⟩⟩,⟨⟨(R u90 Z491 90),Z4176,(R (R Z7283 u44 44) u82 82),(R u90 Z491 90)⟩,⟨Z1516,Z5042,Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z5995 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6680 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z688,Z4496,(R Z7661 u92 92),Z688⟩,⟨Z1828,(R Z5431 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2705 49),Z6127,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3587,(R (R Z6818 u68 68) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z35,Z3817,Z6999,Z35⟩,⟨(R Z938 u20 20),(R Z4750 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2134 u106 106),Z5645,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6298,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4020 u72 72),(R Z7164 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1357,Z4920,Z1357,Z1357⟩,⟨(R u42 Z2355 42),(R Z5786 u120 120),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3235 63),Z6563,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4326 u87 87) u96 96),Z7412,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5092 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6022 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z6721 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z718,(R Z4532 u96 96),Z7697,Z718⟩,⟨Z1871,(R Z5452 u87 87),Z1871,Z1871⟩,⟨Z2755,(R Z6151 u44 44),Z2755,Z2755⟩,⟨Z3632,(R Z6837 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z7044 u82 82),(R u1 Z89 1)⟩,⟨(R u86 Z1057 86),(R (R Z4807 u72 72) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2217,Z5671,Z2217,Z2217⟩,⟨(R u122 Z3108 122),Z6419,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4076,(R Z7223 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1413,Z4985,Z1413,Z1413⟩,⟨(R u102 Z2394 102),(R Z5863 u120 120),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z6595,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z595,(R Z4355 u87 87),Z7465,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6056 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R Z6745 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),(R Z4580 u120 120),Z7730,(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5482 u87 87),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6186 u82 82) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z6861 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z154,(R Z3895 u72 72),(R Z7114 u92 92),Z154⟩,⟨(R Z1151 u24 24),(R Z4847 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2286,(R Z5716 u96 96),Z2286,Z2286⟩,⟨(R u127 Z3153 127),(R (R Z6475 u44 44) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R Z7246 u82 82),(R u65 Z437 65)⟩,⟨Z1471,(R (R Z5009 u96 96) u120 120),Z1471,Z1471⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5959 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),(R Z6654 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4432,(R Z7625 u44 44),(R u15 Z634 15)⟩,⟨Z1788,Z5166,Z1788,Z1788⟩,⟨Z2659,Z6086,Z2659,Z2659⟩,⟨Z3538,(R (R Z6781 u68 68) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z757 79),Z4688,(R Z7760 u44 44),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),(R Z5504 u87 87),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2930 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3719,Z6898,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z6982,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u72 72),(R Z7835 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2086 42),Z5613,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3023 63),Z6260,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3980 u72 72),Z7141,(R u65 Z238 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4899 u72 72),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2338,(R Z5765 u120 120),Z2338,Z2338⟩,⟨(R u122 Z3209 122),Z6548,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4184,(R Z7288 u82 82),(R u90 Z502 90)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5047,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6000 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6690,Z3359,Z3359⟩⟩,⟨⟨Z692,(R Z4502 u120 120),(R Z7676 u92 92),Z692⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5437 u87 87),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z6823 u68 68) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,Z7007,(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R Z4757 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2145 42),(R Z5650 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3068,Z6319,Z3068,Z3068⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4034 u72 72),Z7170,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1366,(R Z4956 u87 87),Z1366,Z1366⟩,⟨Z2364,Z5824,Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6572,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4330 u87 87),(R Z7428 u92 92),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5098 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z6727 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z722,(R Z4540 u96 96),Z7702,Z722⟩,⟨(R Z1893 u38 38),(R (R Z5458 u87 87) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6156,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3641,(R (R Z6843 u44 44) u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R Z7050 u82 82),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2236,Z5698,Z2236,Z2236⟩,⟨(R Z3122 u92 92),Z6436,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4080 u96 96),(R (R Z7232 u82 82) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4989,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5868,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6610 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4361 u87 87),(R Z7568 u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6064,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R (R Z6753 u68 68) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z4632,Z7737,(R u79 Z744 79)⟩,⟨(R u102 Z1955 102),(R Z5486 u87 87),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),(R Z6194 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R (R Z6874 u44 44) u68 68),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3915 u87 87),Z7119,(R Z164 u20 20)⟩,⟨Z1235,(R (R Z4853 u72 72) u96 96),Z1235,Z1235⟩,⟨(R Z2290 u106 106),(R Z5730 u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3164 127),Z6494,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4146 u96 96),(R (R Z7252 u44 44) u82 82),(R u65 Z447 65)⟩,⟨Z1491,Z5015,Z1491,Z1491⟩,⟨(R u104 Z2498 104),(R (R Z5964 u68 68) u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3296 127),Z6659,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4456,(R Z7639 u92 92),(R u79 Z648 79)⟩,⟨Z1799,Z5178,Z1799,Z1799⟩,⟨(R Z2671 u20 20),Z6091,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,(R Z6785 u68 68),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),Z4696,Z7770,(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R Z5508 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6219 u82 82),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3733,(R Z6906 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z6989,(R u65 Z24 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4740 u72 72) u96 96),(R Z7844 u44 44),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2099,Z5626,Z2099,Z2099⟩,⟨(R u63 Z3031 63),Z6272,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z249,(R Z3998 u72 72),Z7148,Z249⟩,⟨Z1343,Z4909,Z1343,Z1343⟩,⟨Z2344,Z5778,Z2344,Z2344⟩,⟨(R u122 Z3216 122),Z6554,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4318 u87 87),(R Z7332 u92 92),(R u15 Z519 15)⟩,⟨(R u86 Z1534 86),Z5052,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),(R (R Z6011 u44 44) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6695,Z3380,Z3380⟩⟩,⟨⟨Z696,Z4508,(R Z7682 u92 92),Z696⟩,⟨(R u104 Z1849 104),(R Z5441 u87 87),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2733 113),Z6136,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R (R Z6827 u68 68) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7029 u44 44),(R u1 Z43 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R Z4765 u72 72) u120 120),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R Z5658 u96 96),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨(R (R Z3092 u44 44) u58 58),Z6334,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4044 u72 72),(R Z7191 u82 82),(R u15 Z308 15)⟩,⟨(R Z1388 u92 92),(R Z4962 u87 87),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2377,Z5831,Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z6583 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,(R Z4339 u87 87),Z7445,Z573⟩,⟨(R Z1628 u24 24),Z5115,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6036 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3458,(R (R Z6736 u68 68) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R Z4548 u96 96),Z7719,(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),(R (R Z5462 u87 87) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2788 86),Z6162,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3649,(R Z6848 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,Z7078,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4830 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2241,(R Z5706 u120 120),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6454 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,(R (R Z7236 u82 82) u92 92),(R u1 Z408 1)⟩,⟨Z1454,Z4997,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5882,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z6615,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4365 u87 87),(R Z7592 u44 44),(R u15 Z619 15)⟩,⟨(R Z1735 u38 38),(R Z5144 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2634 113),Z6070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R (R Z6758 u68 68) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),(R Z4640 u120 120),(R Z7743 u44 44),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5496 u87 87) u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6199 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3688,(R Z6879 u68 68),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3934,Z7125,(R u1 Z199 1)⟩,⟨(R Z1257 u26 26),(R (R Z4858 u72 72) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,(R Z5743 u96 96),Z2295,Z2295⟩,⟨Z3177,(R Z6515 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4158,(R Z7259 u82 82),Z459⟩,⟨Z1495,Z5019,Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z5978 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z659 79),Z4466,(R (R Z7647 u44 44) u92 92),(R u79 Z659 79)⟩,⟨Z1812,(R Z5184 u120 120),Z1812,Z1812⟩,⟨(R u84 Z2682 84),(R Z6102 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3559,(R Z6791 u68 68),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),Z4706,(R Z7782 u44 44),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),Z5596,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),(R Z6224 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3741,(R (R Z6912 u44 44) u82 82),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35808 ok35808)
