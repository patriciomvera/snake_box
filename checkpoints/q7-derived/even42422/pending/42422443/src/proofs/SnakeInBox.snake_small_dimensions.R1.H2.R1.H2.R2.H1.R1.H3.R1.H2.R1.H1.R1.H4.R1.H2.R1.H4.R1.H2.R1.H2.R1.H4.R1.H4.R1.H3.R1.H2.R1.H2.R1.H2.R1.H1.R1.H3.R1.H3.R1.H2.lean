import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s23143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393398) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 8265096221399022469198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725718556701) (lf 950292) (lf 68725718556701) (lf 68725718556701)) (lf 17249050849)) (node (node (lf 2885902347) (lf 774698303697911824) (lf 2885902347) (lf 2885902347)) (node (lf 1417373) (lf 122608700391444) (lf 1417373) (lf 1417373)) (node (lf 16040927463) (lf 909820591002435626) (lf 16040927463) (lf 16040927463)) (lf 3506479)) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (node (lf 15839346884) (lf 15839256684) (lf 15839346884) (lf 15839346884)) (node (lf 7449960527) (lf 1044942873474957380) (lf 7449960527) (lf 7449960527)) (lf 3244381)) (node (node (lf 221199) (lf 16107044918) (lf 221199) (lf 221199)) (node (lf 118761551708356) (lf 108860778528776) (lf 118761551708356) (lf 118761551708356)) (lf 8389615723) (lf 734172510832263184))) (node (node (node (lf 1335435) (lf 116553870237760) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 1080987063925211232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332555800657) (lf 13153894436) (lf 53332555800657) (lf 53332555800657)) (lf 3178765)) (node (node (lf 9887652990688889487364) (lf 774698308798349328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 565315) (lf 516132) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 950322) (lf 16175145189) (lf 16175145189)) (lf 3473729)) (node (node (lf 5838675991) (lf 8265096193911231774748) (lf 5838675991) (lf 5838675991)) (node (lf 1071978770998018190) (lf 1044942872669577284) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856913489) (lf 3309923)) (node (node (lf 1826959) (lf 8265096210403906191418) (lf 1826959) (lf 1826959)) (node (lf 135804116164807) (lf 76971182817292) (lf 135804116164807) (lf 135804116164807)) (lf 9298289549712696230074) (lf 286744))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1062954524547579912) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876163) (lf 111058459639844) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 5301739535) (lf 9298140877041540218896) (lf 5301739535) (lf 5301739535)) (node (lf 15369543813) (lf 14966226980) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 13288505414) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 6107127827) (lf 123156845821996) (lf 6107127827) (lf 6107127827)) (node (lf 120410953392339) (lf 12818743376) (lf 120410953392339) (lf 120410953392339)) (lf 7986896947) (lf 3375473)) (node (node (lf 1335331) (lf 123153356161088) (lf 1335331) (lf 1335331)) (node (lf 66526963769369) (lf 108861046964236) (lf 66526963769369) (lf 66526963769369)) (lf 1007735) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 1008922877850550356) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 945832893937762316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258149) (lf 129753513033766) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 44531361898505) (lf 14362001432) (lf 44531361898505) (lf 44531361898505)) (node (lf 12175328519692063694914) (lf 14966898758) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 14093811794) (lf 16175177963) (lf 16175177963)) (lf 3195219)) (node (node (lf 15944730714125) (lf 113261375242286) (lf 15944730714125) (lf 15944730714125)) (node (lf 64327672045651) (lf 630578715964833800) (lf 64327672045651) (lf 64327672045651)) (lf 8121147447) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 119861129461846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 138003407855819) (lf 107756703219732) (lf 138003407855819) (lf 138003407855819)) (lf 2023615) (lf 981879287706239020)))) (node (node (node (node (lf 155655) (lf 102265520652346) (lf 155655) (lf 155655)) (node (lf 102816082649227) (lf 8265105231896812109908) (lf 102816082649227) (lf 102816082649227)) (node (lf 12839492372788973043740) (lf 972892974139195412) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3187075)) (node (node (lf 11476770955) (lf 79172890460176) (lf 11476770955) (lf 11476770955)) (node (lf 138550948757660) (lf 12818448404) (lf 138550948757660) (lf 138550948757660)) (node (lf 16040911047) (lf 93466273644586) (lf 16040911047) (lf 16040911047)) (lf 3309875)) (node (node (lf 14161240211) (lf 1080949679992602652) (lf 14161240211) (lf 14161240211)) (node (lf 129755929673868) (lf 950367) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194347) (lf 945864781184254022) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 1319067) (lf 1008926169741606966) (lf 1319067) (lf 1319067)) (node (lf 14497259716) (lf 118756383326216) (lf 14497259716) (lf 14497259716)) (lf 8255332411) (lf 89619861864464))) (node (node (node (lf 1089541) (lf 131952334995520) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 122609103093823) (lf 11611234445) (lf 11611234445)) (node (lf 140752589668568) (lf 14093533220) (lf 140752589668568) (lf 140752589668568)) (lf 3293453)) (node (node (lf 9731940491) (lf 1008885487811166224) (lf 9731940491) (lf 9731940491)) (node (lf 1614019) (lf 14965686308) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 118760409858116) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 62127843434513) (lf 909835982755938374) (lf 62127843434513) (lf 62127843434513)) (lf 13577380161132323209296) (lf 3228009)) (node (node (lf 2214830097) (lf 14630469696) (lf 2214830097) (lf 2214830097)) (node (lf 9076798002144061472918) (lf 76971182948364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732019293) (lf 116561319460888))) (node (node (node (lf 1006706695) (lf 1597560) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 765688908842614796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892547) (lf 7785283620) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 5301723143) (lf 1008892084880637976) (lf 5301723143) (lf 5301723143)) (node (lf 12027736546106338197510) (lf 11409285162) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 127556905664586) (lf 68727060930667) (lf 68727060930667)) (lf 3293515)) (node (node (lf 85232590957988797898440714) (lf 7822347323339725979692) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410819158163) (lf 1062964968028889170) (lf 120410819158163) (lf 120410819158163)) (lf 16846315731) (lf 3506545)) (node (node (lf 417827) (lf 117661569302606) (lf 417827) (lf 417827)) (node (lf 123159866687700) (lf 118756651761676) (lf 123159866687700) (lf 123159866687700)) (lf 909407) (lf 1008895937198424092))) (node (node (node (lf 1122313) (lf 981902379597906006) (lf 1122313) (lf 1122313)) (node (lf 67623924883483) (lf 76972190040076) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564549) (lf 107763548586026) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 10035389081661512728584) (lf 983064) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 99740291233317385788735498) (lf 1564752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 14496464984) (lf 16175177957) (lf 16175177957)) (lf 3359063)) (node (node (lf 10478164982626875818004) (lf 11677925422) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 64327135158293) (lf 9126969352) (lf 64327135158293) (lf 64327135158293)) (lf 7986667575) (lf 3416479)) (node (node (lf 1035923583015338118) (lf 138552827412566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1126021967331868826) (lf 11408850964) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105473) (lf 94568939716652)))) (node (node (node (node (lf 1138821) (lf 981886984287633466) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 8855446078252865290324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778331) (lf 91262820859940) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 13624500363) (lf 8043483056850111528976) (lf 13624500363) (lf 13624500363)) (node (lf 516143) (lf 118753631862804) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 13153894450) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 10182728842672787832836) (lf 123155772080156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100949364644900102929465358) (lf 122610042732594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 118753430536272) (lf 16040943823) (lf 16040943823)) (lf 3473761)) (node (node (lf 1826977) (lf 1080966172667019322) (lf 1826977) (lf 1826977)) (node (lf 65426781003847) (lf 9127755784) (lf 65426781003847) (lf 65426781003847)) (lf 16980599019) (lf 954870333050617872))) (node (node (node (lf 4630585349) (lf 13825761358) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 9127583752) (lf 129753983303820) (lf 129753983303820)) (node (lf 876645) (lf 15838576676) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 10537279629) (lf 119856431841296) (lf 10537279629) (lf 10537279629)) (node (lf 1613893) (lf 12818448420) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 13154287684) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 10330573015638421454868) (lf 11543167020) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1513271052884099088) (lf 972888576562495562) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 140753663541484) (lf 3178861)) (node (node (lf 4362346521) (lf 16912449600) (lf 4362346521) (lf 4362346521)) (node (lf 66526426882133) (lf 6272640659568023879692) (lf 66526426882133) (lf 66526426882133)) (lf 14020102025499227619420) (lf 123158389325848))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (node (lf 32439284424723) (lf 14966423564) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925283) (lf 129750157590564) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 11745239183) (lf 94566053412888) (lf 11745239183) (lf 11745239183)) (node (lf 1035945575865442498) (lf 1062972119015325738) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930605) (lf 14496235600) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)) (node (node (lf 14698127515) (lf 8265123224305089069100) (lf 14698127515) (lf 14698127515)) (node (lf 8929206034056162730178) (lf 1044953867785855064) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 68727597867093) (lf 3309941)) (node (node (lf 1315106069726666786) (lf 13825409102) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1794139) (lf 9396191244) (lf 1794139) (lf 1794139)) (lf 2105583) (lf 94568939175980))) (node (node (node (lf 1188963496369373188) (lf 1135026963804553306) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16845856939) (lf 6375637012) (lf 16845856939) (lf 16845856939)) (node (lf 15638241477) (lf 115460130095146) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 720655664502898824) (lf 131949449314328) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15772377291) (lf 14093639762) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 129757942218856) (lf 16175177901) (lf 16175177901)) (lf 3178841)) (node (node (lf 10537361549) (lf 102258876825654) (lf 10537361549) (lf 10537361549)) (node (lf 48933972254741) (lf 9127100424) (lf 48933972254741) (lf 48933972254741)) (lf 66528440393833) (lf 3408255)) (node (node (lf 1908873) (lf 138553095848026) (lf 1908873) (lf 1908873)) (node (lf 68725987057755) (lf 13288128532) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521) (lf 10939269174)))) (node (node (node (node (lf 1138823) (lf 1335360) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 8265123247394833252438) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827035) (lf 909820588183601188) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 15944059559941) (lf 774698305040252944) (lf 15944059559941) (lf 15944059559941)) (node (lf 175930450911294) (lf 129757338238996) (lf 175930450911294) (lf 175930450911294)) (node (lf 66528037642341) (lf 14496235570) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 10182981046451145187332) (lf 7822347314543632957468) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 113813078204559) (lf 107764957970500) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 115456506298450) (lf 16040714415) (lf 16040714415)) (lf 3162467)) (node (node (lf 1826971) (lf 123157785346106) (lf 1826971) (lf 1826971)) (node (lf 119311441748167) (lf 945830696323792904) (lf 119311441748167) (lf 119311441748167)) (lf 16846315707) (lf 1080953530431176720))) (node (node (node (lf 2483200005) (lf 14631067738) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 909801897895477256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 106994141370981130044981282) (lf 1044942872669356068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 11611119757) (lf 138548129792016) (lf 11611119757) (lf 11611119757)) (node (lf 11953940565910645915652) (lf 6376095780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 118760544075846) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 1269787) (lf 113261241024556) (lf 1269787) (lf 1269787)) (node (lf 63227757748243) (lf 1062972121162809418) (lf 63227757748243) (lf 63227757748243)) (lf 7986913395) (lf 3309933)) (node (node (lf 6510092321) (lf 1008922871206674496) (lf 6510092321) (lf 6510092321)) (node (lf 66526426882073) (lf 7969759128750899150860) (lf 66526426882073) (lf 66526426882073)) (lf 140754468946156) (lf 89620667088924))) (node (node (node (lf 11208302727) (lf 1080977171206242382) (lf 11208302727) (lf 11208302727)) (node (lf 30239992635415) (lf 909804096918732812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 11140726822) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 11745222791) (lf 524312) (lf 11745222791) (lf 11745222791)) (node (lf 8486466157489704943750) (lf 13154115652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 950352) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244369)) (node (node (lf 14698111115) (lf 954858784151830574) (lf 14698111115) (lf 14698111115)) (node (lf 8929206034056095482002) (lf 127550328922204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023543) (lf 3424633)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 67626072694811) (lf 76973599227916) (lf 67626072694811) (lf 67626072694811)) (lf 2056431) (lf 13087637548))) (node (node (node (lf 1138699) (lf 1135030262339436640) (lf 1138699) (lf 1138699)) (node (lf 2072763) (lf 1564692) (lf 2072763) (lf 2072763)) (node (lf 7047274567) (lf 129753781469226) (lf 7047274567) (lf 7047274567)) (lf 3440941)) (node (node (lf 87970662154376) (lf 9297933718055750565916) (lf 87970662154376) (lf 87970662154376)) (node (lf 15906463941) (lf 778332) (lf 15906463941) (lf 15906463941)) (node (lf 9298240007368016167084) (lf 945866977925742642) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359067)) (node (node (lf 270359) (lf 13825065014) (lf 270359) (lf 270359)) (node (lf 64327672045589) (lf 93467615510536) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710259515480) (lf 10939293760)) (node (node (lf 25841543503883) (lf 16107110512) (lf 25841543503883) (lf 25841543503883)) (node (lf 68725718605853) (lf 14496235540) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249) (lf 113260637044790))))) (node (node (node (node (node (lf 90117) (lf 123156241842230) (lf 90117) (lf 90117)) (node (lf 90068884532266470469812234) (lf 8043744299713359953998) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12839492374438441861204) (lf 945863679390810132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17248952545)) (node (node (lf 5033517067) (lf 79169132363792) (lf 5033517067) (lf 5033517067)) (node (lf 2072749) (lf 122608834625556) (lf 2072749) (lf 2072749)) (node (lf 16577798375) (lf 972870983906623530) (lf 16577798375) (lf 16577798375)) (lf 3522863)) (node (node (lf 5570256915) (lf 10469507100) (lf 5570256915) (lf 5570256915)) (node (lf 13557596300) (lf 15838576735) (lf 13557596300) (lf 13557596300)) (node (lf 7449927727) (lf 1062957271984472132) (lf 7449927727) (lf 7449927727)) (lf 3277149)) (node (node (lf 188431) (lf 983094) (lf 188431) (lf 188431)) (node (lf 14497259730) (lf 111059801817096) (lf 14497259730) (lf 14497259730)) (lf 8389615707) (lf 774708755769425936))) (node (node (node (lf 1597579) (lf 119857706909760) (lf 1597579) (lf 1597579)) (node (lf 1351139264859291684) (lf 9298240000213807661152) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 106390194929471084095537184) (lf 13288128548) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195149)) (node (node (lf 9887652997286160605194) (lf 95667175669776) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 581699) (lf 1564708) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 108864805060676) (lf 131957033582820) (lf 131957033582820)) (lf 3506497)) (node (node (lf 3691175943) (lf 8855392004271011168284) (lf 3691175943) (lf 3691175943)) (node (lf 8781650092016033906830) (lf 1062957271447494724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761) (lf 3342691)) (node (node (lf 8191210140627507527822) (lf 13825065024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9076798002144061571270) (lf 765688905285795852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701) (lf 1335320))) (node (node (node (lf 13221601413) (lf 16107462768) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 76972189450252) (lf 131403384971431) (lf 131403384971431)) (node (lf 1876131) (lf 118753162035236) (lf 1876131) (lf 1876131)) (lf 3490073)) (node (node (lf 3154239499) (lf 9298167898639304491024) (lf 3154239499) (lf 3154239499)) (node (lf 1026937276495052932) (lf 12819152934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 13556645962) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 3959644171) (lf 131952938975276) (lf 3959644171) (lf 3959644171)) (node (lf 133605092925651) (lf 14966227024) (lf 133605092925651) (lf 133605092925651)) (lf 8255332403) (lf 3408241)) (node (node (lf 303139) (lf 1135030259721961536) (lf 303139) (lf 303139)) (node (lf 12691900407449987498068) (lf 111060070252556) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 1007727) (lf 927831143905607708))) (node (node (node (lf 13355901063) (lf 1080980471888609364) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 1004418175020449804) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 11141021734) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 44531361882121) (lf 14630469656) (lf 44531361882121) (lf 44531361882121)) (node (lf 12175256455500754599946) (lf 13557555274) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 14496268376) (lf 16980484331) (lf 16980484331)) (lf 3227987)) (node (node (lf 51129237069837) (lf 116559910174766) (lf 51129237069837) (lf 51129237069837)) (node (lf 51132995624981) (lf 630578717038575624) (lf 51132995624981) (lf 51132995624981)) (lf 7986896983) (lf 3219847)) (node (node (lf 10847144912192639614982) (lf 123159664394326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 138003407855771) (lf 5369004052) (lf 138003407855771) (lf 138003407855771)) (lf 1958111) (lf 1008900885470511148)))) (node (node (node (node (lf 155659) (lf 12483584058) (lf 155659) (lf 155659)) (node (lf 129205167022219) (lf 8265123246295321624660) (lf 129205167022219) (lf 129205167022219)) (node (lf 12839492374438441811996) (lf 7785381908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3219847)) (node (node (lf 13624254603) (lf 702640711002193936) (lf 13624254603) (lf 13624254603)) (node (lf 532543) (lf 14965932052) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 8707836073776157229098) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 115459056910483) (lf 113260167282716) (lf 115459056910483) (lf 115459056910483)) (node (lf 15839297676) (lf 1826932) (lf 15839297676) (lf 15839297676)) (node (lf 16175194343) (lf 972886377337913414) (lf 16175194343) (lf 16175194343)) (lf 3375457)) (node (node (lf 1319063) (lf 1135030259721961526) (lf 1319063) (lf 1319063)) (node (lf 1761367) (lf 9127559176) (lf 1761367) (lf 1761367)) (lf 8255266875) (lf 10939924496))) (node (node (node (lf 872488965) (lf 131948912074816) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 860264503768612872) (lf 15906218155) (lf 15906218155)) (node (lf 123709958062240) (lf 14496235556) (lf 123709958062240) (lf 123709958062240)) (lf 3326221)) (node (node (lf 10537246859) (lf 113259361976336) (lf 10537246859) (lf 10537246859)) (node (lf 1630403) (lf 122608700391460) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 13154091076) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 13745439023113) (lf 8855446047466539712540) (lf 13745439023113) (lf 13745439023113)) (node (lf 62128917192721) (lf 1062958370959122502) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107241) (lf 3260777)) (node (node (lf 4362346525) (lf 15033172032) (lf 4362346525) (lf 4362346525)) (node (lf 9076798001593970114710) (lf 972854491231846412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889558125) (lf 117658683621400))) (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1004396184787566604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1892515) (lf 1062968266563715108) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 5301985295) (lf 85769960259608) (lf 5301985295) (lf 5301985295)) (node (lf 12027736550504384708614) (lf 93464864358442) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478765) (lf 129755928952906) (lf 68726792478765) (lf 68726792478765)) (lf 3342667)) (node (node (lf 10537361555) (lf 7896161321232462676012) (lf 10537361555) (lf 10537361555)) (node (lf 133604958691475) (lf 1062972121699680338) (lf 133604958691475) (lf 133604958691475)) (lf 137455464243410) (lf 3539313)) (node (node (lf 1368227) (lf 119860592590926) (lf 1368227) (lf 1368227)) (node (lf 14564376788) (lf 9395994636) (lf 14564376788) (lf 14564376788)) (lf 115457138689183988937637950) (lf 1080953531236483100))) (node (node (node (lf 13745036271623) (lf 117660831383638) (lf 13745036271623) (lf 13745036271623)) (node (lf 11585104751532957909018) (lf 1044912086343999500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 108863060230186) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 79724190736521) (lf 16912449560) (lf 79724190736521) (lf 79724190736521)) (node (lf 14698537163) (lf 778320) (lf 14698537163) (lf 14698537163)) (node (lf 132507057823917) (lf 15570108508) (lf 132507057823917) (lf 132507057823917)) (lf 3424599)) (node (node (lf 10478164982626875817996) (lf 138550143057966) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 64327672078421) (lf 882780298318872584) (lf 64327672078421) (lf 64327672078421)) (lf 16577880279) (lf 3539325)) (node (node (lf 1368201) (lf 123159932829786) (lf 1368201) (lf 1368201)) (node (lf 1126021967331803290) (lf 1044928579017981972) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067577) (lf 1135001675037114412)))) (node (node (node (node (lf 1204357) (lf 1008908582051905594) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 9298167936022699835476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778327) (lf 972868784883023908) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 8264843985735028801552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564859) (lf 122610042732564) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 13288128562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 10182981046451145187346) (lf 131951865233436) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100949364644900102929432590) (lf 129757338239026) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 1044953867785797712) (lf 16040943791) (lf 16040943791)) (lf 3490145)) (node (node (lf 1269911) (lf 113262180548666) (lf 1269911) (lf 1269911)) (node (lf 103366625961301253300994070) (lf 945830694041829384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980599003) (lf 963859940119330832))) (node (node (node (lf 1409392645) (lf 13826023502) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 882810539452432392) (lf 1433647) (lf 1433647)) (node (lf 876647) (lf 950308) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 11611021453) (lf 123154966773776) (lf 11611021453) (lf 11611021453)) (node (lf 1459221260487139394) (lf 14965932068) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 111063962566726) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 10330573011789929414664) (lf 11543248940) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1513271053890756624) (lf 1004421477716131914) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 140753663541480) (lf 3195245)) (node (node (lf 6509830169) (lf 1080977167783411776) (lf 6509830169) (lf 6509830169)) (node (lf 48934106603545) (lf 93467883945996) (lf 48934106603545) (lf 48934106603545)) (lf 14020102025499227553884) (lf 13087211544))) (node (node (node (lf 4765048839) (lf 954876383787122766) (lf 4765048839) (lf 4765048839)) (node (lf 63225878470707) (lf 882810539720867852) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 13892722831) (lf 11677319192) (lf 13892722831) (lf 13892722831)) (node (lf 963883583311200390) (lf 1564722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792429613) (lf 753744) (lf 68726792429613) (lf 68726792429613)) (lf 3539279)) (node (node (lf 12550627475) (lf 9298140892434703007788) (lf 12550627475) (lf 12550627475)) (node (lf 8043744303020015894674) (lf 1062968266563772504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528306045013) (lf 3342709)) (node (node (lf 10773348923200854310916) (lf 138552290541646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133398278219) (lf 972854491232206860) (lf 51133398278219) (lf 51133398278219)) (lf 2105567) (lf 837764099630121004))) (node (node (node (lf 9731907719) (lf 1080987066810892384) (lf 9731907719) (lf 9731907719)) (node (lf 1126004372998013082) (lf 14965571604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 118758665027626) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 79724123619464) (lf 94568469331996) (lf 79724123619464) (lf 79724123619464)) (node (lf 14698504331) (lf 14497079384) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 15570206824) (lf 16980484325) (lf 16980484325)) (lf 3211609)) (node (node (lf 10805813389) (lf 12482723894) (lf 10805813389) (lf 10805813389)) (node (lf 64327403610133) (lf 882780298319003656) (lf 64327403610133) (lf 64327403610133)) (lf 66528440295513) (lf 3506559)) (node (node (lf 15570616456) (lf 131956428636256) (lf 15570616456) (lf 15570616456)) (node (lf 53332555816989) (lf 13556596756) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801) (lf 442403)))) (node (node (node (node (lf 1204359) (lf 1597504) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 1080981566367072342) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827031) (lf 93463857414180) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 1441222253865320480) (lf 14966226964) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621357445551800420) (lf 753714) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375425)) (node (node (lf 1237015) (lf 8043708243428550230044) (lf 1237015) (lf 1237015)) (node (lf 1071978770998051014) (lf 1004418178778546244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 127551134302300) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235)) (node (node (lf 1237135) (lf 131953878499386) (lf 1237135) (lf 1237135)) (node (lf 135804250415315) (lf 74774576070664) (lf 135804250415315) (lf 135804250415315)) (lf 16846250203) (lf 1134996725959720976))) (node (node (node (lf 4630683653) (lf 14631329882) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 105012487913480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1892581) (lf 1062957271447273508) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 6346382602072256233604) (lf 8043735258429244735504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11953940565910645915652) (lf 14966030372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 13288308806) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 3959660571) (lf 116559775957036) (lf 3959660571) (lf 3959660571)) (node (lf 102158438020456222141603906) (lf 122609103437898) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8255348851) (lf 3342701)) (node (node (lf 10805813393) (lf 1080980466318344256) (lf 10805813393) (lf 10805813393)) (node (lf 66526963769429) (lf 765688910251900940) (lf 66526963769429) (lf 66526963769429)) (lf 1056891) (lf 837759151358033948))) (node (node (node (lf 13355786375) (lf 1135020366734786638) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 1004413776973873164) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315726437) (lf 118758396592166) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 13892706439) (lf 123151745286168) (lf 13892706439) (lf 13892706439)) (node (lf 1663051) (lf 14966882372) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 14093615186) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260753)) (node (node (lf 14698373275) (lf 1080959575597252654) (lf 14698373275) (lf 14698373275)) (node (lf 1744981) (lf 129749620613212) (lf 1744981) (lf 1744981)) (lf 8121147507) (lf 3449251)) (node (node (lf 30239724199943) (lf 131955623329876) (lf 30239724199943) (lf 30239724199943)) (node (lf 104576584825608357357961242) (lf 8707836057283482812428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056415) (lf 927836092177694764))) (node (node (node (lf 2885787659) (lf 1135039058432458864) (lf 2885787659) (lf 2885787659)) (node (lf 12550774941) (lf 1826836) (lf 12550774941) (lf 12550774941)) (node (lf 7047274535) (lf 11409457194) (lf 7047274535) (lf 7047274535)) (lf 3457325)) (node (node (lf 1204243) (lf 95667980976156) (lf 1204243) (lf 1204243)) (node (lf 13624713357) (lf 1826908) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 115454224498738) (lf 1957999) (lf 1957999)) (lf 3391835)) (node (node (lf 270351) (lf 14227767350) (lf 270351) (lf 270351)) (node (lf 64327135043605) (lf 765686709618032648) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259417176) (lf 138549404860483)) (node (node (lf 58827026571307) (lf 138554572243056) (lf 58827026571307) (lf 58827026571307)) (node (lf 68725987057749) (lf 753684) (lf 68725987057749) (lf 68725987057749)) (lf 8657969217) (lf 116561319460918))))) (node (node (node (node (node (lf 155653) (lf 131952334995510) (lf 155653) (lf 155653)) (node (lf 96218878664843) (lf 8265123242996786741326) (lf 96218878664843) (lf 96218878664843)) (node (lf 12839366271999406669852) (lf 972885277557686292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304157569248)) (node (node (lf 9597722763) (lf 9663873040) (lf 9597722763) (lf 9597722763)) (node (lf 2072733) (lf 111057050353684) (lf 2072733) (lf 2072733)) (node (lf 15638257863) (lf 93464663031850) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 5570453523) (lf 954848888547180572) (lf 5570453523) (lf 5570453523)) (node (lf 129755929673868) (lf 15839518828) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 7969903275824812474438) (lf 7449731119) (lf 7449731119)) (lf 3293533)) (node (node (lf 778263) (lf 16912449590) (lf 778263) (lf 778263)) (node (lf 118761551708356) (lf 9127460872) (lf 118761551708356) (lf 118761551708356)) (lf 8389615675) (lf 89619861782544))) (node (node (node (lf 1335443) (lf 123156241842240) (lf 1335443) (lf 1335443)) (node (lf 1351139264859291660) (lf 1135039055815180400) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 106390194929471084095471648) (lf 13556596772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3244301)) (node (node (lf 9887652997285959254020) (lf 9664118800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 614467) (lf 778276) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 13153992772) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 5838921751) (lf 9298113862040845713436) (lf 5838921751) (lf 5838921751)) (node (lf 62128917192783) (lf 1062972120760156228) (lf 62128917192783) (lf 62128917192783)) (lf 13577380161132323242088) (lf 3178857)) (node (node (lf 1318945) (lf 14227767360) (lf 1318945) (lf 1318945)) (node (lf 8191327264458147414166) (lf 9395535884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727732084845) (lf 548888))) (node (node (node (lf 107761535877253) (lf 16107044931) (lf 107761535877253) (lf 107761535877253)) (node (lf 131403384971407) (lf 122604942032908) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925351) (lf 6174670884) (lf 1925351) (lf 1925351)) (lf 3244315)) (node (node (lf 5301723147) (lf 85766202163224) (lf 5301723147) (lf 5301723147)) (node (lf 1630279) (lf 14966636582) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 118760812511306) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363)) (node (node (lf 6107127819) (lf 11543707692) (lf 6107127819) (lf 6107127819)) (node (lf 118211795902611) (lf 115455097012306) (lf 118211795902611) (lf 118211795902611)) (lf 7718199347) (lf 3457393)) (node (node (lf 319523) (lf 1135039055815114816) (lf 319523) (lf 319523)) (node (lf 123709622509781) (lf 9395896332) (lf 123709622509781) (lf 123709622509781)) (lf 974959) (lf 954852741669879836))) (node (node (node (lf 13356032135) (lf 116561319755860) (lf 13356032135) (lf 13356032135)) (node (lf 32439015923739) (lf 972854491702034444) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 7969876236634862157862) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 10035172900632860393480) (lf 15033171992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12175328513094792527882) (lf 13556768842) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 127557845188696) (lf 15906726061) (lf 15906726061)) (lf 3277139)) (node (node (lf 51129237020685) (lf 123156980039726) (lf 51129237020685) (lf 51129237020685)) (node (lf 64327135158341) (lf 76974940848136) (lf 64327135158341) (lf 64327135158341)) (lf 7986896951) (lf 3375485)) (node (node (lf 11745419399) (lf 131955757547606) (lf 11745419399) (lf 11745419399)) (node (lf 1126021967331868874) (lf 6174310420) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1958079) (lf 1008913530458210348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087752250) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 8855419056655101018196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1826911) (lf 127551134302228) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (node (lf 516155) (lf 115455096930324) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1044928579018391594) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (node (lf 1695823) (lf 122608700391474) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 111056849076298) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 1319055) (lf 131949449314358) (lf 1319055) (lf 1319055)) (node (lf 65426915254343) (lf 127552476479496) (lf 65426915254343) (lf 65426915254343)) (lf 8255135803) (lf 927831143100301328))) (node (node (node (lf 1409359877) (lf 10939727936) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 74773166194696) (lf 130303739125901) (lf 130303739125901)) (node (lf 140752589668512) (lf 753700) (lf 140752589668512) (lf 140752589668512)) (lf 3375377)) (node (node (lf 11610988683) (lf 116557896908816) (lf 11610988683) (lf 11610988683)) (node (lf 1663171) (lf 122608834625572) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 127556503011396) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 48930482233365) (lf 1008892086491807772) (lf 48930482233365) (lf 48930482233365)) (node (lf 1513271053890756686) (lf 111063492853834) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141303419347177) (lf 3309929)) (node (node (lf 6509830173) (lf 16107044928) (lf 6509830173) (lf 6509830173)) (node (lf 1777753) (lf 76971988254732) (lf 1777753) (lf 1777753)) (lf 68727329366109) (lf 117660831105048))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 12818939916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990891) (lf 7785381924) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 9731956875) (lf 11543085080) (lf 9731956875) (lf 9731956875)) (node (lf 127008023109831) (lf 93464864456746) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 13556940874) (lf 68727060930661) (lf 68727060930661)) (lf 3359055)) (node (node (lf 10537361547) (lf 8265096202707324796972) (lf 10537361547) (lf 10537361547)) (node (lf 133605361377491) (lf 122609640308818) (lf 133605361377491) (lf 133605361377491)) (lf 68727597867123) (lf 3178869)) (node (node (lf 1400995) (lf 123159127523406) (lf 1400995) (lf 1400995)) (node (lf 15034163414) (lf 127552744914956) (lf 15034163414) (lf 15034163414)) (lf 2105595) (lf 89620667629596))) (node (node (node (lf 13745036271621) (lf 1008926174237950042) (lf 13745036271621) (lf 13745036271621)) (node (lf 11585104751532957843482) (lf 1062972117002059788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 111062083518506) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 88520417976457) (lf 1080980466318344216) (lf 88520417976457) (lf 88520417976457)) (node (lf 15772278987) (lf 1826896) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 15838576732) (lf 16980517101) (lf 16980517101)) (lf 3473751)) (node (node (lf 10478164980977407000588) (lf 8265096203806836424750) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51133264076821) (lf 74772159561736) (lf 51133264076821) (lf 51133264076821)) (lf 16577781975) (lf 3359103)) (node (node (lf 1908903) (lf 131956025983066) (lf 1908903) (lf 1908903)) (node (lf 9224371956382669815962) (lf 409620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569) (lf 11678277678)))) (node (node (node (node (lf 1335429) (lf 1080966176089964602) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 1080980466855444564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778319) (lf 91267250044964) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 1564847) (lf 6376095764) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 655410) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 10182981044251920580612) (lf 10469965852) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100949364644899552838074382) (lf 891820491177246788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 127550328897616) (lf 16040911055) (lf 16040911055)) (lf 3514795)) (node (node (lf 1269903) (lf 116560715481146) (lf 1269903) (lf 1269903)) (node (lf 103367511432038939215151126) (lf 7969876220142187741192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980598971) (lf 981874338628845584))) (node (node (node (lf 2483134469) (lf 14228414548) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 891817738707189768) (lf 61026049810471) (lf 61026049810471)) (node (lf 942183) (lf 127550328553508) (lf 942183) (lf 942183)) (lf 3178773)) (node (node (lf 10537246853) (lf 131951059927056) (lf 10537246853) (lf 10537246853)) (node (lf 1459212463387459588) (lf 122609640030244) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846266603) (lf 13288210502) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 10330573015638421454856) (lf 954857684640202796) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1728595) (lf 111057050501194) (lf 1728595) (lf 1728595)) (lf 140753663525096) (lf 3244397)) (node (node (lf 4362346513) (lf 1135020364117164096) (lf 4362346513) (lf 4362346513)) (node (lf 66526963769431) (lf 765688905822715916) (lf 66526963769431) (lf 66526963769431)) (lf 16980599021) (lf 138549404860440))) (node (node (node (lf 9597689991) (lf 981897979403911246) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 891817738975625228) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990819) (lf 107763280150566) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 11745222795) (lf 442392) (lf 11745222795) (lf 11745222795)) (node (lf 1035941177349128326) (lf 1826866) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 15570108496) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178833)) (node (node (lf 14698111123) (lf 9298167914032467279916) (lf 14698111123) (lf 14698111123)) (node (lf 8929188018558074372242) (lf 1062972122102333528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13724918087124272316500) (lf 3252619)) (node (node (lf 1315106069256880132) (lf 117661971955796) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 67626206978123) (lf 76971988615180) (lf 67626206978123) (lf 67626206978123)) (lf 2105535) (lf 94568939257900))) (node (node (node (lf 9731907717) (lf 123156242038880) (lf 9731907717) (lf 9731907717)) (node (lf 1532077) (lf 122606686879764) (lf 1532077) (lf 1532077)) (node (lf 1892455) (lf 11409260586) (lf 1892455) (lf 1892455)) (lf 3375405)) (node (node (lf 87970662170764) (lf 8043555121041219354652) (lf 87970662170764) (lf 87970662170764)) (node (lf 129207314800843) (lf 14496292952) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 15838642284) (lf 15906676909) (lf 15906676909)) (lf 3227993)) (node (node (lf 87971467575436) (lf 524342) (lf 87971467575436) (lf 87971467575436)) (node (lf 64327672045637) (lf 74772159692808) (lf 64327672045637) (lf 64327672045637)) (lf 70926621122665) (lf 3539327)) (node (node (lf 1400875) (lf 15033368672) (lf 1400875) (lf 1400875)) (node (lf 68725718605909) (lf 655380) (lf 68725718605909) (lf 68725718605909)) (lf 8658034785) (lf 1335350)))) (node (node (node (node (lf 1335431) (lf 113260637044800) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 8855446081551400173658) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 972870983906312228) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 24740957888517) (lf 7822194185559232315408) (lf 24740957888517) (lf 24740957888517)) (node (lf 1441222253865320480) (lf 122606686879780) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621361843598311524) (lf 15570108466) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3408193)) (node (node (lf 1677910023) (lf 8265069172313467502620) (lf 1677910023) (lf 1677910023)) (node (lf 999912930287337614) (lf 972885278027612228) (lf 999912930287337614) (lf 999912930287337614)) (lf 1974385) (lf 3228003)) (node (node (lf 1564823) (lf 12483231802) (lf 1564823) (lf 1564823)) (node (lf 119311441748119) (lf 76968230027276) (lf 119311441748119) (lf 119311441748119)) (lf 16846250171) (lf 94568939094040))) (node (node (node (lf 4630814725) (lf 15033720928) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 972852292678778888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925349) (lf 107759924707364) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 1171471) (lf 8265096187314162008080) (lf 1171471) (lf 1171471)) (node (lf 15369674949) (lf 127550328922148) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 127556637229126) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 6107144219) (lf 117659287601196) (lf 6107144219) (lf 6107144219)) (node (lf 102158438002440724053245970) (lf 122610042732624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7852679251) (lf 3211631)) (node (node (lf 15100813469) (lf 1080983764853276736) (lf 15100813469) (lf 15100813469)) (node (lf 53332287332377) (lf 9395650572) (lf 53332287332377) (lf 53332287332377)) (lf 1056879) (lf 89620667170844))) (node (node (node (lf 11208351879) (lf 963886881576763476) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 105012756348940) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852597349) (lf 11140825126) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 13892968591) (lf 13825064984) (lf 13892968591) (lf 13892968591)) (node (lf 58829979639883) (lf 13289119814) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358828) (lf 127557442535506) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342673)) (node (node (lf 8043618171440365453450) (lf 95665565204526) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 64327403610195) (lf 1062977062656868447) (lf 64327403610195) (lf 64327403610195)) (lf 8121147495) (lf 3506553)) (node (node (lf 56628540203047) (lf 14228062292) (lf 56628540203047) (lf 56628540203047)) (node (lf 104576584825608357357895706) (lf 1044912087149379596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056383) (lf 954857689941966892))) (node (node (node (lf 5033271307) (lf 138549404860536) (lf 5033271307) (lf 5033271307)) (node (lf 16980074669) (lf 14965686292) (lf 16980074669) (lf 16980074669)) (node (lf 7986798631) (lf 891806190882308138) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 1543675923) (lf 10469425180) (lf 1543675923) (lf 1543675923)) (node (lf 15906463885) (lf 15570821224) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 7969939303522319876164) (lf 7584211023) (lf 7584211023)) (lf 3490139)) (node (node (lf 778273) (lf 14362001462) (lf 778273) (lf 778273)) (node (lf 119311307530437) (lf 9127215112) (lf 119311307530437) (lf 119311307530437)) (lf 2056315) (lf 89619861536784)) (node (node (lf 58827831877675) (lf 16912449656) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332555767837) (lf 15570108436) (lf 53332555767837) (lf 53332555767837)) (lf 8657838145) (lf 117658683621430))))) (node (node (node (node (node (lf 548869) (lf 138549404860470) (lf 548869) (lf 548869)) (node (lf 129204227498123) (lf 9298239990318203011150) (lf 129204227498123) (lf 129204227498123)) (node (lf 12839492374438441861148) (lf 6174670868) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3162371)) (node (node (lf 10403029131) (lf 1008885487810838544) (lf 10403029131) (lf 10403029131)) (node (lf 16979959965) (lf 122609103093780) (lf 16979959965) (lf 16979959965)) (node (lf 15638257831) (lf 1062942977796210730) (lf 15638257831) (lf 15638257831)) (lf 3195187)) (node (node (lf 14161207443) (lf 1008892084880932892) (lf 14161207443) (lf 14161207443)) (node (lf 15839346828) (lf 1564788) (lf 15839346828) (lf 15839346828)) (node (lf 110620845065368920025317422) (lf 7969939304621831503942) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342685)) (node (node (lf 86441664369572614215221262) (lf 1080981565829988406) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14295908548) (lf 115457848393736) (lf 14295908548) (lf 14295908548)) (lf 8255332443) (lf 837759150552727568))) (node (node (node (lf 7158066364012550996100) (lf 131948912050211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139264859242508) (lf 1564767) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 106390194929471083827036192) (lf 655396) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260685)) (node (node (lf 9887652997286160605188) (lf 9664200720) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 680003) (lf 1826852) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 115461874925636) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 14429642899) (lf 8265123215508996046876) (lf 14429642899) (lf 14429642899)) (node (lf 53331750412305) (lf 122608700784708) (lf 53331750412305) (lf 53331750412305)) (lf 13577380161132323242064) (lf 3211625)) (node (node (lf 2214830105) (lf 14362001472) (lf 2214830105) (lf 2214830105)) (node (lf 9076798002144061571222) (lf 76969169682444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732084829) (lf 1597464))) (node (node (node (lf 1105927) (lf 1335416) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 860280996711710732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990887) (lf 129749620490276) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 3154239495) (lf 10469212184) (lf 3154239495) (lf 3154239495)) (node (lf 12027736550504854511682) (lf 12819185706) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 13556744266) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 6107389979) (lf 138550008840236) (lf 6107389979) (lf 6107389979)) (node (lf 133605361361107) (lf 1044950569250971730) (lf 133605361361107) (lf 133605361361107)) (lf 16577880275) (lf 3482023)) (node (node (lf 352291) (lf 116562057658446) (lf 352291) (lf 352291)) (node (lf 123159866687700) (lf 115458116829196) (lf 123159866687700) (lf 123159866687700)) (lf 974943) (lf 981874339434151964))) (node (node (node (lf 7305658333200028598407) (lf 1135023665269669972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 67623924949035) (lf 1004421473555382284) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 11408916522) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 10035389081661512728588) (lf 16107044888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12175328519691862294538) (lf 655423) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 129756868477016) (lf 139104396091621) (lf 139104396091621)) (lf 3293523)) (node (node (lf 10477894764999764770828) (lf 131953073193006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734814781461) (lf 74769206771720) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647) (lf 3391869)) (node (node (lf 15503581351) (lf 14362280022) (lf 15503581351) (lf 15503581351)) (node (lf 999919527894007962) (lf 127550328438804) (lf 999919527894007962) (lf 999919527894007962)) (lf 9445859000902036996286) (lf 1080958479508570156)))) (node (node (node (node (lf 1106053) (lf 927843788759089210) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 9298140914424935563348) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 794719) (lf 11140382756) (lf 794719) (lf 794719)) (lf 3260675)) (node (node (lf 11476885643) (lf 7822122127965194256400) (lf 11476885643) (lf 11476885643)) (node (lf 516151) (lf 122609640030228) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1044928579823796266) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 46731190542357) (lf 119857237147676) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535523139655) (lf 14965932082) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 115456506216528) (lf 16175194287) (lf 16175194287)) (lf 3440993)) (node (node (lf 1564833) (lf 12482773050) (lf 1564833) (lf 1564833)) (node (lf 48934106488855) (lf 129751499767816) (lf 48934106488855) (lf 48934106488855)) (lf 16980599027) (lf 954852740864573456))) (node (node (node (lf 2483101701) (lf 138549404860480) (lf 2483101701) (lf 2483101701)) (node (lf 15906218125) (lf 12818907144) (lf 15906218125) (lf 15906218125)) (node (lf 1153045214564909216) (lf 15570108452) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457297)) (node (node (lf 9731940485) (lf 117657408552976) (lf 9731940485) (lf 9731940485)) (node (lf 1728707) (lf 122609103093796) (lf 1728707) (lf 1728707)) (node (lf 8255266859) (lf 129755526299716) (lf 8255266859) (lf 8255266859)) (lf 3260741)) (node (node (lf 48929945329673) (lf 9298167905236374257692) (lf 48929945329673) (lf 48929945329673)) (node (lf 1513262256791076880) (lf 945866978798223434) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 132507124990184) (lf 3342697)) (node (node (lf 2214797329) (lf 983104) (lf 2214797329) (lf 2214797329)) (node (lf 53332287348821) (lf 76973598867468) (lf 53332287348821) (lf 53332287348821)) (lf 14020102025499227619436) (lf 123156241842200))) (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 9396019212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925315) (lf 127551134302244) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 9731956871) (lf 954857684640038936) (lf 9731956871) (lf 9731956871)) (node (lf 118211393151111) (lf 1044928579018416170) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722662957) (lf 14093533264) (lf 62129722662957) (lf 62129722662957)) (lf 3457359)) (node (node (lf 12550643867) (lf 8855392013067104190508) (lf 12550643867) (lf 12550643867)) (node (lf 133605092909203) (lf 118753631895640) (lf 133605092909203) (lf 133605092909203)) (lf 68727597867109) (lf 3277173)) (node (node (lf 1315075282931302404) (lf 131955220676686) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15034163412) (lf 129751768203276) (lf 15034163412) (lf 15034163412)) (lf 2105591) (lf 1134996726765027356))) (node (node (node (lf 1188959098322862084) (lf 1080983768276009050) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550758555) (lf 122604942688268) (lf 12550758555) (lf 12550758555)) (node (lf 15906709733) (lf 11409162282) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 720655664502898824) (lf 1080987063388209176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 13893197963) (lf 14094426194) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 950364) (lf 139104396091565) (lf 139104396091565)) (lf 3490135)) (node (node (lf 10478164982626875768844) (lf 1008901982096457774) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 64327403610181) (lf 74772964868104) (lf 64327403610181) (lf 64327403610181)) (lf 135805928259798) (lf 3383707)) (node (node (lf 15637733513) (lf 14630715482) (lf 15637733513) (lf 15637733513)) (node (lf 53332555817045) (lf 13153894420) (lf 53332555817045) (lf 53332555817045)) (lf 8658067553) (lf 954870335063883822)))) (node (node (node (node (lf 1597573) (lf 1135009371618508858) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9298239993616737894484) (lf 1417261) (lf 1417261)) (node (lf 1843423) (lf 11408850980) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 15944059559947) (lf 774698304369164304) (lf 15944059559947) (lf 15944059559947)) (node (lf 175926223028256) (lf 127550328922132) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642343) (lf 14093533234) (lf 66528037642343) (lf 66528037642343)) (lf 3506491)) (node (node (lf 10182981046450943836164) (lf 138548935098396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131405532717255) (lf 909834889686761540) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 7785381968) (lf 16040911023) (lf 16040911023)) (lf 3539297)) (node (node (lf 1564827) (lf 119859250413626) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215052822) (lf 909801897694150664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16846315739) (lf 1008895936393117712))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 909832137216704520) (lf 61026049777679) (lf 61026049777679)) (node (lf 942187) (lf 972885277557686308) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 11610988677) (lf 9664659472) (lf 11610988677) (lf 11610988677)) (node (lf 1459221259480481796) (lf 122610042732580) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 115462009143366) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 10330573015638421438472) (lf 1080958476085624876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 63228026216531) (lf 1044946171204460618) (lf 63228026216531) (lf 63228026216531)) (lf 1990771) (lf 3260781)) (node (node (lf 6509830161) (lf 981901273039798336) (lf 6509830161) (lf 6509830161)) (node (lf 53332287348761) (lf 765688907835981836) (lf 53332287348761) (lf 53332287348761)) (lf 17249050861) (lf 774708756574732316))) (node (node (node (lf 10134560903) (lf 1008919577168183374) (lf 10134560903) (lf 10134560903)) (node (lf 11289920815357025861650) (lf 909832137485139980) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929278100447367282850) (lf 108862791794726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 13892706443) (lf 12482723864) (lf 13892706443) (lf 13892706443)) (node (lf 1035945575395639430) (lf 13154902084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 15838576720) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211601)) (node (node (lf 12550627467) (lf 11677384750) (lf 12550627467) (lf 12550627467)) (node (lf 8929206032956583854226) (lf 122610042962008) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13724936101522781798484) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 119860995244116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133398212635) (lf 1062926485121794060) (lf 51133398212635) (lf 51133398212635)) (lf 2056439) (lf 11544059948))) (node (node (node (lf 79174032212100) (lf 123158389522528) (lf 79174032212100) (lf 79174032212100)) (node (lf 1532061) (lf 122606955347988) (lf 1532061) (lf 1532061)) (node (lf 7449944167) (lf 127554758180906) (lf 7449944167) (lf 7449944167)) (lf 3391789)) (node (node (lf 87970662170760) (lf 8264916049926136627228) (lf 87970662170760) (lf 87970662170760)) (node (lf 8634058124478159274122) (lf 1564764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484269) (lf 945864778902454322) (lf 16980484269) (lf 16980484269)) (lf 3277145)) (node (node (lf 270363) (lf 131948912050230) (lf 270363) (lf 270363)) (node (lf 51132995510293) (lf 972852292208590856) (lf 51132995510293) (lf 51132995510293)) (lf 66528306077785) (lf 89619861889040)) (node (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398294557) (lf 14093533204) (lf 51133398294557) (lf 51133398294557)) (lf 8658034753) (lf 548918)))) (node (node (node (node (lf 1204363) (lf 116559171977280) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9298167939321234718810) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843297) (lf 409636) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 9887580933094851559428) (lf 8264916043329066860560) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1441222253865320480) (lf 122606955348004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175145191) (lf 15838576690) (lf 16175145191) (lf 16175145191)) (lf 3440961)) (node (node (lf 3691192343) (lf 8043735265026314502172) (lf 3691192343) (lf 3691192343)) (node (lf 1071978770998050958) (lf 107758515617860) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129856946281) (lf 3260771)) (node (node (lf 1564815) (lf 138550948364346) (lf 1564815) (lf 1564815)) (node (lf 119311441649815) (lf 9395404812) (lf 119311441649815) (lf 119311441649815)) (lf 16846119099) (lf 102265520603160))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943849737030778894) (lf 74773166784520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1990885) (lf 108859436351524) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 3154255887) (lf 8265123208911926280208) (lf 3154255887) (lf 3154255887)) (node (lf 14295801989) (lf 129757338239012) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 129755660517446) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 3959644179) (lf 119858310889516) (lf 3959644179) (lf 3959644179)) (node (lf 102158438020455122562727954) (lf 12818546768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7852679219) (lf 3285391)) (node (node (lf 15100813457) (lf 1080987063388209216) (lf 15100813457) (lf 15100813457)) (node (lf 66526426865689) (lf 107761535320076) (lf 66526426865689) (lf 66526426865689)) (lf 1056863) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 981901277938794580) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578646) (lf 122604942393356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 50033081278475) (lf 13288333382) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091627) (lf 129756465823826) (lf 139104396091627) (lf 139104396091627)) (lf 3162451)) (node (node (lf 1286173) (lf 1135002771931004974) (lf 1286173) (lf 1286173)) (node (lf 51132995625029) (lf 129757338304620) (lf 51132995625029) (lf 51132995625029)) (lf 8121147479) (lf 3539321)) (node (node (lf 56628540137479) (lf 138552693194836) (lf 56628540137479) (lf 56628540137479)) (node (lf 104576584825607806998102042) (lf 294932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2023663) (lf 954870334929666092))) (node (node (node (lf 2885804043) (lf 702640708586242064) (lf 2885804043) (lf 2885804043)) (node (lf 16980074653) (lf 107758515421204) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 909820588586516522) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 3422724115) (lf 1008892084880850972) (lf 3422724115) (lf 3422724115)) (node (lf 15906414733) (lf 15571083368) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 107759924904004) (lf 7584210991) (lf 7584210991)) (lf 3178845)) (node (node (lf 221207) (lf 15033172022) (lf 221207) (lf 221207)) (node (lf 118761551708356) (lf 107761266884616) (lf 118761551708356) (lf 118761551708356)) (lf 8389615731) (lf 107212047581200)) (node (node (lf 58827831894059) (lf 8043735292514105196622) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725987057693) (lf 15838576660) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865) (lf 119857706909750))))))
set_option maxRecDepth 524288 in
private def p23143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a638486288dcf1c24373473f8e8e1d12367c7470d9d19ee3a3867a8dd71d6c375473d8ed21d9a37dc7690df51a4e3b486928cef1da433b471d8ede1c7230bc76f0c2d1be63b786f88dd31dbc37446cd8ede1b32348c76f0d211a363b7868c8e471cfc3a747038e7e1c0a37bc73f0ded05263aa81488e031d5438046d98eaa1b62362c7550d8918963aa86248a0f1d8c28346f38ec61bca36bc7630dad196e3b0865a8c0f1d8430346df8ec21b7a2e5c7750b951c863b885ca8e3f1dcc2e5471d8eda172a283c73d0a0d10e638f84388e371c7421c47198e3610e232dc7190871196639184388caf1c8421c41878cb2061a32ac657030d194632d81868c8b19540c346178ca2061a0a4c6450291003630b800c8c27184c006460f8c1e0032306c60d0019181e303800c84d70a34135426d851a09b21efc41107bd0f6e20883da872b104c1ca439388260e4a1cbc413072d0c5620a83148627105418942e3854a0b8a173c2a505cd0b8615282e0867f0a9c19f4423881e108a601c1b918050b0e15482c29b5707346d54d8f836e363a14fc5fd053d354e1508d5283af119c0eb4dc9837a10ba6b8c2a31ae135e620c8d7889bb0a5426e4249852a0922127c295049d0c8e20e8322841b07341064211839a0842107c1cd041d0f9620c83e485ef0ab417b431d883a0c7218dc41d06350c8620e832084e70a4c13941e9839607a2109c1cd04250d66157835886a70abc1a942d785560b5a1d5c41b07550ea620d83a8874f106c1d34215839a085216ac2ab05a90b4615582d085a70aac1694357855e0d5a1d1c41b07450e9620d83a49b8f143469443ed88320fb21f4c41907d10f9e20c83e687d710641f5442b882e10aa214c417085110b620b842c85b30aac16c4351855e0d426d3c1cd1b4d371628785329b8704c46e0c70f0c831d6c3204dbf986616b461646538ca6061a377c7150ddd1a3e3ad868e9a83350412a4dbd8aaa0ae46ddc6b10ea136e607f8db099fb18e43a844df89be139c22b42d980ca124416c4c0981b2035401342b985420ae2601c40f0bfa108a1aecc0906ba0dcc1b78c02981330241b4836518093026604837b19f936de1fe8d189b6b0a5406884dc9b5b04ec0b447178bea0eec1fe8c0b035a1c5c0b4864f8d4e193a68cc1b91b59109e2078426858701041614cff8a16142422b47598eb61d62605c40f035a0ff42114367981633fc1b38d189b67173c2eb85b89b630a8401d81151b3a0ae26d7ccb118020d9c6704dad881e17f42118d77053936ae15684c308ad0f2620d841707910d4620c841b06a1123e247848b0bcd09560e4825486ab0abc1aa461d8e12187269ec2ab090a0b5233ecd3d0cf936a605f823c8a8311f42a0825b0872078c30c87229b4f130c0488212849b0a541264da58492368e28b851308ad0ad615082b491a3071c03d820291970ee41db89f49113232c444809b11a1368622f82b89a630a942588d31038e020c10142bb88ca0aea358c7090d6118e638486389b3f0a840b28d531ae63676359863b8d3218ea6cdc1bd1b33176c2e6842c9b2f0eec2114d9589fe0a4405f823a8e871d9c3b487429b27034407a4d9189fe1344293429b8be20a6a6c7c40f0bf20cac2124d8d8ce219726bdc1bf1af5362e09783730229340e04182008d0b14fc1b980ff0aae350412b40f98ec21a12079c0f9031a03ca61dcc3b08d6119c6814c3b9876118c61e425f851e097a30dc61b0d550a7e145829e9b1300c415b4d878d3636163b7867c9b07063c0cf80f09b031c34324c7690c9135fe69e86cc9afb16442c784569af7034407b431f883a037418f4d798b2e0d1c1f44d778d461c4e38a8712853f06e414f4d758526167428485e69abf10e46af84da9ae70dec07f811683ab11840ea4d7188fe014c1654d6f83a635b60378d6b8cbe186e3b1861a9ad3070c32e81d49acf17fc2dc4d658e6a19826b1c4d5086e155a6b0c1c303a9357e39887610e3135762d683790aad075e0e1803503ad356e2918d598952135a6abc6ad0e6b1d5439a4d5582e603b405d46118c221d3c2ab41d7843e075a360c6c10ec21aa26a9c46900760dec15d4d5186d2040408b4d4f88d6075a6a6c1ad030e108c328876f0e15352e08b8d498cc618de39f86369a8f029436087610c41351632187150eb914d6286853089bb143c12644d9811202ea217c417085d10c626e843109b114be29785d10a69350e25484da9a831a143b0874c863f146418f424b852a092a343c41d0a320c8a003c00700061a1a337c41d063d186630c866e8d7b1c2435e4d3f8b9614a43b68d3d8ede1d0235ac7610d81182630486b49a771ad43b08724983312ac2548c188ce31d843384d398d6e1b0a699c4ab1a651b9630886e49a6f001c0008d3588f20b22393c49d0c17182c39346b78c161ada343c4a905c919ae33587630d0d34ce39884da9a630b9430a86728d931b043b08730848f0a5412346158c2a1b22334c7610cd134be15482c29a5b1c44317c7470c5d049e0938129004d34ae05f80e89a531064175831e8ecb1a443b78764853b0a2c14e4d2780e601d40134d2581360392691cbb3043e31e2690cba51862087460b4d1f843e2f420e9c1c303a5347664f852319392d8e02e806103452d865b18b61005600bc5ce4b6196c62d9c01a8b6096c700b4019803916c5) (q (ReplayFast.packedGroup 6 0x25ca76cc3ff02d53b5e1fc83f714253b564fa8eb79d6e27e2769c325122536060d6813d07e636042114ed1823e15841304ecf91ca3b0646589e291f33b0447448f591ea254c1f988f891eb0fc41ff88f49d9b30ac673821f179137060d98dc09b3f160c6cf4ecb836604d268fcc331a3e33d2764cec913ce0f044704ec9876a0edc4744ec78abe15e275fc11f1d7d041e084810703453b161a083a29d870ef44ee4ec18776237a75fc5f503660f046e04ebd916e27e419489d09d77054417883ea9d7338ac0a580269ccf08442888e669d6f0c944e84eb5816203ca6f5c1b90d3637aa759c51901ba0c82758c2191545384e0fb8e129d5709b4755829c9d5f07dc2c681471bd63ab61368eab8d261a72754c0891d4d39be73782b69d4f12e41084ea589fe07dc11286750cf63614350823b02f637c2751cd8704753a860fb82250cea19ec6c286a1047616f414e4e9f93ea22dc19389d09d3b06d46ca85fb1b0a1a6c14e4e798b1a39e272ec71d1cb93a6e69680e68cab19540734e99807e02ea74bc341074d3a5602581e29d1314647444e938982084a748c5830b65052e0a581749d1f0d641c34d9f8bde367a746cc0904993a1e74383410bae0fa2745c2af055a0f9a744c0dd049939e60fb8d951cf209b2743c34107ce0e9c17981269d0b0c7c6d38dca9d070bcc0ac83ea9cff0bac73f463f8c7e059a740c5ed035213446a7c09b1a9d39fe2e685d11cfb0fac73dc1950cdd193e327816a9cf31a4c33f4e77840a092a73ac19507d51856189831108f218541734e738922019416b4e7186820b5a6e5c0dd1b9539be24e8e6d8c161aaa735c19501ed39a6320869f0539399e261866e9c07164c7014de38372378a1c9c3b70242109c1c986eb0e1d399614e816b0c9a1a8a731c0c101cd39863008e0c829b052c0a680269cbf047c09a46558c5e195272ec7410a4d394e27f80bf0da61b3431986830e82394a72dc4ff017e1c2c3888d850c5e1cfc729cd951ca6039a315c62b0e7539662b585e69caf14141884e558a0a08ea729c21d0a4d394624e8e4f8c16197a726c65d0a7e196a725c6a30e26109a30ac6150cad392602d80769c8f0d041f485d7074d3916303865d03a5390e05f84ff1a9d08060d482011c7d390605f80e69c7f0ffc2f784249c7b04ec2c2826c9c7712e41074e398c06383271bc5f11c6b0a742d98e338e7a1a72718c1f704d9371e6e382eb01b6035c1f38349004d188e052849d0c16188a717c5931c5b05447014dd59baa149a6e0c4271b8204d2715c0b502e938a630587329c4f0b6c188476b8bf61daa712c6011bad144e123824d0a26084a711c46d1c4300f41598e1f9ac2387633386b29c373614316470d853a190c09a464981960c4a1f6c59f07d9159e08781308a0713c429742018b0a04ec14683ff0bde06b4207870b0e1a1a44324873d04da09ac0b4816b0b6616c4681807b095614fc07f84d70e6219c407c865b040209542b385030e3938661958de29bc313f46f04e17817e37be14e8def01cd385627f876b9be61d2c293464f8c9e1daa5dbc21f176d384e0a3858d04d92ee65dc821f1915384617e866e98a7086c6294d9f9b3e1092707c121026938360de842c9c17121418d4e0982a20faa703c34107c938160ca80f087bb04f41fc858307b9380e17583ea9c03119c10f81d71bff359426d4dfd85d60c7a6e9c5850eda13fc0fb87411b0a1a446e9823a9bf71d242944df985d637de0ad859f07d537d62ef83a89be706ac6f8c5fb053937be31886a29bdb03441254227853a089c33d86a09bd717f414e4de989e616e26f3c16517f936066c0816a9bcb04f40b54dcd81a237326f1c5fd053a35dc2124de181820c426efc73f0a51377609d816a9bb7164c1f54dd98b760a723a5c6a50e95375e0df842c8c7f192431f4dd59b9e109a321c6430d45374e0c0826c9ba310946e7c7130e913736287824a9b9714641254dbd878a0b5a6d4c50504790d761ae8dae8c9718bc3254da58e46183a6d0c58307b51d0e3a185b29b3f16cc6cbc73d0e1936466c78d8b9a5a03a26c4c0b102e935ce38e870a9abb015402b81a29aab061c38f4d4f81ce149c319874a9a9b11a46de4d358e4610e2698cc2108d230ca695c3ff08450d961b28bee9a4b143c1244d038b62118c2d94775881e35322a0c1c50a811dce14a8da48d0b07243424771805a362a3b7c5f51b2d1db62f68d908ed3118c6ae4767835234923b1c0311b411d860418d308eb70a446d4429b85160a6a15dc2a105751d561508d888e9f00ec6cf47478962340a3a2c2a31a691c5601c8d4e83ab070c0ea4709807e355237ec03b1ae5073e0e181ce84770a4411d4203838e080a100c1c704010ba615282e88d4f06d46954425881e1092163c2a3058d0b2e15182ca84c30a3c13041e3838a078a0f0c1c503c108f6148823c84730a4411c42e5854a0b9211fc291047d07460e181d084af072412b429985160a6214bc28b052d0ade15082b685670a84159433d854e0cf2164c2a305910cee153833a87bb10441ee4311882a0c42328c6a70ca11a9635386a48d071a9c34146338d4e18ca0c3c715030d193638a864c8da31c5436846998e2a1bf2318c7150c61190e38a8642801b1a6400646678d32199a315c6990c55187e34c861e8d171a6434546138e12184a382c7090e09) (ReplayFast.packedGroup 6 0x3e6a16cc41b083a2b8416c8ac49f53003c6974fa786d215526d8c03b05721aa407c80ff04aa3b446d84f019e0235827d2c73509a93e8e04482109c3f187c35f4a5b807a387a525ca4b1efe296a7c4c7250c1235c259ccb3907a62d2a511c1050a8a2b0a503ca231f12281a568c21f04322b427d0c10504ad3e361878f8c9f3f1cc435a8f629f3b12e41094f9b953a0b645564351883610641be83509f33004c697460f854a3e4c082860e9f2f11cc6974f95897213e27c9c3d316813e464f6832513953e3e4f1832513c93e36029847f05913e2e29e8cfd1aa13e2619289fa8c1f1b943074f878a7e155a6a3cd4705cd3e161e985ad13e10d461a98351002610fc6974f838c221aba7c0c3251419189e05286270c6e0462509c37d0585249620b8419124a283c1f98a129eff106420e8f7d8122130c17b40c9803202ea062c0c50192181a2d7ce330b5d3dee20d8419083a0b44169844500320bda67eccfd0aad39560658e548de71bcc3554ea3819614147514ddf8bf613f40da83291bbe0a727bcc5f90656363c6e7cdcf0a513dde2fd82989bbf377c3504ec1882e106c1e08ec09eeb016c1694f73924a247e1f8891e9c6b17c42c18e349da73b4c4854e6d9cda126a702c1891c093dc602981e09edf10dc19f4f2d80fa12a47964f6d822e18dc31346e78bb20f92344c6e70d113dae2bb83c29ed3164c1f24f6788b6290472781d29e973d2c12b4215846209d410a4f6380fa3d8a7b2c479009a0b227b1c4a905c92346255821d11a13a5623d8e949ec311e424e4f5b867a0e2c1e54f359e6a2b5a7acc46b0a7e358412a8f4b81f2197279acf3515453d2614d86170d3537fe6ff8d609e6b388c53c837b160d39960d58e649c3b1d6434a4b41820a2d026b5c46d1c392d062a2833e967f3cdc38f41db800e0714149829503ba076c32c8607094a01e410a4b2d825e01c258cc46d007a0ada58bc4ab09b52c56352875e95d31c8c39b4ac384ae2a26345865894bb06c414e4a578bee15e43af86a5053929562fb829c94a70f4c19f4a47809635aa51bc07d07a60b9a519c479009a126c0378329059128ae0e884d79aca135a003caa31eb611840038a33145628dc17d8f6103a6198432f87350c16291c5208b2d167e350c2d68b40948f28cc7b18a3795863cd456e8f5b146e28ac0038aa308c2074c32f860b15d2290623c8523093528de5808a4d14660be4515800715463d6c23081d30cba199435a862914822b1c78a8a8900f62b0c79a8add146e2b8a520cac304563cc2515ca2b146528d623c804d061e18241644a2b85622a8c5618a41145628d2520cac3042e3cc45518219158d28ee23081d29467001c56b8aa31eb6118451982b6946f12c418782e494671acc3338007154607547ad4007954600f401a8007146a28cc56b4a359586085c7988aa3148e086c7ac4a33954600f45618a2b85fe0bec7a48f58800f2a8c7ad8461000e28ac35f866703a128ae5618f5b154600bc7a58035007a000479a8a2b162a294c17e8b171eca2c62515cac31eb62a8c0178f4b006a000479a82ff05f2295452e8f6514ad001e56181eb154600bc01a803d1eb62b0c79a8a33145628d452082fb1476001c51b4f65861e0b2269bcf1b03a5001e18780071a7234da7b1c2ff16013d865618f3515b93d7e23c849a8c5702943158d429c53116c23c8523093638a426b4f5d9a720b92339c6730c523c527adcafd03da2b0a7accac3042e3cc456b8b01158e0bfc10c8a4c9eaf16b47974e1f9c3e0ada7aac0310572186c03746bb8c221aea798c293052a083c798820c8ddb18747a646458d1e1912367c6cf0dd93d4e08286069a8b35140984f519dfa19f43ad4f4f8d5e14fc39185549b730dec6dc4f4d809a01c2050c07b01413d2e79a829508ea11e40f4805914693d262ee82930bca0a5410b8f49088a13140f4801904193d261498295042e086c1078ac69e8f1acc7a2c66703a93d0e261809104293d0601781d49e7f3c043b44f3d8e9a1da279dc4b105c935a63038d6895132cfc0b28a889e73040429e833c9e4711747914e5188c239440ea4f37882a032c0c34f0f81fe3c3a791c53f1e453cd614a8f33892201940f44f31888a00640f44f2f88ce074c6b28d429e5b197433286610d6a18a439a82e501420ca426b4f2b88da3c8601e8f20858f11e41634f2987323c9e02d82d69e4b020c25882e69e4715dc1b985549e43074c33286b1056d3c7e17f81749e3b073c78dc62501413c6614982951e213c5e14982951c753c5603d80a48c4b18943304f1388e234ba788c08904193c3e08a8d4903a93c3623c8f0b809a0b2a784c039022a35246b04f078732121416b4f058a8a041419e4f0383a61554780c7230cc53bfe29f85549dfb13fc2934edb87723b6a77dc28d0b0a1c72346c68d0d353be62fd8def836a37ba77bc6a50b9522ce77b8ef9139a0ca44594ef986560c944554ef7916a273c19389f29c3b00f41598e1d03a53bd60e681cb04913bce2c285b29cef009c6048e769de300e40e74eef8c06375a776c5cf07513bae0df8603085d3ba60c6866e9caf032c72b4d6b80e235ac6b04ee782b6167c1f44ee5819a033c0134ee38c0210b2770c13b0b0a09aa76fc5ef07e21092731c1b7064e398a130c569024a098276ec1f71c793b6e090855f072925ce34888fd1c7a))) (q (ReplayFast.packedGroup 6 0x157c2b08986a16f06e40d681b3118942d61df83b913a942ce46f88e1076223a2858c3f307fa275a857c47120c142b624482d081df062c077415d868205747e250ab80ca3f4a767c5df0756414415785109d933b24767497d8242047c4be504da0ae413283cc18b20f1241e46d81a7120d42a647c8ece8c37117c30d50a7839a08c2852c5f70bf627e2851c0b301e54286240848b03e5427e2379060a13b17642ef84530a960d2c013506b889241aa849c5e50bb2178c2e89092a137010c05d509980be0b5284bc4bd0421425604781a2a127123c0f4507f93f20ed44f24e6b831239aa38bc2790e2e04ec4c84ec39d8627d283ac1bb20e941ce0ca82729de707344119021101134d60c590728ecb1d94779475d877e41fa3aac13d030d162620787550f5908fe2b0829101963cdc340875d0e3e08fc05185790b12162c0ee845d1a69424630c8752a11f1bbc3514131821e0fdc0984d459a8a15ea846c32511b9414682883aa8e2f043c38b508b877a2332844c7d90fae115a843c6d10d45421600e82d4a10706dc1938426853706ac14d8b1520bd4206223844d0a3504c60d38131053941fe08781b108020a6c098c69f0d4619043268130a0fb0cd43758edaa0f717642e8906ea0f3066c07b5077816241d67f78174a0e7066c07a5051a0a20ea2838c343074d41be27685b89b87047c6e1506d89da14ba835c44f0a35288e0e48a22a0d306ec0699067816203d2832c34705d60f92831c4b309f105a625e8fa2826305a409850618902128a288c5150a21417e2f585510af1341e1a38d06a0bb251446683bf1275416e2ec85df0686152a82cc3a7074604a416a5057855e0aac1d1505592820c9449c47e58fc61f9422b4dc3877a06cc0878dc31815414e2c6814707b541461a183cea09f07340e59006a09b049c1d4495992b2257a825c15106ad41262a885b0a08f0234108495d83260eaa4acc95d0aa22562386c1210e1941160808d4aa0870df41d54137821e04da820c3c10bea109a81fc4e90a5d40f67258512a07701a40f94e1f809a3c3470f806ea073016c18e50378bde0fec211503583120fa2819c9f9077e276a818c3ff1a31370608f8dc09fc3047c7f043978abe0e5a817c5f9084d18fe0d3863f026134d669a8556a03711e47284f71807a0ae27a5c3c1135d021e069808701163f1480d831c94770f3c1a083cc8df700bc51d804d1ad9193e01e8d608c4b006c03b417f88fe3dc20bcc6fb0d39028601a80a10c4a074a0b7c13d0c9e3a420b6c53f1e9504de0b6817702dd04ce09b8179026505a60bf8168a05b0dec6b5502b85aa036412341e188fe014c80681e0a053054c69350278bee1c360d8870ca04b014c7e35015810e4052811c04100ed285602b83aa91db23b44788a15077a2882810c15b04e5407e473901d93f20f044f94e4b81aa392a346c5f703621a32805c29d162a15ea477c04b0c3523b680588ef077623b2805c3c1077e2842306c1952016091a0a4c1490c19406e031839f05ad23e676188f8a0330f046c050178ac2047c6aa40c9801e032280ac1710175404e1dc8e0e9ae706e46b950118d1e0982801c01120053d560268f54a01f0ee46b8468d9da21a3414e4b73805a2dca806c66d0d7a35c2805c26f011e144a804c26f0425392e044824681df066c0774d738bfa392c14f47558b1a35ca053c01f0175028e2b0857a8007029c00180a28c3700c4037861b0ea9401e0688246a00b03440dd80f68c1f01f43075003803201da800c05b05a93ffe07c8ffd8a7e03fc12b4e6d9cda0ada052c117001602927fdc0ff1f5d3fe600c821094470a9c511460f8392183a737c45f1cdd28ae2338a2a9cef3bd473b4fcd836a3f326cfc3f11b3d3c3e01c8f0e9ea313fc7a84ed9835a3b6270ac5fb1c29385e0da8e169fab12047ea47ad835a1eb274dc1b71d353ece1f98fb29fef00e46b04a5386c6294a7fac0370571290622d8a409ab7116c6ad4f3785223cda76bc3f31dad3b0e1e08ec29fe706d47204e19836e38623b7c40f0edd28ee0178a3a9fe306ac14d4e3f835a38fa3b1c2a10ec53aa61168ea89fdf06240ca80f4829f053c1394f8b86d23e2a7f6c46905713fae289820c9fd30bbc06b831c9fcf120424185e69fcb070c7f1c6070cba073a7f0c56104bd0216044808504953f7e1a08d069a1727ac45883271395341e0a883e89a0b342c68383d31a093f760de842a9fb7177c2ec854b19fd3f6603182d29faf064c0c58174897712ec17b4fd5896611bc22b4fd389120b527e8c05f03453f3e6688b8901c62f227e6c2971b0e1d6a7e5c1bb019e068a7e4c0ff1a953f1e23d81e09f8b107406981a29f8706c409847ad87e6108a3d5c7ab0f5a115a43fc1ab036a06c443f4fc18e021b8a288c51108ad3efe1758fbd9cfe10b40c4818d07d617643374e9b817e0cac74d8d8e8627030419484fd06253eee04482129f7317442ec85b89f6f06fc07a4fb589fa3de27d9c13d1f6306b40b54f8b80723e2a7d7c53f04a93eb620b841913d6243c1ff89f094a704045294f7382ca01f404f4d4b8072352c6b04f6f88c2126a55dcf7312411d5e522816515751ba637487569b0317d46c04a3787a63dbc51b4d8d861e271a6a0c41b082e0f323a3c0ff0a7e3504791471583861c546c687469f571af43324f9b825e237a562c41b083a) (q (ReplayFast.packedGroup 6 0x5dc6f841199caa395c36886808227127c2508d7c800b046400281129fc7070c0258fe29bcf379c5e64f8b979a086463b4ebb88d63e2a757c1b91d5d26462638990938717d44e1488b835e222a743c56b20e126fe2f989be8c9314143244d078b2e341a6e3c5931c11348e2cd8eba958707245614d219d163a1a689ce8b1b8d285602d8a14990727cc4f683f31225312e1d583cc988f34845dc8d2304322f3a5ebcba918962f5c10c8c4686e3410c1b783711801310e192884297a7310c5e98c830142344a82acc271ad632924dbc9b9120a0fcc4db50259b4e0c0a3a3cceb19de338c64d874717f5374609a8643052d36be2ec85df0756322e0c983e894b711b452d409f82ca045c005809e86cb40941b28dae990f321c600837517dd321e1bc837719612f6e10c871497572eac5ed4c4b9752321a60dc5f91ba2149a5dbd05512852ea65d4821b176d2ea65d4821d18353076230804d1ad92ee6690821b1a452eae5dc8c1d043a2eaa5edcc8b17b6086462550b381a203c2855d0ab1be1423684688e6a1571d2c4154f3b81063cea850c469189d427e2358cf4a0d718247c64d319a6211ac2368cb0a0b731cc10d8ce6a0a333a41bd8bf8a08732c4654837317dd3d566118f55184141060978bfaa04b36bc1b4837b194d3f563918fc58a7a155a7accb8f16e2086c5bc4f2193b6271c19289d891af239446688d911ae234c75788e29e3b335c10d8c6e9d9f27cc6b989ac9d8f41e473580f71f8a4262761c9371d8d39360258d6c9773086c5dc406180c23ee26eac243212d370e2548c6c9adb00bc6b68d6098d700ec1bd8d4c96d701340258c5693cf01ec10c8f1c937b00e45b5499788ce35824c8c465187525de6738c7319d233945e48cb91d9a30ac5fc8c9908b6071c2558033054611e472681d292df309c10f8bc4920f30bc63b821b19e123c6634821b18412326611821b18d5144e464851290671a447094827879e1c5e82183cc8c3704f409d89968a2742dc483439d8362157c85c434f83ee395218bd0b3216a27741d989e682bb06e40d888e480c305740f88060847f26ac41389ac80c301840ae84f7047e0344011827903d6144a11fc15d00c2146428b9001209e08cc2798e250bbe368c11f8d3520a23b241e68bc919ca32e40f58c5b1856409401a86690cba075211fc0d1209e17942ec85e30bbe02a40768d27020e152a0aec06101a2413c27b84ed1c4a037c079907905fe0bf405480af213e14642ef815d055e0aac1d58ec7079a334465c8cc5061e20ca0aec5190bbe09e428981e52156009c76390e119ca32e46548b89009a186a030c285096613b403080f300e613dc71280df0bbe42f469a8fef02ba420485f8fd31faa08fc1d48ec90a3609e4107423f89da42fc0398fd30bbe13cc03a84f71c4a131c2f285e3075a0f3c1e683ab04f2437c1a08ee50346069418b89af11b226ac11f88270e2d0c5e47882971daa1a8c2fb8713062e3b4c3d68f90862f0a5c34d86910739057603080f303e201847f78d350bca3f140d284b309ee13b485e84f304f2083c701851501a6177c0798e2501be057428d8ec907520e9c18b8093069e24de42390c10f450d3e22b834f1a4d146e5e48ce5185631cc050c461014105761d683cf079a416c2888819052e1a6c348883d1a3205741c0c3f31071021e2ec85df0a95018603081f100c203ac07684ed015e02a417f8ea91c4a021c03990bd0bca178c2ef90bf1fa63b1c69390db020e24dc1c0851a926f0e1c1e7408784f2021c1e7851b11f323e476188e48a3733946548c2b19c62fe4639845f1e420ddc4ca81f712c5021e28a808680c313b417e84f31c4a12cc850851b01a60c7484f806103e524b61d48ec8921303fc7ac482b8bf6149a1b2c36517ed1c5e27d89af0e2e26ac46c90b70bea375411f4827864a268a38bc90111b116262fc8dd4847f17d40d9840f04f2168c2ec84fb12b625dc414882b104e24dc484892d13220a442b0811f0e2e04ec0fb8589047e26f44b789b2925b25dc4848dc3137524061e089aa91e341ac84088c91d9e232427d8901125a1a8c35085fd0e261cfc213852711e13b3e27d85f714aa1a8c3508ecf0e261cfc820852711cd3b3e835908109f624b42fb829d0d421cfc29389f28a4b17ec292496fa0ca1442245c5fb0a4a1d2c6f8406180c2122c739492d92de21d4510892d1c2a144476a40a184320282245c1cb0916424c28d80651d9d2406464829691e34074478439d928226644f58e1312c90576487890111f6384c479408781a617942f18389070e0f340438107073a0572871c94107822332870c3cf21be0e1a464d0b7036206ac46450df879e0d141e650dd8b0604f41fc83daa1b7176486cc15304e5435e0598fb69d8f0eb476350d5864e268a869c4f1214d434602981e29a5717ac1e08d2a8ecb1d9471e49c38bee270a763d04d1d912c5658a8ec6911706c40d3888a84c3098447050cf8372109a866c5612171432e01f8076a193062421650c7859e019a862c52b213d3b0e47c8ec3077e2762515c4ab14553e8629f8fa0938717ac4e1508da11a2392814c1572051430e0df80d301e943061e0883c980b00f401c8c04a17f112c228851aa17b0aac156906b2177034c18e49bf8bea17dc4df50b98bee402a067c0cf00cd35be026802f1add01860309092930f) (ReplayFast.packedGroup 6 0xcee7938e6a830b104c20a818505d627240c282eb082a27440c282eb058e2c2420a86c116b20cec20289c686770b1c1ad834106762d1a360c18505d61b0488846d78bfe41ba360c18505d610541e289c7081a101c22c8b09082a1ab62a889d288b33b8c3008593031e41bc8764185875a104489483c3078a116447182c71612104419789ef1cc2243c08785c702fa06142df8d4488b30f14892433b858e2c247e0833b16ba1b9417c82fd0d5e2c8453584691fe910165ac8379152d0f0e208840f13d50cbe4eb89f10aa227ba18cc50d20c10b86241856b08ad0b1e18c82e1058e148c5848415081e0f0c197835b06fa2d1419d8f6b0dc10cbe17083c3058e101c19743c3858e148c5848415081e0f0c36e832d0db61c0c88d837914e10f0e2038b0907860d6c1bc82c314590f0e584845d058e148c2d6911b0e061c1439b87511ac50b8658482c705c22c7c58482c705c244b218ccb09058e0b842918407082a103c57a832d0db61bdc22c835b06d60c64197c2c3147e1b7455c431988b20b8e1b98a7e85c3117488986d70d56449a163cb0905c60b8459182c706ea2d6a163c45d16460f0c5a982b30d52182436f82c706762cac8958b4885c30b8c18c8ad905fa2b9420a840f1612117454a82b30d561b5c196851d0d5e1c0c35486b5080e104436082e1159e129437a84f9159a168c201431985c60c0c19782e31612117420286d905661aa430482c715be2c24527845d0d5a038c518845d05661aa436f833b15e2289c18c46d985c62b6218cc05b08221034209840f07323ca47ba844705d60c6450c8359020e004c88e4405952a2b62197caf505c62c2422e83c315b10b8e2038411081e0cbc58182ff05f20b8c5328b4f1662445c36386c30e061b5c36c8a3d05860d6c202816515210b8e58482e30dc61b5435a8701222e29a41bc8a428e032cd41bc8a848dc7101c171835b05862c24371837914861b6451646e394d21b6451f42e3880e2c2417182c30e020cec37086e30dae1b1452786d9222e28e2380ca4f0586104c3809117165e28e436c86d50c123c344ea8b288e030b0c36386c30e061b5c36c8a3f05861044207840502ca28b236cc415081e2b22171c411081e0df417186e3067629845a28b2f151a445c0b286c70e061012171c4150822104c20786c50db229641718acf00f229241158ea71f3a0c7c6fb8a05078a280a36cc7010d8a104420786d893ab0e644ea46f5882a10447dd8fa31bee0c7c4e546f1808634ba197cb031612104420782ff05f20cbc1ad84590de21bd435a8701149e1b6688b8b35080a0594542432f880e2c2420a840f0db20dac5348b35222e1b0c36b832f01c60b0c51f46d9880e2c2420a840f08b21bc437a86b50db20cbc527911701c60b0c51c4ac981c60cba360c45d0d8208b488c82b70d521ad45678ac8a23300f45524f6b8dae0cb2360c45d149e00dc88b86c1056d2b3e20a8411010612c41744abd8952446436484d48dbb148c20a840f065a1b743338f40880f4484203847108e62b3c297852315792b3e2398b02957b1054208840f139e27cc7df89ec88b3104c2078f6a880f4484584845908e22af4535847316ba10442078acf02be2d642d684070e0e2cde33381d6959f29ac20a841116b20c1c567890b05d6243a567c165152d11668908471157a11cc5ae845916121054208840f00860bec5ac8b370b5a446436386c30d6a1c0c36b8731080e0cbc6a1815f01be085c10d84d9159d44868908ad8a25b10542078523065a1b6c381911b06f229fa895c39922520c0417586f2a22710542079112a253104420989e0a24f2c64159837515711bce20a841313910f0e209840f06de15dc15986f30785445e20a8411222d2a561ba837b1529449620889d6a2470dd45a7512194b62a9288dc411081e446a19dc411082614f419d46ad882a103c19786ad05653f0620884130a7a0d848908fc106754486208840f0b5a0d84201511f8116009a88ec1bf00ed446e2d68402a233105420884a905c101be037861f0db90b1e20a8413058d445e03e82e2a22b119c7fb51138a460cb2888c40f082a2732887c6030851080e3388081040604fc30345458a8a0952886c4a905cd442e1ff8e18a20b019488251098ba20c82883c6030a1a10b40c6832096c72d8c0f4510589220b52881c56d07513a4e1388e9281ab03541244f0388d63c0a2a4c5490a8e179a880c56b0bce15241d540d581aa084a356c6d90d592c562fb8b15053943fe0d4809b02d541962cb90649a9f06a46a74da9819636a287ec46f094543ee27e83290a4d43e62af83b90af543de3018532872f04841dc8396a1eb17e487a45c58b8a14a287ac1b70656109a789c0431e2543ce25b82f6a1e30b4485690ef891a179a876cfe7094543ae0de8174a1d30c1c7cb8302a1cf39cc1268519215943960e5824ea1b706d48554d49836a0a72088c0391ac23524088508599a62fd41b18ccea0a30ab4154844f088213e41805043a16a0c6a1bbcca519a60ddc5fa437186e2414482147d9889642123ebc7d70fb2009a860c4472131321e6438cab19de0dec5fd50bf8876111427c50bd86523be285bc2d1216b0b5c02f866ea0e30f4c65b4eab8352026c0b74181896a13e20bdc5d90b9a14c20bbc1f70bf613fc0bb823b02f6060475541778cfe3614349869b04da)))) (q (q (ReplayFast.packedGroup 6 0x1a7c1fa87591002417a011c0230f810ab641f8453106e212415582a9055e15441fd83668557005c4284023802e21442298023080220da011cb4708a61ea45a387fb109217ac2c2813b051a114c0d38acd0046113c3f783bd10a60aac3d980bf0f210aae1d982ab055a0abc3ba88611f7e101418d885d09f635521dec4150779113e2298acd034e0ecc578881b10a634647f8841510c21a8c0c383491669008e5a387fb109217ac2c2813b04c60a342298023089e084c3ef8b490fde2bc440d88531fe22cc420a869b0f221c740688ad91b9a218a5a4cacd034e04ec76e86970c9a3cdc87f88530f661e425a3c2a9055e0d9259fc1b11be1005e00b8b3e8ff7212422987fa802f0aa41568303002e0c0259fcb3f107d2d162298836967f114c41b82850f820ecc6db881a8ff715843fd48018ac2200257ac32b0a4d29762f78c031b2e3a4200bc023002e398471284f70175280e0308a6490ef17d43d6486b8dbe1d347e248698bee297235dc45d0d761d12382c1b70e0921962f78d491aee420a42ec413082221a23d8ceef0f611ece15582ad21751ec615482ad060602cc82847ab8c0614c2229c2a9055e0e1a224c41f07990ef62828b3e87670aa415783ad07660ef41bf8864877b0ef41d9c3ad05560abc1d983a50316415c2e7842f05521ec443b83bf06fe2d12220c4fd14050ece1d684530882113c22483b30f562bd443583bf10b90ece1d68af507650ef61de87b290cb21943d447a78bf614a21d9c7a7076620da5a2c86510c12cd606087908f670eec3d94b3181363992595cb2b18552cbe82d8c2a965731cc10c8bc8965306642f3464f88da193a591cf8305651cde7ea873685d3003436582e89643070c01a807d1c89135e017846709ae074a58fc47f21a12c762638bb896132f0c1e98bc6907702ec62343ed855a0abc40683ed1075192e3258fb29607311c3eb4af99a5a398a57ac2a9055e0dfa578c51905560ab406e832295cb143418d4adf82a23a2a56cc2ab055a13ec27e832310a52b3e7318e1b1ca921961e08864959b047c3fd468781ba1a1a564cf4b11b12af67448fd304990f862f383e1157315241ab4a9787320e1a54ac0d321ad12ce25984b50bcd2a461e0811f1d95139627a84e508ad285e6d184570972092a4ddc923137628448188a16951b06341254a85868a0e12534c4b914d129fe29f825694e3117c23d8e6c94d7173c2ef853294d33e74107808d04992996068824c94c3034c2df46cf835a0fcc212422d897208b47dd43118abe0ee4090832909fa030418886cf072919ce33988d08673013415386090c0e0ce47864a59888e10fc25146ed8dda19923aac0c103560a2c20a8df11bbe1a8c3aa86a10e7e1a8c36886310bf606d487d84fd0182116c18880e70952026c04b84db0d924432322c11f0c8a3f820b7c3f902dd293e28682cf0641290e10c8f2a83bf03e40e2853f01fe196c30381df1f5d28fe35186d1065213f40608e2701820ca435186a10c621cfc07390fb147b025451cc4c7060d28c620d8e58945b03440dd906694330d047734a058c0613c42984a03865242aa1a4c0d121ad05560aa834907cd17162f9869f0d421d6439f85c50af51946147811f0ca10db61b6836b180127862f8813d07f239924eac0c1217927466f9813b1d59272e33b867e8b8317041354887841a023484a483389fe17e487a832b1b9d1c162fc90f50656396a099c1330a8b06c47344105820a1512380c30321e60c2a37bc44b0886128a37ac8330d351bce22f90a08dc7111421e84a28dc3073487246dd852a180c28785e68db706c40da88868db3071c03d86068d83106c20e836e8d5b11ac7808fc48b8f178c2e985328b6304041b484598a7a0cfa203ccff0a650dbe24282d085eb00fc88f42e3837e10aa166c5b11c662952163c2eb1cf9061628a82cd064105f60be82f508520b1c0be818505ea171c2e786ad08b22c2420a82e3138d0b1e0be818505ea171c2e786ad08b20b1c2038b09082a34bc007842b03160ea469e836f138d1ab63608e968b8f105420989c908b30bd47df818486df2d441b98a9685c711641b782e288b3448c58e42f5882a103c17a89cc87870d342b5905885eb06140be8407081e0f0c15785c7069a20f42888459059a165c22b82f51cf91166288831b06420bd40cd910308ad0f0e0c282eb08b206161e1841308222784356817d030a0e9c360c18b08551ab60be85cf08510cbe3008428830b0f0c0be84070d5a0cbc214842b0b9e17440c582af082a104420989e1139620e41a183a90cde0b340c2432f878605f458484110852180419746ad82fa0634215418585da115a0bec17d0822103c0c289ea880b0c6c18e85df03360eaa0c2c405030a166c0be86ad0826103c1cc89e28d5b10140c284588b8f104c20789e28b370c6c18e85d91ce911661f283e70bb239ea202c415081e05f44e643ed82b60fb218cc6010b8d05f60be9129030a3ef4379817d961205f420382c7030a0c6422c84050d5a10542cd46ad8cde0c6c0c682cd085a180c25144599612101c163818502fa101483090c50a3a2b945818463157a16b457c4319881a3b8c202818d08b21ab418c866e8d5b105420889ca8b8f43246ed459b8d5a27422cbc5970b36115a0bec2c7075a0f140be45bf8a1a19ba0bec9dd0b8e05f42df900b1349) (q (ReplayFast.packedGroup 6 0x35c435f86b9001a1b1479281410c331fbc3fa434f8dc22074417827f050e20243ea81f70232395416d867f1b8e1a4c709882284f709ec41e8819053e378c351869b07e21b446c287f90dc2395c3248e551b523c943658619163d09ee3708291069e209442b85f1082a141470b8d490d461a6c34e86d11b0a1cf472b8e550c3e204c13d814f02b61f8c2be886d043a1c7474883d70fdd187e77d856110e90d3e37085ef069e35cc14f8de31c2e1a8c34d83f10c621b446c286a7005620c41dbce570c9239546d48f250d961b0c30f86b71e9a0edc6b8434f836e1b8440e834f101209ec0ad87d510463b7c6cf870b0e2236143178e55043a398a1a7c82d0dc214143fd85ef081e0a442b085cb05021a0c1a787d48f33373c40d8859145621ec3e58bd710de056c40a8585027620a43cc86e10a0a105414885f10fd21a6c38e87ef10092f5e3cc87cb03521b8405f858307f220a42f889e11c6e365c04a84c7214e1f9a515c81b0f32373c3e581a910b21b8414187e7013639043168d851caa07dc13c88149037373c40d82830dc200840e68015017613b45eb87830f6e1f6c0d487d5060e0b6c72b86d30d4a0a5a40dcdcf1036377c51587829bbf1e041de87890f3600840e68015042e02ec144815b0f2a160c1fc8ba91c6d1f46144815b0dc20a443f087b70fd61f6c3ea84110b0604f47f885050be21a6c38e87ef0fa1206e6e78021002a28ac05d828902b61b8405f81cb039a2b3462c8c6f192a309c5e282190fc21edc3f587d5103606a41544a2b839a085c2788c6f184e28ac66b4dd181fe3f926e7ce39108521463708789104621444044db788de13e2031c0631fa1368e1fc8eaa9b2f026c6f74d91829a05d26c5c091098608426c4c1bb1b11361e06d80269afb04f46d081791fe135de19581b71b210cfe080833e9ac7033c01343818f7e20641c08e649aab0f14217818b1d2d35168068b1e965b00b45964489891243ba50bc1511a260bac05a8302802f005c50b44e5802e1392696c0171d190bd600b82f48b2f005c2cb42e1802e0b82203c017080d053600b814c8227005c0894d2b802e40a2288c0170a21349e00b8fda9a4b005c73b4cff802e3b92621c0171d71302600b8da289bf005c26f4c03802e33fa3b9c0170ee52ee600b8d7c824f005c0934b5d802e349a013c017004d115e00b845687db1a7c34d868f0d220fb25adcfef012510c62d6843096b309f414387ba96a700e429f8f0296a30a0c4034b4f9062310c41e4ac381fe14fc5614b498f7e20e440c89e110992d1e0d88dd0968b17642994b35837641da594c6e1103220f4757883895e3065c59447a789fe1e9a1e1c44707852bae2c985b895bf17f48674a4f81b6293a36dc1b90db52b660da8df08dbb105c36e42cd81120b32566c17d15d52b2e0be8aca947f005c11986e11811287e1479016813f00cc04f49e788aa42724e5c03513cd219e0d38d2a90c713b418548618bee028a42fc1f704ee204a42ec1cd10ab3c7461347758eea31ba429c4ed188d119623284d490a3051c73c484981a619ba41fc1b5091520ee14f88379b0e08f2415c80902761ef233ec4ff0bf2365433e8af4903f07dc405480f8f7a0ffc412480d904a1e24193881c900320341ff8800901b1f1c1f887c890030fe443647fb8afa160c2c28ef28fdf1a6c6c286a3052202fc0da875b0fdb09740c347e98be235247f8878084d709ac3f6826c8f3b00bc7f142358dc20a443e8879d0fd2158434682350e391fb60ff85408de7025437947b3842e00840e6801510751e461c687928e9702e485346e18fda1e44370904f0f66203419387ef0f311b863c887ed0dc2072c0e6904f1dea349427d8799039a1e240dc874b0f0631bc613821b21551d2e3c482830f361d2c14087808dc320643c881b7081e1fb437081cb039a17f4400880f053e28fc77a824709f602f43fd87f8903709643e8480f8fde210a400c7ed0f2220040e581cd1dea349412385d920e62052406c6e1039607346928858900317f40db86e11bc60a7c51f880f02b621541f8827910b51e463c887ed0dc2215c3f7887309fa10540e581cd209e3bd412387970f66176405e819504e6200c40988250ff70a3c0e581cd0bf606d464a8c6f18b20994133c26704b2096c6aa47ef8396073469247df877640da3d9c7910fda1b843ef87b30f2d1f7e3c887ed0dc20cac19488568fbb1e0c19587e28f8338646f187b3864a1e323a5c3ff1bc51496292874b1eed053e0e6814e8f63217c3e287dd103e219c04d89e0888306d422046e181ba146437047a988aa110c228844b21111e463f68ef503960734123877f831a17442164775978a0864613471989fa0c9441546f3898e429a2e0c095214d0fb62e0825e82b7056c1f646e9873239ca2c0cd95139608922bfd0f90dd20e5a2bcc9f712220fe44f5445388da1bca227cbf906da2fea1c0c381107910161fb840107fa287a1f6c1cd0b3e09ca1dec1ab03521e221d9c3ff0b650d9e1958e42859b08a474942af81820c9c6c59082855b07dc5d942a9851604f47a440178552005c40642a984f221441548b4507ea0ab2154cb451092154415482af06cd0ab600b83ec855716042bf8718804715842bc401788a620dc00b82ad00461ec456f88490556206c2c282cd036a06c43bf42cd8aa217ac1d9829d059a) (ReplayFast.packedGroup 6 0xe3e065827b036e05042fc840f0dc207343828e5b084a0f541eb834f012a2ea41b3c3ad058a1b8427f82911ea2149c72e87490ab20e3479b811b04bb09741d487fc869f06dc37080bf0bf2103c27f82911cc61954316838f1b0a1c7411e825d1a89058e13d8141040220746f080cb036e1b8405f85f909fe058c34087491b2a08f477e852908f6116c1a78f2506ce1b1c36187051cb61c0c305842508120eec24e434f8dc202fc27f8681047a0c4c0298d951bc2020c2fc87491dfa14a422d82a5069e0d9e58b86c91e490d3e0af86e109fe17e43a4852908b612ac340823d081e0a4401081c1002a085c10e821b017618545d385430a821c7a0b1c6e1103a06dc05f863101ce03a42fc8713084a43d420782911bc20c4c03e834f071e0ebc0c3816308121bfc35a910d1e4a19f21a7c0bf09fe0d3c3a08d851b2a08f47928d391ae10d3e27f8efd0a52443469c8f0c84f71e24100879b0f1a032c370814109fe1f0414f81b921561a8c34d86a10da2361439f8e571caa1e9c16d845b04f61e0421383f30f0e3c940fb86b51a6508060a080cb0bf2103c37084ff052208043c687890f8235cc14f81b921560fec1f885a9075a1a8c34d878f0f2a1c7436885590c920b141c68ec50f2508060a080cb0bf21b8427f80bf036e08041a785270b120d9c6cf87490e8218c43688d8501d200ac37083b710390d3e1a786e107fe02fc6bb806909fe3de424a81cb03e50d3e37084ff017e17e440e834f1bf61b8405f81b7039612541de86d30c6640ec07443bd8dc202fc27f834f0d0208f46ca84c9099a13442fc840f052207046f08313054a020c0298415077a398c74d862d07e216a438e86150aca158c6a244158dc21a046ca8de101060a9405f84ff047a11ec26484cd0bf2103c14881c11aee0fc42d48f250c2a1c7c361855b0e4d0ef634b86e10522070401586731e2a1614310871f040609aa1a7c4c909a206dc38986310da23b7c07480e70056378403e8d468233133426884ff036e02fc2fc840f05221a8c34d87130c62361487a842501d2039c6ca823d0b5200ac03d847b02321c72100c6e1028213fc06580bf0bf2103c148910b21b63be43e08d73053e20ec26884cd0b521a8c34d86a10e3a18c46c2873f08fa1a9c6ca87a7005601ec08cc5730c45032e10086e1023202fc0a080cb09fe0d3c3de87cf21b63be426384d1012a429c3db434f850208043708119017e050428e844308a2073427c87a9188e025477c88188403046406587bf0b461b8405f814109fe009400e8021039a0054143834f21b63be426380951605046606581410dc21e043c682010f3609fc143834f0f0e1e0c0fb8177023215f42c682db1c121e52100c6e109fe1e24140878309a242ac0d8877c81971b840a084ff040213bc3c687970f0e170430f879b0bda04ec37080cb082a0ef43c4829d0d461a6c79b8d851df608f412e87848c3f0a0c3c145c182761b8427f8dd303ee1e6c72a86010cfe3614349874104da16ec2be8527098e16e2277c141040213bc0d486e1017e1704073862d1b0a3654370881f0f511706012801d0042005404d87d689df20640a0827d8dc202fc27f90db0de63be2100c20109de09f442644ef804a007401080150fae050410084270dc202fc04d8ef904f220ba213c15f0dc200840e680150f3609f405d87830f122c7470a420182b6050421382750401109e370814109fe02fc74082750f5108062f686e10f2a1e0c2c183f909a21d0c3b641418f32210c0a08201084e13bc13a881289df17042778275101113be6f183ff07e6187c40b88110bfe13bc575461f82b609f443845c18f762d640ad87cf0f7a20046f14427884e08040a088430f32192c3df81b70dc2170430f809b1c8218bc38886a11c7e0a7c41788090b2a3bca2e0c3f30b82378c3ea464b8dc202fc3f188130f9220946cb85e90be221e42ca906e8c3f1f4c0ad87e08b8306dc370809b0c963902213c20102821e643c087970f0e056c3ca83f31bc61e22100c1410f321b8414882010f021e343cb81ad0276105406587891ae60a7c6f186a307fe0fcc1fe86d1030e1e6c3ca878f1cae19241c7859305b6381c3c942018c3e109c10b814110861adc10084f10b8108060e087bd0ef2080441746b78506109a2e0c6e10bfa170470b461f8f3220f2213c61f02821e6437087810f1a1e5c3c181ad027607dc08c8e5505b61a0433f87130da23cdc34986491c6216ec2be858d084a109c3ca83fd071e0f943c783410f25187e0a087990dc2187c42b87e30f9207dc0d4809b1caa386c720461f8dc202fc0a0861f0f8620743ed85fd1b2d187e370861f0f6e1f542fe8d73053e378c70b86a30d360fcc04c86310da236141db86a68c3f1b840fb8acf1caa026c6c28deb0f79050642187990dc205043c687970f12105428285fd1ae60a7c6f186a30d361b4472b864905b609ec3cd83fb07e21e3c3ca815102b60f9c3c383410f223bea13dc6e104fe0a1c6e387870f063abc3ca41418dc209ec1a7814110f2215c13f828710261f8c0fb81191caa0b6c33f8dc70d26384c43641418dc207342fe8e17012a050442d828710a61f6a0a0c6e10bfa385c14f86a30c621a9c015869b1b0a1b446f18d730a0a395c3248e551b5201f40a083d5076d050602682a5053e1a942fe840f0dc20a440e085cb071a))) (q (q (ReplayFast.packedGroup 6 0x38e443c829f0d361a746c286770472039c75080e5044200bc025827a81cf025417582de81331b840fb80bf039a032c56586e10522061c04c880681971b840fb86810d2e08ec2e18e3080a3003437080bf05220a0413a828300a2205c3e781b502762b3443e85f71a921a8c0c38b510133047c3da40978dc213fc7df88790656032c70c4051850620ba006c78b000203a4006850d09e22b3429a8a050e96429c2f480951032039c37080bf053a1a8c31880e50f7e014413a880a80a31934370829102763b640b3818702561eba006c0e9042e0004186828104ea003441487cb102a06d42f8829d02761614351869d0c9a1cf4028886f05d63efc43983ff1f6228f41d940518be20a7434e873d0d461a642c283f913c20f7471b8d031ab21b240a7400d81d2000413a8281042e0c34370800d0f7620246f9910b0d461a6c40986991b0a3efc6ca88110ec20f72006c5ed0dc213fc074800104ea0a0410b80bf061a0a442c28119001a06d46f886a30d361a946c2875b00a21f1c208814704061ee2028c6e109fe06d46f8869b1b0a1d6c35286a30b0a17b405f813b00a22b34370829104061ffa028c13b1be21a7439e869b0d221a8c34c85850bda1b8427f829108220fe415483dd0e3a340c02882a504d500362f686e1017e0a440e081cb0ef21ef44158823035210441fc81410c9a1a640c38ddd1b5a0f746d080fd012e02640a786cb0d16199c00681cf00a2048c0828c10829f3cec7b18764828316142f686e109fe0a4434086970e3e1d6c770825b0fe104662f686e109fe00041408fbf01ce046434086970d4636543ad8df104fa209208cc00105023efc07386e109fe02fc38981411be2046441b4141904a203c6c7411980020a047df80e70b0a17b437084ff017e0a446f886a502321f2409d814102fa080c401414180023efc0b141198d421cfc2f684ff0656442c77e81190a5103a62d180010282053c074825d0512056c400425d84ee143400e844b04ba20f4175815107ce0fec18d8e7110690b7e33782af832a06340ba40e98282053c00080e9055e39fc716857d103200040da8e37098e14d2157c27704bb009400e8021002a1f5c594880a81d3053c3df85a30512056c3d4809b01d2209441185ef027a0e02074c09b02b603a20a7c51d00020c3401080151c723efc05d814f0faa1edc3f081b50be20a744f083f90b061a8c34e8e370d321cf41ee8d0304b9053e3018fbf1c7214340a787bd104604f41fc90ff0c8e1be41ee82db0cde08d60c6842c829f168c14481cd036a17c414e869d0e7a053c3e3823516620abc09c82dd8afa09ca157cb1d0b6508d630185a3003a112c2009107085236f43d8414f836a17c4301801d0896053c71a8da307ea441c2148dbd0f89053e0e68b1c8283168c00086e1088611440e684f9046a311c3d9885d012a057c1578fbf1c1a366c2f4814f05ba13fc26881411862327c5ff8ced1d4a20fc07f881108c20fd46a542dd8dc220a44378815036a1bd414e42af82be1b8405f81cd055e20a44398277036a20540fb8ea117d2305c6338c7509a603fc1fd8d4a855f1b84268832b10be160211ac6e1159a000422a844308a2112c3f387d509fe17b40da8df10d461a84389873f046a1f743f28efd0a5238fc08c42358dc206d46f8869b1b0a36542f68fbf0fc2160c11a40cb8196436a13ec40f0dc202fc148828104ea1ef4404882b1dc2099c3f8427b8c2619944cb425d9ec61b246ac42038fda172a100c3b90e19058e439879704fa20920a0c8510fa9039e0db81a90f91032e37086a10e7e1e9c42683ff023100ae1fc8d7c8003000401588428003000413c8283050a20c43d4880b10321e2c0da86e1019607dc2dd85f71caa19fc3498e3102761f32000c78b0002039c13b82810282216c41788170fd60c9c0da80cb10f217a47064141906238e4000878b064e20343f18813036a17c406540e78f7e21343c5883101ce056c13a81410d461fa440c4141835219340a087d51046026c1fc8de482831f4404d80e993c220e2073c78b00021b84282817d1032202c2f887e902761a6c30c8efa81971b840fb8ea3053900ae000878b065220c2000c6e10522050427f80cb081e17e4100827b017e06dc073800121b63be414f883b0d461a6c35086311b0a1cfc3538d950f4e00ac02584ab043a116c23d84db0e621ce439986710cd21874314860b11a23a540388f15093a04ec133864481cf06dc05f85f9081e13fc36986cd1ca61a0c31987411b2a08f407480e71dfa14a4025802b0956116c26d87310e7219c4334861d0c52234474a80711e2a04ec32840018282080413d881d019606dc37085f9081e13fc6f0831302c60e3c0008c1b0b120f541eb836680031b841d782dd05be0a9405f81c10002363c6bb8e9b1f6a1c2c015804d08b611e437c84db1abe1cc42c3820306720f6a000c6e1075e06dc1f983d507ae0004731834f0c5e1c448174001854a06dc37080bf0bf2103c27f8291000220cc81782af08b61c2c015804d1b0a1a4438e867304d608f2000c2c50bf2103c37084ff05220eb400085291a7e1d243a08559071a3cdc6c2811b04ba08f2000c45b08f2350c39887390e661824314860b1e2a127400083b505950ebe16f81b7017e17e427f8d95159e1a046c287130c621d0436780e91dfa14a4015845b0c55) (ReplayFast.packedGroup 6 0xbfc0c8817505f204fc20e811915362d0c59d81ad14dd04660918119027e11ac6a082ff03220684078819901320bfc0c8817505f20d6c0e081cb14be2a2c587820382ca3f220e5c41708321074459842109da15e20e0c199032205d420e8b3d1526299c59981ad82ca05de187890a823307c408c413f95c21b0408c4123824604fc08c86c11505002e886800b08b105ae2358f8682472a9c09f809906b6048c0b5817708d62a047b881ad0a7e29f20d6c46b1f0505de09f8a9a82d704fc54d813f0b5a2a62091ca9901320a8c0e185d30bb616e420c846702d60df454d8a75151e16b423f853d13e22a3c1e98a871efe0bec0918a7682d7174c2ed85b9153616b40b1c1631525048e09184ab1abd058e20b89f708422a2a0a1c9fd0836050c1da89e88287105c4fb413f827e2b0454e8abf08c607142d6814302ee058c5578f7f153e3dec55682a308fe195c6af86b1043a354c52282fb1555058e5608177038a2afc0b5816282ef14fc554416b8836107423a847f05a22ab20b1c2a502862b04231815b8cb63cf20a1c4a909562abc7bf8a9e827f04fc233846b16bd04fe5858099082e106c09f8335079a0e0a09fc039027e026401c835b1ac2198c39181430b5a2d2c589837d01fe14fc5aa8f091d8215520a1c09906b6155c29f8ad4827f02641ad8e211ac22c9c5928b0d0cc616b429f861082332c2c08c8aff01ce02641ad812b954e388456d411995fe176c2e985c702320bfc2dc8417083a2bb458285230b5a281a08ccaff01ce02641ad8aa714a229ec0b28d4b01fe2b52082c89511220fc444940998232176c2e9841b083210742dc810521e60be400f8353013204ac5a6835f164d04ae1b0813e8133174c2ed81190b72041420e82fd05b6131c27681a1082e064420c8099141627fc506816301ea22ea04cc1430ba6176c08c85b909da13dc08282db083a0bf409581a1082e06441f98a01129a05ac04c815a82d7068420b819114be026c0adc0f5117904ae26381a1082e064420e89211232248c0b180f5111d04660a181190382249208cc4170832101408c83ef07ea24ba08cc419082e101449483fb124d04160a184170832041408c812b02b610141fe84ed1439056e20c890e82570fbc1fa83f7125e13b44954119820a105c20c811907ee0ff44f54119820a04640a1841702560c94488412b882e106420e891d07de246a08ccb4306f2056a082c4c70286105c20c841d03822494276816b0232248448c8923064a13f408289b68233050c0e0892509da131c20b8419083a04641f981ad13fe04ac50684fd215626da08cc4c702860704492841709da284427b894d0832282c1ea841d082e280427e85e3034209e44dc89a102ee1dac4e8896d061e07d408c416b8286070449284ed09ee178c0d084170836103420c841d145205ac4a68279124228045058a09142226e44d0813d09fa37cc2fd858d13a21a8c34d817703ea1a6438e896d07be0e4408c41c18286105c20c81c1123e24820e0c41708320ffc1fc8a0a82d7106485881431219058e27e83250bf237846bf8af482b7058c0ad4167807239420a1c3c90285058e54d836106ea2a3c1a88a8082b70dac549414f85fe2d520a1c15f082e106c8548b5715262adc5888379028311ac7e4413f86ea2c6a09cc3fb07de254a095c419083a3e044ff41238256048c7bf8ad1157e087454f41239672087c091412b94da2914531821b07a6292a091caaf07a62ad208cc24f03b20b62082c1b9215503a630e8b2c81cf11742308ac081cb0eec60540cb83621a34866811f03b2125481d9026818f054468982bf142d027627084e908ad026619383291421025e2408471215a0b547438fa880a311a41ba85ad1f060aea006c4ff09150006370800d00a21e6c13c828505061e243c387810f0606ac09d80010d2e1a8c6ec8e308003193437080970186031c0c18051001a1e6c1418783050a1e0413c8787027607dc3c481ab0042005405d87770382073414b87850d3a0fb433b825104a600045d1816b02ce2eec11280391b4a1da2000c051001a1e6c13c878705061e0c142878102761b843c481ab052e1a6c3488e310b16384c3ca8785012e060c1f682510186031c0fb877700020c340e081cd013a0ba41758c6c812f0144006879b05061e0c142878104f21e1c09d86e103ee1e240d5829101960a5c3be87850d36047c6c281870b9208ea028c0510dc202fc0008021002a025c13c82850176039404c87b70f7607dc0738d490d363614348823b1c26170c3e38e310272380a073c2850bee1f3204cc0510f52014404b8279050a008400a80bb01ca026400080e7052e1a8c0748139027a380c40840e981361b8405f82910c9a18c40b387671fe605f40c3812b0f3d039e04d8051012e0a14010801501761b840e682ac81cb026437080bf0522072c0e687d510561ef4404809b03ee032c5248bb51762061c12c87f0813306d40d487bc812f003404b81b5105d025e028800d012e205c0ad827710e21f3c09e87eb0136104441786e1017e0a4404c8767052e1a8c326818702ce04ac3da4099905e18bc3508d490bee21f204bc051001a1fac37080bf000207dc04c813b0286051c09f87cf10e220bc04b80e50c5a18bc6c286a1047616f46a44097905e000443d80971be1039641786e103ee1dec05f81c10a1a)) (q (ReplayFast.packedGroup 6 0x6ec69a8fb71b16298471d826304e23c5c06f851d04f240fc13785cf02c63dd416a838b08ea0cdc15a82c306b6050404f861f06fa30aa04fc38b08c212cc1cc85e70b1200e46b0865d0cca1b7c31c8629013e2f0c5e38f93177916266008bed0b3a2fda259cc9917922fe41018ce2856b147469885890966388415a859f80762f7a2c4c35b079e0dc2259c38b195232c464883990b3a329a19bc8f906b628642c48141066e30b45fd84b319dd05066178ceb193a2ff46798de7028116266138bf5178a325466a8cd308c2080a259c57702cd09be28e85330966177c0b1c58907523b246728c2b1972331462d8cd108c2058c7af416991b624044e040cf819e36d40f6852e819f14bc10b81cd01be07b40f8859902d2022478887ab04c609bc2cf83cd079e0e2c1ad9079090202bc0138047019e0e6430a861f1ada188e233909e8c3f307c614859d186518565be8b910b3a2e1a2f3cc9b19de167466d459f842e1664788826f04c605a43d58f19012a07c424f8d8b04e214c42ff85e71d8e06ec1f586150c3e2fe464c8ce7185633a42cf91148c3f17e419b8619a0822e2a30acc2719ae2fd466c8cd1192a334c23585ad0d0917e647588d9118e278447145ed8d5a05ac64b45e79dd6037c28e85cf20f20ea47648cc519a22e2465c8c2b005e01ba2f1d059033619ba2edc8a7116e1a3445245d3833607b4126408f811e40222e4c34d0975131626284568b8f128424f85d70226072c144457b8be615ea2ccc1f101e511b6234846d13223142266c2730b3213322e1c46f21fa42fc2db85b504b517067d188548b7b033462145bb9e6a041a2a1c4852205072e14981c10396150a2d9c5e1033a0ea22d4c09d096a28c22cfc0ff02d916767d086891e09162e2cc82728903437c085426b890209aa2c4c3cf0e2e0c0a138c4c104e1161e05481268b07167c8104581a1b20a22228c451088613e22bec4d9011209dc106427184e2083a2b9c25906a9159e177866e8acb14bc0798e6b1d5213b42a4856384e60a222a4c5cd16890a6e2b0829a84a33cc40c69047088a094225ac4b50a87166422b4541946215b422b452987e2297215ace23056a106c3548c4f17ce3ffc61a452791f23b32284c37917a913be48690a913ba27646c089d689d325d44d78ed111b106ce0d9888289b709641c344cd8b3a115a25fcda7061112ce04c82d484c33b44130448f877e417a245c4b908ad122611986e1052a084c093848184de068a23fc5b50b6e070223ec06120c5117e54b83cc822f33f408b4459824e3f62225cfa50e5110e686f8c4a8867026c481442789b20922212c05b220a2af220ec4790837117c736441980721ab220bc055207110565dc85b888230a4c13c82710c0a08e2207cc25185a30a408c8ba4881b33b46658bcf0232337a204c96f19ad0fb666b8c2719a62f140eb8165014a19921f1c18f033e03d21f0c49f01390c9e193889a815b02b4183809104610f7e2cb83e487b7173c2ef853081cf00e423381d30cc21cd40738c851eae31fa073c46701ce16b466940a5806618e431480a487af03fc64b400381fe000a193c32712710f562ee83ea8793232465f43bd985a31d410d8cec835b0f140d64327864e25021dbc46b1fed0ed679681d68703085c62383811b4d0ece57484d4875f35942184391861e22aa1c7c2a3054e32da1c6c061051104ae284812a87033b9c7be400380663db400142f7897e0bda1b5c3e315e10d9e452832712f10d7e86a88a686a322e44e9832713ed01f603e81650066189a1a7c59707d50ce623185ad0e6e10c208cc10102ca00cc08c8635022d002e6198c251862303c6168c29038a118c25482a507a614f438d84390d8a1b9400542f385e60f9a19bc4210af10cc607a8fef05d3042c67f42e5928a24f41da894084af0ffc1f8890e82af055c0a98026835b10ac214818b1dd9058620081ac809f11a401b853f054603fc1bd8d53027e0b6435486af034e35340b080f90e463fec12b8557023e16142f585b30eca1cf436c804f0ca50b7e01981651aa10b661bd86fd1b3a3fb2158c50d0cde0c7c82342ad877e159a04cc09909110aa604c84b284fb02641f0427b81322ae2135c099110d097604c910084b70264876425981321522129c09921e1094604c8b62849f02647e5423981323f9a083c099020d088604c8d5c843b026424741cb813235d20e0c0990bcd068e04c81a2835b17ac824406f861e0134037833080c7026403182d48133026457d41a188660b920ccc3370ac60e520c8c0351e35058e69d8f8c829f038c60e4143805e291a09fc4691b7104ae2708530824721ac52941198d6a1b7c51b40e784362c5a04ccd41013204ac2d18417083606440cc8ec9027e2d5c0ba85ad029d02666a080990712174c2ed81430b720bfc08c8417083607b4764812315fe039c53d8d4101320d6c588820314cd050e04c8d41024604641ad8163007207b40a18aff16ae2c440b58f450ea5048e0d08aab1a8204640ec8ac1158a048c55f85ad0359048e17c8123156506b66a08ab70bb6174c2dc81428343350404c82b1071105de0af84d8827f105c20c85791f5a0fcc1f8891682330464095c09906b634c40954123882e10745578ab7061e10844e6411982460be417f813f0322066420e8175023229cc5598aaf0eae05da08cc1990246) (ReplayFast.packedGroup 6 0x32c4610816717dd19e61b8867900661b1c35b86e50aee1e4a179c22b05e51e5e1798f328ee70f3451d87728d6f2f7c6b58bee849343140f6824885e7372c17940dda1ce036406e82d285e70bcc882843b205501ee35b846f098e08bc11581ed0946121410b879717de31a45df8c2116fe31546518c9100f60a8c07f879c8f1f1e3c442479b878a3a3a3ccca3f048d1e1e6078d6b18a91ade11780f30d6d080e3c38d310f2e2fbc610820319211e5e3c48f2b174a2a845528c1f17be013c61146b783e6076411782170bb61e5c1ad87870f121e0c82a80e316fe35ac35b4797990e1e322edc5db11091e563c4857717fa1e4e617902d19591e4643f8a548f1f229406588a68f1b269446f89dd0d1a25ea3c5c03100762d9a165c38b05951e266198f2b19610bce6e5910505e643041234787974a35ac5df46fd842e23e433c4037806e35ac37e4785947e092a3c1cc2d1e5632aa192c9fb13ee0c944e940d781ae361a3c0c05d064115a64c3898d0ad2286a3bec08718111dee4918905111e110448c45c58b8a2cfa3bcc45308d611846804777917227ec19489d28ee725741f3476da11e0e5a3b3c5cf0ecd1dae0a883e687eb24bc1fa89268ecf175c2ef85408bc3175c2ef85e10a811d9604c845689ab10dc26a476188ce050a232cfa50cc1029e00980a684d7411c135437586ea16b42324757926225148668932836b06d486647558226359a13ec39b04f910ce21988a68e9319bc38d80db05ad04a6094874888cb119415d4753984e388c652474f973e038c5fa474b94b62e923a4c0db218d172627380010b92300a19bcf19066e3eea3a1c8991ae6227a1afc35f135511966ab84648caf150c22b82e10cad1d062878690875f119c1d781d286df42d41b7433986c20ce239bc1bf21651cce16b90e71ff11cc67118b708e532e3c5b8821f16c91c9e1fc88be82d32b240b4471b8a220c6a2c1cdf1053a26fc51043fb880a0fec2c146c9889a1b2238bc91113d600ac4fb41678aee059a0b7c5eb02dd19de33b86e51ad6167a388c5d108511c365f48bdf04362ffa2b2c56518c11c2e2918cec8a17148c5ff417182e605c40d1409d813a142c24942398b2a08e2382cde719d51bfe23d8c568dfb39bc61746cf842e1b3a019c03700651b9669886e48c3f37d430f46f9927a23341dc89448deb3eac6b846f39b96369c3434037807a00da1fec3fd07f6245a372c6771ad60ae46198f4f183d1b4e5fa837919b11b3e6c58c46868f0d1c1ef46cd9da624421b6c36d089e0dcc67746cb828211fa364c43f09f11b1e6198c7b17a2290c65846c58a220c82361cc09049900ce5df803317dd00de01b8ba48d832a5c1e746b78d6e2f7a35fc2d9183d1ae66198ba50d6f1d3c60f42018bee0802353c0ff0d091a0e0668b5a802f1a2c00b425183621a0a120c24104a111f6273847c88b31f6422c43e1813e0f8216cc03b05b1008e2fb80228d233bd469642f38d161dca0acc15905e503962fa80e4813b027404fc09f00011a2e8278000843b076410e468986521d52342c2a516411a0e27f90aa8d032f7c5f48219173d08461088b2a8cff2f7c5ff821f173d19f66118c25181e309c2448c16898b139c00084c48cf30dc43234677996232446108b5317dd19ce0138cff16b519c601a8d368caf09641d34655875a24b2314c8190fea18a43d145af8be216ba329c25907bd192e09383a68a070d041f344c598061312273c4e703e2140a2ffc07516ba049c08383aa813f027c05990d280cf049c1cc80668a07428c04f44e78a06027a26fc4e70bfe137c5dc8a308a8315040e046358c5a192204fc635013e192646689451262032c4994647995235ac61546459276422c4a042ad834e0ab22d7c5af053918d604f83ad1dd618b2319c5f7053118be1ad83ce89d30534274462da1c6251210ec007043916f64998d19128115e64a3893311e6278449f43d587ea254212bc57904ae245c1f989f081e306fc0784197832e0f5208cc36302310cc61ff890c849f34d419840ef816206ec6c180ef1c0a03c412785bc8c57237c4d2897b0c53047c5a34627990a0864622461f84ba440c22b461988a62c8a30acbd11866086463d45c79972334462d8c73091233122cecbbf18420864634458997d6323c1bc8c8c8b070fbc494456598a6303a0fec1fd14fd13a60ab828889831864671448989621222259c58305111226041830f1eba3e32027c74f009d0cde26081c0856b2934580821f154509be6158b8919ca307465c416788f6059a0b1c40f17bd050610b8f1702c5027e1378141013e373410b82b50162159215ac26f0282025404f82171cd60ad4296852b016213b417e82891bee085c2b18b490b8d0ad61378e6b0282027c10b817b0162158c2ff8297a0f614c2137c141012a027c10b81f10a5e152405884ed05fa0a247778df7042e0a242b18d2b0bf220f442387bf203220e20f7cc2b14b632a20a0c0f3013e07c42a48141042e3fbc2768b350ac5058e5638eb11499050604f8c46819f11d423d847905aa315a04fc51d03ea033c263809f012a3aa41128db51dde19e433d868f0d4205046da81d901a203dc0d2829709d1050675481e701a2022425c821700ea07bc07682ff09123c9c76483cd197233946158c05083a32a204fc0f3019e12e410b81eb1b6a411c03981f101ea))))) (q (q (q (ReplayFast.packedGroup 6 0xa2407b83a08adf321c17987b68743098c27382fb217637dc76a823f211a1a3431986a30e260e8412b87468743139c3668ed5075a209c1e783cd0db60e6c1ad838b0f56179a120c7bb19a903de73581bf1bae03dc2e682410ac5005e07987b303e607946bd900520f239ac34580d12146139c1d087b9002e11cc17e80a9015e0fac013848104ae0e2447c8ce2874303cc0f981e503ce35ec83c8e6b0d16428c05480af004e042c1d082791b663a1416a90790add1eee6138b85183a32d22b7c0df08723b0c13743a181e61ecc6bd90051cd6139c06f85630c0a090c0e082590ade0e841a2839b11f209ba3dcc27900c208b46f647b78f261cc47aa8e23183a328a3dac945126224cc34688cc8f6717641668dec881b103c20686ad043e2f1a37cc3ad22061be222dc46308b633ca092c97d11c2049446a47b18956370a2a3caeb05ee16e21d0c3a1091a151c2b7444b88b6148c2258a40853724ec4988933128a23cc14d894688db11b461d43ab86da0eaa3d7c3f3127d11a62348f828f57262c47f83f913111ea63118c3108b630ba3d3c97f0db721dc7c8440b82ca102a0a0c2ff02810f9e1f382568bc323d42f041b38db606ca343c6db0d0e06bc454478d995e388c618472d83361bfe08580d68d0f1b6c0d988da8c9f30ac65486871c9e193a35ec6bd0e5a193c32e865f0c12182c37f8cbd1ae2317a396c78d185d1af66518c551ae21af43968f5f19591e8e3c9879f8aee1e3a3cecf8b185d1e665388c0e8f2b007c1a2864a8f1b308c3c68c0e8f2730bc7118cac8f1f32c47118c328f1b3e247af441d97822f3420e8bbe8dff126c7af86fe893b0acc52d86af0d561c8c305849d189e3bfc61a449d893a10d423d855518291e2627185408e971bec0b2874b177d06ce0db81b2829b0004013814d01751dfe3bf8caa8e631cc45bf47878f0e30845f78fc919211e1e71186bf18651dfe7118c2c8ecb333467783d319c10aa615487648efb2dfc0718bbe8da71b4c6584711926a35cc4a646fb8d021ada369cbef1922242461046bf9c461afc5ef46c390fe231203ecbc519862fd403e8cd28d4f13c4006414f829e334a343cce518b611ec7b746538ace334a323c4f1008d01c630e800900e105360a6810a826317dc098405d8d0e0172063c68b0d85027e04f80c6856b050415a4241832a0902122c4bd0489122e0e6848a87f70004273884287db10241f64267851a099a027c17d009d019e007806682630efc09843f595760fec1fa45e192aa25441fc88f68a4b174477444e5984e296c6524017a17e1b2400b44898be6353a227c89d129224d4220894e848b0914823436d8b9e17821a5c77d04950ba618d877f0639065e22381970ca50b9e75d8cce8493105c03b41cf86da113c674837919c504663698cd280fb0464667407b81ae1444337404780f613dc00682ff05f211cc10b807d008207c403b8047082e08ac13a86a71d7a01041cf879900ee016c20b87770df6122433e857708ba15340e185c703a2284c32e838f0dca1e3c0e789ad11ce032c4c041cf892e0ca432d899303fe258203ec00d050201ec27b82ff05f211cc10b84c703e62d8424a84a3218a121418d822b049201f45b087770cfa073c32e86b5045e0b9c360856707f23c945f9816517850b9e45188ab116a229c2828524845f22344898329121501f65fa8b85196a330c6138c9518de2dac3c3407b8456003417f81eb16c207b417c8473042e131c14087970f121e0c3bc814f06f20d2c27282bf00f60df4372840f039e11ac32e86650cbe182435a861d0c1601f425880831e760b9c187907080fb2e0c6648a331965017618d831d00ba424a03dc14f0ef21e0c000822f00f63af418d831d00ba0ba203dc3790aee01ec6648bcd025e01f2272d0e9001e424c18d877b02ca2f046c68bc286971e5c0ec82ff00023acc0f381e511661394323878d057e0df41a546478e22152c2e685d90c8d1c462e785df0c8f2a34216434b8706191c1a1834b1d921c44692414f979633ac6168b8b029e32ea3c4cb85196a0134353478781060a8c6e8478399e630cc6608b91029e2f42353ccd517ea33646618bc5184e325422e86a68ef32da45cf8bfd17e2053c5ef471597ea33645c28c2718b211ac0978142891331ec6318cc10912333237ec53d0a7e325a37dccc918be31dc2448cbc8dcb2fa46368bb318e2046463a46c196f22ecc0718c6e8c8f3f3c2ed4625868a042a307cd0d188a321468b8715180d159e5c580e31795114e66d8bfb06d233ba101d085040508be5c48ce5197230ac7e786fa82db038c5e88bbd179a2e940b68f4084072e146138cb519a632546618bc5199e00bc026860e80f72e442bb8b8c801b01ec0f8822f001a085c2638c8704050e7e009862485e71de42298c3d08ba30e2174cfe913ce1442101c2030f05059e5ef8a5b17dd04b65ea8c4513963212006c07b001a04b403a816707320e7c05982f321863edc7f787d905d10bce03d83cf152e059e1e68a951ee904b6006807b00b601dc009812d07320eb403486c1078a0d94315412d879a0f2c7ba8f271f7e111c747400d801a0e2417186fc806f009c06b8566801b01ec0f5805b2196085c26382f3001a0d6c32387870f2a059c4c1896903ba00da006c3710c8e1adc46f89dd0f12276c4b189a5025a15dc0064167995a) (q (ReplayFast.packedGroup 6 0x268c4d788a709fa0304194848885cb049c1d5426987fe1c9a122c1c91ea508e66168bcb043e33b209cc13907aa255200dc01300360e12101c46f217e128a0fdc6031b8902360468238833b0c6c122831c82df07ec32d414d8a7a3e9a0a0c5fb0516158477b8ad881b326c44d4816f120501be27880d90a5614b40a0849f08de09a4245825903da29a40ce81f1029a0be48878ee706de2b947648fcf00de080a0a6d10f033a3b240f740d98a5614b40a0849f08de09a4245825903da29a40ce84e7012a0bfc75480890ba61374773818d01b210bc1ae837f029a02d42774269833a0504296852b05ca0bfc1f0825906fe09a2172c19d03e2139c172910f1d9106760f8849f028214b4295846f09ce000427883e109c20964518856b0cae0e8c25a85d3083a0be46d382fd033909a618b81ee80df139c28e8d0b1a0a30ac5c48cc504d201ba1d1c76707450b967e78b2b113506761bf835d132a24ec456896303ee1b020a0c52d031e10bc27883e11e6a0674579814105ca3a1c322441d890a0dbc2f18656883714f408086370e463f1408a85550bd615fa209c02d0d590c467b08f5f1eca3c341888f4c880708cc6c543d9895612a464042b39f760aca1cacc870f0d0ace047817484d300d40178b6484733a4c12281c0845f24e4499889b0882250a0c0c6450e2105260238180822f14fc07f8116820706c41dc8b14810317cc2af83b909fe02fc0d782910242104c59f8e9d0d3e1a8c34d86410dd6061c38e81351db602041ec810304d201ac0368148844b27cc68c89ac825302cc09441fd84563e520e9c5c10811071e03a8cff16ba02247db416d8682355421785d7206903de01a81d281bb22dc04d891480cb09642a08358809f115c11c8fba80671a9c019806501ba131c0f984e5116603dc02782791d09013e799804f1b16017207bc0dd09ca22cc0f984c7217e05b475980f70bcd05b679981c7009e3fa46ea40dd89da14740f981d903fa03747998dfd1d0a09dc12b86530bb5037628684ed15ca0c841758195031a053c0ba825680cb1a9c01982b3000201947308ee309e60634181822502da146475985b701b905b60f981d91e66362c0a7832102da13ec481888d1f9a23ea112c4e503e64414117814f02da09e46d3416d990e1d2a032c1f303b213941598001217e08941ca8f3300ca14647428263008a321c01b873101f605b42ed43959fd23acc75381c70ba2176470682b7885a06242b14225856613940f991051d7a1ddc37d82250f0615441ca89da8567147487b850d03fb07cc27281d9220a1ed42ed87790f062d843be837b083a1afa0e3cf330f0207a2019c6a7200607ac159840308363a2475382f30066139424d859d0d020a8452d82b71866305c6178c0f183e1aa40e3847b01fe14fc07c81fd0cb5013e37b84e50936167452d8c33174a2f7c611804f183d126e4a1889b0656250220dc8b309c9100e15981eb20061a9c28e840300b601dc014841b1d123a9c31a859d14b61e64617441b8806016c03b80290a3a400423a82f3083630bc52d8cac8837126c20d872f1e8a3082201c1eb0a3a0bcc35e838b1d920f3432742b383d6400c35386dd093a0cbc1d6841f05661c047448ea70c92321c35c42b38b460f4464382f30f261dfc20187070e06199c35782b318422efc01a81d4893b07ac2908e8920063a9c7df86c9073e01a424e862b06b60d5c1b2462b875a1e6c315449d85e607bc33c83710d8e16743c985770939148685f81eb20021bec27282f30eee3af411283cb07161af41ca85511866296c6584395938e0ca445642258bd60bcc56684e50dee0eb4263835b078a1e3c3c981250efe15c42d380330f0e0e1c3a5833503ea19243a385210e3a1c7c33a86ef044a0e5404d88ae8e8f22d420ec09b08391bee2728ebd03de0dc43d146dda0061a9c2a48a6b0c061b740e08ea70a1a218c71c84b30e011ae637d859d1c461ae4616472d85e61e1a015c8b1111a229c01588b88e2f226444b88a10196220238ac1950e591bde147828b12e91b6e489888d1216110448145e787121b6a2b7c389190e12064ed89a5138e1104456445f939a39544b24411a02225fa1c2c0d114ca279c06342739f1e2722094c0d31d12179a00bd0a3002e139c2e180f3002e04a483c8273075a389427388f91d920e242a18471094509ce00b90791cd604a405780a9214607b427386f704e60e1406f846d08bd0e1671283cf079a0e1c1a283991ac509ce27386e30162389423882fb215e128c6ed8db314ca12144138fa30add04a6851801703da09cc20883ad20f239ac05880af0152139c37b88f91d9205a42a18d21094611c41c28a85066a009c38a871702520f02208c4e70dee41e473580af015207b406f841108da117c24080f71ac51046058828909ce11c417d84a31bee120c2428411104e15be597856e84e7005c8518d7b037e41e473580b10512139c371826b04e617346eb46db91f207ba2f3c0891ccd16f6239800c8b6f16dc2da87888adf16f44a087af11e50f062738eb70782423222fc45f14b631947268b9488bf30dc60988ef16ed0e8648a89af13de27844fe426f935a244c4f689e113f503de22f83ce802f005c0f98f3320f203cc85180df015202bc2b782ff01ee36cc71280df1d86209c13740f783e63ccc07980df0ade090475a81d920f2) (ReplayFast.packedGroup 6 0xc8c0db82c50726239a0d2c151166a22cc71682eb0bb2055469480d7831a38ac06b41a185d621220a9c533015f00dc2984087834e06a40d5888280df180405781cf02a63b8c0c681a509e60a1425c81cd010e177c1b683cb06b6168c78b808f03ea131c13c822d1b4e3e7412e866f00f20df412986db03822d84037846b0d5a358432e86630e4605ac67d8b9319ee068467c406f96c23284037846103aa1974332865f0c12187430581c71a12343c5198b98838f075432e86df0eca2d020e0c22f0db6088c33d86a10639021e0e38601015e073c0a98f17038209e427984b9039a083c12e8c0906fa021a0a9c4f3097207342eb85d90b2a2ee41078da71f3a054c18f8019078a0b4c0f38492839f3c5c2e141c784f2054e1168da71f3a004487440af865e023c7ca8473015e3efc263856e815f3e5421485e9085606f4239808f098e0e240e788ad13ae24ec4ef8da31219023e057808f05c502be11581c71f2a054c0578204838f023c23985e682a708ac78b8016815f07ac501408f840e034404790d703fa023c0df820701a20a540e68f9508e63edc6bd81c7045a02bc0a9810703460e1c10583ca83fb3894047c08f04e6081c12182950972073427981fd08fd09ce0478a03040d023e1158207097236dc7ca8473011e334c6758cab185a2c64359866704e63d045c54273815a07ac744408f9f2a11cc047825d845a4092047c08f04ae28ec77342079d52081c1158f951b1611cc181423f84ae08266558a5b1859081e27b820584f238ea0fec36d0799023e25c822b011e36220bec5111091055e2798bb90a8102b612e807309ce01d45a7820b0216055c0568bb702fa07dc05480ed004e03ac2dd90e105c107de367830482af05f4273908d047e02b410486a10e7e1a7c320869b03620a2c263807500e601a409c8157026a047c139417d84ba0e2c06884250409055e6c284e71daa42340be862d126e0f0480e896508be13fc4bf81f703ea15844cc871d02ae0b72085c10b0586110c020825d0416139c08582c303fa0f3c47c81eb0bbe10f40208f97015a29945db8ecd1f462cba0fec10b058610ec80081fd04b9042e08584e7169d042e039825d040e139c020820b211a2cd436681a71daa08fc4df82a9004e0d143ca83ad02160bec0aa829d01961a8c38987a682173fbc08542a989ce0974056820700e6010410581fd05aa3f4c0f58a6501520f8c154847f060e1b3c5db42a9a17e18140e08271188e2eda105c5871a69081e27382bd008202b412e908d0ada3b5411f807305522cd41b68207051213a4266820b004e049c31242a98fea24dc06542078bae173c27185b883fb209c1d440ad83d60b2403a80b31a6a09740fe83cf05863e5c21d843d20020ea42ef8a65015a08520fec06904ba01d416482e500e6139c05982bd061e0a0c302820706823df40fe8306840f0af40598d35040e111c22690010755081e14180b31a6a3fbc1f1810b16ba056413a80ad040e16841b682a907550c3e0598d351fde08c417c86250ce50b96273908d0fea047c76a8937204e08fa170c3a7074a123416a42c981661a9c185427392fe260438c897884bb139c846823f0592139c846823f036209cc034825c8593190434f8209967e0a7c4f9420589ce3acc1398a2d0d1607ac53290070bbe0b24102820907190b2603a8b5d209a049c21c425d9196383a0e5c62717a9065e017803916d9063e1b48412827304e42fa85f7135504e64fa85fd135d044e01480bb16c1037604181a081b3139c01b80330baa1794299406f9a362f740b28c0c806f01bc237852b0a5a139c00080d90226004400c801f09da0f8401b8d3d02720bfc7cb82f906fa063c000819700fa095c06e8cc7072232ea0c7c019002236447eb818f04ba0f3209cc06f022614ac1f080d90a5a0c3c2738001003e0064008852b006e13b427882930bba2b5c7418139056a02ac144413989ce0c9c6698ab10272388a089c0d900de0f3c1f0835d09e2044c276852b0a5a136c1498288822711bc24f82f909ce0004037837d07be0afc1ad84e109e20364295852d079a0b841728127039639240898213149e0b221aec49f07c20e14296852b00de03642788d0706fe0be41ae82bf06b6138423784e700020f3417083430396084c172900105930bfc06c84e707420b24685832702c61b9410c8b088743194c0b186e513962f2a1c2c0d9079e01ba1aec52b00de2b94337836f073206540c68f1f070d044e2738001093e11bc22b80d90a5614b4037811305fe3cd4187c4db079d044e06c806f079e044c2738001093e11bc22b852b0a5a0c3c1a183ab05aa0d741bfcf3509b50d7615f82f91dd23642187c0d9079a01ba164c7750591044e06c806f079a139c000849f08de14ac29682e1039613b414440d98a5a10b40c780d9093e38e4278852b0a5a139c000806f0796137c23785a9051103760f8856681b3127c27880d900de0f14296842d031a062471c846f09ce000425b84571af213b4144858b1b163df43998eb281b313c408985d70ab214b4216818907d613b4296842d034a38e403783ad092a131c273864901b242e406e83a081b310cc06c89ae822714b4216818f1c72127c237852b09ce00040e581c1022613c414442c980de0eb432441a18d6a1824026830f03420b2218ec31d135a1e444fc431d9be2))) (q (ReplayFast.packedGroup 6 0x496005835b011a3e6206ec2ff001603745d68379175d0376005835b011a0b0c17f80dd189e312411b8c3e81bb0de40a740c7818e14245ec40c7818e23cc0b2860e818f08640e583791911030e005835b011a18045758fb91f3209ea03ec1e7018d013e36d822f013622c2005ce2500161804214804f05f20bfc2d18285011a41b4216812509c6131c0c68283000209e42da80c300de07cc10e84570a6e01f41be86e9029e01743bd844f0eea1a043c1816508ba155c5e18b6517662f0406e874c80fb2d842d1816300fa081423081d502ae198c30887828187094c5099003081e01f47ce84610072358433187230bda2f4463d80c3199904966178cf319d62f34235803517fa379c086c1171939013e300842d031a10a40058283011a389400082850b462bac2dc8fb9082a09e42c8804f04961ea408680a701920bec81181f30922067c11a8197024a2ff46178cf308323372092c24d024a096a0cbc19703a6309c7978cc284b732dc6118cc108262fc2126cb85024a2e0211ac24d171d067e1be827a824b2904225872b086e18441ec410d9c4a002c1418601011a000420a842d031a16e413c8591009e092c2c78fb91b662bac1428307038223cc08682f70d8a088c0ab410d8032408c0f98491029e2d841608de70ef205945e78bc11ece2e92027c213059a0244183400b833e002c0c58ee2809708d4362400b811a128c242848708ea180412d85930b2a2964371849505063894000828503e209c404a80a7009e0bfc37882fb213606b42148079075a0d641c780870016188c0e1827d0c361d5c09285651eb2012c0a1802f0c7e04346b440e797ea336466b885501cd0b061f68bf484e302341418e2509461214243860104b616542eb906114b21b8c24a8285010e031c13881c10df21d5a126cbff19be30c42098cf48497145c12541e99e8200bc376408d9c4a0a1421d8471058213cc7dc8283057a02340f48db30c022bac126839f188e09ec03b822320ba28541e58976849b10ec23884f3057a0234712828505823ee414181e9188e07cc0ec87b483d3029c064878503d2432c0f9408d850618042dc85951f7236cc57585a3059a09c4749808d1b4e007c126827b03b207ac5b087b51a3e19fc20682c988a60d8c1bc8ce082af3ccc0f94007800e055a15ac0070745005e00380168067001c019404f800e013a032c00700c9071e00381c68553001c2b94171800e05c2150c0070bfd0a5e00385c280c7001c0314099800e026213dc00704f5096e003825a820f001c0834221800e08820d1c00703450a56456893b01362432149ce970682322a139c3f51dae101450783ff14150966003908104b1035606a894284db3eec25f40d58136244a063c0d5018d09ae0d88e5e846f038c01682f9046e310451a8620846f0be46208f73189906767598d8b033907fe2d68c008187086406180a10cba1ad479d81db8652250a0e4c00704d5067e30184ed052d035e28680d715c9061e5e28bf519a605942358d4b02d703fc64a414d8a7a0da40808f5a828b068417586e6827f335423c8cb48277119c2308cf081ef15147e140c388c2086407b4087810e222c3614007960e2a8c53c803908d6030c57e81d50cc61c8c569853f000e04ec2aa400794f2001c09dc37915ed001e53c80071546030c57e803903aa197407c813f15de2b4c7fd8ffd0a7e03fc09d8af31e6a0df433187230cce11ec23581c5052a05ac78485a3019620844ac865903b607fc563413f9546030c57e8a790072075433286390cba1b7c29e83690d5a0cfc6a883f915ed030e5698aa314f20edc33187230cca18e432e86df01f219a4003813b03e228bc025849508d600e451380ff0a7e3fec09f8aef06d21ab40cf833f1e0a35440a68f090bd6051420d81a704e6030c0bf413f800e04ec57981f1145e012c5518a79076e197479a847108d600e4149829506fa3c4c6978a4d056a003c3428f0715c62b747a182a30db22b1a09dcaa314f204ec57e83b70cca18e456980ff0ee207c4517413b954629e401c81d50cc61c8c7918ad2818b2f3c0718cd680ff0db4325404988c614fc01682651aa631ac2d585a50d521acc355863b05b204fc0d380f91ffa04ec7fd853f01fe07241bd803b05421dc4062826d0956196c024827308ee287a024c04900fe181a062c561051e047c07f81c900760a8434a86970d261a3c3ac81870e4236c405180c508ee147c25382370a0d0a9e66c80e317a10296052873884fb240c48a90cd11f909ce328875f0145099e0d58a5484cb11a47f6425d8aae36ec3b14197832e2f8c0168b74847b13fc11e425397be094c0f88bfc84a730042358a1317ee0b0c5fd835b04a62e7c01a8d610d5a19742d686df17fe0be45f98f9317d9094e17d82ff17ea2fcc5ff8523095216b41d98fc4848b284c21d8f2880e300e41db8f0900e2199200ec0190039067e1538244811b067c046424380261e520d4c447035108b63008aea8457180c29a4223808239220b6c3c502d906ce343841f0365082e27585bc811f139c047420784ca099a102c68b069507f62888748839f0a7c2c141c784fa15ca033c5b30c3d007600e806683831b2c62341a9887e0d1a0d2c50d0b91035e242836e813f05441fd8e2f1c5a0bac7df809f13f617643b5815513e606942f781a1066a0d0406b88b513ca) (q (ReplayFast.packedGroup 6 0x1d040318343060e36ac36782310c59018e273800120b2192c1779059074e066c2df405f806e000c24f84a1014a017c04a84e700020f6c03188f9062e08ac3018dc9085e054c0c58c0307520dc41e190010e620cbc0b3812f0bf1018e01b8003093e1284052838900bf139c00086f105f6443c0bd8ec900be131422683431d0e018c15a405f8de2443c76483db09ce0004121804301123b0c013805f0452010c0008ec90112049c0b884d8814b03140018bf9006e339c28e8c2b0072049476680a4824b339c6158bf90a3a0bec6628ce3095233a406bc467076e16b423240c5800607ba052cce9075e338a031c1930316066c2df80628007000c0528208815f33d410d8c7a814b02bc52d80a4815f00dc05281f10a3a2dc46188c3300620dd421b8050814b000c01b8caf000632ac61084670a3a32c42d68bef076e198c33087230e6a13543b4401d8cc610dc308400f805e26f2001c0030942139c000800f0de2010c17d837d0e2a16fa007c2210007029400181f1094200dc00786f106b60df417d80431716139c28e8bfb185a331c66d84670952040426b8d4b042e05dc1de400f800607c45c581f10006194c01b830702f60f6c05284a1093e139c11c80af1a7a0b4484c9105001e0074697821d078a08c4193812c815f08e43298c2d1976119c6b740a5806e33b4001c4a1006e029406286f106fa02bc0018236815f128406286f106fa0bec01b817b07ca139c00087550456095c25080c50de20df402182fb01ad000e05785ad094203143788037012a139c000875500060eb424a89fd13a604944fb85f515f2420a092c3ad078a26c4475839d13d10316057812506f200dc27380010eaa029400180c50b5a06941be89de834b02bc01b8003014a031418382210a3a06941c08338834b02940018bc701c6333a092c0a5000604941be8f130e9d049601b84e7000202bc3aa84a1093e069417d8124834b02943a78002824b0f7c5fb8bff1f0a2fca057c0a5000602bc78982a6815f000c0528125015e30ca092c2fb054d02be1be80a5006e08dc01b8307093e1284273800106fa0f7c3aa82bf014a147466684a909ae085c10d8c7b09b2035c0574123807208d2052c1f1020a02945b4410583e22e42052c03703e2029417d84a10de20df45c7835b0b5a118c5c38b830a7a048a052c1f1006e2e3c28e81f116ca00dc3948b910862029439d8b3716cd029628e81f116ca059401b872906f202942184003806e07c40018b8f020a07c400185ad1721041601b84e700021d5445c40038006069425084e70002349c0a940af89ce057c71c8124800700dc2738001000602bc3aa82bf034a128424f8603038e0bec1ef824b020a035c092c1250b5a33643b28d0a824b0d4409240d78156139c00080d70b7e049c0ca86fe838f069401b8307044200dc1c086030b9a173c1d684a1093e139c10e8231064e1d0a057c0af0c060f3a057c1a51e261284697800f002202bc01b850d1fa60c1c25d8daf079506962508037093e139c000837d1e2634bc3aa80110026091c12c81c7060e06941e54003894200dc24f84e7000209341be8f131a5e004c3aa824704b2071c28783070d9e2f3c5ff8cf5193e05941bc800284b3128401b849f09ce00043018307078e09cc178834d08ad071e0e382a904f60d3c1cd836a849b00dc11bcbff19be00b411b424b84d223041f988c2848f38e41e74237811a2ffc67a8c31046b0edc33286390cba1b7c35685b107f23542110c037045608841be83ce844300dc250849f02f60f6c2738001060e0bb42a58456843b152c6d5403fa00600fc86590150e12088210cc60302a5081e0448e98840b0bb438d4049959a01220a0cacd0281079e566820683a72b3472e41cb959a19420cfcacd0c2d065e56685ca83032b3438f417f959a1c720b6c16d0b3e30820b6c03d00722fba092cc2717ea0b9c66c40f58612369c62340d381e603d406980ac8227044c4fb891108022762089c3fd0662277a06dc0db1c2103760b685cf0b9a0a4a068c15121d5031e56c90870625030e06189630dc2031c06e80f301a2044c7448247015a023c2048180822707ac07940dd802e1b844b180c3018e034403981eb1d122af481e8e4b015a098c5ae8c5919b2325465a80fb14fe19ac0bf40c79af607ac6bd807301a23edc0df8a65157a392c2ef85d105420f2c21740c3850626944b183490502144c27380c30bf637c4351871311f227642118adf04e637f479040c391da26ea049c1f1002d013e2338dfe8017013c005808d88a60b245fb83611801013e0278601018613b417c831900160d6c092835708520d4c1cc82e904b208cc141808d05860a1417f806f1c4a09ec86284c70126037406386da81bb1de45d040c7818e043c47388dd06522212049c601018610a417c831900160d6c092835304f643141cc808d05860bfc5b880dd1739013e30080c309da0be418c800b06b60494214835307320ba414184c7050a389404986db07ee013a049c601018613b417c831900160d6c092835708520d4c1cc82e904b208cc141808d05860a142168189031a0bfc03780931c4a044c13d90c50716065c0e58b6f033e301a0e5c0c7033e2e6c5cb8bdb16f5067e07189cb0b12387c63e41978c02030c21482f90632002c1ad812506a609ec8628399011a0b0c5b880dd17c9) (ReplayFast.packedGroup 6 0x13ec0b487310f261e3c018861b04ba059c75e806702ba3084346807080cf019c46c89a7135e26b44d489a312ea263c2af85f30182072c2c6819682570a54095419186ce25fa0c7c18f178d04962388124825b342c1af8351053204b429484110d3d061e80180530421060e52c81770e350606020824882ff0c9c018400988ce04bc004899682f706c43b68a5482f3088c4134177890a04220b9c483021105c6273901e82df3fc40bc83dc8297009c0f28690815f02bc619412386c2048a03cc5fb00f100f60de814a801f00f40074025804a090a0b5c455035103761e280dc82d334c41ca415d82da1b4a0aac79b0711001e271800682a741fc4f9414586ca0e1c06140b7800222cc175859b016e10ec15e8301060613d40a285d91c5a0f940648e70828b0bac6949043032a140a05bc2eb02aa4194288807b058e0afc2cb8301060602dc85f406180c2054c17581a1028a166c2ec851506820cec1f5415389ce107c056832507fe3ad436640618b261b5c20f815300c20684056801682a7164c00088b31cfe41941638de90a2104fe33785d91c1104e6044909a826722cc018412d93d2278c4e48865115d04ae4ef89a5121a27844eb411985fa0c7a062c8490159024e0c6910880fb0b8c81140538082088c8018ec2806333645fa8c27006233441db86650c72014c5c2816b0ee1014e613846b006233445fa803906e607c466a8577025501160978373008900c666c8031018a0df40628bf5184e0edc32f860b0cba18242358cd306f2014c5c2802d00620cd4573812d196a046466a8093008a406c7868f651ebe14ec29c85751db613f403e411999a62fd41bc8118825b03146698bf506f2309c01880530dd207cc08ccf13030d03165fa8cd306f21d4a049c053170a33546138f410cbe182c332861d0cba1824230802f038600c419a8ae7196a04fc12082a31ec23d947af865b062215c42ba8501095212b40e9403199b200c461383b717e900c6667853d018a0d6c32e86630dbe00c45fa8cd30202294c19e8cc307160bec17c8bc50126335a018c6650d6203141ad8053170a32940188fec818b333c66c8bf5018a197436f814c818b2fd461383b719b1014e029875306ee014e08c8bf5184e33641db865d0c1207c466a81eb18b211ec062837d048a32d402982cb079503160628cd28257075433187231dfe3252092c48500850476291878c81fb07c4034812b023a049404781ef079e0d6c3c9878d01fa148c4728d7311b103f60958125011e01a408e81eb03e21e4c3c680fd09a2148c501898513fa3afc4fb412ba03e05a40f888f906b61e4c0f5812d0256023c3c6852309c904ae0f8835b0f26401c095878d0a462152096c8f906b61e7c474412b898e0d6c095896913ea0944210877e825707c41ad87a2824b07c4034811d024a1e4c3178ce4823b26b4473811d130104960f882f303d6401c37b813901fa23543d087a511ca236447488d30ac20a7c68c815d092e13fc52b869b03de05fc1e7853b0b4e0d6c30c855718d205bc3a640fd80d203f44d78983023b05740e7864304d503f609c8069092e03f44ba89ab1b822a44056864103de41a438783cd079e240c3d689a90682051207ec13902ba04cc0e7869f0d3605b43208d85026a09ac0c1811d01fa255c3f987f7047a13fc0f1823b0cda07e4309410b80d2003446689411262251454886410d3e0a7c49940a1990a31145ea80a11a2904262378042820b00f43c5403b807600e45b940cd888a10f402140798bee17c451240219e7e0eda00fc22300b6010400f802100f2049406680790446049418340798042007c111805b008201e417c80cd811e19ca03cc223019a3edc03c80df03e204ac0828109185e309c085830d05de30947cf8d5a8257088c06681eb00b62af4093c6cf060d04960668fb705de042c5e241098322075a082c22301be07c46188bcf027619c2073c70b19d503166678cd9184e048c5fa40b997f633bc6758c2d19b6117482240a58212412a049c5ad0e061124205407d8dde0602021c003094500ae17d802b00060312015c02b012611c40f6810505fe0bec021800309461b8c52c807d0452029203ec0b900fa09dc21340b98afa02960738c268057024c23881ed03e2029478982ff05f6025424a8125042e0a0c05c82290006128c75e8475090a22cc0d680870eee19f42a6854f0386074432e8127066a0df421485c7085617340c483eb0bf209bc01583b906522722093c383071e0eb432d8127099233b411b8b8e824f15a485c89ac824b024c23881f1014a3c4c17f82fb0086000c25186e314b222cc242800b035a049c0b982771fba0acc1d6837d024a1c5c0ed8938824f025414484d9014e37dc1ac8579024b3d641de82370b5a1dda082c47101d3000c83040c588e242bc70584a2814b02946008105005a336417d847103da000c2518485198230cc4cb865d18c641ac66640a585fe33d204bcc331ad632c2033c28f05160a344b840099e12199400480e880c713c402fc0030a5d011622e8070806f07cc001c0a500be011447c83170006180c217818b0942127c01b84e7000208ac095815308ae019c04b830a808b0294001805f0942127c01b81ed03e2443c76484e700020f6c12180c5060a01143a0806303ee0d0c3168dab046103168878ec909ce00041ed8243057e)))) (q (q (ReplayFast.packedGroup 6 0x33b2033cc2f183e30a40678a2280cb3c246a58b47034e019409a863d1b0a395403389b280f71ea44838565015e0ef423d807d0e1a071403d807f183e309460c853f054a056a03fc021086e035a03dcc79186201ec64f407d9a3a148c5ff8c79186201ee6658039076e0a94258808303be197200ac033003e02a407580ed0062000c0f884e7002a1bc45ae843d020e02344ed80c301ce08cc7d18907015e148c5ff8c31009b048c66f401f8006007c6c98127003e364c69a803303e2037c026843d057a072403d905d0a3501ee7f7801f006200cc02682bd01a638941d681750535013627389430062007c069803300e6000c0f8807d009a41d4479401f806600c400181f109ce037c0dd81bf003e311c4a188f300f60af4026862d0a35013612980e702ca01346f3407b8006007c62381bf03e2037c32283cf0a35007e0f58031037e02b4744818d0066399c00f819c806700cc03d8003060203ac076807300d20e1c1c48107075a18a417a40338066000c01881f109ce321c4ed893b023a241a019c07b01d603b400181cd01122d740838033028901261bd804880f7000c185407780ee05441d6807b1c8e3f7c1a0818b0bae056471584591d8901ee0688ec880ef0bac157813e80eb16140b040719bd207f202fc00300bd01be1d6907f068201fa033c4d1136901964af84d112b5005600a84431a5d018e744821480bb0df41e5404388e2010a02bc609201d0156319869f0eb2008a029c429012610aa026c523179d012e0018c46808f033410740418b263a0a01ec67f0e5204bc766403b832a06346cc83e8806f00ec5f04035806a0ed2019c4030601006632086eb0eb200360bd9013009a0032009c003046100362f8828b21f20e5c081855f08ba3d7c23c854d0e4a182c304865b05561d142808196800f05bc86e83d31c69000e01e800d000e000c2a480131c1200cc0098007006e143400c831a8067001c0018a6b001a38e401b803309ce06cc06c8277003202ac05a8ec311ae00c474f835f01960642009c2fd002500de01e800701b20464019800709ce000c0fd80310366143c29985e9007a0364042800d012a057c00084c7064e0d7c74f80b514aa052c179869f01f60e7c347803703b206440b38ed10222089a01ec2ff002500ce27880068033001c00184e70026055c02d90ca80270034003800309ce036453580330032004c71c82f900c609dc0f582230302015402b80531fd6209c595817e8067001c27380d92046004e003803703b2036400184e714d615240068285098e38e417c8e0900620abc7eb85bf220a3a7c32a882713860ea4096400d800e13c400384ed000e003406c82fd002600341448df7047d004e00380030a92180c0fd80131d520ada009c00701b20036003800314d61524273800108e60034301821903f6101c21684290312158c84b80111a5e0df42a5400d85f20bfc2398007000629ac27384e1001a07ac161804100a6060403b839f0446015c3a0809d02f205ac0c385e1064e3442006c00709c2139c17c82ff000629ac01b81d9001a0ac4882808700623a7c1af8a55029e1a7c34782570322044c3b98ec504c100363cb814f0966095a003c0310026003400388b3008e00cc01e4013800e00344598047001a0be418f8013030207cc0ab805c806707c401982fd082e432a01ec013006607cc17e831f1e660172009c007001a00c424d800103da11bc87e818302e6418474490bf05fa362c0e0400d802e003417f800701fa042a006c08f01be001c2cc80f31fde01d4009820b001a13dc17c8d2f050200f4050804b17a60e0c12b83411d91012e50983e6807b03cc03a8d2f0d0601cc03480ad1092279c0be89370c51004e01880f3000e02b401e8013021500f60798007015a03f4009c47305f211f44244007800e06fc21583ad002611cc17f803d00d201d45098629049d00f600b80068027001c6eb85cd166a3894047800d08a2004c05480170b022d72009c0071c4a00346eb85cd166a023c7f78562800f001c00584730c8e13e425286c9217e418c7ca814905f20bfc2638013019a00f4018800b06b6158c1448189032a098c215866f078a0df411787771d7a42dc1c781630c2a1a043ce854d0a9e070c01c8d610cba03e432d8ffd08f2324a01ec2bf06b600040af8fdd007a0df403d822f02c602e430a868108d6352c09183d68027001c00586470d9211cc83182f905fe131c025801309023efc0954013800e002c32384c705fe0be42398f9520c61b240258d2f002602342598356809706f40ba82af014a19bc0468480800f0194038828500ce0cbc771818d001a01bc643860100020f2c06d804b030a372c003803303e6032484940db898e1202033c071050a00340f8806680e301c400690bf21fa057c643872c80e3003485f90fd00660bf403886c900ca131c05382891bee0d5c1b2848080e3003485f90fd00e238342e8803305fa036c865831f02ae0c6a038c0651f7e0034643812a809711bc101817714b218040254065801a0194364807105fa04240af816882130a240538df702a901c60068065217e04240194065808e0a5c142800b00ca01bc033d0031d3200ca032c4e309e6002c02382970b6a0d6c1428087000218042d1803304f20e1c01f82fd014e0cbc17981f306320f140ec879700ba055403285db0a6e) (q (ReplayFast.packedGroup 6 0x57c086405d80be0174018409d85f600c4001802d00ee005401f8085042e08a403e801f0f6238a2042c05f010a002c03a4099885614942144059800600b402c801e80eb017c03a40958006024e291802c81232e442d68b8a80fb33042d68cba80bb000c006802c80b3017c0068030809b017c042402d8126001667a8057186200145ff8b8f005a33c40ea86650c72197436f804d03d232fc0228ce700ba053466f86e900b101765ff8057171e00b41ad837d022a040466f404d80ae30c4002813b19e22ffc5c7802d025e339c0ea865d0cca197c01886090dbe18743058a33197e33d402e837d009901765ff814d19be0e641e5400597fe015c5c78cf5000a04bc67383b70cba19943048639006204940f68cf500ba2ffa002cced17fe33d41bc83b70cca18e4002816500562f3a02ccc31171e3184311814280af2ffc02c8ce703e233c40498077197e07ac6188c610072015c0ea901b07621bd202bcbff186200e40f58c6100b2339c0f88cf1012601dc65f8c9f03aa406c78780570cb901660f88bff19e230c401c8f4717fe30c4018809100ee01f467a83b70cba1994304863900b2017665f8c611f1a35c4665838b05f601745e78ced05be337a049cc3114b632ba048ccaf17fe354c67a408f928624e4194803a806b119c01a401d8b5a0de400e4001887a1134000401d88ce075c00e8e00806f00dc5fe408d842e03d201bc50b0061003e082800f006d02261e28388810f329c1b28f38802b00540c04085802a04ca000c0010409020e00a813880ff0054103403f802a00fa03ec015204501ee00a90ca80ef00541114075802a1dda039c015014d01c600a80c880df00548014069802a3a62033c0151111019600a80ba804f00040134061802a22e202ac015110900ee00a889a80030054000401797d22f7c5ff821b0d6d005600a801680333eec25e8336801b148c003c00713b6000c00689f3135a0a7c0dc86a30e26006448989f907761f7c3b78ecf13f60fbc143827f13da250c6918e2f0082084c45980b1079e2eaa00cc00d13e626b414f86a30e26001c4ed80e513f100364fc8003000e276c4d6800d050a08b448989ed0262239a006c9f9135a18cc34e873d000e276c4fd800d050209d44898075133500364fc800713b627ec2a88ca1180203fc4d686330d3e1d6442088451286003413b899b11ce161481981b1091e16bc02a855d0ab6132c2698a8904a900364fc800713b627ec2a88c011226043c47340078076001c006826f012a0182006c00d13e6001c4f689fb07e2006445a89ad0bfa352468c86a3075a1a6413b838313360cd48294061801a27cc00389ed13f60fc44d681b9122605bc0338e3480770a1400c88b5001a27cc4d685fd000e27b44898c83027a2cc40304019935a00344f9800700ca320c0b88d18801b00344fd86011bae22d421489f90032244c4d6800d04ce1a7c3ac86eb0c821a6c47381ab000e27b409e90a505160d6c1d683c513ca0484081817b2026066487c819f00d6030435d400d935a003400cc9f9135a239c14289fb1082211400c89e5078a3f7200cc1b100322952003c03b01ba279400389fb0016239c4d689f910d21a7c83e8386800f001c4d6800d801a239a003c007007603744f2828513f627e42f588e7035e210442289ad1a92006634f86a5003100ee01d89ac80c30a0c4a1403b87f6001c4f9803b1ae6018403489fb05d63da41a0815280d3018400389f3036e17f414e86a30e260fec01d8e3f013e244a030c00713e606dc2fe829d0d4618c438983fb007635cc4e78e63012a01844fd8e3f00ee244a030c28513e6001c0db85fd053a1a8c31889cf1cc602541fd803b1ae6035427b804106160c1c15e82bf05e201ba01dc0df007622ca003c8b5135a001c4fd8e2500c1019600a83fb01dd001e45a88e7006200541fd80ef000d018601889f302e20184112403b81be41941758e7f016e166c7b4859301320d04038400d8062001e0d885f1053a1a8c32687131226001c01d89db001a019201dc401026d003600385a304de06c42f8829d0d3e1d6437586410d4a210442280dd13ca00344fc4007836217c414e86a30d32244c04a803b13da0f74003806785b628e201dc069012a06c42f8829d00ce273c01d88b501c627e4489875d0402276c06e89e480770f4420f869b1b0a1a8c368869f0dd6037c00a80f10e6e0ccc05e803b12ce27e436a83350a0a39546d486090d6a3b6c7928d71062901a60d885f1053a1a8c38980651225019e033806880cb01944f94069836217c42d1829d0d461934489826f1f7e27cc1ff8ddd1bf2266a033c30d036217c414e86a30d32244c03389f3065a3efc36a89ed0d6a0f747b1800680cf06c42f8829d0d461c4c489806590ce27e2019cc6118c616b462e401f99e233cc2d68cea80372a5c1c44015802a006c0018306802b006c00a801303d6000c01884c30122018c10a83490159006e05980158062000c019801f05f600547128fb90189005600d801f002a02c404a84b30af1006e0188033003e005405882fb015203ac04a81eb02523fac0568df71c4a15e200ac01f00660bec05480eb01da000c0f887a9006201cc0f5806909ce00541ad82bd00f607340fa81291fd62d7405682631a5603ec083801b1c4a0b8c0d18fa3075a094c08d84a500ce019467a804d809a) (ReplayFast.packedGroup 5 0xaec02886a9086a14dc29e8609003a01341ab804100d1005e10b82850036321c0398003005a05b447883bd015e005c02885370a7a00741ab839900822cbc0348f9b1eb10076614821b18e1006e001802d06b636cc13c80250716009c00e803f009623c41de80af020a0aec02886a9086a182400d804d9eb23c2c1e4404b842e006478886010036011e379804c807f0074001803d84f2023200ec01d005f00ac017401d80060094013827906b600b414285a3042e311c68f87290cfe369c01f801d008e0df402c8ecd007a15dc033404782c6087c0c7403f84f23ee46d98217007e04942e986f307520f14026403f842e011a013c279042e009c005804d00ee1bcc01f806f041a012a013c00304f2085c01f808c804b0094013806100560e22030c02f0711009601283cc80a7388c60f4027804a0f3401280031d923b32012c0030c0216e42c8858f045a09e41428217001609b4623807302a9008e475806b00c201b44a380071362245c04d89d513a6008c1d6808f13ee27f41dc83bf13d2277c21480990b9e014c1778025059e009c15f808880db018400389b115b21a7c3478023035e27f41dc89851fc23b440ec806d12d6078474480c713a501b603080070bf613fc05f8e9d03ce09d44cf406b811e01e44fb40238046018400389b115b21a7c320826b1309008e4d8807500c201ac427884b000e17ec56c869f0dd61d644fe8095004627a4081817b0242020476d90f90a7a1a2435d4023812a277c4fe800700ea018456c869b0d3e1d6434785fb017e0a4403681af011e27dc06e89f1130a008c08f8fe110c203dc0cf845d027a045a04ac9fd000e01d427f806115b21a6c6c2875b0d3e1d643478e9d0bf602fc0d7884f130a008c08f8fe103ba05042a980f703ce12bc561407580c225ac4d8809f00ea038418f82eb13e201840038ad90d360a2c0d78095033e04f40a3891704ee267a04fc9fd000e26c404789f70b8a027c03c8916813f001c24c806113622b6434f87590d1e19040358095055a26142b0802304be3b447c390911f8d025608f8984811f0184003832b006101e614289fd050a26c40188285011e001c7ee83ad00f206c414e869f0eb2261404a8860811f0a144754049800600b2006c003005a00c4006808f171a32b45fe8003005a32740248cf2811f000c0168031000e148c00e405f80be023a003c05f000d027602f89da8107017c4a1407980be01e202ec05f138901665e48bcd16ca2e940228bd0801b017c006401d985e00bc5e68cf3000600b45fe801d19d500be17d8003005a116c04e805900ba30bc6798cc919d62e340178bfd1e5e0de410b89070106))) (q (q (ReplayFast.packedGroup 4 0x10c0128d2f062e00442a185d304290026016835b1b7e00cc0488761001207fc26040258006009c017827505060a0411881f5075a125400ec023003a009402a88d5036a236200ec007135e245400e899c804b008c014898f120625d471e8e1d004900a631980cb12e61a6a013c3ad002e1922012c561014615ec43085eb00b900762c289d08017000c00583010616022c1978025050a0a0c03980650052009c1c583c5001618042d18fb908da09ec00b8c87003a025a013c2831dc60634005830106160a140458073004a18047dc85b90a8e163c1908017190e19dc0aa82c5126a252c0bd88ce804b0a0c0188fbf002e017a010c0170126020a00dc031012632b200cc5ad0072008421b804e802f000c0168017004613440034017802e00bc00b80030036002c1e78526802f000c01e8c870f1e000c10b8279002e36cc00c86011e22011c1428017042e006c03f800f000609e47dd844d088a369c788802d190e0274267807300e2168c16b838b003a0d5c1cc8ddb0c1a07b4012853f04ca30845f78b7f19520114656402580a6324200ec01d0dfa155a00ec74d0ea21b7c35882b9010e2fba00bc003042e0a1400d8073002e00b40b688f1077a02bc02885370a7a0d5400e4017842e0a1400d8c8700e6000c016838b002e05b447883bd015e) (ReplayFast.packedGroup 3 0x32aa000c0170002020c0f88003006e3bc432f860b00de001c03d806900b60042003c0170002020c0f88003006e3bc432f860b000e01dc0048011850a251c018801100ad002600b800311e600c40108704800f000c0034001800607ac004800100ee07c40188057010a005c001813b03a2197c3058031002301f4520801e800301bc03b801500020bec0314009800607c4003c00714b6006a002c0110016002400b8003004a07c4002803100be00ec01189331fba3efc479893f0af205bc071803516e1004600480170c690026015801303ea07c45b08283050209d4001802503da1254011801d0012000c23880e9019a)) (q (ReplayFast.packedGroup 1 0xc01680170c6a002c0008946800b0a0c0118003005a00066df80490002001400789970cca1ac458c8007000b0014000800c800f005c6588bef0032) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23143 : (runProg 6 (evenMask 217) (s23143,get4 s23143 0) p23143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h84 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4452 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,Z5819,Z1046,Z1046⟩,⟨Z2367,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z2367,Z2367⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z211 1),(R Z4735 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z6132 u74 74),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2621 113),(R Z7467 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3542⟩,⟨⟨(R u1 Z415 1),(R (R Z5128 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6394 u24 24) u88 88),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u63 Z2820 63),(R Z7767 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3745⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5614 u36 36) u91 91) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6797 u24 24) u88 88),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u63 Z3126 63),Z3978⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4527 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5869 u124 124),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2465,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2465,Z2465⟩,Z3372⟩,⟨⟨(R Z270 u38 38),(R Z4797 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2686 84),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3617⟩,⟨⟨(R u15 Z519 15),Z5174,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2028 u104 104),Z6559,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2865,Z3773⟩,⟨⟨(R u79 Z755 79),Z5689,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2229,(R (R Z6894 u74 74) u104 104),Z2229,Z2229⟩,Z3175,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4577 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z6022,Z1167,Z1167⟩,⟨(R u113 Z2528 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3434⟩,⟨⟨(R u15 Z309 15),Z4897,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u102 Z1757 102),(R (R Z6232 u82 82) u122 122),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u15 Z631 15),(R (R Z5378 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2110,(R (R Z6650 u104 104) u122 122),Z2110,Z2110⟩,(R u49 Z2927 49),Z3826⟩,⟨⟨Z811,(R (R Z5748 u96 96) u124 124),Z811,Z811⟩,⟨Z2261,(R (R Z6950 u24 24) u88 88),Z2261,Z2261⟩,(R u63 Z3237 63),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4660,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1366 u28 28),Z6079,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2545 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3491⟩,⟨⟨Z360,(R (R (R Z5015 u36 36) u76 76) u100 100),Z360,Z360⟩,⟨(R Z1892 u38 38),(R (R Z6368 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3699⟩,⟨⟨Z676,(R (R Z5465 u36 36) u100 100),Z676,Z676⟩,⟨Z2142,(R Z6713 u74 74),Z2142,Z2142⟩,(R u63 Z3025 63),Z3866⟩,⟨⟨(R Z940 u20 20),(R (R Z5774 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2338,(R (R Z7043 u74 74) u82 82),Z2338,Z2338⟩,(R u127 Z3259 127),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4470 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,Z5839,Z1063,Z1063⟩,⟨(R Z2373 u38 38),(R Z7158 u74 74),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3318⟩,⟨⟨(R u65 Z226 65),(R (R Z4749 u76 76) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u94 Z1550 94) u96 96),(R (R Z6142 u74 74) u104 104),(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u113 Z2632 113),(R (R Z7473 u104 104) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩,⟨⟨(R u65 Z450 65),(R Z5145 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z6399 u24 24) u88 88) u122 122),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2834 127),(R Z7786 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩,⟨⟨(R u79 Z742 79),(R Z5643 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z6801 u24 24) u88 88),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R u63 Z3137 63),(R Z4006 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4542 u96 96),Z35,Z35⟩,⟨(R u94 Z1110 94),Z5922,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3378⟩,⟨⟨(R u102 Z277 102),(R Z4855 u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6184 u82 82) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2040,Z6571,Z2040,Z2040⟩,(R Z2884 u24 24),Z3795⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2240,(R (R Z6910 u82 82) u104 104),Z2240,Z2240⟩,Z3185,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1177 u88 88),Z6043,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2532 113),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R u15 Z318 15),(R Z4917 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1788 u36 36),(R (R Z6295 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R (R Z7543 u24 24) u88 88),Z2755,Z2755⟩,Z3668⟩,⟨⟨Z643,Z5390,Z643,Z643⟩,⟨Z2116,Z6667,Z2116,Z2116⟩,(R u113 Z2955 113),Z3831⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6954 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u63 Z3244 63),Z4174⟩⟩,⟨⟨⟨Z141,Z4676,Z141,Z141⟩,⟨Z1467,(R Z6087 u110 110),Z1467,Z1467⟩,⟨(R u49 Z2549 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R Z378 u24 24),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1897,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1897,Z1897⟩,⟨(R u102 Z2791 102),(R (R (R Z7560 u24 24) u88 88) u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3716⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2146,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2146,Z2146⟩,(R u63 Z3037 63),Z3875⟩,⟨⟨(R Z969 u91 91),(R (R Z5778 u36 36) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2344 u110 110),(R (R (R Z7068 u24 24) u74 74) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3264,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,Z5847,Z1072,Z1072⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7175 u82 82) u89 89),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨(R u65 Z239 65),Z4763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6151 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3589⟩,⟨⟨(R Z480 u26 26),(R (R Z5153 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2001,(R Z6432 u89 89),Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R (R Z7823 u104 104) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩,⟨⟨(R u79 Z746 79),(R Z5660 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2203,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2203,Z2203⟩,(R u127 Z3152 127),Z4024⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4558 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5975 u24 24) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u49 Z2510 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R u102 Z288 102),(R (R Z4863 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1712,(R (R Z6206 u82 82) u104 104),Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5342 u36 36) u91 91) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6611,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R (R Z2909 u88 88) u104 104),Z3810⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2245,Z6917,Z2245,Z2245⟩,(R Z3200 u30 30),(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4588 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1247,(R (R Z6048 u24 24) u88 88),Z1247,Z1247⟩,⟨(R u113 Z2536 113),(R (R Z7292 u82 82) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R u79 Z334 79),(R (R Z4950 u76 76) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1812 u100 100),Z6344,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2768,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2768,Z2768⟩,Z3686⟩,⟨⟨(R u79 Z648 79),Z5408,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2130,Z6679,Z2130,Z2130⟩,Z2977,Z3848⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R (R Z5766 u36 36) u100 100) u124 124),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2295,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2295,Z2295⟩,(R u127 Z3250 127),(R Z4262 u91 91)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4706,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u94 Z1482 94),(R (R Z6103 u74 74) u82 82),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2570 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3517⟩,⟨⟨(R Z401 u104 104),(R (R Z5054 u76 76) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u102 Z1905 102),(R (R Z6379 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),(R (R Z7564 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3725⟩,⟨⟨(R u94 Z705 94),(R (R Z5587 u91 91) u96 96),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2151,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2151,Z2151⟩,Z3073,Z3882⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5782 u36 36) u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2351,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2351,Z2351⟩,(R u63 Z3268 63),(R (R Z4426 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5853,Z1082,Z1082⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7194 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3328⟩,⟨⟨Z258,(R Z4788 u96 96),Z258,Z258⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z6164 u74 74),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2658,(R (R (R Z7496 u24 24) u88 88) u89 89),Z2658,Z2658⟩,Z3613⟩,⟨⟨(R Z485 u26 26),Z5165,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2016,(R Z6542 u104 104),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z7839 u110 110) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R (R Z5668 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2217,(R Z6873 u122 122),Z2217,Z2217⟩,(R u127 Z3163 127),Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4570 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1150 u24 24),Z5999,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2524 49),(R Z7254 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R u102 Z293 102),(R (R Z4867 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1736 u36 36),(R (R Z6219 u82 82) u110 110),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨Z618,(R (R Z5374 u36 36) u100 100),Z618,Z618⟩,⟨Z2099,Z6624,Z2099,Z2099⟩,(R u49 Z2914 49),Z3816⟩,⟨⟨(R u15 Z768 15),(R Z5734 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2252,Z6941,Z2252,Z2252⟩,(R (R Z3224 u110 110) u122 122),(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4638,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z6071,Z1355,Z1355⟩,⟨Z2541,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1817,(R (R Z6363 u24 24) u88 88),Z1817,Z1817⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3691⟩,⟨⟨(R u79 Z659 79),(R Z5457 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2135,(R Z6691 u110 110),Z2135,Z2135⟩,Z3018,Z3860⟩,⟨⟨Z917,(R (R Z5770 u36 36) u100 100),Z917,Z917⟩,⟨Z2314,(R (R Z7021 u104 104) u122 122),Z2314,Z2314⟩,(R u127 Z3254 127),(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z4718,Z194,Z194⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2597 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3530⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5087,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u102 Z1956 102),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2801,(R Z7606 u89 89),Z2801,Z2801⟩,Z3733⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5609 u36 36) u91 91) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2155,(R (R Z6779 u24 24) u88 88),Z2155,Z2155⟩,(R Z3094 u28 28),(R Z3931 u96 96)⟩,⟨⟨Z1026,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1026,Z1026⟩,⟨Z2358,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2358,Z2358⟩,(R u63 Z3272 63),(R Z4438 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4454 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1048,Z5823,Z1048,Z1048⟩,⟨(R Z2369 u38 38),(R Z7131 u74 74),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z4740 u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6136 u74 74),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2622 113),(R Z7469 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3543⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6395 u24 24) u88 88),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u63 Z2824 63),(R Z7768 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3746⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5615 u36 36) u91 91) u100 100) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z6798 u24 24) u88 88),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u63 Z3127 63),Z3986⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4534 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5870,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2477,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2477,Z2477⟩,Z3373⟩,⟨⟨(R Z271 u38 38),(R (R Z4803 u36 36) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7522 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3618⟩,⟨⟨(R u15 Z529 15),Z5175,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2029,Z6563,Z2029,Z2029⟩,Z2871,Z3774⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2236,(R Z6902 u82 82),Z2236,Z2236⟩,Z3177,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4578 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z6031 u74 74),Z1168,Z1168⟩,⟨(R u113 Z2529 113),(R (R Z7273 u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3437⟩,⟨⟨(R u15 Z314 15),Z4900,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1762 u100 100),(R (R Z6238 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u15 Z632 15),(R (R Z5379 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2112,(R (R Z6652 u104 104) u122 122),Z2112,Z2112⟩,(R u49 Z2930 49),Z3827⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5749 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2263 u36 36),(R (R Z6951 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u63 Z3238 63),Z4158⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4664,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨Z366,(R (R (R Z5016 u36 36) u76 76) u100 100),Z366,Z366⟩,⟨(R Z1893 u38 38),(R (R Z6370 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3701⟩,⟨⟨Z680,(R (R Z5466 u36 36) u100 100),Z680,Z680⟩,⟨Z2143,(R Z6714 u82 82),Z2143,Z2143⟩,(R u63 Z3030 63),Z3868⟩,⟨⟨(R Z941 u20 20),(R (R Z5775 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2340,(R (R (R Z7046 u74 74) u82 82) u104 104),Z2340,Z2340⟩,(R u127 Z3260 127),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4474 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1069,Z5843,Z1069,Z1069⟩,⟨(R Z2374 u38 38),(R (R (R Z7169 u74 74) u110 110) u122 122),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3320⟩,⟨⟨(R u65 Z227 65),(R Z4757 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6144 u74 74) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z7481,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5149 u36 36) u100 100),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z6400 u24 24) u88 88) u122 122),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2837 127),(R Z7787 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R Z5649 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2189,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2189,Z2189⟩,(R u63 Z3139 63),(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4543 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1111 94),Z5954,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3380⟩,⟨⟨(R u102 Z282 102),(R (R Z4860 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6196 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨Z567,Z5187,Z567,Z567⟩,⟨Z2050,Z6595,Z2050,Z2050⟩,Z2886,Z3797⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2241,(R Z6912 u82 82),Z2241,Z2241⟩,Z3188,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4585 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),Z6044,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2533 113),(R Z7285 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3455⟩,⟨⟨(R u15 Z320 15),(R (R Z4919 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1789 u36 36),(R Z6323 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2762,(R (R Z7544 u24 24) u88 88),Z2762,Z2762⟩,Z3670⟩,⟨⟨(R u79 Z645 79),Z5397,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2119,Z6668,Z2119,Z2119⟩,(R (R Z2961 u89 89) u122 122),Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5763 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z6955 u24 24) u88 88) u110 110),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u63 Z3247 63),Z4178⟩⟩,⟨⟨⟨Z146,(R Z4688 u124 124),Z146,Z146⟩,⟨(R Z1470 u30 30),Z6091,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3500⟩,⟨⟨Z380,(R (R (R Z5020 u36 36) u76 76) u100 100),Z380,Z380⟩,⟨(R u102 Z1899 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2792,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2792,Z2792⟩,Z3719⟩,⟨⟨(R Z695 u30 30),(R (R Z5472 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2148,(R Z6738 u74 74),Z2148,Z2148⟩,(R u127 Z3056 127),Z3879⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5779 u36 36) u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z2345 u110 110),(R Z7079 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3265 63),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,Z5849,Z1074,Z1074⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7183 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z244,Z4764,Z244,Z244⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6152 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R (R Z7492 u24 24) u88 88) u89 89),Z2645,Z2645⟩,Z3591⟩,⟨⟨(R Z482 u26 26),(R (R Z5154 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2002,(R Z6444 u89 89),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z7824 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R (R Z5664 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2211,(R Z6812 u89 89),Z2211,Z2211⟩,(R u127 Z3153 127),Z4026⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4560 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z5990,Z1129,Z1129⟩,⟨(R u49 Z2514 49),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3399⟩,⟨⟨(R u102 Z289 102),(R (R Z4864 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6208 u82 82) u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5363 u36 36) u96 96) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6612,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R (R Z2910 u88 88) u104 104),Z3811⟩,⟨⟨(R u15 Z765 15),(R Z5729 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2246,(R (R Z6932 u24 24) u88 88),Z2246,Z2246⟩,(R Z3201 u30 30),(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4624,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,Z6062,Z1248,Z1248⟩,⟨(R u113 Z2537 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z6350 u24 24) u88 88) u89 89),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2771,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z2771,Z2771⟩,Z3688⟩,⟨⟨(R u79 Z656 79),Z5411,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2131,Z6683,Z2131,Z2131⟩,Z2979,Z3849⟩,⟨⟨(R Z887 u20 20),(R (R Z5767 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2300,(R Z7017 u104 104),Z2300,Z2300⟩,(R u127 Z3251 127),Z4266⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4710,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1499 u89 89),(R (R Z6104 u74 74) u82 82),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2573 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3524⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5078 u36 36) u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u102 Z1906 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3726⟩,⟨⟨(R u94 Z711 94),(R (R (R Z5588 u36 36) u91 91) u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2152,(R Z6754 u82 82),Z2152,Z2152⟩,Z3079,Z3885⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z5783 u36 36) u100 100),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2352,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2352,Z2352⟩,(R u63 Z3269 63),(R (R (R Z4429 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,(R Z5860 u124 124),Z1083,Z1083⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7195 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨Z261,(R (R Z4789 u36 36) u100 100),Z261,Z261⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z6168 u74 74) u122 122),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R (R Z7497 u24 24) u88 88) u89 89) u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3614⟩,⟨⟨Z512,Z5167,Z512,Z512⟩,⟨(R Z2024 u104 104),Z6548,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,(R (R Z7850 u110 110) u122 122),Z2855,Z2855⟩,Z3767⟩,⟨⟨(R u79 Z751 79),(R (R Z5669 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2218,(R (R Z6880 u110 110) u122 122),Z2218,Z2218⟩,(R u127 Z3164 127),Z4046⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4572 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R Z6002 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2525 113),(R Z7255 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420⟩,⟨⟨Z294,Z4884,Z294,Z294⟩,⟨(R Z1737 u38 38),(R (R Z6220 u82 82) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R u15 Z621 15),(R (R Z5375 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2104,(R Z6628 u122 122),Z2104,Z2104⟩,(R u49 Z2917 49),Z3817⟩,⟨⟨(R u79 Z786 79),(R Z5735 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2254,(R Z6945 u122 122),Z2254,Z2254⟩,(R u63 Z3232 63),Z4142⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4646,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z6072,Z1356,Z1356⟩,⟨(R u49 Z2542 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨(R u79 Z344 79),(R (R Z5008 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1871,(R (R Z6364 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3692⟩,⟨⟨(R u79 Z660 79),(R Z5461 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2136,(R Z6695 u110 110),Z2136,Z2136⟩,(R u63 Z3019 63),Z3861⟩,⟨⟨Z934,(R (R Z5771 u36 36) u100 100),Z934,Z934⟩,⟨Z2318,Z7029,Z2318,Z2318⟩,(R u127 Z3255 127),Z4282⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4726,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1534 94),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2598 49),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3531⟩,⟨⟨Z406,(R (R Z5092 u36 36) u100 100),Z406,Z406⟩,⟨(R u102 Z1957 102),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2806,(R (R Z7612 u89 89) u104 104),Z2806,Z2806⟩,Z3735⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5610 u36 36) u91 91) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2156,(R Z6789 u110 110),Z2156,Z2156⟩,(R Z3096 u28 28),Z3971⟩,⟨⟨Z1027,(R (R Z5787 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2360,(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),Z2360,Z2360⟩,(R u63 Z3273 63),(R Z4444 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4458 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1052,Z5828,Z1052,Z1052⟩,⟨(R Z2370 u38 38),(R Z7132 u74 74),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6139 u74 74),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2623 113),(R (R Z7470 u104 104) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R u1 Z426 1),(R Z5141 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6396 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),Z7771,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3747⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5616 u36 36) u91 91) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R (R Z6799 u24 24) u88 88) u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u63 Z3128 63),(R Z3998 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4538 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5872 u124 124),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2478,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2478,Z2478⟩,Z3375⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4828 u36 36) u91 91) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u15 Z531 15),Z5177,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2038,Z6564,Z2038,Z2038⟩,(R Z2881 u24 24),Z3793⟩,⟨⟨Z758,(R (R (R Z5710 u36 36) u96 96) u100 100),Z758,Z758⟩,⟨Z2237,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2237,Z2237⟩,Z3182,(R (R (R Z4083 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4579 u36 36) u100 100),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1171,(R Z6036 u82 82),Z1171,Z1171⟩,⟨(R u113 Z2530 113),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3445⟩,⟨⟨(R u15 Z315 15),(R (R Z4910 u76 76) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1765,(R (R Z6240 u24 24) u88 88),Z1765,Z1765⟩,⟨Z2750,(R (R Z7541 u24 24) u88 88),Z2750,Z2750⟩,Z3665⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z2113,(R Z6659 u110 110),Z2113,Z2113⟩,(R u49 Z2932 49),Z3829⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5751 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2269,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2269,Z2269⟩,(R u63 Z3241 63),Z4162⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4668 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1464,Z6083,Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z7357,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1894 u38 38),(R (R Z6371 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z7558 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3703⟩,⟨⟨Z689,(R (R Z5469 u36 36) u100 100),Z689,Z689⟩,⟨Z2144,(R (R Z6717 u24 24) u88 88),Z2144,Z2144⟩,(R u63 Z3031 63),Z3873⟩,⟨⟨(R u84 Z949 84),(R (R Z5776 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2342 u110 110),(R (R (R Z7049 u74 74) u82 82) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3261 127),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4476 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z5844,Z1070,Z1070⟩,⟨Z2401,(R (R Z7171 u74 74) u122 122),Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u65 Z232 65),(R (R Z4758 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6147 u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7483 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨Z460,(R (R Z5150 u36 36) u100 100),Z460,Z460⟩,⟨Z1977,(R Z6412 u89 89),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R (R Z7799 u104 104) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R (R Z5650 u91 91) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2197,(R (R Z6803 u24 24) u88 88),Z2197,Z2197⟩,(R u63 Z3140 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4546 u96 96) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,(R Z5959 u74 74),Z1112,Z1112⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3392⟩,⟨⟨(R u102 Z283 102),(R (R Z4861 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6200 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩,⟨⟨Z578,(R Z5188 u124 124),Z578,Z578⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6602 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2896,Z3799⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2242,(R (R Z6913 u82 82) u110 110),Z2242,Z2242⟩,Z3194,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4586 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R (R Z6046 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2534 113),(R (R (R Z7289 u82 82) u110 110) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1808,(R Z6335 u110 110),Z1808,Z1808⟩,⟨Z2764,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2764,Z2764⟩,Z3680⟩,⟨⟨(R u79 Z646 79),Z5399,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2121,(R Z6672 u122 122),Z2121,Z2121⟩,Z2966,Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5764 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6956 u24 24) u88 88),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,(R u127 Z3248 127),(R Z4182 u124 124)⟩⟩,⟨⟨⟨Z152,Z4694,Z152,Z152⟩,⟨(R Z1471 u30 30),Z6096,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2551 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3505⟩,⟨⟨Z390,(R Z5039 u76 76),Z390,Z390⟩,⟨(R u102 Z1900 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3721⟩,⟨⟨(R Z696 u30 30),Z5490,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2149,(R (R Z6741 u74 74) u104 104),Z2149,Z2149⟩,(R u127 Z3061 127),Z3880⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5780 u36 36) u100 100),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2347,(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),Z2347,Z2347⟩,(R u63 Z3266 63),(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4502,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5850 u124 124),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7187 u82 82) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326⟩,⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6155 u74 74) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),Z2647,Z2647⟩,Z3593⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2003,Z6534,Z2003,Z2003⟩,⟨(R u127 Z2849 127),(R (R Z7827 u104 104) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),(R (R Z5665 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2212,Z6843,Z2212,Z2212⟩,(R u127 Z3154 127),Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4562 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,Z5994,Z1142,Z1142⟩,⟨(R u49 Z2515 49),(R (R Z7224 u82 82) u89 89),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3412⟩,⟨⟨(R u102 Z291 102),(R (R Z4865 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6212 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨(R Z590 u28 28),(R Z5366 u96 96),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2083,(R Z6615 u110 110),Z2083,Z2083⟩,(R (R Z2911 u88 88) u104 104),Z3813⟩,⟨⟨(R u15 Z766 15),(R Z5731 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2248,(R Z6933 u89 89),Z2248,Z2248⟩,(R u94 Z3212 94),(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4630,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1259 u26 26),Z6066,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2538 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3463⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z4981 u36 36) u76 76) u91 91) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z6352 u24 24) u88 88) u89 89),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2774 u38 38),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3689⟩,⟨⟨(R u79 Z657 79),Z5414,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2133,Z6684,Z2133,Z2133⟩,(R Z2989 u26 26),Z3854⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5768 u36 36) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2303,(R (R Z7018 u104 104) u110 110),Z2303,Z2303⟩,(R u127 Z3252 127),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4714 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z6108 u74 74),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2594,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2594,Z2594⟩,Z3527⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5083,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1911,(R (R Z6383 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u102 Z2798 102),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3727⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z2153,(R (R Z6757 u82 82) u104 104),Z2153,Z2153⟩,Z3082,Z3886⟩,⟨⟨Z1023,(R (R (R Z5784 u36 36) u100 100) u124 124),Z1023,Z1023⟩,⟨Z2354,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2354,Z2354⟩,(R u63 Z3270 63),(R (R (R Z4430 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4522 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1086,Z5863,Z1086,Z1086⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7197 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨Z264,Z4792,Z264,Z264⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6172 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z7498 u24 24) u88 88) u89 89),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3615⟩,⟨⟨(R u15 Z517 15),Z5168,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z2025 u104 104),Z6551,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2859,Z3769⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2219,(R (R Z6884 u74 74) u82 82),Z2219,Z2219⟩,(R u127 Z3165 127),(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4574 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),Z6011,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z7256 u82 82) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432⟩,⟨⟨Z300,Z4885,Z300,Z300⟩,⟨(R u102 Z1755 102),(R Z6223 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2739 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R u15 Z622 15),(R (R Z5376 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2107,(R Z6636 u104 104),Z2107,Z2107⟩,(R u49 Z2920 49),Z3820⟩,⟨⟨(R u79 Z788 79),(R Z5744 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2255,(R (R (R Z6946 u24 24) u88 88) u89 89),Z2255,Z2255⟩,(R u63 Z3234 63),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,(R Z6074 u104 104),Z1361,Z1361⟩,⟨(R u49 Z2543 49),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1885,(R (R Z6366 u24 24) u88 88),Z1885,Z1885⟩,⟨(R Z2779 u38 38),(R (R Z7554 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3696⟩,⟨⟨Z669,(R (R Z5462 u96 96) u124 124),Z669,Z669⟩,⟨Z2139,Z6703,Z2139,Z2139⟩,(R u63 Z3023 63),Z3863⟩,⟨⟨Z935,(R (R (R Z5772 u36 36) u100 100) u124 124),Z935,Z935⟩,⟨Z2319,(R Z7035 u122 122),Z2319,Z2319⟩,(R u127 Z3256 127),Z4286⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4730 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1535 94),(R (R Z6120 u74 74) u89 89),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2609 49),(R Z7457 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5117 u36 36) u91 91) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 Z1960 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),Z7754,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5611 u36 36) u91 91) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2164,(R (R (R Z6793 u24 24) u88 88) u89 89),Z2164,Z2164⟩,Z3124,(R Z3974 u76 76)⟩,⟨⟨Z1032,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1032,Z1032⟩,⟨Z2361,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2361,Z2361⟩,(R u63 Z3274 63),(R Z4446 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4466 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1059,Z5836,Z1059,Z1059⟩,⟨(R Z2372 u38 38),(R (R (R Z7154 u74 74) u104 104) u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3317⟩,⟨⟨(R u65 Z225 65),(R Z4747 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1546 94),(R Z6140 u74 74),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2624 113),(R Z7472 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3555⟩,⟨⟨(R u65 Z447 65),(R Z5144 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R Z6398 u24 24) u88 88) u122 122),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2829,Z7782,Z2829,Z2829⟩,Z3749⟩,⟨⟨(R u15 Z741 15),(R Z5640 u91 91),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z6800 u24 24) u88 88),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u63 Z3136 63),Z4002⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4541 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5899 u24 24) u88 88),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2479,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2479,Z2479⟩,Z3376⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3620⟩,⟨⟨(R u79 Z551 79),Z5183,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2039,(R Z6568 u122 122),Z2039,Z2039⟩,(R Z2883 u24 24),Z3794⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2238,(R (R Z6904 u82 82) u89 89),Z2238,Z2238⟩,Z3183,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4582 u36 36) u100 100) u124 124),Z88,Z88⟩,⟨(R Z1176 u88 88),Z6042,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2531 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1786 u36 36),(R (R Z6294 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,(R (R (R Z7542 u24 24) u88 88) u110 110),Z2753,Z2753⟩,Z3666⟩,⟨⟨(R u15 Z634 15),(R (R Z5381 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2115,Z6663,Z2115,Z2115⟩,(R u113 Z2952 113),Z3830⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5761 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6953 u24 24) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u63 Z3242 63),Z4170⟩⟩,⟨⟨⟨Z139,Z4670,Z139,Z139⟩,⟨Z1465,Z6084,Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R (R (R Z7398 u24 24) u88 88) u89 89),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1896 u38 38),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R (R Z7559 u24 24) u88 88),Z2790,Z2790⟩,Z3704⟩,⟨⟨(R Z692 u30 30),(R (R Z5470 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2145,(R (R Z6731 u74 74) u82 82),Z2145,Z2145⟩,(R u63 Z3036 63),Z3874⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2343 u110 110),(R (R Z7050 u74 74) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3263 127),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4482,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1071,Z5846,Z1071,Z1071⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3323⟩,⟨⟨(R u65 Z237 65),Z4761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6148 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7487 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨Z472,(R (R Z5152 u36 36) u100 100),Z472,Z472⟩,⟨Z1978,(R (R Z6424 u89 89) u104 104),Z1978,Z1978⟩,⟨(R u127 Z2841 127),(R (R Z7822 u104 104) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2198,(R (R Z6804 u24 24) u88 88),Z2198,Z2198⟩,(R u127 Z3151 127),Z4022⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4550 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1122 94),(R (R Z5974 u24 24) u88 88),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2505 u104 104),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3395⟩,⟨⟨(R u102 Z286 102),(R (R Z4862 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2718 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3637⟩,⟨⟨Z580,Z5189,Z580,Z580⟩,⟨(R (R Z2052 u36 36) u38 38),Z6607,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R (R Z2908 u88 88) u104 104),Z3800⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2243,(R (R Z6916 u82 82) u122 122),Z2243,Z2243⟩,(R Z3199 u30 30),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4587 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z6047 u24 24) u88 88),Z1181,Z1181⟩,⟨(R u113 Z2535 113),(R (R Z7291 u82 82) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩,⟨⟨(R u79 Z331 79),(R Z4945 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1809,Z6339,Z1809,Z1809⟩,⟨Z2766,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2766,Z2766⟩,Z3684⟩,⟨⟨(R u79 Z647 79),Z5400,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2125,(R Z6675 u110 110),Z2125,Z2125⟩,Z2976,Z3847⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5765 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z6957 u24 24) u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R u127 Z3249 127),Z4186⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4698,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u94 Z1481 94),(R Z6100 u122 122),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2568 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3506⟩,⟨⟨(R Z400 u88 88),(R Z5051 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u102 Z1901 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),Z2794,Z2794⟩,Z3722⟩,⟨⟨(R Z697 u30 30),(R Z5504 u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2150,(R (R Z6744 u74 74) u110 110),Z2150,Z2150⟩,(R (R Z3068 u91 91) u124 124),Z3881⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2349,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2349,Z2349⟩,(R u63 Z3267 63),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5851,Z1076,Z1076⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3327⟩,⟨⟨Z249,(R Z4786 u91 91),Z249,Z249⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z6159 u74 74),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2652,(R (R (R Z7495 u24 24) u88 88) u89 89),Z2652,Z2652⟩,Z3595⟩,⟨⟨(R Z484 u26 26),(R (R Z5156 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2015,Z6538,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R (R (R Z7829 u104 104) u110 110) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R (R Z5667 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2214,(R Z6859 u110 110),Z2214,Z2214⟩,(R u127 Z3162 127),Z4034⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4564 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5998,Z1148,Z1148⟩,⟨(R u49 Z2518 49),(R Z7252 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6216 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨(R Z591 u28 28),(R Z5370 u96 96),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2095,Z6619,Z2095,Z2095⟩,Z2912,Z3814⟩,⟨⟨(R u15 Z767 15),(R Z5733 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2249,(R Z6939 u104 104),Z2249,Z2249⟩,(R u94 Z3218 94),Z4126⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4634,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1260 u26 26),Z6070,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2540 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3464⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1815 u100 100),(R (R Z6362 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2776 u38 38),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3690⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5433 u36 36) u91 91) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2134,(R Z6688 u122 122),Z2134,Z2134⟩,(R Z2990 u26 26),Z3858⟩,⟨⟨(R Z889 u26 26),(R (R Z5769 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2304,(R Z7020 u104 104),Z2304,Z2304⟩,(R u127 Z3253 127),(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4716 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6112 u74 74),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2595 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3528⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5084,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1923,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1923,Z1923⟩,⟨(R u102 Z2799 102),(R Z7599 u89 89),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3729⟩,⟨⟨(R u15 Z726 15),(R (R Z5605 u91 91) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2154,(R Z6759 u82 82),Z2154,Z2154⟩,Z3085,Z3895⟩,⟨⟨Z1025,(R (R Z5785 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2355,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2355,Z2355⟩,(R u63 Z3271 63),(R (R (R Z4431 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4526 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5865,Z1095,Z1095⟩,⟨Z2454,(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R Z269 u38 38),Z4795,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6176 u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u84 Z2680 84),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3616⟩,⟨⟨(R u15 Z518 15),Z5173,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2027 u104 104),(R Z6555 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2860,Z3771⟩,⟨⟨(R u79 Z754 79),(R (R Z5671 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2224,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2224,Z2224⟩,(R u127 Z3166 127),(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4576 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z6015 u110 110),Z1155,Z1155⟩,⟨(R u113 Z2527 113),(R (R Z7264 u82 82) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3433⟩,⟨⟨(R u15 Z308 15),Z4894,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u102 Z1756 102),(R Z6228 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2743 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R u15 Z630 15),(R (R Z5377 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2108,(R (R Z6638 u104 104) u110 110),Z2108,Z2108⟩,(R u49 Z2921 49),Z3823⟩,⟨⟨(R u79 Z793 79),(R Z5747 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2258,(R (R Z6949 u24 24) u88 88),Z2258,Z2258⟩,(R u63 Z3235 63),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1364 u28 28),(R Z6076 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2544 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3489⟩,⟨⟨Z353,(R (R (R Z5014 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨Z1886,(R (R Z6367 u24 24) u88 88),Z1886,Z1886⟩,⟨Z2781,(R (R Z7555 u24 24) u88 88),Z2781,Z2781⟩,Z3697⟩,⟨⟨Z671,(R Z5463 u96 96),Z671,Z671⟩,⟨Z2141,(R Z6712 u122 122),Z2141,Z2141⟩,(R u63 Z3024 63),Z3864⟩,⟨⟨Z937,(R (R Z5773 u36 36) u100 100),Z937,Z937⟩,⟨Z2321,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2321,Z2321⟩,(R u127 Z3257 127),Z4288⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4733 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1536 94),(R Z6131 u74 74),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),(R Z7461 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3538⟩,⟨⟨(R u1 Z414 1),(R Z5123 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 Z1969 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),(R (R Z7765 u110 110) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5613 u36 36) u91 91) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6796 u24 24) u88 88),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u63 Z3125 63),(R Z3976 u76 76)⟩,⟨⟨Z1038,Z5818,Z1038,Z1038⟩,⟨Z2364,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2364,Z2364⟩,(R u127 Z3292 127),(R Z4450 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23143 ok23143)
