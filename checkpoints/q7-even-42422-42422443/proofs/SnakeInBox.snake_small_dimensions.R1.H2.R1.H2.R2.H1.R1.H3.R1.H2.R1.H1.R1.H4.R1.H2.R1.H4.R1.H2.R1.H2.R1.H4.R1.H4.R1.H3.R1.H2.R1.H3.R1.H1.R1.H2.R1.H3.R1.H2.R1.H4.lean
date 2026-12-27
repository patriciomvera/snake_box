import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8117414150532183326740) (lf 57349)) (node (lf 4362346525) (lf 963877535526600768) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 105561438289964) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1004406082942500914) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3391835) (lf 7748515306650433257508) (lf 9731907719)) (node (lf 129205167055019) (lf 1080943082922672144) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 918836586887086138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1044946177043005514) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 89620666974236) (lf 8117540263416377835562) (lf 79724190736521)) (node (lf 64325524299813) (lf 7527055294175667142684) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 6936741458422261956616) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6107144219) (lf 10939760684) (lf 8117540277710028996676) (lf 6107144219)) (node (lf 138001260044443) (lf 109963377033256) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 1004396186398179364) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 7748398199865981878284) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3506479) (lf 990873288056635412) (lf 1335435)) (node (lf 1368227) (lf 1117004870861127756) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 119855089664044) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 882810542942093372) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3211625) (lf 9002956954059747770404) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 918844284810657808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849541) (lf 112163608821836) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194347) (lf 1099000918718709842) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 9002983983354093436978) (lf 14161191059)) (node (lf 12148056213) (lf 7527136358968959959068) (lf 12148056213) (lf 12148056213)) (node (lf 7852466197) (lf 860280996711710732) (lf 7852466197) (lf 7852466197)) (node (lf 16577781943) (lf 882780299124572168) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1116999921649516590) (lf 8117513259410799607882) (lf 51131384569869)) (node (lf 68723570860061) (lf 119860189937704) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 1004421475165995044) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 7748515293456293724172) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 30239724216359) (lf 119859854671962) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 900822192135553076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1004411581708681284) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 3539321) (lf 8117414160427787976742) (lf 112709673787531)) (node (lf 16107552912) (lf 927820696397660176) (lf 16107552912) (lf 16107552912)) (node (lf 12322920481182758518798) (lf 9150512914241415659596) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1657395039200673872) (lf 6936606350433440595976) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 99516339626117) (lf 13423108136) (lf 8560199080687033729084) (lf 99516339626117)) (node (lf 16577388723) (lf 981870488995971100) (lf 16577388723) (lf 16577388723)) (node (lf 135804250415303) (lf 1098983321835044876) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 9003056017858387312648) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506572181645) (lf 878304194132918326) (lf 9003056061838852423768) (lf 121506572181645)) (node (lf 106115557138589) (lf 119855089664040) (lf 106115557138589) (lf 106115557138589)) (node (lf 121510666272924) (lf 1004411579695415334) (lf 121510666272924) (lf 121510666272924)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 7305712384087305895972) (lf 11208302727)) (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296242312) (lf 8043708256622689763380) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803273) (lf 122608834707526) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956875) (lf 89619861700624) (lf 9003056034351061729318) (lf 9731956875)) (node (lf 102816619585683) (lf 1116978477548240924) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448785) (lf 1004379691844468744) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 6125057697579801018376) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237141) (lf 100066497314860) (lf 7969885260326791331908) (lf 1237141)) (node (lf 136352328237236) (lf 837765192095219752) (lf 136352328237236) (lf 136352328237236)) (node (lf 16711885015) (lf 1004413777510744084) (lf 16711885015) (lf 16711885015)) (node (lf 16846250171) (lf 738667310071709708) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 109964250529850) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 1116991671687872556) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1004400584847409194) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 8560054943508725055508) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 7453367392674450538516) (lf 155655)) (node (lf 532513) (lf 1080971125838446656) (lf 532513) (lf 532513)) (node (lf 1613893) (lf 131954818023468) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1004411580500721714) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3408225) (lf 9002893903664964468772) (lf 13490004101)) (node (lf 1053944578863022218) (lf 900818891184701456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 981894682815184960) (lf 1679437) (lf 1679437)) (node (lf 16175161549) (lf 122610042732624) (lf 16175161549) (lf 16175161549))) (node (node (lf 9731940489) (lf 107212853051420) (lf 846774591849726002) (lf 9731940489)) (node (lf 12685058227) (lf 900818891990007836) (lf 12685058227) (lf 12685058227)) (node (lf 5973368853) (lf 972882532000006152) (lf 5973368853) (lf 5973368853)) (node (lf 136355885383860) (lf 7231925392399170682888) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12550643867) (lf 837765199141748782) (lf 9003002007648207601732) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 918836583665713192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1004406082002976804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9002776796880513089548) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 8117513229723985657876) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 981897981551394894) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 6715425586424339398702) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 1004413780195098684) (lf 1876165) (lf 1876165))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 8560280132286187012132) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 1080973871396290576) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 1117005970708299854) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 1098997069152944216) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 882808886426894396) (lf 14161240211)) (node (lf 134702859460773) (lf 981894680399265820) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852302357) (lf 882810539720867852) (lf 7852302357) (lf 7852302357)) (node (lf 66528306077785) (lf 9002893888271801679880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 878301994975412276) (lf 9003002010946742485066) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 927853678659469352) (lf 35738221912093) (lf 35738221912093)) (node (lf 761885) (lf 1044957720103157796) (lf 761885) (lf 761885)) (node (lf 1056889) (lf 9002920912068589207564) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 8117315080136474017828) (lf 11074117765)) (node (lf 30239724199943) (lf 702640709391581200) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906183) (lf 900825490670485556) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 122608700489796) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3375485) (lf 882796791798988838) (lf 112710479126669)) (node (lf 1466419) (lf 963849493416689680) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 8043744299713359953998) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974505) (lf 8559919828922833928200) (lf 1974505) (lf 1974505))) (node (node (lf 5838659603) (lf 119857706909736) (lf 1098981670956695612) (lf 5838659603)) (node (lf 100617327796375) (lf 102258474057768) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 860278798225293332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018089) (lf 6936642381429482881036) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117288054694580748428) (lf 109964250497078) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105565801365660) (lf 810743593928343596) (lf 105565801365660) (lf 105565801365660)) (node (lf 1827023) (lf 122606687223846) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 8117306064141126238228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 8560090981101837107236) (lf 11208417415)) (node (lf 57727112241161) (lf 918813493921382416) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 9150566944242804670516) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465800) (lf 1004423676470984774) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 9002812842170206535722) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 819740897712635932) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728595) (lf 860278797419986952) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7453223270889304653832) (lf 2007157) (lf 2007157))) (node (node (lf 10805747849) (lf 105564055535660) (lf 7748542345840383574084) (lf 10805747849)) (node (lf 67624059232299) (lf 1116988373152940072) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 8560027917512914272268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 963877535123947578) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601568) (lf 109963377033260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843843) (lf 1004410480452206634) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 7305712375291212873748) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 8117450179329202356244) (lf 1204357)) (node (lf 1319057) (lf 113263121031246) (lf 1319057) (lf 1319057)) (node (lf 125907571875973) (lf 963882476215304236) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3514795) (lf 8560199067492894195748) (lf 2885787659)) (node (lf 33538124898317) (lf 810727106085814288) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688581) (lf 7600977398250670227520) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957100675276) (lf 134153237332048) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1204243) (lf 878301993364799516) (lf 9002857882564526833714) (lf 1204243)) (node (lf 103915996995749) (lf 9150395794262824747036) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852417093) (lf 1044957718224109576) (lf 7852417093) (lf 7852417093)) (node (lf 7986667575) (lf 7305757404690416893960) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 109964250431534) (lf 7969939304621831503942) (lf 12550627467)) (node (lf 35738222026797) (lf 109964048203816) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956382669815962) (lf 1004411579561197604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 7305757406889440149516) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 8560262109091584475156) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 113260637421646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007083520135) (lf 9150395804158429397038) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 972882535489667132) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3482023) (lf 7969759143044550311974) (lf 42333143965709)) (node (lf 131403384971407) (lf 7896125277042280857616) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 1117010368754810966) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1098999268176199772) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946329107) (lf 4496654376) (lf 8560172059089269456956) (lf 1946329107)) (node (lf 1499191) (lf 7600977378459460927516) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 122604942393356) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164312) (lf 972852292208951304) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103914386186381) (lf 109964250480692) (lf 1098997064119550032) (lf 103914386186381)) (node (lf 68723570810925) (lf 1117004865827602472) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 1004396186532397094) (lf 8389369933) (lf 8389369933)) (node (lf 1056833) (lf 9002956940865608237068) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 765702101975515172) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 900805697044971536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 927851486481334324) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044900) (lf 1004421477313478724) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918813498284261508) (lf 3506557) (lf 9002893904764476096550) (lf 918813498284261508)) (node (lf 63225878470707) (lf 85764860084252) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 6567707497755597504520) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499287) (lf 136347495456808) (lf 8117540273311982485564) (lf 1499287)) (node (lf 16711606453) (lf 113254932512808) (lf 16711606453) (lf 16711606453)) (node (lf 9076798001593970114710) (lf 860285395295158292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7969660049559096819724) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615890572) (lf 981884785264377910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 109962840096812) (lf 532543) (lf 532543)) (node (lf 8657772625) (lf 1004421475300212774) (lf 8657772625) (lf 8657772625)) (node (lf 3211529) (lf 6936723450620822208532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3457359) (lf 7453331372673524531236) (lf 1122313)) (node (lf 25841543503883) (lf 1116971880478474256) (lf 25841543503883) (lf 25841543503883)) (node (lf 99740291179273090748661770) (lf 918844287360794678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 1098987173548294214) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 846770193803214890) (lf 13892968591)) (node (lf 1482805) (lf 927827290380140572) (lf 1482805) (lf 1482805)) (node (lf 7718264915) (lf 860285394489851912) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867061) (lf 9002749773083725561864) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563844233) (lf 112163272884268) (lf 945863679390908484) (lf 14563844233)) (node (lf 103916399648923) (lf 109963242799144) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374874) (lf 1004423673115541524) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020102025499227422780) (lf 7231871351402665394188) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1826971) (lf 1116999922454822970) (lf 1826971) (lf 1826971)) (node (lf 17248559293) (lf 918836583665713196) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 1004418177033715754) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 8560090972305744085012) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9002902902068126203924) (lf 1204359)) (node (lf 319523) (lf 13423108220) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1080977167783411756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1004423675128807474) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3260771) (lf 1044925280483409956) (lf 10403029131)) (node (lf 1433647) (lf 900825488254566416) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 927853686846767180) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 990907379560972370) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 945853783786258482) (lf 5570453523)) (node (lf 134702322573461) (lf 7084387479601361141788) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852499033) (lf 860277698176778252) (lf 7852499033) (lf 7852499033)) (node (lf 16712130743) (lf 8117414143935113560072) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 981880387217866798) (lf 9003002008747719229510) (lf 1286173)) (node (lf 33539064504349) (lf 105561438289960) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369947) (lf 122606553006116) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 7969840193544191967244) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 9003056024455457079316) (lf 2483200005)) (node (lf 125355399856260) (lf 1117010368419266646) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489772093634) (lf 7084369478396991160372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1044940129527726140) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7231970444888118886438) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 7896134284241535614992) (lf 16174669969) (lf 16174669969)) (node (lf 44535523139655) (lf 119860190216282) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723048) (lf 5460866824533992112136) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12147925139) (lf 107214597963816) (lf 8560181066288524214332) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 9150503880653881835548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104419007622332438) (lf 1004421473555382284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456473) (lf 9002956938666584981512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682645) (lf 1116999922052169780) (lf 8560280157574954451026) (lf 121506840682645)) (node (lf 95509714816837451367415836) (lf 1080981565829988392) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14832845004) (lf 1004406082137194534) (lf 14832845004) (lf 14832845004)) (node (lf 141303889133760) (lf 6125057704176870785044) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 8560054952304818077732) (lf 4764803079)) (node (lf 127005338427527) (lf 8855139796094808195088) (lf 127005338427527) (lf 127005338427527)) (node (lf 972888033719779464) (lf 1117002670831239220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803303) (lf 1044957722250641476) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3506559) (lf 9002956955159259398182) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 109961632088092) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583965263) (lf 1080983765658763354) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 7748299118475156291592) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 95662008287276) (lf 9003002003250161090620) (lf 12282159239)) (node (lf 1581237) (lf 136347495268392) (lf 1581237) (lf 1581237)) (node (lf 8120901719) (lf 882810540257738772) (lf 8120901719) (lf 8120901719)) (node (lf 114248065300118170422165562) (lf 6125057699778824273932) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 221207) (lf 107214598537270) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 109963242799148) (lf 1581247) (lf 1581247)) (node (lf 1585337443753328672) (lf 1044957720237375526) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3178765) (lf 7969741118750436147220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 8560136017098110894116) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 864770297587662864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221707) (lf 864793391358541882) (lf 120410282221707) (lf 120410282221707)) (node (lf 2056427) (lf 1004418179181199434) (lf 2056427) (lf 2056427))) (node (node (lf 10035172900632860393480) (lf 1080971122617221136) (lf 9002857878166480322602) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 1116978477548273692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954113218) (lf 1004410478170505224) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566517) (lf 747672310303211528) (lf 8389566517) (lf 8389566517))) (node (node (lf 1777801) (lf 119857706909740) (lf 7969939303522319876164) (lf 1777801)) (node (lf 138001394393243) (lf 981883680853491752) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 9002758782482003574796) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 109964250579008) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 963875879145439276) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1044940128319766570) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7453331363877431509012) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 8560136008302017871892) (lf 90117)) (node (lf 270365) (lf 981890282822516800) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 112163608428588) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3490139) (lf 7969876235535350530084) (lf 110510650499207)) (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634004080183119200394) (lf 918844288031883328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1044957722653294666) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956877) (lf 85764860043292) (lf 8560280135584721895466) (lf 9731956877)) (node (lf 64325524299797) (lf 6715425576528734748700) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241853523) (lf 105012487913480) (lf 6241853523) (lf 6241853523)) (node (lf 136355885498548) (lf 7231889363602151653384) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 6107389979) (lf 810743601377476654) (lf 8560262135479863541828) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1080963973643681832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 860285396368900132) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 7969759128750899150860) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3162419) (lf 1044916484390387732) (lf 1597579)) (node (lf 1400995) (lf 112163273277516) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1117024657037197356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 1004410481660166204) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3309929) (lf 8117540260117842952228) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 927851484065415184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 963883583377424462) (lf 13758980293) (lf 13758980293)) (node (lf 16175194343) (lf 990910678095855704) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 981874339434151964) (lf 9003001997752602951730) (lf 12013723795)) (node (lf 16443154597) (lf 864776898684125212) (lf 16443154597) (lf 16443154597)) (node (lf 7852499013) (lf 860285394758287372) (lf 7852499013) (lf 7852499013)) (node (lf 16577650871) (lf 7748515291257270468616) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 95668451377198) (lf 9002956974950468698186) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 131954818023464) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605853) (lf 990896932388569124) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 8560172032700990390284) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 747687703466000420) (lf 11074084997)) (node (lf 25841275035655) (lf 1117024662070427760) (lf 25841275035655) (lf 25841275035655)) (node (lf 119310502125765) (lf 7527109350565335220276) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 909834889686761540) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3187075) (lf 8560136018197622521894) (lf 112710479093899)) (node (lf 131954281660560) (lf 8043744265628499492880) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532717255) (lf 927853681746493516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 7231754255613330292744) (lf 16175194345) (lf 16175194345))) (node (node (lf 810733704834072708) (lf 13423370280) (lf 972880879511273532) (lf 810733704834072708)) (node (lf 12282290327) (lf 95660598984744) (lf 12282290327) (lf 12282290327)) (node (lf 119311441649815) (lf 1099000914021089292) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114409) (lf 6124985642184786214924) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730837) (lf 864791194952532022) (lf 9003056064037875679324) (lf 121508719730837)) (node (lf 864795044787683484) (lf 1117024657037197352) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 14832730268) (lf 909832139229970470) (lf 14832730268) (lf 14832730268)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 801730898994544676) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 837748699420753936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8855364995867386429492) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1004418178912763974) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 6936777505910978658346) (lf 9731956871)) (node (lf 133603213631667) (lf 85770228793372) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 1004384089891045384) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315699) (lf 6272631650169745866760) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563860629) (lf 100060054863916) (lf 8117459212916736180292) (lf 14563860629)) (node (lf 1531963) (lf 864786790262095912) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 105013293219860) (lf 16711885001) (lf 16711885001)) (node (lf 16846119099) (lf 7748371178268217606156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 918841538850160698) (lf 1319063) (lf 1319063)) (node (lf 1441187619047702560) (lf 98964368425004) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 942181) (lf 860290894329774122) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 9002776801278559600660) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 882786896194338836) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 1116999922857476160) (lf 1319069) (lf 1319069)) (node (lf 11953940561512599404548) (lf 136352864600108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 1004413779524010034) (lf 1990819) (lf 1990819))) (node (node (lf 13490069641) (lf 3440993) (lf 9002902910864219226148) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 7600869285471334072336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1080973874617516096) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112397) (lf 122610311200848) (lf 16175112397) (lf 16175112397))) (node (node (lf 10805715085) (lf 783715955829489692) (lf 7969840214434912895026) (lf 10805715085)) (node (lf 12148170917) (lf 7527082315773431414812) (lf 12148170917) (lf 12148170917)) (node (lf 6241804357) (lf 1004421473286946824) (lf 6241804357) (lf 6241804357)) (node (lf 2023543) (lf 8560090965708674318344) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 864786796906020910) (lf 9003056050843736145988) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1080966172666970152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 882810541331480612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 6936777489418304241676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3326259) (lf 8560235087493820203028) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1080977173353726030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113812943986823) (lf 6862999539014284247086) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876133) (lf 122608163618876) (lf 1876133) (lf 1876133))) (node (node (lf 1155085) (lf 3408241) (lf 9003001990056021557284) (lf 1155085)) (node (lf 11745419407) (lf 1117002668415320080) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 113263120449614) (lf 13758980237) (lf 13758980237)) (node (lf 16040943791) (lf 1099000919121363032) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 89620667662364) (lf 7748515319844572790844) (lf 14161436819)) (node (lf 134702859460757) (lf 1080973872201596956) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262711205908) (lf 1004410478438940684) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 113643749955258445950943320) (lf 7969885227341442498568) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 837768497676632116) (lf 990907372917112912) (lf 86322065875085)) (node (lf 68723839311917) (lf 963882476215304232) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 1098983323445657636) (lf 8389369933) (lf 8389369933)) (node (lf 8658034753) (lf 990868890010124300) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 9002758795676143108132) (lf 13221601413)) (node (lf 56628540203047) (lf 702640709660016656) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 9150449850652492824628) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 945863686705791044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3391869) (lf 7748515307749944885286) (lf 112710479093893)) (node (lf 32439284441139) (lf 981863891926204432) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 8855401038958056620110) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105585) (lf 9002641686692668473352) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 131952334995496) (lf 7969939299124273365052) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 105557411594280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1004393986301149204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018073) (lf 7231790286609372577804) (lf 17249018073) (lf 17249018073))) (node (node (lf 8117414157133615939732) (lf 918841538581725238) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916332548252) (lf 819750793317302316) (lf 103916332548252) (lf 103916332548252)) (node (lf 6241853521) (lf 945860936248999974) (lf 6241853521) (lf 6241853521)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 9002812838871671652388) (lf 13355901063)) (node (lf 57727112224777) (lf 927820693310341136) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 981883683135504436) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449416) (lf 1044943978019749958) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 7231970447087142141994) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 864776894657429532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6107619411) (lf 1004393985495842824) (lf 6107619411) (lf 6107619411)) (node (lf 8121131123) (lf 738665111048454152) (lf 8121131123) (lf 8121131123))) (node (node (lf 1319061) (lf 107215269134380) (lf 8117477227315245695044) (lf 1319061)) (node (lf 94905178124558541550665754) (lf 819754091852234792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 972882532805312532) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 9002749775282748817420) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269911) (lf 981886984287633466) (lf 1269911) (lf 1269911)) (node (lf 1441222253865320480) (lf 1080963973643681836) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843811) (lf 1004411579963850794) (lf 843811) (lf 843811)) (node (lf 3522833) (lf 801722102901522452) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 8560172037099036901396) (lf 1335429)) (node (lf 1581217) (lf 117661167542358) (lf 1581217) (lf 1581217)) (node (lf 125907840311429) (lf 981896874993221676) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 972882534818578482) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3539297) (lf 9002920925262728740900) (lf 5033271307)) (node (lf 33538124849165) (lf 900819990696345616) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 918839885421969472) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108044492) (lf 134155384815696) (lf 16108044492) (lf 16108044492))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 9002893911361545863218) (lf 3422724115)) (node (lf 103915996995733) (lf 810733703155580956) (lf 103915996995733) (lf 103915996995733)) (node (lf 5570600981) (lf 1099000913752653832) (lf 5570600981) (lf 5570600981)) (node (lf 16712130803) (lf 7453331357280361742344) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 918841538044854318) (lf 8117513257211776352326) (lf 14698111115)) (node (lf 35738222026781) (lf 918839882200645672) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 909832139095752740) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 7453331359479384997900) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 9002983966861419020308) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 113262784905294) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 918844286823923758) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1004421476776607804) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3506545) (lf 8560054953404329705510) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 8855355968876922372112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 117661166960726) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 1099000919389798492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3557007381) (lf 95668450738216) (lf 9002893916859104002108) (lf 3557007381)) (node (lf 30239992635415) (lf 7896125283639350624284) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617969311018801217558) (lf 945860934504169484) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 13872528070710259417176) (lf 1044909887320621064) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 121506572230797) (lf 918841538447507508) (lf 1098999263142838352) (lf 121506572230797)) (node (lf 68723570810909) (lf 112158508154920) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369885) (lf 860285396503117862) (lf 8389369885) (lf 8389369885)) (node (lf 17249018097) (lf 8117540246923703418892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7748398213060121411620) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 7526974222785304559632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 963880283500363828) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 990899682979577924) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918820095555379338) (lf 3539325) (lf 909818389563260966) (lf 918820095555379338)) (node (lf 92484965266054652776169490) (lf 810733698323644444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 1080977168588996686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 1761431) (lf 10939760680) (lf 8560262131081817030716) (lf 1761431)) (node (lf 1581239) (lf 117653515894824) (lf 1581239) (lf 1581239)) (node (lf 1777753) (lf 1004400583371014164) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707))) (node (node (lf 270363) (lf 981891933365026870) (lf 270363) (lf 270363)) (node (lf 516155) (lf 819754091852234796) (lf 516155) (lf 516155)) (node (lf 5973352481) (lf 990896932522786854) (lf 5973352481) (lf 5973352481)) (node (lf 3227913) (lf 7231871355800711905300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541129293831) (lf 3490127) (lf 846766895268331556) (lf 22541129293831)) (node (lf 58827026571307) (lf 79173159026704) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233316286277107722) (lf 927851486615552054) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266859) (lf 1099000917913403462) (lf 8255266859) (lf 8255266859))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 7969840210036866383914) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 963856087935975452) (lf 33538661834789) (lf 33538661834789)) (node (lf 63228026216531) (lf 860290892048072712) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131109) (lf 6272640657369000624136) (lf 8121131109) (lf 8121131109))) (node (node (lf 1777813) (lf 113260637044780) (lf 990899676335702084) (lf 1777813)) (node (lf 138001394393267) (lf 918833285130780712) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191309338) (lf 1044940126843371540) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025498824769596) (lf 747674509326467084) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1237135) (lf 102265521143866) (lf 1237135) (lf 1237135)) (node (lf 1581217) (lf 102262903357484) (lf 1581217) (lf 1581217)) (node (lf 1925349) (lf 972882534281707562) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9002812830075578630164) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 7748542319452104507412) (lf 1335431)) (node (lf 352291) (lf 13423370364) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 981902372551442476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 1044940128856637490) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3309923) (lf 1098968476817162276) (lf 11476770955)) (node (lf 25841409253391) (lf 7527136352371890192400) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140365) (lf 963882483865796684) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 1004423677276291154) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 918820090991108124) (lf 1098976173398556722) (lf 10134659219)) (node (lf 12685058213) (lf 900822190524940316) (lf 12685058213) (lf 12685058213)) (node (lf 6241853461) (lf 1004392886252634124) (lf 6241853461) (lf 6241853461)) (node (lf 16577880279) (lf 8560136001704948105224) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 981891932828155950) (lf 945866977925791818) (lf 33537050976269)) (node (lf 68723570860085) (lf 112163608428584) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869853) (lf 945860936114782244) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 8117414146134136815628) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 6272640672762163413028) (lf 4630683653)) (node (lf 1026919682161262724) (lf 117660831416406) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 900819993112264756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040927463) (lf 1098983325056270396) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 846767994779959334) (lf 81000834017446539126980612)) (node (lf 16174817425) (lf 8043708236831480463376) (lf 16174817425) (lf 16174817425)) (node (lf 61028331806795) (lf 136352864632952) (lf 61028331806795) (lf 61028331806795)) (node (lf 1657386792662138960) (lf 6051162634893771505672) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516339626131) (lf 102265520603176) (lf 9002902924058358759484) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 918820094212669468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748167) (lf 1004423672578670604) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 8560262102494514708488) (lf 16712130793) (lf 16712130793))) (node (node (lf 103914654638221) (lf 98966986260532) (lf 9003002015344788996178) (lf 103914654638221)) (node (lf 106115557187765) (lf 1117010363385823272) (lf 106115557187765) (lf 106115557187765)) (node (lf 121510666272924) (lf 882810541465698342) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162371) (lf 6567779561946705330196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 9002776810074652622884) (lf 4765048839)) (node (lf 819750800901554310) (lf 702640715028725776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044945627757707400) (lf 109963243388980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1098986074036666436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3539327) (lf 8560262118987189125158) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 918820090991149084) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5436465169) (lf 1117012562677792858) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 8117233999950018412552) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 98966985670700) (lf 9003056046445689634876) (lf 14429642887)) (node (lf 16711688373) (lf 8321859624) (lf 16711688373) (lf 16711688373)) (node (lf 991321) (lf 1004410478975811604) (lf 991321) (lf 991321)) (node (lf 16846315739) (lf 6936714439023520940044) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 918833285130780716) (lf 1564859) (lf 1564859)) (node (lf 1585337443753263136) (lf 1098983323579875366) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3195149) (lf 9002758786880050085908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188972292462395396) (lf 3424599) (lf 9002857874867945439268) (lf 1188972292462395396)) (node (lf 90068884532266470469812234) (lf 109960826814480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 918844287629230138) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 972888583004946506) (lf 1925323) (lf 1925323))) (node (node (lf 10035389081661512728588) (lf 1116999919636250640) (lf 8117459198623085019178) (lf 10035389081661512728588)) (node (lf 64324987412517) (lf 85770228826140) (lf 64324987412517) (lf 64324987412517)) (node (lf 981902380672499858) (lf 891817738707189768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641320629) (lf 7969741112153366380552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972865490509791368) (lf 119859854393388) (lf 8117513256112264724548) (lf 972865490509791368)) (node (lf 102816351084699) (lf 1080962874132037672) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 860278799299035172) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 6936741460621285212172) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 918841539252813888) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 981890277923356716) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1098983323848310826) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 846758099175309332) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 9002857866071852417044) (lf 155653)) (node (lf 4362346513) (lf 981891934036115520) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 113263120072748) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3318163) (lf 8117450188125295378468) (lf 13490004103)) (node (lf 1053944579064422562) (lf 79173159059472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058123378647646346) (lf 927851487286640704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956873) (lf 89620667007004) (lf 9003001993354556440618) (lf 9731956873)) (node (lf 64324987297813) (lf 6862999529118679597084) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973368901) (lf 122604673957896) (lf 5973368901) (lf 5973368901)) (node (lf 1117027414004498612) (lf 8560054936911655288840) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537361555) (lf 819750800632234030) (lf 9002983993249698086980) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1116992771199516712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 1004400584444756004) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 8117333081340843999244) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3227955) (lf 1098959680724140052) (lf 1335443)) (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 131949717749804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1004411581171810364) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624369291) (lf 3342697) (lf 8560262117887677497380) (lf 13624369291)) (node (lf 11745452199) (lf 963880281084444688) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 981897981886939214) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 1004423677678944344) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 9003056040948131495986) (lf 14161207443)) (node (lf 16443154581) (lf 918844285615964188) (lf 16443154581) (lf 16443154581)) (node (lf 6241689621) (lf 860290892316508172) (lf 6241689621) (lf 6241689621)) (node (lf 9150697582724241866934) (lf 7969876220142187741192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 107214061666350) (lf 8117540281008563880010) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 136352864600104) (lf 35738221977629) (lf 35738221977629)) (node (lf 761933) (lf 1004423674189283364) (lf 761933) (lf 761933)) (node (lf 8658067521) (lf 9002893890470824935436) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 7748380198661611896868) (lf 13221568645)) (node (lf 30239321546759) (lf 131954482577520) (lf 30239321546759) (lf 30239321546759)) (node (lf 128106595147973) (lf 9150422829054728552500) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1004413780731969604) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3219847) (lf 9002857875967457067046) (lf 86321394720901)) (node (lf 131954281660560) (lf 8855401004873196158992) (lf 131954281660560) (lf 131954281660560)) (node (lf 113813078204559) (lf 8855401037858544992332) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 7453115184498247565320) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 113260637044776) (lf 990895278289190972) (lf 1237015)) (node (lf 16577388711) (lf 98959536521256) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 860277698713649172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114393) (lf 6272559594774731063308) (lf 16712114393) (lf 16712114393))) (node (node (lf 121508719730829) (lf 878307492667850806) (lf 121508719730829) (lf 121508719730829)) (node (lf 105565801365684) (lf 131949717749800) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827035) (lf 1004413778718703654) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7748371182666264117268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 7969795170742057713700) (lf 11208351879)) (node (lf 22542605918217) (lf 864770297587630096) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 9150512901047276126260) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080992019110461640) (lf 972886383981690950) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 7231925411090868355114) (lf 11745239183)) (node (lf 133603213598867) (lf 783712100156801052) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583965201) (lf 860277697908342792) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 6567779555349635563528) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237129) (lf 102265520603180) (lf 9002902928456405270596) (lf 1237129)) (node (lf 33539064487979) (lf 109962840096808) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354006221000) (lf 122605479264276) (lf 136354006221000) (lf 136354006221000)) (node (lf 1130536563082215610) (lf 7969732107153134878732) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1319055) (lf 927843788759089210) (lf 1319055) (lf 1319055)) (node (lf 1441222253865320508) (lf 837769590141796396) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 876647) (lf 1004406082405629994) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 6936777493816350752788) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 7748515297854340235284) (lf 1106053)) (node (lf 10805813393) (lf 105564056027200) (lf 10805813393) (lf 10805813393)) (node (lf 125907840344261) (lf 13422788652) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 122607492530226) (lf 1597603) (lf 1597603))) (node (node (lf 900799099506311300) (lf 3473761) (lf 909817290051633188) (lf 900799099506311300)) (node (lf 33538124898341) (lf 8855247882485865283600) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140427) (lf 1117002671636545600) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957100675276) (lf 127556167467088) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10805715081) (lf 878297595318222876) (lf 8117414167024857743410) (lf 10805715081)) (node (lf 12148170901) (lf 7600869292068403839004) (lf 12148170901) (lf 12148170901)) (node (lf 7852499027) (lf 1004423672310235144) (lf 7852499027) (lf 7852499027)) (node (lf 8121147479) (lf 9002812823478508863496) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 878307492130979886) (lf 9002920943954426413126) (lf 12550627475)) (node (lf 1548349) (lf 1116994970222805032) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1004410480049553444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 9002812825677532119052) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3424565) (lf 9002956945263654748180) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 1117005968225271886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 7084360467899201519662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 945860937725395004) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3441009) (lf 9003056033251550101540) (lf 24740957888523)) (node (lf 16040452263) (lf 109960827469840) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 981902379933450326) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 1044956072647655516) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 107212853706780) (lf 7969876248729490063420) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1117002669220626460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1004411577950584844) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 7969903241739952013320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914386186389) (lf 878307492533633076) (lf 1098993765584617552) (lf 103914386186389)) (node (lf 68723839311901) (lf 981896874993221672) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241755165) (lf 1099000915631702052) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 1044912086343876620) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 6936741473815424745508) (lf 11074183301)) (node (lf 56628540137479) (lf 6641530507245635469328) (lf 56628540137479) (lf 56628540137479)) (node (lf 128106595147913) (lf 864790092823658548) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1004418178778546244) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3416479) (lf 7969876236634862157862) (lf 702640716170477700)) (node (lf 30240126951443) (lf 9150666003643397701648) (lf 30240126951443) (lf 30240126951443)) (node (lf 999912930287337614) (lf 9150548944137946316878) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 6051198663690790535176) (lf 1990771) (lf 1990771))) (node (node (lf 1237139) (lf 131954482479144) (lf 8117513251714218213436) (lf 1237139)) (node (lf 12953510069) (lf 13422133288) (lf 12953510069) (lf 12953510069)) (node (lf 9076798002144061571222) (lf 860280997248581652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712016089) (lf 666609716033650700) (lf 16712016089) (lf 16712016089))) (node (node (lf 8117414157133615939724) (lf 927841589735833654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105565801316508) (lf 837765192095219756) (lf 105565801316508) (lf 105565801316508)) (node (lf 8657805393) (lf 1004418176765280294) (lf 8657805393) (lf 8657805393)) (node (lf 3482023) (lf 9002749779680795328532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 1400875) (lf 963849490866176016) (lf 1400875) (lf 1400875)) (node (lf 58829174300683) (lf 9150666023434607001652) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 1044957722384859206) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 109960826740752) (lf 7305757423382114566186) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 109961632120860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7718232147) (lf 860280996443275272) (lf 7718232147) (lf 7718232147)) (node (lf 66528306159669) (lf 7969732104954111623176) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14563942549) (lf 13423108140) (lf 8560199085085080240196) (lf 14563942549)) (node (lf 94905178124558541550600218) (lf 837768490630152232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1004421474092253204) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619388) (lf 6272640659568023879692) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 1581245) (lf 864793387331960876) (lf 1581245) (lf 1581245)) (node (lf 942187) (lf 122606955659306) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 7748434233061047418900) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 9002893894868871446548) (lf 1597573)) (node (lf 12953329809) (lf 119860190797914) (lf 12953329809) (lf 12953329809)) (node (lf 1026932878649893058) (lf 1080976068271767596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 1004421476105519154) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033517067) (lf 3162467) (lf 972867685371740196) (lf 5033517067)) (node (lf 1351112876580225036) (lf 819734305340571664) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51132458688525) (lf 927847084676726848) (lf 51132458688525) (lf 51132458688525)) (node (lf 15705342156) (lf 972892981051457618) (lf 15705342156) (lf 15705342156))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 9002902918560800620594) (lf 5570207763)) (node (lf 99517816152213) (lf 6863008536317934354460) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852417045) (lf 860268902083624972) (lf 7852417045) (lf 7852417045)) (node (lf 16712130791) (lf 846751502105542664) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 9002956972751445442630) (lf 14698373275)) (node (lf 68723839311931) (lf 1080969471201902632) (lf 68723839311931) (lf 68723839311931)) (node (lf 761947) (lf 1004413778584485924) (lf 761947) (lf 761947)) (node (lf 2023647) (lf 846753701128798220) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8560280123490093989908) (lf 2483134469)) (node (lf 98967120789636) (lf 981902379597906006) (lf 98967120789636) (lf 98967120789636)) (node (lf 118211393151111) (lf 927851486078681134) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 990896933999181884) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3539313) (lf 9002776811174164250662) (lf 42334217805837)) (node (lf 12953444497) (lf 9150503874056812068880) (lf 12953444497) (lf 12953444497)) (node (lf 990904631520952460) (lf 1080983770759037018) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 1099005865245966440) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 98966985670696) (lf 7969885255928744820796) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 8043699236229295472668) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713788950) (lf 1004418175020449804) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872528070710125199448) (lf 1098953083654373384) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 121508719730843) (lf 963877534721294388) (lf 8117540285406610391122) (lf 121508719730843)) (node (lf 68723570745373) (lf 1080977167783411752) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 1004400584578973734) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018049) (lf 8560280119092047478796) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3342661) (lf 7969759141945038684196) (lf 1105927)) (node (lf 100617059360903) (lf 7600761199080276983824) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906121) (lf 981894682009878580) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004648) (lf 1004423676336767044) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 918820095354028164) (lf 3359103) (lf 972868784883367974) (lf 918820095354028164)) (node (lf 92487031319406406334308386) (lf 837755296490520604) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465229) (lf 8855419057754612645974) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 13087244328) (lf 9002983988851651575868) (lf 12282159251)) (node (lf 16711688375) (lf 119852807585832) (lf 16711688375) (lf 16711688375)) (node (lf 729175) (lf 860290892853379092) (lf 729175) (lf 729175)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 1080971125167358006) (lf 270359) (lf 270359)) (node (lf 516151) (lf 837768490630152236) (lf 516151) (lf 516151)) (node (lf 1585337443753328720) (lf 1004423674323501094) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3293449) (lf 747678907372978196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 7969840206738331500580) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 810727101253910544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 900825491073138746) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 111063492853834) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 981874338628845584) (lf 8117414162626811232298) (lf 1187857)) (node (lf 33538661834773) (lf 981870486713892892) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361377491) (lf 1004406080123928584) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306044981) (lf 6567788562548890320904) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1319049) (lf 117658683621420) (lf 1044942872669454404) (lf 1319049)) (node (lf 103916399583387) (lf 927840484519739432) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1044957719029415956) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 7969741114352389636108) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 107214866972730) (lf 1564823) (lf 1564823)) (node (lf 2105537) (lf 109964048203820) (lf 2105537) (lf 2105537)) (node (lf 1990885) (lf 1004421475568648234) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 7231970434992514236436) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 9002920916466635718676) (lf 1597575)) (node (lf 417827) (lf 981896882039767116) (lf 417827) (lf 417827)) (node (lf 1026932878448541828) (lf 1080981565829988396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 1098983324385181746) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3342691) (lf 7969939285930133831716) (lf 13624254603)) (node (lf 61026049810471) (lf 7600923328666862616592) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458639373) (lf 1080976074177642572) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1044957723190165586) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 918820090991370268) (lf 9002956961756329164850) (lf 10403094675)) (node (lf 12685058197) (lf 837755300919853084) (lf 12685058197) (lf 12685058197)) (node (lf 7852466245) (lf 860278797688422412) (lf 7852466245) (lf 7852466245)) (node (lf 16577880247) (lf 9002857859474782650376) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 990902974870585418) (lf 51129237020685)) (node (lf 33539064438813) (lf 113263120072744) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369947) (lf 1004418176631062564) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 8560136003903971360780) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 6567788577942053109796) (lf 4630814725)) (node (lf 1026919682161262724) (lf 1080983770423492698) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 9150404814656219037748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1099000917242314812) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 7748479278952925855782) (lf 81000834017453136196747268)) (node (lf 12886327440) (lf 8855364976076177129488) (lf 12886327440) (lf 12886327440)) (node (lf 61028197556295) (lf 7896134317226884448332) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723024) (lf 6124949611188743929864) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10537312389) (lf 105564055535656) (lf 909830484191166524) (lf 10537312389)) (node (lf 12282388647) (lf 8043708243428550230044) (lf 12282388647) (lf 12282388647)) (node (lf 135804250415315) (lf 1044940126306500620) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130777) (lf 8560280116893024223240) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506840682637) (lf 107214464319540) (lf 9003056058540317540434) (lf 121506840682637)) (node (lf 106115557187741) (lf 1080983764853276712) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832844956) (lf 1004410480183771174) (lf 14832844956) (lf 14832844956)) (node (lf 3187075) (lf 6936714443421567451156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 6936777502612443775012) (lf 9597689991)) (node (lf 1035927981531652258) (lf 79167790317584) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560262138234951729288) (lf 9150503893848021368884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 1099000917779185732) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 9002983976757023670310) (lf 5301739535)) (node (lf 102816619602099) (lf 927827290380107804) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434513) (lf 1117024657305698416) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 8559955857719852957704) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 98960543219756) (lf 891820483728162884) (lf 14429905047)) (node (lf 2039989) (lf 810743593928343592) (lf 2039989) (lf 2039989)) (node (lf 136903762043081) (lf 1004411578487455764) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 7231862344203410636812) (lf 16846315707) (lf 16846315707))) (node (node (lf 516111) (lf 878307492936286266) (lf 516111) (lf 516111)) (node (lf 1564855) (lf 927840484519739436) (lf 1564855) (lf 1564855)) (node (lf 1585337443484827680) (lf 1099000915765919782) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292932182022) (lf 3490135) (lf 7453367401470543560740) (lf 1188972292932182022)) (node (lf 90068884532267569981440010) (lf 918813493921415184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439435) (lf 927851486883987514) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925291) (lf 1004421477716131914) (lf 1925291) (lf 1925291))) (node (node (lf 10035389081661512728584) (lf 89619862355984) (lf 990885382684540970) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 6641611578635998052380) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771729391762) (lf 1004411577682149384) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 8117315064743311228936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 136350381572140) (lf 8560235113882099269700) (lf 1269787)) (node (lf 138001260109995) (lf 1116991671687872552) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 1004393987374891044) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 7231889365801174908940) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 927847087293972544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 1080969471201902636) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1099000916034355242) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 7748479269057321205780) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 7305793440084505690132) (lf 90119)) (node (lf 270353) (lf 1080969474624847936) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 117661166649388) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 3375457) (lf 8560172045895129923620) (lf 9731907717)) (node (lf 1053937981793255562) (lf 7084360451406527102992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 963880284305670208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 122609640030288) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 85766403620892) (lf 7231970451485188653106) (lf 88520417976457)) (node (lf 11363716799950764670996) (lf 7084360458003596869660) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852466259) (lf 1004418174752014344) (lf 7852466259) (lf 7852466259)) (node (lf 134706416615604) (lf 9002776794681489833992) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10537361547) (lf 878301994572759086) (lf 8560280149878373056580) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 109963645501480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 860290893927120932) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 8560054939110678544396) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3277107) (lf 7969939277134040809492) (lf 1597587)) (node (lf 1351717) (lf 981897979403911246) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 136347764326444) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 909832140706365500) (lf 2007269) (lf 2007269))) (node (node (lf 13624500363) (lf 3285391) (lf 9002983975657512042532) (lf 13624500363)) (node (lf 11745452175) (lf 981894679593959440) (lf 11745452175) (lf 11745452175)) (node (lf 14832738507) (lf 1080977173689270350) (lf 14832738507) (lf 14832738507)) (node (lf 16175194287) (lf 1044957723592818776) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 1080953531236483100) (lf 7453367414664683094076) (lf 12013756563)) (node (lf 103915996881045) (lf 927851484870721564) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852498965) (lf 1004406080392364044) (lf 7852498965) (lf 7852498965)) (node (lf 2039929) (lf 8117450172732132589576) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 9002983996548232970314) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 13422788648) (lf 68723839311925) (lf 68723839311925)) (node (lf 1024093) (lf 1044940127917113380) (lf 1024093) (lf 1024093)) (node (lf 8658034801) (lf 8560199054298754662412) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 56628540153895) (lf 136352529088632) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 837768495059386420) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 107764957970500) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 3309947) (lf 7453367402570055188518) (lf 112709673787525)) (node (lf 16107700368) (lf 9150548910053085855760) (lf 16107700368) (lf 16107700368)) (node (lf 131405532717199) (lf 981896877275037772) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 8117197971152999383048) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691175955) (lf 117660831105064) (lf 1044938474622943292) (lf 3691175955)) (node (lf 16577388695) (lf 100059182366760) (lf 16577388695) (lf 16577388695)) (node (lf 135804116066455) (lf 1004392886789505044) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 6567707499954620760076) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6936696433977169445004) (lf 109963377926198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864795044787683484) (lf 136347764326440) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827031) (lf 105014501179430) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 8117369123332002562084) (lf 13355835527)) (node (lf 57727112241189) (lf 109960826781712) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 9150548929844295155764) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117020816129425608) (lf 1004421477447696454) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892722831) (lf 878304191582781456) (lf 7748434245155675324458) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 810733698323677212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540220432) (lf 1004392885984198664) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056519836713138) (lf 6936714436824497684488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1777815) (lf 102259078152236) (lf 909834882237677636) (lf 1777815)) (node (lf 67624059232307) (lf 918829986595848232) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 945860935041040404) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 8117306059743079727116) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564833) (lf 927848738104918074) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601568) (lf 864791188308672556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 882810541734133802) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 7969876226739257507860) (lf 1138821)) (node (lf 12953329821) (lf 107215269625920) (lf 12953329821) (lf 12953329821)) (node (lf 112713432342661) (lf 927853678659469356) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3490145) (lf 7969903257133114802212) (lf 1138699)) (node (lf 24741897609229) (lf 9150395787665754980368) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 109964048695360) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108044516) (lf 127558314950736) (lf 16108044516) (lf 16108044516))) (node (node (lf 720655664502898824) (lf 819744752848519196) (lf 8560136024794692288562) (lf 720655664502898824)) (node (lf 16443154611) (lf 8855247889082935050268) (lf 16443154611) (lf 16443154611)) (node (lf 6241804309) (lf 1044940126038065160) (lf 6241804309) (lf 6241804309)) (node (lf 8121147447) (lf 7231970428395444469768) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 109962841055278) (lf 945864778902536262) (lf 14698111123)) (node (lf 35738222026805) (lf 102262903357480) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029609626) (lf 891817740586237988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 7231970430594467725324) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 8117540251321749930004) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1117005970372755534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 900818893197967406) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1004418178241675324) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3457393) (lf 6936741474914936373286) (lf 24740957921293)) (node (lf 16040452239) (lf 7600977371862391160848) (lf 16040452239) (lf 16040452239)) (node (lf 121509793800333) (lf 1080981571735781462) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1044957723861254236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 10939105320) (lf 8117450201319434911804) (lf 1220629)) (node (lf 9002857884217955877012) (lf 109961632776220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1004413776973873164) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 9002920909869565952008) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 121506572230805) (lf 109963243708468) (lf 1044953867785797712) (lf 121506572230805)) (node (lf 33538661785629) (lf 1080976068271767592) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369885) (lf 860280998456541222) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 8117513225325939146764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 7231889378995314442276) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 7084252365015470014480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906181) (lf 918844287226576948) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 972885284470063172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 8117450189224807006246) (lf 7526974222789667537028)) (node (lf 32439284424723) (lf 1080943083728535568) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998050958) (lf 981897976786665550) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 6272559592575707807752) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237127) (lf 136350381572136) (lf 9002956967253887303740) (lf 1237127)) (node (lf 1499317) (lf 112155286667304) (lf 1499317) (lf 1499317)) (node (lf 9076798002144061472918) (lf 1004396185324437524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 7748299120674179547148) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414155484147122316) (lf 963877534855512118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 864786790262095916) (lf 1564735) (lf 1564735)) (node (lf 6241787937) (lf 972882534013272102) (lf 6241787937) (lf 6241787937)) (node (lf 3178761) (lf 6272640663966070390804) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305757420083579682852) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 1080943082922639376) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 1116991671956865076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960491) (lf 1098987168514752575) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 109964250185744) (lf 7453331375972059414570) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 918820090991181852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151123) (lf 1004396184519131144) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 8117306057544056471560) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220745) (lf 13423370284) (lf 9002920942854914785348) (lf 1220745)) (node (lf 103916399648939) (lf 864790088797028392) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 990896931314827284) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 114852675792889672658288700) (lf 6936723446222775697420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 1080971125435793466) (lf 1564827) (lf 1564827)) (node (lf 12953559201) (lf 109963645501484) (lf 12953559201) (lf 12953559201)) (node (lf 106994141370981130044981282) (lf 945860936517435434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 7969795161945964691476) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 7748524305053594992660) (lf 1138823)) (node (lf 303139) (lf 131954818703472) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 112158508154924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 990896933328093234) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3195235) (lf 990882084149657636) (lf 9597722763)) (node (lf 1351112876580175884) (lf 900822189719633936) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 51132727140421) (lf 981890280205271104) (lf 51132727140421) (lf 51132727140421)) (node (lf 16107995340) (lf 1004421478253002834) (lf 16107995340) (lf 16107995340))) (node (node (lf 3422773267) (lf 864780749122306076) (lf 9002920932959310135346) (lf 3422773267)) (node (lf 134702322573477) (lf 7527091322972686172188) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241853509) (lf 1004384090159480844) (lf 6241853509) (lf 6241853509)) (node (lf 16712130775) (lf 7969840191345168711688) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 9002983994349209714758) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 1116998268757737512) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869901) (lf 105014366961700) (lf 6241869901) (lf 6241869901)) (node (lf 2023615) (lf 7748479264659274694668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 9003001981259928535060) (lf 4630618117)) (node (lf 125356406513826) (lf 1080981571400237142) (lf 125356406513826) (lf 125356406513826)) (node (lf 127007486173319) (lf 6863008549512073887796) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274535) (lf 1004423675799896124) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 9002812839971183280166) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 918813497142902800) (lf 16174817455) (lf 16174817455)) (node (lf 1695823) (lf 1117012567778066522) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 1099005867393450088) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312403) (lf 100066497314856) (lf 8117459208518689669180) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 8855355975473992138780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419557713690646) (lf 972882532268441612) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130805) (lf 8117513223126915891208) (lf 16712130805) (lf 16712130805))) (node (node (lf 88521223348365) (lf 1116991674574110772) (lf 9002984000946279481426) (lf 88521223348365)) (node (lf 95507501207548606221221916) (lf 1117005965339246632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 121510733389981) (lf 860290894061338662) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 9003001976861882023948) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 8117333094534983532580) (lf 2617319431)) (node (lf 127005875364007) (lf 8043483056850111528976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258756) (lf 1080973873812209716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196226605860028456) (lf 1044942878508122180) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 918820095555379332) (lf 3383707) (lf 1044926379995037734) (lf 918820095555379332)) (node (lf 92487031301390908245950482) (lf 864776894657396764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 981902374833176662) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 666607517010395144) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 95668450738220) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 2039991) (lf 131948911886376) (lf 2039991) (lf 2039991)) (node (lf 8120901719) (lf 1004406080929234964) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 9002677717688710758412) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 100066497888310) (lf 270351) (lf 270351)) (node (lf 516143) (lf 864790088797028396) (lf 516143) (lf 516143)) (node (lf 1585317652275527712) (lf 1044940128051331110) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3326217) (lf 7748380189865518874644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 8117414159328276348964) (lf 1188959098322862084)) (node (lf 90068884532267570048622626) (lf 837748699420786704) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813212455051) (lf 7527136375461634375738) (lf 113813212455051) (lf 113813212455051)) (node (lf 1958123) (lf 122609103142986) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 981891930814890000) (lf 8560136020396645777450) (lf 44531361882121)) (node (lf 64325524299827) (lf 1080949679992438812) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953375891) (lf 882810539452432392) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131061) (lf 6936723444023752441864) (lf 8121131061) (lf 8121131061))) (node (node (lf 1777825) (lf 117660831105068) (lf 1098986069003206724) (lf 1777825)) (node (lf 138001394393259) (lf 963869282075574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1098983322371915796) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 8560036924712169029644) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 109964049014848) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 927847081589604396) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1004423674591936554) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7305757411287486660628) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 945837291111841812) (lf 1204363)) (node (lf 1351843) (lf 1080976071694614604) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1117010363385823276) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 1099000916571226162) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3178857) (lf 8117513238520078680100) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 864770301614358544) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249052440094493458444) (lf 1117004871196672076) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 8560262125584258891826) (lf 12013707411)) (node (lf 16443220149) (lf 900825489059872796) (lf 16443220149) (lf 16443220149)) (node (lf 5973254165) (lf 1004393985764278284) (lf 5973254165) (lf 5973254165)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 1044946171204337738) (lf 51131384569877)) (node (lf 68723570860077) (lf 117661166649384) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869853) (lf 972882533879054372) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 9002857861673805905932) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 6936723459416915230756) (lf 9463472261)) (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 7084387492795500675124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 891820491177246788) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3506553) (lf 7969840207837843128358) (lf 86321394720907)) (node (lf 16107700398) (lf 9150512881256066826256) (lf 16107700398) (lf 16107700398)) (node (lf 12322920481182758551566) (lf 8855365009061525962828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577380161132323209296) (lf 6272523563778688778248) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147990677) (lf 107215269134376) (lf 8117477222917199183932) (lf 12147990677)) (node (lf 12282388631) (lf 8855364982673246896156) (lf 12282388631) (lf 12282388631)) (node (lf 119311441748119) (lf 1044957718492545036) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018101) (lf 9003001974662858768392) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386137229) (lf 837769597188259894) (lf 9003002018643323879512) (lf 103914386137229)) (node (lf 103916399665309) (lf 1117012562409111592) (lf 103916399665309) (lf 103916399665309)) (node (lf 121510666272924) (lf 891817740720455718) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 7231925407792333471780) (lf 10134560903)) (node (lf 1035923583015338118) (lf 810727101253877776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258696) (lf 918833288352202804) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835899593) (lf 1004413780866187334) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 89619861667856) (lf 8560280133385698639910) (lf 5301985295)) (node (lf 133603213615283) (lf 1080949679992406044) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 860264503768612872) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 9002677715489687502856) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 107214463729708) (lf 7748524331441874059332) (lf 10134659209)) (node (lf 2040001) (lf 819750793317302312) (lf 2040001) (lf 2040001)) (node (lf 14564384969) (lf 909832138022010900) (lf 14564384969) (lf 14564384969)) (node (lf 16846250203) (lf 7453223273088327909388) (lf 16846250203) (lf 16846250203))) (node (node (lf 10551816850932691550222) (lf 109963646361658) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1564847) (lf 1080962874132037676) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 860285396771553322) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 765693305882492948) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972292932182020) (lf 3359067) (lf 882795692287361060) (lf 1188972292932182020)) (node (lf 102816082649227) (lf 927820693310373904) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 109963646042170) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1004423676739420234) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512712200) (lf 107212048400400) (lf 1044928579018293290) (lf 10035389081661512712200)) (node (lf 33538661720085) (lf 6862972507520915324956) (lf 33538661720085) (lf 33538661720085)) (node (lf 1089990970752647314) (lf 909832137216704520) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 9002758780282980319240) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3959660571) (lf 136352529055788) (lf 9002956971651933814852) (lf 3959660571)) (node (lf 138001260109979) (lf 98964368425000) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 860280998322323492) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889000144529899582) (lf 765688907835981836) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214830097) (lf 927848738507571264) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 1116998268757737516) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 860290894866645042) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 7969840197942238478356) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p38275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c98b92e884bf192412f5319906621f6448887ca62f1c440a5888b067620c645e8830a62b06240e3531382de4c460b98460a1a30eac5f04fd79fae4342987c2a7013e0a1a413c629104d4c36036864908814c2e07680e900514c2600a85f704714c1e2ff801d24c949be3d885d8a197137c9374fd99fb2141c290851d20193f667ec85150a22403a7ecd0270a5245e227ec40709f93f4e7e990cd0a523f627e9c5210a3a3f4a7ebd3071fae14a486553078a2a14447e95305875216a496d50d982a64362981c21f0c7e47cc0068260a60308041c9817f03454bfe28a917aa5fb14a428a917c90f3064c07081fc83ab1ea497b84eb10fe220446b88cd110e21e494a81d50a694bee30f8666a5f31ea42ad85a925d2080c44981a30ff321343fc52db84124b6a97bc1830eae4bd62758570a58f4b1c8408fbf0a1e421220dc04508354bce2e38564a5e318fc33346a18d461a8430752ef830a00a2976c2030b521cae3d492950e564bae44588bb917a22ea974c2030b521762973c63f0cc54b9615282849e6f18c479b52e3a02a4614284917ea5c340dc8c48513237513f637284fca1b3171c38f842d0a9d43467ed90d90a26434296fcd791d42144c72e52dda00a453c289913289fb04ac27e52db8f62176492891dca5b3011c90852d78bfe0074130521d809648721c3c3db070d1076028841ca5ab048427f52d3a5964b3a968c2ef005209fc0c88388a59f018413052cd8b8a171c27c52cb8c8e190c3ce42d7843a0b5a964c407024213f2963d2c71f8a142c7e452c78a4a144c84f52c5880e13f2961c62b04714b0631a8059257f195403d92bd91461f5644287d4a2cb45948b784b922ed4aee110863f04b947fe06d83d50d3a1eb4272925b0d7e206e8ff881aa573036c151438987b60e2295bc18903994ad634380a705114ace3cf86f10edd4aa695492aca563185432a42758436024413a52af8d5e1aac30752ad8436024413d52ab95422c940578c02a553203c3ec52a782a61532952c3db0dae1b6c1c552a383c207ac0bd52a18436025413d423d843e08f2429c88510a508ee318805104754a7e31787008fdb22143f64235809208d211ec04904793cfe31387008fdf20fc3f74f3780a208e2793cf371e7e1444793529da53a149c2878f38a53b3cdc28a8f3ea53717ec2fe8764a53317cc2fa8764a3c719248f152978266068a94ac55b0bb14a4e34e87cc87d31e8c1e8820907560fa2948c69d0d790f9e3d283e6a51f1eb427285daa507087c1969282a51b203c3fe528b880617242e384408e931cec3a4879ca5130acc05080f109054a1e04a82789047230c4115285843e0c84941c04d04754a06108927f81ce043a93ec12b0a010ce61ea8338a4f700cc205807724f31f44428524987a2492293bc033081549d6201806701e2110212fc22100da0ab412f5273867a478a938c09d090149be27284d9155d49b6420926b91ae206a934c1e703f2043a933c8890fe723343f940d7a3fe21b2069c0d3001e035a932c22104bd498e04e8482a3c708848f152618c421d0c331525f83b603ea92ec1810ae5496e34e82410545133e2e480f1099d496604e8484a4af19ec348525584124924929c5db24a32124447c891111d493e312924d809208e2925c3d5249308241f552478422043c0bd809d008e046c014524587b61d84350879ca48717141ed87630f390746372812b05d5073e0e781e103a1490630b8230a47f18e402d8424a47b0844087523b84ca08bc91cc079246f1ffc3e8c8c50fa148d608f9233808e06fc0a1523180b201ea917c0f5058148b6135822ea4571ef44275229807e04240685227842e0c041468232a44b0dd40fe52238376041c06652218bf217cc143486190c2230c427521f802e003c04641698046003c20d415f82d2057c0fe521d895e107290dc61b060a08ca90cc72302ba153290bc04b08314856399882f11ae22e2909c625046d484604d80cca4171014905520f82d648360b081fca4171a1c0538482a4130c6c191900486230ca41888ff2a40f1004227841aa3f71d841c2411d81360a94143411b823a046c0fe4809a3f62022267c6b1099d48162e486b109a5105e2008416a3af089418c91d6a4071724267480da3ce07f23e5c7cb10192176442885ca4031dfc35f88d523ff235c45451fd9186218242bc40108391ef63de8856a3f7230c44f51ef880247ba407c8c3101d47e642c8862a3ef054c0fe48a18c6a108a413c4ad08391f063e088a08f8b1f1441348598f8221628fac21f064208d28f9c625047147c6200841a8f931f2440a51ef8c5a1072433c21f04691f263e48866a3db0fb41e14239843e08e2412c8c31011204641288b7102147ae10f823ca3d318dc32a47e78242050a07fc0ff0d2f2234349c8b10fcd055e0ab815b0051056634b85f30d2505560ac81550051479e0a7814d0051479606d80fc893f02cc24f51e380da09828f0c5c508ea133a0eec1dd03b61d541b6877123bf20d446b88c8a3bb0f441f447cd911a1f3445786bca3b7027c153828aa3b30c3408f82ea8e1302bc07c47038e1217d438151d7823e1b6c17551d583c607ac0e651d3830e062c24251d183ca07b40e6422f842e08ba8e7c4e5154147362708aa8a397019403481fca38b012c8e251c9808e050a8e3c5050a2e40a28e2c4a50839) (ReplayFast.packedGroup 6 0xf14268920301160f6c215923ba47649fc0a680bf018a00a29c9cc5d18ca1a9492e84cb2647109c991525d88c611d492e8c68a72307940f9817aa71f036407382a10d3e31929c6c06124c94bde3aa85930b6e129c3b88c6909962344213883f25ee319a92fd25f03494b968ee92e510854e2e3148414a7130d4c95d5387908e47729c2c18b0b1d4e0e324843ea70306241e2537f83924df60f6810ea6f71d4c2b953798116043a9bac08b25014d6e101935aa6df05641c68c6f266e4dbc625820926ea4dde2d39354a6eb31b427284d918b22a3c63280c9041a4dce045927ea6df31b46379337071a0ef45f08c4526de4d0461882b5151e169c9b1537188ea133a9b1c7a126c64a3a9a0c755118e1a7413788a924d620d49a082a0a6df1e842728a8f056a30c434e826f0b4e07763aa877103ba232493582a0a6db11d49b5c1950ec6163a9b4c42709a24d9e3c9854e8d83229c35dc6c10eee1aea9b1c889111a22744539362a6cb1ebc8ee53638ee21dec35e536181b20394618869d04de0a82423c7e9109120668ee82971032211a9afc4cf05814d7602191eaa6b74a3c933d26703494d66097817aa6af080c3d684d918ca039c93f80ab0952069426687f3084e222463385550bb14d563d89253a4a647729a9c0dd097d4d4607391e0a69f05fc0d2534d813a03529a5c2bb18d922d642588b4a6931eec4275347a67217729a2c7530ee14d0e97385daa683076c1b6533f80be023299ec62b046d4bd60c0875325e94cee2ed9339911e22ca99bc3ed07994cd634f82a2a66718fc967533181fa1fae3f586bea65f1d4c2b8532d8d361ada995c49320fd4ca644e8888a64f1a5c07e532581920722943c6a523c24a1c90153238aaa319a990c18b18d14bb62ec92e791124b9644e8770a5c7027c053920280bf017402f81fc8f8f002c3e352d38c3e198a07fc4e501fe4a3a0efc1df11354b4607d86bd0fd71fac45a52b98d4a134294ac61f25cd4a26213854ea50f31a4231925d8ea6497293dc0dd01f949de0218866a4ab1e8c2d785d8a49704ac37282eca48f003400c8142a48322743b9523b880a491a913c22525a1075638681d48e57156c395522384424b4a90dc3f924f5236e202928891b3022c91e48d7806248ea46ac55b25d923367ec92e291971ea494a48c78f424a421e8c3d124a91c260ff870890f3171443c48c584424b92461c3d725710f9e1e883e6917b0fe493b48b78cea4a1a450c3fb114122c601c921a915f186c9134891842e4902442c7b12495220e01f922286230c9c188411d84460472169c21d05a508ae10b822a87d70f441f542a187ae0a8213bc21b04ed09ee10d827a84fb086c13e4279843609e2426c20523c910961fd842486770f5419d42538432094a127c219049d094610c825085470f5c151429f87ae0a7a238c3fd08e10cde1ea83368463085c118422d842e08b2119c21704650b6e10e82da85b3087416c42d5843a0b521f2c3d107c90f8e1e883e288170fe4205442387f6108a425c84d10951fae42687ea83bf22440ef47f791221fda439c89110e520fe44888828fd322443f44807907e201a3f0c83f0fc11f5e41f87d6905720fc415400b910a002a3efc8850fbd229e45888ae90e322c4438481f9162207a40cc8b1103121de45e8876905b22f4416487b917a21ea44ec8cd11952206466888090d723344354837919a20da40bc8cd102d226646b889890ff235c43f486d91ae21b241ac8d7106920be46b882e907b229c41e4865916e21923eec8b70fb921d64628874912b230c44a47bb91861eea3bfc8db0efd226e46c877e913323543bf4759918e1d622f7c8990bdd225e44b85ee912b22542f747fb913a17ba3e3c89b0bdd077e3fd81de80171f1c00547c38f86002a3dfc7bf00151eee3dd800aa63f013c42b436b87a60daa1b6c3d306d911be1fe846e88e70ff423951c78a3e471a987c223261d209e2008826a4df0824937441b8802106a967c221259d4876200921c883b100420e52a78b8e4a9a96ac40725a949ce3249272846b087c11a528f840e4a3a924c7b124914a8633a92a0a4e31014938527d8dca49f292cc40524b1484e10f9212a4c71014931523f87f648fa90bc401242d4c763119206a3f70f6c8fd51f5809a47d2159c3df056508de10f823689a71724269428384460a0a143c223050d0a161118284a38b10148e24419880210622c4c5c50b1110562008414890f10142434481880a120223fc40508fd476611291d8899b172426644cb8b92132a268c5c909a10d2e1ee834a89f3101c27c438b87b60e2a1c2c3db07090e0e1ed838284c30884130425d84420972131c22104c50a261118288a3b7088c8ed42e7844a0b9a175c22505d51406203850089f7101c27d425b8442096a21fc403087d15462e385508a9f171c2a7454d8b8e1532177c22505dd0ba611282e885db0894176428b84460a2a220c403088110f6201843c8873100c21c443b880610ea241c40509051216202848489ff101c27f45498b8e15222a5c5c70a95478635291e08b2317142c8458d8b8a16322c5c5c50b15163e2e2858ea3a710148e9530d88064c3286cc55f21b14b5e315924ca59b101c96652b584464ad2306c60d25ad4a0e31792828477087c11d52198b8e48620e8c22503a14c6e02791eea62f0f542a9855f18ce)) (q (ReplayFast.packedGroup 6 0x5f440647f596220854625820127922104935936f0e1216bc1d686b901fe3e6c3fa8c6509b231b415c8c3117c2037c9ed828f267a41da3fac7f518b14a1e0228416a4bb0ea49fe47f5a6ea1ae2384c59316220854625820126de31bc1d687a5279221243fb870918ba1fd46368b7d01564ff49e5817d03023114634876307123be604d86b901fe135463282b902061a941438c678d0e480a5becc590d7203fc26a937518c91fd63848c5d09be03fa384cb11042a312c1008c6f2792210493588490fee20fc1d685930d724b6c2a9870918da16f49cb855518ce08440a9817b025e06a405586b9042a4dbc15c8c3117c2043c1b081ed271e4864136826f0aee4fca384c59301fe136462c8c6501ce497499184cc8d7331bc5478b11042a312c10093c9109220fc44780ff09ca136c27085af24de31b49c98c58842b1c245888ef901564dbc15d8c6d042a0f6407f89b9136e080c26f87ad09b2317462c8c65018e03042e480e717c20ad408491e716fa08d461881fd02fa4a1c3fa86b9073a31140c68029095610ac26647f5937226dc2cd8c690956063c266842b00511ae634e81a51e3241dc3fa826b114e1ae2943c17d01fe137c62e8be109b2319407380c1018e31644dc89b70b2612a4266842b26ae00a41ce818d18893be607f8709057631b410a8c3d89b231649b98c648fcb1fcc0d24709951e2c444548c6d26de0adc61880db18de2f841da87e5046a034c07f84db0b5e31944639077187a1c2478c87e3007e21fc06680eb250d30f65be936f04d609948ab93892181231e25980d28fcb4dbc5f080af076a1f942d78f9a8fcb164c4548c6d26de0adc61880db17c20ed405781ff01fe136c27087a318b2319462e86a5118e01c438487e30fca1a4c43f87f3111a49740d485d90996111c28f8f8e918f22a4636936f17c20ed40578b7d056e30c41a98c3d04824c5c7b792bb23c6117a454c4e501ff31bc07f8c4b17c2206e104937681ff03fc15d8ef9103603240ac481b98de03fc77c820d10364e5c087481b81fe0aec63682b518622f8446388ab113a22a493587a107ae2df477c820d26de26e44db80d903da474407080e326c24e3c40d81c70b2631141368c3d07120e0c170875100521dc40268291051a3d82949c62f046d497e14382830d0e4e72910c867046e003c9104ef99df231ba799c7a526de1fcc44e93cb0ee231143a883889df32c441018b11278603fc4468893114e212c9e48c4b056a30c4463934a9dd7082c0e546c18856134229ccfab228a0a4c84b429f8956056207fcbe118de03fc6258a8f040a4dda0a2cf331dd6099c77c40ff828a02ac6378a8f01fe31b415b8c310b4e4fa207fcc6f0f462a3c0a280ab16fa08d414f85a7040e03fc2ed429f951e081c637929318621ad49fc8158828b31bc360820f17c22a3c10387a32642176c443888924d622740a28c6d056e30c45be80db27d20d4c61e824111860a7c3bd82910ee105163d18a8f040e1b0410793210bb62234453888910d6222c43d83d917c24a4c35e8c310efa1dec34c869b276a31941cf85c9099e03c42688c4508c6107c62c8189093e109c0fe8c5d18ce051423a853909d631a2360d25f18dd03fe07f9097111a09ac360525f97c22a3c58880af03fe497c62593ff18da0adc61880db280303ec349888d27854ffe5f08a8f26b70ed49ad4881910222229fed1dd034a4fee3fb8848a7f302ac547859309524a3c267888d18ca1a4c9fbc0dd01f54fd635a82c4a4bf2a3c0ff93c910921fdc3f483ad278e03ec92f8c3101ba16d42d18c6518ba4dc463452d18d36037496853f3871231129f8c07108b54efe0a98550a4b705fc9df481b8d3a496c40d86bca7df06140c38028a77f0e849df53ed8ae2141c3b553eb8db24b22437c88110dd4fa610380db01f61a4c44685db0f4631ba9f3c62d0e094f9620f84c0a5271eb494985a7251d4f8e43684bea7c31c6c3ce53df88ca1a7c25f53dd8eba0e1c36fc6df0f394f6e34f82a0a7b3083c95b53d7809a47aa9bbc3ab26ed4f5632a93d38f821ffa9e8c849111e17729e7c03701794c869b785930b324c840e653cd81b61a7496853cb82fe0e4c0d253c9875a0f9a9e3c0db01f54f163c982b2a78716bc3d185daa7570eb49d553c182fe4efe3aa836ca77b19f414251f78b8e47da9ddc7a525c94e7e10280b3273d4ee609e9398a76f09bc1b6535584124d529a3d3470d794ed63d692e7251d4ece0258416a763201c42a46978d2e17729d7c75708ca15ca9d6c0df09814d6e2d7935aa75708042d793a2a7531d8c2c8535b84061394057928f26b622340ed869301f54e9e2e1858ea74b1c440a58536a74713949aa53538d364d4a9d0c047019d4e7e8ee884701f50b963ae818d05ca0e2a9cec1950b1d4e6e3fc88d2a72b060c3ab836ca6df0e3463783ed189608249bb8c6f0b4e4dbc54784db18ca4e5462e838d07da312c10483e310862274424883f18de1e8c96d856f099e0af22b7c46308ea31a43a9856f0a0e1dba9b7d39518ba4cdc1f68c6f078a06242d3838d18964b6c9b79397811631629b7c553019208349b7810f03e603840718c59272e07249cd86c908c14e6e4dc89b7081e4e6609b8028a72f154c0e1817aa72b4cdc1f68c4b18de4dbc1c689b9136e13842d584d518b22a3c96d8c65041a154c2e486a501ce) (q (ReplayFast.packedGroup 6 0x50b46bd942b0e4e197c2a981730e9a05e42b08d491bae33a401c861704d64b045bb871102964ffc98c8536a867188c20d54318db24b52a16d42b285a4a0c31791eb008607d40f39430a85b08ec6dd8ddb285214a46a4542b87ba0f641b0542987ba0f6402691eb0c4a2e3e1b087890f2e50d232fd429285a509c6d983dd07b2197c6bd82f905e635246db836102de33a4a1583db07b22e3c1e381c30b4e374a32fd4271b661e241ee879707b250cc6ed82fd1a924a141b0865f286b05cc3a7543383ea079c1ee83d9250618bc8f5804306c250c63a2817aa85b509c6d9942907b60f741ec8b8706c250b40b78d4905f20bf46bd8ddb285f010c31791eaa84f0f6c1ee9426a85b33a40fa81e7285635eca16817b1a921d1417e8ddaa85b1e243cb817325064a14312874ea85709ac17d8dd70e86376aa14c3db07ba0b2c6d9942785d20b9c97785f50db600446a491eb1bb60c146bd542587ba0f7ca11c06104b550861e987551131507ea0f8c49072a3102a0fc39b074e31d2551d41f09ca1364551541f9552136c653541da76208ba36fc6e30dbd0cde38782cb066d506e3aa8770a833054c0bd4c6f8b321d4c3d1820327860ecc63744bf840e037425f85dca82f032410681cca82b01eca09d237046150460ca87630b193cce3d18f32a81f03840718028a81b061c0c2940b810e02040144847908e0faaa04c17f0eaa0daaa03c721069550163d185990bb5500e2cb846509aa46729fbc20709b64fda9ffc71102960cea9e0c3b504de4f029fcc5af03491df6374832e8d6f222c44688bb114e1ccc3be86b6a7e713645955267a4ce17629f4c2030b5e31b27a8c19f03423d429eed3dd1842166c57d53dd8b3216bc57a532d8c9e4cb29e5c15d0aa14ed63a98c6ca73b1c343975399830a071a092c129024a07f29cbc5ab0b5a165c5a05395839a4adc0c38288a72706241df81c6957f138426a8abea71f0f6c0c481fc8d8303bc35286c099a306241c44c67850e1aa46334acda71e2b3426d8cd0a71f139426c8abea7131ac407884d0a6ef0e441379394862b0c549eb536f86da4dbc8ee537584124dce13783910eae060c1f1836d26df20dc421536381364d822b7c56f08154d8633e8286a6af49b4150534b84120f8a654caab09b632a292fc4d509c22a8a62ec6db0e0919ae62e819524be0e22334c6690be219aa9a1c0dd03fe136ca0053238f5a081c9685321807e033297bd2f7031e0b9a98bc05704a54bde0e892f705d14c463428288a5ef1b8c2c644bf897e21c6438888ca5df047c173523b82ba153a868c1530a9d3cce2ec8c6fa6521dba0eec26f03b931b63d1934298d3101c202858a98cb06240e54c5d88f2064c2c74c59831e07f2625c58f03da480a622d39b034930f611f88c297c313949b14a8f808e03324dcc153251126de0f6858e912f1f0444b48a9817620563f088548feb002c40a456f8caa08563e0885081ff22a42b780ff21a22a3a07fc56f042a31bc07f820f1e6503fe07f82150fea22a426d8c650b92138462e856f26de26e44db8c3d188a0f6c0c492b70396032c0618be10756312c15b91e703fa03bc014811f070e0e0c3b08286987b15bc1cf8be08adf31bc2b78c3d18ca039c45486a509a2480c2e482150fea4dbc15d8c4b04120f8c424888f041a26e44db8c6918ba16ac71a926f18b2154c215808b247531a62b78c3d18ca039c45486a52406118c10a87f526de0aec625820907c6212441f820d019247840e6932118d205f49bd4c3d842a083407f87f526de26e44db84d518b231740648083839e47440e68083021d15be6378a8f042a30f40f2820f0ade312a61ec0ff042a1fd454784db18ca138462e936f137226dc61e80cb018631b462592ef0adf03fc454820707c6210c44e8849107e223c3d184db18ca1a942708c5d23c2480c63485990ade49ba636c0ff042a1fd44548a8f09c2317461e80c30196136c63286a518b24dbc4dc89b707b2479c63692ef83da03bc9cc81ca98db172426881fd08564bba61ec8a901fe08543fa84db18ca1a9462c936f137226dc0e791d1039a4c847cd84d1030a061c07b842b0052010478c48a998da22a45478c3d18ca085410687f501fe4dbc4dc89b709be317462c80c924fe073c0e680838082020c9f74c3d89b203fa3facc3d151e4bdc3fa90d1a1a231ba3fad2f7187a2a3c15d8c4b0fea31742c9931118ca039c35284d125b64c8c62c531189aa03fa97bc7f502b130f63fa8c5d09c203fa5bec04b104d1fd663787f516fa30f463690d185763cca61ec2150192083461e80fe96fb1fd46378b7d1e6743446254ef987b64f72618c04100be00a25bec2150fea12cc63780ff151e1394636936f17c20e7c6228189041e31640e3816f0d9212b498847f5842a31bc3d185b718d21d4c2c987f518962c4610492e48feb1fd410a480da2aa3ffc294912c8feb31bc3fa8c6d01fe4dbc15d8a8f09b631943528c590f4626e44db86890d16129c97b9203099631140f6930f08520e243ae860e8feb083c07f84e509b22a3c62c8c6501924dca384d3290bb11ae606f826d27b50856637821518961ec4588820101fe0eb49e485af10861ae462e84df18da2df40558ef927fa05f479946b996220854625820126de1c241d685af1c6a38dc3d886b9137226dc3fa80ab0216040c06380c127fa) (ReplayFast.packedGroup 6 0x396a5c7c2f1289e33c46c18e071b560bf45c78d449c0f0bc46efc62728f133c6178948119e20bcc17c8ddf0c4e510c703547987ba0f7ca3c87069c0f35540b98e310a0a1c1c36c8e2c9bbf2e3c6bb4cf1a89e35ec70e8e071c36377c135942519e1377e6ef803d290a08ba6efc3db07b2514c6ef828d078a37faa42c7ff0f8250e4a41c7270e055206178944f0dd20bec1828d51171f0f741ec8b8ea8ff362c17d8e02a8f70f6c1ee83df04b6006417794798bfa0972a27c3db07ba0f7c17482e70bfa00641314e7187b60f7472d944f1c05381e1ed83dd1c0e513c7385477812202eaa37d42519ed51a61b28beea8b31f043295455a84a33b29eac3db07be4f4e34380a705154aee2f8825ca46f00c417d8890912f225c32a4ddba7a6194a6a4cd490009375e00684189ba719d42384dc7801a215a6e1c61727aa22426dfd23700f536ee91b822e9b6f184c39492c09b5f002c4024d7b87ba0f7c324806d04c535261ee83df25753476330874e99d317ec00b82628a6f19ec92c42c58c52215a002c0051a9236dc6dd82c5009e215c6db86291b750b166db8dbb28b235ec162803528dd0b162448db71b760f6c1ef86290962128c68e8dc3058a33a43368675050a36ba162cd1d1ba636dc6dd862928b235ec29b82f107be0f6411986171bae1b24162947924d133a66e980931b8e36dc6dd87fd100a47f43ef8471017612e407b8dbf19d2111c20d4dd3a8b235eca29828f1b5d373e1ef83d9057936dea348dd31b6e125c6e34db7a8b235ec01e861d28d2374c0028d490a6e0bc42918ddb065636dca2a8dcea8d351646bd853705e251dca3d8dbb0c3a00f4119880510a6102ca3d8dbb28d2371c0028d490932122c68e8dc3008e07049a6547b800a51ac6a45469800a3524a348dbb28d7013c4135469891251dca2c8d7b0a6e0bc4a2bc61d007a373e1198dcb900a214c2054611a7f6068a002c0051bb614a46dd86290c2136ce2ba92588c2300146ed85271ba614a46dd8611100a51a46eb87d50a42373ca2c8d7b00724874a138d1d19d209ac6d98415088636fc6e3805901ee01e26d9c0051bb614a46dd8527095a374a002d46b28b235ec01c853705e200146e985250a3636ec6e7862d284e515c40287ed026a067c6e54005a8d651646bd8039000a14dc17886110ffa201441187ed026a51ec313831f061e1d146db8db307260b6436686fea8fb018c21f4473812a19d4239547ba8d614dc17894591af600e430888050fda04d46e7851f1b7651cc68e819b1b9551e6229841a8c2351dca2c8d7b0072085c29b82f1046622c4308861d0c2e376c6dd8dd728ae12b4a315477a8b235ec1ed83d928aa514c6db8daf051e3474a2dc1c50791515ea2c8d7b007204bc0fa81e728ae185c6eb87430d9205ec2278668a8af51646bd853705e208cca2a8dcb863e36da002c0051b6e14dc6e5831f1bb5372e6e58dd30a4e515a6e5c0051b6e372ca24c1c5286f0f6c1ec83c89b97372c6dd94771a3a51646bd94371bae185c29b82f128b6515c01c8233100a1f54413804519d209aca2454779a3a516ca2b812f03ce07bc1ec8dd30392067457554758aea16e26e5cd1d28ae372c24484931b8619ec34a86270a52376a6e5d4591af650dc6eb861728b6515c01c853705e208cc40287df000a36dca298daf07b60f64a25819907910016a2d9457025e079c0f783d9071a001468e81c703362baa002cdcb000a36ca6e5cdcb1bb60c3c29b54738c5a48726e5c38d28b214dca2b812f0dd20cbca3385151b95517e1d08beca8af352429b830d1b660c74a2b8db6a8b714dca2a8db728b60c746a4545ba8b235eca298daf051e34741ef83d928b6517aa38c4b110ad517ea3594591af600e4a298daf28aa36dca1b8dd70c2e14dc17883df07b233a413582310ffa208c18f83091bb636cca2f82d904de2d8aa37c4b11a3951b63a086d90dfd517e368945f1b6551a62569468a8d704540898dcb28ce36caa34c5210a52373c6dd844f0c461052a33c3db07ba519609586e505dd518e2299461808a1062a2fc3db07ba1b3436782ef0256372aa1bc3df07b24c7636482be9023013c98e4005a8aa50da001c003000a09ec40882d8a8af51541ed83d928ae2fb2a2ad4591af60a34a2a543787b60f645f6943f286d51763178238a8b7042415e543f87b60f7ca1f54598a6e0c8c1908ddb1a9214a479b8dbaa8af0d94a2acdaf28a70f6c1ef93bca8a306fc1e1544f8db60ba2a26c393188d512e04880bc90031f744005319a6324ffaa24c07f01ee371aa23c1c7033651165838b05072a2c4aa21c3db07b20f12a20c72901fd50fe04d8282a87b18a42568414a87718d402c8424a87318d4958542d8c5a509e228841a98530104316845123e114de6148db3284e14da614d42d1af60f6c1ef83d90a6e0be41798d491b6e05bc1e181bf24d20af229bc3dd07be14dc61483db186e2f4c13793bd1b5d50de1b28daea8670f6c1ee82e905ce17d400891eaa857154c0bd465788a650ca29bc5371b9e195c0b78d490a3e14242908dbb1b96376c9fac62d0cbf1b6438346578a6e373ca1581f503ce33a40bd86571bae1d0c6ed83df07b2147428c8dbb1ba6188c027921d23e249a433082c48caf50b46bd803107b250ac393865f07be185c1358891100a1ffc3ea87c100fe195c07a93f48a6f)))) (q (q (ReplayFast.packedGroup 6 0x1fb4a1b81990269197e10093fc85a30f6c1ec8277863e0f12125cb1519be092c7108d251aaa00f430e8dff02260be468c87fd04ee33cc28f81791c6109dea1f8de307f2001410c80570f760254713867b0a2614947168db31c69092e58a8cdf03ce07bc13b8d291a4634540e3803d0c3a0bcc32f82330ffa201440387ed04960cbc289851f1a6634f469b424b82260fe45818c2b05a20d941258d2085a300141ed8e3e8497001410c83db07be0f641688393185a092c12487fb0f7619b4047828a9857044c09a47f587b60f645ea8bd707262b9a32fc28d28a6348213bcb1519be09dc32f8cdf1c060bcc00283db07ba0f7ca1f8c2b1bcd197e6ac8e03065e044c01c800504320f6c1ee83df287e379c14683651b36259c5f28bcd1c86092404a87f5254109de32f832f04ee3544289851f1c1e34f47094277807a18741788d190ffa203c13b8da3051a35126d1cd4506ca4a846af8d9b8c4e12ac169c67b0d2909de01e861d05e234643fe8823101e044c6cd828d06ca0b4c16c85ed04ee001412083db1691366ea1f851f0a2637bc6f98d3d8c4e1b643a286fe9a3300141ef83d90462099c69e82bc8cbf346432f4d838e8a0d8232fcd510a523874289865f1c1d353631387069a3334646a285130a5235326bfc39517ad3536a1f8dfb1bde197e313865e9a8b50fc6a64d1985e600141ed83dd07be30aa460c84b11812c5666f8d831b1634646e78b151b3635146c382f5000a0f6c1ee83df287e35fc615c365185636ac61b4d9b99be362c68c8dcf162a05cc6cf80470a0a145c6cd8da3024207040a14e3f87be30ac6d5c24116d92c5658a8d45064a36ac28e8e3e962b04bc197835d162936ce2548db290570b6441587fa962b189c37f86d9293d2b5658a824115a939c65f28e6b979a09045a44e47875a2fca6e7cd8b1a32391c6cd8dcf063a0c7c6a285291b55391e28985051a8a38fe0b98d9e9c370cac1e34dcf87b60f646e78da3038a0f0a6e7c5251a8a011c6e74df990460b5a61cc6030dfd2c0e1ed83dd07b230dc61c83931605373e0df87e69b4f0f6c1ee86db062e0ba26cbc30b2865363e41282509af7113421f4d498022007c0684d03802e034266fcd03186b33a466f94671ace30d42888d76986b0f6c1ee8c349a7b001413283df07b2042415f86c91a1d340e67494671c96356428a82c91ce20c3c72d4cff860a39c2674c3db07ba33a2676c5f50c061a52674c30d25dd339602b807a99bf14a4a3383db07ba144c74f8c358db60c3c1744537895614da5c7c05918f90016a4580050962365a212c079257a194a002c00519da2e3c61a8cdf000a33a4212828f28a930d62128ced171e00146748cfb186a185c6d38ce499f734a41478de6971f34f42128c350c2e00146bd8b8f04d608bc40287d510a633949188e3e971f34f45c78d3d084a30d430b948b09122014429840b28de00125c7c425186a185c1138d49000a2e3c1194ced800a509469e8d8f000a33a42128c350c2e522c2448d7b0816213c8fe8da719f633b42558cff1a06025433a84b908e1369e42a8807000a34f42128c350c2e089c6a4826b171e22426c7c00519d2109461a8617044e3524a4584891af638fc6f3942519ee12ac5c7826b1c86391c44880950cea12e46c787fc9a7b1094002803d006a00c46d38d3d28dd369e66f80049a7b12c4a454cdfa84a337a63ec4b9084530d600294251a9200146bd8e6b084a089ca45879107b61e6c0fc81ef07be0f6468780311a7a369c25884b309562e3c72b858f09a63a04746845b19ca12e461a8ca5190a31f442a8209100e4dcc1194da7884a089c6a4948b0962523a69ecd491a1e34f46d385e11b9d369e6a48d3d1c3610946878031044e522c0028da71d6a37e433a8e8109462e3c72b82332762339275acce90009386e2128d49000a0a3c6748df89b9f35240028d7b1cd601642128227291612242ef948f09463a3474084b9012647e42114da79a9234f42128d0f0062089c00283dd07be369c11982f1171e0974a3d86290bfa386c17d87071d69369e6a480051af639aca4584890ffa20148fe885319ca395c2518e8d1d0212e4049847099cb1094018948b0912102a212c005284a369c212949b19ca00b468c4da7a9365204212948b293212c46c54d97800a50949348dce9b2718d43294d8fa3fa11c2212c4251a92522c24480051af60f6c1ee83df04b6097402a80170bf60a2ca4d8da71b1e35fc6c584b11a3202442518d971b2612e433a88a123f347e4238549d801a47c2212cd49000a109495d8da6884b1094a4dd2bb000910961ef800507ba097412d86330bfa006402a8615291612246bd840b10a21f0442787bd1b1e1094296949d0d6a1944a4d8d45258a527e2898d9aa93b0f7c1ec82bea9370f741ec872706c205cc1928d9f0e5236aa903c621240d372e6e58230a93300f40198ce4a92f02440498de727aa390aa4ac85529271f5c03d52bb87ba0f7c95d83dd07be096ca48c00d047133a61ed83dd07be0a146748282a91f523c30b86151b15523e72b861d1b4d52360e183c8a91700141ee83df04ba52262f885fb0d29521e0189230a90b17c42fe86fea9035094002547f8c4e1bfc301868ca8f317c42fd8690a89f19ec9314e078c4e1bfa678c05919e1377e3a2870299e309aca0a4b8f85e2513c5c7947f1bbe) (q (ReplayFast.packedGroup 6 0x2aee07b84b9157539b619182369cb3016c31c84229aeb012c31494709577171c2e285c9157213ac55d4d3f8be60a22688c0632515335ea4987fa9997171c2e48cca8ba3174469f8cd71d3a51bc9728d751d6e36a42938eae99af174469f85c519ae34447574cd799ae143475b4cd78ba234fc6d48cd71d5d36a62e28d11896616e266bc5d11a7e143c2858d751cb232b6258931a8ba3335c2e88eaf195a3964972850b1d39332e0318447087532b62e88eaf0c4e02ac6568e8303f607a42e285c91d1e4b9474e85690a1e35d402791f10a063a9c0b884431a22043c7368ac581ee12e455d45d18b8a174472c84ad0b7117462e88ccb1ae917462e885c528d651bc2de8e9d027e35342fe81731589335e75b8cd71d5e36a4a378e9d28d6144472c4da99d6e36a46ba521d895a4c5a6d4c5c70b8a14a428a8e591d3a209c00884fa99af3adc6d48cd69bb317f41754da99d6e51bc2868e9c99af149c6ba4cc9853203d415e4cad8b8e17146568e9d0b923324243801f09f533266568e9d0c064b32562c5c70b923a9c6878ac4998b17142e480a70d0e121a656d37d0946129c72c850b1d5d321e250847e8903005c066447f8b8a1724240847f001e17cc42b423d8c5e08f25d5c5c70b8a51b2562c52f1cd92b0e06f93da8897112c9754ab18c524c7a552c4a726f91afe10186bf0bb5174655885d109663abc3edc5c70b8a16542d38cd68ba3174474785d3156217242e384890b8a34fc5528d1101ee00b45618ac90b323abc25684a70b7a116c7418199261a024c05c8dd90fb6015c3e88076954b2ac40bc816f1d4e35d4552851f1cb12a966ba84ad0a363aba2e9c5c90b8e2a9426d8ca28ba32ac456281fb0b8e07a42e28e8f05762eac69f810f02f2021c0458ea7258636a46568c07190e32cc2e585d10ba60a4c74f4bab81ea12242e385c9021212c496b8d111cb236a430e921b00ae01646ec930d1cd92ac60fd85c703d217245588cc51992326c5d5808b08b63444087930d25ae37641328da899ab037c34f93569993171c2e48cbd1d1e4df464d8f3717563a0c0458da9097234447368265261a3762662c5c70b8a17249be8e8319aa33242cb8eaf198a3964747848f0c52487469f4cc589163a3a558ce8f0b8e17246628ab109aa2ae2662c5c70b92136c2708cbc958b2b1466285c70b923a3c26c84df1979332e29485131d6e4b9474e47d380ee02e43ee87d2998b171c2e48ccb198a335626a8e8e995f1eb4272928f0d7f4ce435f4ac583f6171c0f485c91d1e3354a2d8ccb09b632bc9bc8ac4a8b707ec2e381e90b9213642728ca326f22ae266ace8f19aa12cc7574cd58b2a171c2e285c919aa136466445bb8b7634e4a2d949b8a0a51bc69a549982421402a40c16f19c1516e2dd8d390a3e345a9ebc6b50d1d16ee2dd91e9a706345a2ddc5bb1a7e520431391e9007a4f5c68d51e9a8b64ff43eb88a5290647a2a40d46f1a6a14446a1546f8b8e1714a4545bb8b7600cc01d8ce102e2345a2ddc5bb1a7d4e0e29485131a8634d4972c6d9259916ee178945b270618540f481f10b8a520468d8231100a214c205848926fa4b940b98d3b038e16eaa2dd46f2902516aa45c12109f5520619083231a2e14a46a1546f82f23384135933d1a3551b6203927ca7074e0ca1b945b9a3609ac0bc8ce0a8ab070c2de54378c5650ce18d8236a763010c9615383a7064ec430a840b10aa214440387c123d21c9ca19945505e20c6ca1b54559a2e1c0c6a1933d1a360c1411854378462346aa19d3b10c2a102c42a87d727f94fce9f98d2ca7fb171c2e4817119c248c403d8d2d00ae4fce9868d1ea79718ac9eb53b1807a00ec68d8d17064f18ac19393d6a70712249be92e5262e34ea9bec5c50b924dce33d847ea62f17142dc52eb80c610ea8f4c6150b8e1724a1c8d2d261a47a468f52e5892212746974ed18f461dca75ac08b058d3ac63b1819507113ab63d28e9f8ea64b9274cc06d27053a362d386ef11964bac3974b27a7e62c9a10ac2150ca53a060f0937c9ca70d8c1444e4f80b60942721ce4305f60bf47664e439da20c147724e3f8c7a10f271ac603051138b613386529c4f0c0414982329c2f19f434a4e0f8cfa1a426fdc2a526c137be32986b50d21373e33d84829b5717ec9324da38d0e12126c1c2a524c935ce0bb816703f935be2dc818b0b85359e2dc85c31aab062c2c84d51801201ea6a2c2fb1fd535060cc85c09a7b18d402c8422971f18d45c74d33867a0982691c637262d348619e82ea9a33054c2a54d158e464f2a687c4390882018c2304c2b807a08ca409c11905e60b6468a82328bc700e41b2811304f6204c40787c50ffa0b642f18232962b00141ee83d904ce09941b0816f0e86343a3e3c01f01a9092e12587c71ab230ac58a4d1590461ff258ace4f1a520f6c1ec8d151cb6149c58a4d1587ba0f6418f8d82985734a46ac83db07b2146c58ad45b1ca51f1e1258b1519be30ac68c8d14848f086412282470f8d346628f85291a6e3504616c31f1bbd30ae1ed83d918563544292945b1c2d30ae6158d190a4a148c28585171ae635dc6b38c2d1ad534666158d190a26147c29494491d623ab474c8ea3185b1884a364c2b985630b468cd4491add30b6291850b0a2e35dc6b38d6b0db20c7c3a28f3e98570014133861d007a0be40898231100a) (ReplayFast.packedGroup 6 0x52d62448035017a06640d094391c45529e25c8e58a8ab205405e522d8c6e015c13482509c53185c91648918c2e08ba237c61508150c5609f85bc85b70b6c237946b062a224401a8e82912347d42e29455294e22446ca8493012651bc6ce85d11b120a446c08e290a2236b2714c67d28de36741fc946b1c521e3c0f894af1b0a0e1c10e8119118a102c6be884f0f76015c716c16f19cd2246a5385d128d638a43c781f10b8a0a3c14988910c4e52bc98b85bd0912070c2058de5070e214433e88c50f821a3c6dc86b50c6e38b2448c293294e1744a358e2928de1714a5a889128aa38f2448c5d11122070ca1cc3ed063a0f32448c8510f82171c2e48891045252eca1c8e25261a36e431b92b0a9771ca4a5cc1731c65224642a8807112209ac0b78cf4a9631714a2a54a7a8d617148fa8d8d052651547114e298c2e529a18ac46f05b651ac2e883151d0638a4a53c6150c2636349418e5c9d0700ac01b92c31b1938a623782db062a38a442a91f50fc23a0ca35946f2961529633e82889d07171498b85bd0912066405e80931d0538a618a946b262e122420591f51b190c5618a946b28de17442e28617006a52942dc85bd091206640e18e2910aa102c7228e051c46024c17980bd10023a9a714c0350c2e1f8440380bd045e3a9c04982671c51529601a85d10c2e51aca528e5d296a2154403822f04d605bc68954a5806a174430b8315294e52d442a88071d4e0bc418082fb294a3802a53c0350ba2185c10b831528d61e1c3ca8e451c9a524c70283fd0126046436982fb1d4e1ff441187bb112a0b64336867506c637a44628dbd04ce015c02d8cf91c82529c225874ea96f19d444a54b5a94639e42888e84a96718dc31a8dd79afa4c346c84315a95e2eaca358dd7062a52c66c68dad0a223672a57c6db06323532a51c4930815375e2e88dd72946099c13594ad82de33aaa51cbab28d6528c2e854ab8db63532a54c2090f620fac928926ea94f171c5a98b590ab205cc7288eab0a223a5a6ebcdd7061a1e3c0f8833d25de0e24a52c1c3266d528e2e385c516aa2d4ca5184eb1cf1528e30b8035045e201442987df0b8a2d542e48b510126119405d84db081639226ebc2a526c2005c19e825a955f205420542db88de17446b094a10126375c5578d5b0c2a00dc249840b109e1ef441191fd1aca12e42118e5908e2002402a8d4b0bda19b433a8d4f054a231412d836306620b6c19e8d52997b0fb41634aaf9aca123c25c84ad1aca171c2e48cbd19322abc67184510aaa35b2557c0ab03f607a42e4807101ee043c5574dd788de07dc0f48d5d2946356c6658629095a375c221817a9baf171c2e48dd70875225e3948896a94711bc6b08d5d0126174424980370c2a102c42887c110aa1f842e485c7261a352ca5085c51826194c2de8199017213946b24c1384ce09a46a393b119c5216618f870688df11bc6098d711ac235e442c85231ab552862e385c90c6e18d46a5930d1ab921666bc85d110b22b1628c8d6c90b321646b48569015607ec0f485c51aca2b14a508d5d1996338c08794a2a94317142e484b919492b166b280ab03f607a42e285c9088611446ae8ce3021e2b1242cc40101260ff42e385c524fa354c96684fb043a17f42fa81110032509c9458ce31aba359401684b900b21efc42c8d3c982711bc609817328de528428185191d415286a508eaaa94703dc55354a18a1a3a5aa4fc5c70b9218dc31a8dc5261a397a225c5c70b92112aa4cc61504d6195234bc4db01ba081c34b80fca927171c2e486370c6a36f49868e40a8e351bc726545b8b8e17246e8930d1ccd4de60b7845ca6af171c2e48ddd261a39ca947c5c70b8a5262609c46f18253ade6868ccb1cd1304e759946f1d36304c55885111ca9304e759946f1d3639fc05581fb03d2304c72a804f0c5247c474585071d4a509c221810f251d304e055840909690c5631583149823171c2e486370c6a295e6ea930d1cd111be05585d114ae11bc75b93571caa12d424992e51d364de42e385c5182613ac6085379a50636941478df70c4e385a9abceb701264b9424a935726f2185401b850b081621543f086270b5202f49418d9d051e385c6f85379892a4b942e28e4d0ad2169c6635357815612d299cc67d0d1d3ade9728e791cfe2cf62858e4488df18b402791f125ca2cf499c846f1d163a9405585d103f6171c0f485c90aaa3adc734930d199637540878d0d04d203dc5364eb7883e05bc22f446fa5ca11bc74b85cb1d0d11be2e285c90ad2140c744846f01ee342c6658e67097221a62d38cce88df3a24049931b091202ac0fd81e91d6e043c66592831cce368425c803508de16a443487e101714ce673c8e7d0a0639fa59ed339167a39fa99cc0ab03f607a4a16810f0c5a013c8f8844325ca2cf474d8e8b251f343455d8e68967b165405581e903e2171459e85a9251e073457a4b3d8b524a0c05581fb03d250b408781f10b8a172475b928f039a2cf426d8d99052638aa947c62d009e47c419585630e053ade2e28eaf8b4e2b2a52bd2e5015607ec0f481f10b8a35c46b081c91ad215a4757850b0a06356c6b6942d19c6359408780f714ad3abe2d48d709d4f185c01a82329d3b18bc19491ea9d1f1b6c08f831905d93a0e9418d949c5338a41798dc51c160cf48eb4c2b8c3a30aa279c4f31129))) (q (ReplayFast.packedGroup 6 0x119c04785d10f0e1e540b9816f0e9e30a4279824f0cfa4d8c04d829905120dbc6a588970062015c03d825112a320943e748979a162cf467a44f384ce09ac675424f8b8a14dc0b985d10c2e085c5d5824f1b9a37146d88dd107fe1b3c33a8896849f171429b816f02e6174430b82171756093c3948df51cfa3a5c68583fd0cea1b3c018805719ad093e0b78bab0ba2171c2e28655113e209468f83311a46093c5ac8bbb177e25446778d0704e613ca68fc30d023e1e3c0f892ef24660e22614c6171a3e34e467082670e5230a26a5cdb91ba22cf6180944084a7304c2338327011e174468d8dad0f96094c33e9363053204746be87cb0c2605cc0b78da119ce1ca413480570caa202412847cb8b8e1724a5942538b8a14dc6ca8d810cea086c3098bab1b3a1b3c1ff830d023e1fec3e59233061a047c3c781f107124bbc1768331067a17f46be8b3d04a609a47164b3d80aa016c9458d9088cf304c193808f28de119c6ce8d1b195a36a46c6850b1b49217e04d82868ff319f408e44679826119c2dd8cad1b523954a378e9b02e6141475245bb9826023c3fc8d3a88cf119c609808f0b8a16ec6b085371a96217c59e4d4b8b8a14dc2c985d10c2e51bc7268e83007a102c42788250ba23414a37878f03e238bc1798e111d1e475c1c48331067a19f404d8dcd050e18dc1338299049d34160df9438985300c402b92be90bf15a42dd885f0a16352a42fc4670b8a217c2d38cb890bf158c17887028b77304ca378627011e1744027931b094632b469891f11a5e34d49bc8c2908863384696803100b212e413588a127fa1f5c42f4467982651bc313808f0ba2119c2dd8dc90ff234ac69a8d3b009e4c6c2518d3123e234bc2b48d05097252046964dc98e4e51bc2e28537195a36a47228e4d1caa15a468285c50a6e3914a4986170b8e172472484b91c824c346de82670caa22944038231006233e42258d4b8a063942682c5c50b9221a22ddc4670e4e304c04785d10b8a10242dd85371a96099c1358da9256234146e487450b963742958c5c50a6e34146ea4d4b807a185c11888050ffe214c3e0840b0caa1224a4f931709223042233c5d10c2e304ca37808f0b8a352c233803d0b7608c429b880510a6102c24493171d06142c630ce7f09163a2a233c4671a96304ca378627011e174463092b1009e51ac6568d3b23e234d4a40c44326f3140c69c52b18c2e36f40b78cf900623a9e02b941498c3304ca3785c718c23904726832502e63944297937918a53186609832518c13a0e74d84911cf1119e2e485c7261a352c2e88617182651bc313808f0b8a0c946308d610a6e3a0c1fc803d04621ff440288530816122498b87050d9a119c248850b1cf1119e30b8217182239fc23388949d07171429b83251c8a17242e3930d1c82392425c8b749ac316ec6954c619826023c2e285c928de51ac98d84a3195a34d469d8d311a5e34b42b484b918c1352e609808f0ba2099c1359481295a32b42e285371a0b0c946a5816f1a09352e2e485c7261a352c0848cfd08b6340425c8c509a9717242e3930d1a962a2426d8c509a9705cc22b4c13864e023c2e885c70b92345c6a386171d0635d46ad803d297e21544038d61182608c4133826b1a96338c9868061007e04240468def82f2115a6b0c5d129420c9c6a3808f1a2e185c7418d751ab600f4a5f88510f8235942e385c90e4e1944a4c86550d6a338c13381091a962a8c3a2930d08ad304e6ba8d5b182612cc6b894c10db2142c6b44c138c2e35d46ad803d297e21443e08855100e213c8fe86270b8a14dc6b094a10b8e172475385ed0d9a37bc6a780951aca122c23884b91aba4c346a58c13256208c4a61c72729830bc479f54bf8b8a14dc6b0840b092236a46b844698c5252ea233c5c50b9211a42338c609d4f171429b8d6107fa185c10b94a1109e214444a87c10cea37bc6a74e839af2023c68b85d1064e351c6b28e831aea356a6f7c617294219f4a5f8dee9d073a0c2e285371ac20ff430b8217294200f4245840b109e215444a88070cda19d46a7809b051252fc11882fb06023a9c6a954bf84ce04746a554bd8b8a172404e8486a977012c8f84ea786de355a741c5c70b8a1b3c3688d6928da354a3fcc5bb28d634aa193c08f23ea4b5c68b42db82321b4c415408f8b8a172416d8cc51bca4df433d84a3090e003c3fc8e83011e4b0c6c0408f811e17142e4867b090e003c9618e2c811f4df42518489154a02ac2e881fb03d207c4038810f011e1f8442a846f1b1a3954724832701ee388c0e682910342292a047c5c50b9219ec243808f26fa12245528ea701ee366474583271c5652d614881a101793a9e9be85c50b9219ec243808f091251dc05c8291033247d4a5a8d888ff34b0c6a3477f8ff21dfa6f6c6312509235e02b88d69bcb00d42e8861705b633142e285c926fa19ec24484a3090e023c753828f0526353c6f48ded081621543f08de5033202e407b816f19dd37966628de5296b17142e4867b090e007c007831d02853a9e16d937d091200d42e886171d4e215420594b49d4f171416d85c90cf6121c047937d09122a9401a85d10fc2201c05e8ea71c5206641789337297605bc68681a119e952ee6b881a11aad52d62e282db0b9219ec243808f26fa128c55280350ba2356c72a94b50fbe2014714816f19f1) (q (ReplayFast.packedGroup 6 0x2aee74d85091d490b6e6be82da912f071c2de45e99a1a00bc91842db912e2aec28a82db1d3617a46ea4abb80a2209c75948978a4e143c6ee85e91d4117ae0878aba8bd34b342fe8db888cf07dc0f4817a849f171c2e48dd68007119c326808f0006093a233c5c70b92119ca2d85e9112e1454289850f26ae17ac9868dbd088618b43e5d49d087517ae720921d1cd117a62e385c525ca13ec9669357002200642fe85270a524a2c73488271c8114ce98c85328bc70cf41b0446788ce04bc278c1e903ee50aa233cc290bd2119c712831f0bd21f2c276c5fd0be21c1a233cc290f9617c4233824f09da30446c844ed8f9617f4326861719d5119e61485e90f9617ec2f885df0c9a49346c88617297a397c1fe82171b82171c2e28467023a00e417f8deb051a19d404a82330bc61ff42f588951756225c27684f1183533ae6f28ceb19e9347e2f885fb0d1d33d617f80390526066c11987ed900a1fb409a4ceb8b8e171408881150a02225a614c64d1852304c2e485c7261a332c6de844b0a3e516a614c5e90c9a04bc23345e9a6ae17a4290817928b5304602182388f9730443e585ea8cdb208c10e889505b219b47294c119a223704967938d0bd230446c88ce126ae0bf46144ce1864650ba614c179069e0d5ca2d942f01fe1ca49ab4c118bd2185c17c8c110532370403082a51bd630a41278cd7807e04240464c29807230a2608c5e900720be430b82991b82304412782a51bd630a6147809104661ff4407882304f217b46914c118c9a05e4a2d84570a424d5ca39851b1cd117a63268cd68bbf193431986370c6a17a41298d110bbe335a3e5cd1119e9177e31b86350bd2094c2ef82f10c66370461487cb26ba50bc2fa935705fa30442f54c2985f233ac2f545e98bd2154c03881f703d24d6468f4c119b820cf46a545e98c6a18dc326945b19fa18d431b85e926ae177c1788633060a0bf43e585eb182200344334c11a51634cc6e045eb8b8e172461445e98c6a18dca2d8173294217a4a4992e50a26225a2f4c64d19fa18cc6da85df05e218d431b85eb26ae1d1431687050db6382417a82f90bd117ae2ef863506060c142f4cdb10f95177e31a86370c9a3044a2d817904a633f431a86370bd24d5c3198c1128b63384a498db51b82177c2f385c70b8a00bc2f587cb167a1ff44118d230a2a225c69684fa9b7308ec2e385c509f600646dbc34f04c136d62e385c9088610e26d8ce25063608ea2f5cce10bd535f6191823a967b09ac11845e98c6a3384a4986371822516c3a292f308863984a16825325ca225c2f48b3d04d61f2a670c6350c6e347c294851319c24d5a6a5c2eb1a5b00641304d2386620cf4704811305ad347e31a86371822516c3268cfd82e6304a67acdc119d701846994ce1a5ca225a66bc16f1825304631a863719ae4d5c9728c11112e1414a494cd78c6a18dc32685070a42335c44b4c118c6a18dc32692e5112e1424281808f182251cc1274cd7a8de304a614ce09261a36d259ec4430c6e18d4129802f0bbe143c2f48c110f9651cc1188d2d100a03dc3ea807e912f171c2e48dcd261a398a3fdc64d08cd17ae79b94928bd318d49728e630a26143ca498c1105b7014441342538b8e172467e930d19d5000e2e285371826011c001822d08ce1e3c2e381f10b924d5c129867d01360a241c381bf01aa12cc25882db261a37542918dbc85b704746e042538ba24d5c60983270bd61744193935704a6184c60987870f2a35f46e28dc11b6a36c410b83fd25161b4417d86750bfa1fec94788071b9a17a416d8ceb06ca112c6dc874f28b60c74a2045eb8c26171c2e4930d1b22397c7048deb042e0ff436886750ff6201c2f4816f19f917a6135923684a7184c2e385c90bd24c340308d911cbe38246f58cfd042e0ff4368867504d6094a2f4c6131afa37146e08db51b62085c1fe80630da219d42798ceb04a71fec4039236800708b42338c13064e023c2e885c50c6617ac2f486370c6a1f2c9ab824f0a6e527c0018dc11b6a4a2c02a801700c613cc6758031246e1ff440287d500f203d41298db1012a1eec08c946f1b99094e023878f03e219f41449211037e0e1a001c5d10b8e172498687f90c6a382417d85c50a6e527c2f385e50f1e07c41c58deb012a094c7128365051a09ec001880f0ffa22ba129c31d037e47b2127c5c70b924fca116c08f0ba2171c2e4824f0c6e18d49f985d1049e18dc233863526ae18cc1298c13061a047c44b92330c2e0c343c781f107124bbc19e8dc11b6236e4945828d0602015403184f319d608b40188dbe912f174431b863526ae18cc30b867d167a026c6e0828925160dbc02a80631b7213cc675830100625052127c5d104a6304c233808f049e350c44b8ddd04ce171429b8e8517563a841ff8617042e05bc689803100ae01ec3e7882504a2348c14c833123b24d8c36694b71bf9225e2e285371d0a2eac75083ff0ba2185c10b823f067a2cf49ab91d91bfa17f43668675259e225468987cf04d6521a127c2531826119c3c38795049e0cf48ec85fd259e50d4609833d061a4bbc2e485c7261a047c3c781f1112e0e249198c13011e17446708d2d04d600c40b98c28912f304c186833d25de17242e3930d011e17441b78b3d1a5a05cc44b826b006230a66db8d38967b0cf48ec86030239093e1298c13061a) (ReplayFast.packedGroup 6 0x139426c8a7e9f831ea45e14e2d9c5a3f04a7290ac9a8b351484d8fc305fa418a0d4c1a9298953a63b687790e5d539e44e8ed0a9cb0bf4182906890bb217472754e38f46169c2ec54e18b5e537e1d692da8fa307ac1a547bf8fa21efa9a7c203073a4d3aa6ec58f0b12063c96252538b5a494aa6dc7ad0bb9504e3d685d49f8338b47e54e539ca63f0219dc83106754af60ad826280eb504c03a477380b24af46c945b18b621dca13ec80f04f9536621386b2a9af049c0fe5241a482210aa6ac195031a13faa69c0311c52016491c541d807a08c26c7cd8f0ff94be601e92f89c9f18e47275215a42a4ffa88fd03105f2447a4a8c95124594ebe09284fea5f350749464801806a51dc400822e988b060462293449c871d3433441a9844e390c76f82f91e19069e0d381d303511dfe3bf93ae98c704cc97c4a8d98c6136c54654d1905e4ffaa67ca6f09b229aa845c06904c1418625784169f83422c7e082fd20c152ce04c94b2a99b492c1a554cb832a0e2aa64c06d24c952b603494aca98f015ca1a48098c6e48b44048652a98b390c7784abd957a135455954c18e1e3a321e5c19503160f2a2a1c06b0a8610faa5fc7cf00f152de8098e5f207112060068480a96b3ee417e903ca96706c4066485d9016217491f54ad86860982a50c17902ca153a9e8c20927a1527e04c81b101a952761ba8288a933047c1755493838a034a9e8c7b127a24d2a95ed2bd00f1521e00f80cca907049428054818e1e1ccaa31c30d038d50d601994349c7f11340318e3ea883136c60c543580f249e445e4bf390a648da5f6cbed074e0e3c5f94bed97da0e6c600542f81360342a15c6f90dee309aa14c03300ae48b44a88078a84f08340e35425841a16f2a0ac0630879502610a840aa7fb2e641da8ad6a7f30c2c1c353f396b62b441d68b4aa7bf005c1434813830a04b22b7c6150add1b4e36988128a67052c29953c3812252d2746c79f1d194ed62cc93b4897f136c25f532389ba4c8a9d7c20327f119ae3b1866aa6830e7c9a041d58ab20752911d4252445236e1ef88da9bd7049c6f54b3d8c2e2cf29d1c10926414de6313868e962b0c9458a535d81be4f7a9abc183275d4c6610393a2a5eb167c97a528d8c3a4a326fec3211bf938a60188e28a5e70e84a0452cd84024f2295fc203278522de10d88b69163085c45852b9808647ca958c12f064d4a3e07392b8a51b00f4205528ba5164a344f9839312554a361ca83ad12254a2e4ed8a0d0742245a941c225044649f61e2925d879a48ee0c4838aa46f185445e5231809612949a6521789b62ea28f6c11b0285020e1068082a3af1c8c91d4d838c7e360a8e5c62328c540d631192169d1b156c7464ca58e1e0ce2438c5db10e21302553caa709b632927f8c1eb03c607227f4c5b709fd3a3e320843c9d07019c0fe4e6d9cda3fbc1798fc69cdb0bfc17a90649cc3083407181fc9cbf148c29490349a8b351417c8305223535166a290249ca7394c17d82f92031394e7f48305222938b67169125060a3fc2716c2fb05f240e2712c30d0612072a6fed283285137d696591cb04c137ae0f881ef1bd31b7c1764de58b92039c0fe4dbd8ab236f2354c6a90c1d375e10187b124b90f463d883d09ba3037426e869b0981372604d828890f3084443c940b18b3171462c4dc5841a032493f4caf8d3632ba675c5090a42147c6758e5c9b83080c0d14dbf840e136ca024dbd8f524e726dcc8931096492220ec631083936c636882d69afb0c1417e8d849a9749c473e4d2d881622f401e8ce69a470c3c1754cf189b23012675d2e51c991fee16d87fa9577189c79f86030d1d1f163e28d8505fe38023e2c2f905ea3622366c2a5050517be2e385c5259a13ec2fa801123e111b610b88b1251a22da16dc00305b62aec23692e50d9a0bc46758e4d0bde1f12675d2e50a3e144c6ef8e968f8b00e430b8cf904d6520c96046cd88da2aec01c861705b6000c36687c519e233e23e2d2e50072185c2898cf11a0d1b3623692e50d9a147c28981791d2d1b3623692e505b639342f7c50902f23942236cabb0072185c10b82db00060fec2ef85c70b8a17246758dbd1cba0c1428a8e4d080e49f427d92cd1c0a044400f80190bfa1b3430184871c8a11b467c92cf0662499416b87c50bde0a9433a8de899d72aec01c861705b604bc2e385c50a52149496f8eb31bba101c93e84fb259a387c08880190bfa1b3417c8ceb05ae0cc4130446d8c2e085c1fd8059167a1ff43de87bb112a11b469e4ceb9052214c2058c2989124c5a55dc2db157630a46758d8d19eb14a46d64ceb825e171c2e28cf50a524b7c6758ddc99eb171c2e28dbd1c9a33ae27d92cd002200642fe85f51b6e47aa614cabb25ca17a46ce4abb85b6144c28a8d8d1cba17a63178e6c85b718a416d9427008a209c55d42db80060b6c90e85e89837004441345e9983617a42878d9d1a0e3a1c135803100b201ec3e787bd1a7a12e473c847f894611fa2f4c5df1b4a3434745861704d617a43e787d70f7a229469e84d90ca5306e20085c70b8a172493e92e509f64b3400f8603090e30a42938dad1a26387c7428e930c2e09ac01882f90972306c1184c299b4a3acc6868e8b1cfe386413584b9246e306e69e885d10092aee55d92e518223acc2908ea49823149c28d8eaa95772aec28d850f1d2d))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc5f1536f80c602329b2c1ff076a02bc6224417809e105a41bc6790d1d20760ae91d7243220aca6641d7872209bc3d7869d103a0a840eb81db26dd207640e926b106e21041b681d326c9335666a934aab8f1fec2e8444d8c7a113433255c58c3e17ec33c87490cc5532610b826500ae36be6d7822a8d7f1eb435f53ada3ce21e294fc211027e50340e341d58b2a075218bc317253d4d3634f93ac967b00c459e482b8c92532210ec21d105532c62ad855519611b0e35886a5057d18ee361863a895312a49a64c15981e136460a55c3946e13ac51e51af9746137c5cd4e8f80c63a3a84ad09521aa099c8d755c182ca07f2adfc42723ad56f64668fd90a3e141481655bba0f256e67ce828f21ed3e268a990bf04ce41d27c0cbe904822f427bec045104d3d8e314841a9e7b3df47c08f3d05223d8c2888f6a9f030a4c1468f810a223e22ad3c28f21e1372e30e803d1b95413ead38b569f4314547d04f5f9ec2122c7af503b9eb20a4481d4f7d9efa413aadbd1bd0a2640e27bec28d05263df2ac9d5b72b263f32adbc5110a523f12adad15b218a099c83d55b3a17241b41339130a0ff41fc864826722e956c67b88f5d04ce3e8a867d0cf210a099c8c3533b851e11b286fc09d09560352824c7ad0f9a504a777ceef209209ac13290de8c87190c12e50dd8f5a4cec35e4fd39fa64372678ccf1181156be1e88bf4ab5b0f445c855ab8c2e016403a55a99e763bec1338eecab4f13645a855a597222d341d48ad8916b22d49b255a38412080c56b5569a7a22d2aab3d569193922d645a95669ba702546e950f38a12146c8dd505b8a4214642839028a09f413c1488f5c9edb0a4c1468f6ca0a73e6483a828f21e53afe1468ebe9e7b416c827851120a53bf6291850b1e713bbe77e8eef04ce3cf27bbcf6904ca3ddaacfd59f1d7656861488ee2ab3f3af41478ef29d7b3af41338ec8a1533da41348f58a09342a413490489f93427c7e48515215556467eb82652b21424630c90aca08342441349040ab3b015c7eb559b867a0cbaaccc64324c9565e1338dc2a85309a4a145595ab2a3b5476c85111dbd5656aca85290a263ce2acacf290a2a3c8aac9c513214155e613295788f8f00443e34ef39e0a099c7794ef7ab263c6c77382671ded564eac9907904d240faac9c26504d6430a430c86108e156467eb8269215a4bf47e5558fa1023efc28a9088ab1b0c940bd558b89aa2e7231dc63b2b13187c332558784d601d246bc61711ad56169df8564ab073cc484a826521a9560696d8b4a828b410c0a24ca789aa329aabfc31d02f555f62d48ad8aaf7156c5d2550998e2542461950b3a16609a4135903aa167416413290b2a08755ec134826b208555ee84c826521ad55e602b8074aaef185c03ac03100e9555e3729556aaeb55d458f8bf5073a31d2abad57507520e4c5f7557595da0e4458d5573824a13ea9d7c013004203523ccc79b0f324ebaab2d0290a224042645d565191555c625c8a10aadf185c400556d8f5e0faaab5c61d25f155a626c8c98aacf1ebc35e556589b232129a3c7ad268d558e27591b490030a3c400556183c607cc08745318e1a14c2893d561092e12348935561a27e122c89752418806100422c46e7874e490437354d98c825362aafc5ab0bb532960f581f30152479a1b5cca503b20daaaaec6ef0ab6169c799552d89b63212920c5b52481496ea96925a87330e641cd8b22918323049ce555b85fe4092aacc2090bb9494e3d892529373157c4dc5557825613faaaad25f1541554e3d18870aaa310d40374dbb9b7601ea384c5af0e11518e0c49463070d535e3cd87990246535aaa7d11b05e6426aaa6d07322120bec8a4554b8c821102aa4c0e70999551e071806eaa8b316c2cc8c54a23f447c85255438c8210e2aa0c38f074a0e9c58e44838cfe120a94fc6db253d485e04c809703f929ae90b954114d548963cd87992a4e5414912554189aa29a2a9fc067087954f63408286aa77116c230855f08815286a0a94a0aa73028c0fe55378abe4342a9ac1ab01a954ce10194c0aa63182c27f552f801a005c06a54fda9fa320a2d0c5a1268954b68ef941aaa57101ca088a40aa53081ca6055278d020a12a92cd0f08ad548e258845a92db25bc4b6860eaa4309049ff551f90e62122a8ec63b0cc9546e00d843c8dcf08041d291dc89eb13d43735519840e136c2ee54fb8b4e53eaa8bc201075a0f9c46094d08d6717f430186b285c71e343c982e32a2e0d2a9cdc5b327354ace3cf820325654a5e0bf8399252d545e0f5838aaa2b19dc34752b3876616bc37892b30bb148e601892391c511aa635686a8a9a31e7c377872e9173534445c53f986364fe2a89c40708061522a88c97d12fe183a3bac303214d1cd617e90648e631cd43ba8730aa171e8ca85550f83160722a86c0f303f9494e10483a524a5542e2d585d4aa1309047eb55078b4a169c60b52b39116222445d889d0e5e1de49595505813e0a1aa81d2c50b2132ee65d86f718b5540665084d5195521be9ab886f26b94e6e3b7939b034553fe37c80fea9fb135464247098e12506aa74c6f129d153ee1d392daa9f3301426a8c028b631e7c37785b0a9ef135452a54f586de0a12a79c7a90bb953c60588aeca9df007c00c80f2a9db05741a5521789c2485aa75c7091da153960a58534a98b) (ReplayFast.packedGroup 6 0x99402b848b29290dbe3368e7f0ade34341188e550c3a00f42e385c91bee0a3414780950cea38dc69d8e8b09161b3c45e84b910aa39a43eb930d1baa0dbc672466d845a33146fb828f1b3634ea2b7c8611cd234442fd856f1cfe52f46628d3b051e37da2b7c22d0b9221847348e3f2b8e17441338e8b1a2218cc2fe82311caa00f4245866d298615ba430c2311caa00f411688610ba2571c02d8eb71bee0a3c69d8d9b1a593ade11688612b8e016c2e882311caa00f46628d2d9cfe3a2c450c48b097211bc91588a090c308c472a85c50d9a34ec74585371cfe20a624584b9251a213c3de91fd1cb2375431f806124ca374c1528df68d9b0a3c6fb86398cfa595a118c22d25ca3a6c1ff82171aea34ec01a828f1bee331433e93790d9239fc35a85d12b8e023c04986170bbe099c3299197113e1b343dd422d9d6608b46fb828d051e38dc69d823105e20c1417d8d71246a3862118cdf70b8a14dc73f8675012a3a2c75985c70b9208c46ea930d1cd212e431c803f0212018404686cf1caa12c441446cf8916218494646399d16171429b8e7f0972186c1138d751caa122c4308d2c846337dc2e285371cfe19d41fe8e8b1d661b3c30d821706de19b472a8469096220a4686803104621ff444a86330c7120a675987870f2a1724084844708a6114473485d11d4a1d3c25c8729157e3302336c48b1b950dbe13382650ba234343648109197908b67598cc51cfe08b49d1866d1a76024c1b785291ca90dbe33e83050072465c6628e7f07fa1b3c30d82170b8e172475b87fd0462597c6ea930d118a39a41b788290016016429096551a193ade6628e7f07fa208c3dd836f118a3754366c05b00ae3ada1b7c36306de0b6470c466d9d664e8c1829197198a39fc1fe86cf0c36026cb2d965d1c324bc4411866d05b218cc31c83630d9a3752978c3050072186c3fe823125e2597c08e8dd4a5e3186c18280390ffa08c42fd85f32cbe3754152938d1a1a14841358ea50ba21d3422792f0acbf099c13285d10cae3432b2ecbab0a2a3a6a31cc5c70b92177c31c85d11cd2111421c565b9caa4e8c2948eb2acb351bc74d53a39d6608b433e93a32cae17429d1cd710c9a023c69d809b008e06fc06a848901365294258836f1caa386417d8dcb04d64e8c686422d9d661e3c0f88e37052634ec04d867d05120e1c5d58e9b2cae145411656578c3e1b243475197822a044c8cb54eb8ba209ac1338d0d05b653aab2ac1791d4953ae0b78d708d9f1b4436791979c322eac74d51918f4653aa88ed1970a2246427f6d11d1fe614447f6511d8a52144c88e52578c52495a6c7cd8f045d20be1f6905c86d70b2c3aa879f0de20dac464876c86d720bc41a836aaca720ac078960eaadb57b4928956c8d5f0f7c357879ca4cf080c93356518c7a10e20c7c193031d593e1ae8706ac9b054cb25c20b02f50c6618c8706ac93082c0e456478c4e495ab22c5f90d2959060ca875f09fa5902b21c1952c831d8c1c3563f8eda58f6469884b23b958ee25382d2a5131c5c2ae9288ac4f115cb13845eac7317e430586feac6f189c34a56358c421bfab12c4050c4e5892423c7850f06211ab19c42713721e4c265418f831e00a2a8ec6a52a394fee9fd91dc80ff01fc30756318cf61212b17c4cb099a1e4c0f98550936f132c266878d136d4ea606484b48ebf06549d4475b8eb61d7c307562d8d4a480ab15c0e709a158a6152882aac4f011442b56258cf6183a43ac6c50f39218e43a8862ac471ecc38b874eac430114223936ea1bf011c86f409d813a011c068561f89560274068561d80c2360ab0dc0450589586602891f2ac2f025c04e9202ac2b111caee56138962034ab08c04f0c52128c42b50df837e437aa4ad495081515e62bc84ff09f61c6c8685555805a01e203ec56100f94b8e35292e326c1497eaaa925f09b632629e9d52727a6480a38cc3dd0e321e726d1c0a71b45583e036960e9fcf197432c860e9f7f3efc18282fb1fcd53c605994f0ac1f192421e560d8e3e153a988c37726213efe7df82fd20bd582e36f82e890bb14bc42e4cbba9fe32eab04d4ff148e1bdc4de54ff8dde53fab03c6e10dba1e72b02c71b0f3a1b842a850818a1a420284fc511213d477e18d921286db477c1b656038dae1b543ce5601863e57fe3a18702918308143d588c107d506960ff83b5015e0692afec7530b3a1daaafdc20507564772afcc387025a1d8c3ae84f8a66b037c99a48c38d3e090446155f78e2a1c4c30755f58cfa3722af9c69b09ba1af219cc205067157c61ae8668908f109c94481f309a10ce642380fc859b0b3419c55ed8f5a57b2af7c427271157b610384e50bb957ae95c810e80ff0084242407d8e2e153a000c07f000201f211ec329047957a61df8cd0abcf012c31191f0abcb19ec24355e38872550caf0c6450f39574e37b95d2871f507c1c755dfa5460722aeec62923e1576e31891f0abb3142c29191bcabaf04f409b83df261607f40c393b8abab56dc97e94b6aba703fc37c8bc6aba3088415953c5a78a0d2a033c0670875573e10291dc987b49ac61e438f991e0e3c63f47ed80721fb41185387840a4e1c07c4c398c4e30e434755cd8c0a17dc34755cb8db213e2adbd5b72315546e300951aab9353345ec8bf5074e3032a66d4cd18920eac62d54cd87460ec46474d7f97aa)) (q (ReplayFast.packedGroup 6 0x42ac29090a292c71e940c085a30cbd257668f92d292b31e84a0d493184ba096c2fd93de91db0ec45f0436b87360daa04ec4ab013922a6141809f2a710b56368836505a922862bb84f890c354245cd48298dde2dfa40ac451250d2046408932b21192046247849920f91f7624c84931ce91d9e30396448e83126401b840b102a02e2336d5e5096918c63188c17072a2fc2318c3ab072232022e9c1292a624fba1fdc2271f7e444c17c90148773185484843b78bf617cc331436fa23a4582168c5ff0bee198a167c6050bee1a32124c2232ba1091690c91e284874fbc0e341df80a218c420c40b7877202dc1db8767040a077a115c36f1b1608ac122824305a2525c01a82cf1ab2092466f8e02849300141ee82f907f609245e942cf86de362c1688035292e0914121822b000a0f6c1ee92ef1c060fec1248bd305f6396c58a8b468493086416782cb048209244ae8dae87f70f741ef8bc905962f2a168c245048608ac1b783db07b234a466f824b287e380c6f3836528a23882122c36f0e820fec125424384560dbc66f8e03048634a4125943f048a379a121c2f106de362c1ef83d9006a090c119931d291d090e66f8e030486044c6ac85d319be380c115824586ca0c7471042438ffa0dbc6c58035292e0f74122896307be2f2c00282190f76090c5a3424599be380c115836f1b1600141ef82cf05a2388418e831f1ab2092c72d8039292e22c43fe824512b209044984245800a08641ef87bb049209145a142d18cda08ae1b78d8b000a08641ed83dd07be0b443ee8d59049600e4a4b8741179a259c120824910220bc411587fd0f76044c08a8e0328ca392a408c36f0fba092c3a08d591b160f6c5ea82f919fd1f76168800507b60f7c73583fb87b60f641fd87411c4234a40df831d07850b461b783db07ba2f943a08cdf04960b44701474186de362c055945319f50b461ee83db17ca0fec710831d07ba0f6c5f283fb1c420dbc6c58c3705f60b4472d43fb86de362c14685d286df4b5c6cb8e031bfa35641fd831b1c420dbc0f381ef1a52071c0cd856f0cdb0d942e9d4531bcd15be00283db07ba2b5223fc2f503362c121fdc3df07b20af493b823524d10dbe1b78d971c050dbe1b7800507b607e40f383df07b20fec23f8b6087f715bc00281f903ce0f7c1ec82cb057a0fec72b826916c62d745a1831b072238822b7c00503f2079c1ee83df07b22d7c23fc269057a395c1fdd24f2bd50dbe9d88cf6865b18dc329411982a20f7408c423182a20f7439181198f3a0d2c1a7837f1bd502b608c8da5015a4ec468640ad86de0cb472a80ad023236941188327005e19b42e88e8b04d2493400185f3114252f473f436f846217441968e5506de48dc42a87d702323694193802f0cda01ea196c1191e6e3692056c1191b4a3cdc7458d3b01ee07a403881fb021e07c408c8da504624ac40e48327005e19b48cb85d10b8e172472a83f906de185491b9435109e215413487e11baa11fc986845b11da294405687ba846304646d28625065a3954118823686df3a2c24c83fb1a750cb608c96191b49086e10d80910f7508c608c8da504623acc19692e51ae2144c74d422d80a2576a08cc22d1caa35d408c422d8ade1b242b786b506de343430e822d0ba253ac2ef8ddb1c5115be08c856f07f63a2a2b7c36f1a1a19b430e822d117a4be442a94eb04ca201c6ea8c2b0c7e498475983011c6e32f407a921a87f717142e48489091649c473f436f8c3a00f408c822d0b8a17241b794eb045e2014429840b091249c4630436f823217141b785371cfd0dbe74585c91c7e20a473441199a76046468683fb06de395223fc0bb28ee024c6fb8cc51cfd0fee2e481191a1a08b41fd94eb1c7e39a4229847f1d1639fc2e484b9180911563648aa287f7115472a83fb08fe39fa1fdc1191a1a115472a8ccb1cd2171c2e483fb0c36185c75985d125ca50b42298e8b1d363a9425c852f19450fee69d80930232343422a8e55199639a41fd8035045a085c11788050fbe15bc8cb800b00b60b6c32b85d08adf024c6658e691ae2023c408946f08a6472c7528e9b091214bc05d80f50ba63a2a22ac1191a1a34ec1b7c7950b9208c475992e51d36144c282808f1d4a38fc22a87412b0908c629485112cb235c208ccd3b02323acc2b78e7f046211fc72a4231998a37dc048861b006a08b4118836f0d9b22a445e456f82323acc30d8d3b006a08b42e385c901261b34a7582651baa4c3431f8e690fba3954249856e8fbb01c469d81fb0b8e07a42e4862304621f0c2278e8b021e3a9425c855515711f0e36486648d9b19b401a822d045e20143ea823100f1046608c866d8b8e172402b805914ad046669d811906de39fc2478e8a86df12249be43198a5e50ea08ccd3b0d9a39fc6628df7012219b472a862d25ca3a6c1ff836f232e046418c8d708d9b34ec11683fd012619b472a836f232e1b3218cce190db60c621b7c035045a085c3e187dd06dd1b3631680711a7607ec0f485c91ae2023c02791f1088a3a2c0878e6901ee12e453f466d806a08b430e856f917a21543f0836f817608c607b8e8a845b085c11682311caa0fe401e861d0ade34343368e7f06de218469d86cd011e024c2499197117a4d2402a80572b8e360c6ea486186de4d8c3368e7f0ade34341188e550c3a00f41528dd51d16) (q (ReplayFast.packedGroup 6 0x1a6c9a34e138b5e166449245918b22380e2fb86050d29375620184070e1e1c344e28d151401164670188eb09a627fc26d82070802101c4b58a0f0f463754444889d0b2224646348a050b321d4c3b591730a2246aa2c8c5af0b21375695f94051ba9380e26989ff11d6136c103859312d6283c3d185db111222742c889190b6e37dc5028a0b268a0ec46fec35d1359164610387a30bb622243f98405080e0ed40d2936527d205f450287510b2137de2db8a051be71bbcafe47bb82661be49cd44ef8f76052427785349bd7100c20381530abe152a168c4010806490422d856305a1379e2db8c6889a71ac42694ddb93ba1d4c3af8a049bab2814634891889a7100c20280f109a536c620084071b5f46d48c08511237d31a60c58c689b571a942654da781e248126d2ce250705367e105813f0395366e18090649b2f1b8427c4d8b8cc21574b114d83a766105c0e44ca394ba2d2c5688b5b040a328a6b8c19b15cd35ae105938e849b0eb41264d59849a5504a264d418416543a69dc3952ab934de7f481c89a5b004400781b5032d34a66948301065134a66948fcd05ee3eea694c2f5060641aa688c79d0b020e62686c4a724050f2e1e5837925353426a708ad899ff2e1c1b58ba699f713645ce4cf7872a506a672c08727593316322871728f932f62bb8764995b1a9474743fb9f7e0fea651c5af27920eb4a738842990319dc33c879c98c3485ca864c47a0663f1c17d8fee893b449c8a29129093a3e524b3c9671f8d09162678244988b51045404c3783161d9261ac4db1769306e369812b2431305e841909d0a263f1a5f8c55529f52f964068be51fea14748024be58a3e14848994bcd87be03a405281fc9777156c2aa8bba9797405428c901096c71a141c34b618f820cb2581c1c302852bfe322871708812bf624c803708152ae638b854c91630c8455c832311612ae628e8529206122c681c851f238120f641e8d48915f12aca2740bb812602ea44ac6150c6e502241ec4b30395200e352954a8feb039cb16476982a61c5c2b0854c8db3081ca7946d38e4653b21fdc3fb21111b46213962a8d0f1d841c546738e6e1bfa122c245261919be31292848adf099c727447fa9e229ea20cc6830af612121e7c0a70d0e0a1a1ccd60709fd0cce17d8301060a3f92194c32905f20bfc8884329a00a0bcc7f942d985e2574a16ac5a3188909d6352843509a108ce14180eb27a508662f986030e0d045e13594d2816f0f6405b8e31022e0f6c1e240b7816e08ac0f381ef071a08646b58233053609d40cd819f1a6e51cc751429b839651cc0e34275822e09d4581800507be2bf41208ad284eb08cc10c8d6b05fe0bd46cf8da71c250936a22954107322c62119c2191ad63aa41818233043235ac1c6811707b6079c0f783d9288e34da10cc117016e08ac10c823b1b3d086605b822b0432164c05b822b04ea0f6c08b83dd25de384c179838d03ce07bc656824d039a1fd213ac3db022e0f749778e1305e60f6475482751d461da413dcc47189a0e445f14275816e51ac1154219a8d63a8a08bc1171c2608641868d6a8433086475181171c26519c2878e948433086475481171c26519c74a80b7045651ac5b14219822e384c05b822b07b60f7436d8c1b05dd045e08b8d9f016e3cdc1154117822e0864718824d000a0f6c1ee83df06ca39c2126c28d022d086618e80b7045618a410c83fd1cf6128c1694219846634dc18d8d9f28a637cc1478091016e08ac3148d6b022600e41788005043253246848045063e3aa4458861b0ffa1eec126805b0cea399473d844709461062119c0b71aea08aa05bc0b704ea35ac13d8233065214a475442338536384c13a8d6b046602aca298df307b6079c0f783df1c62071c0cd83650ade2bfa14dc27b061602da13dc275016e102413d8e131b4e519c7ec8ea884f7510c71894531be60d9413a8d6b046602ac1ed81e703de38c40e3847e84eb02dc9e58321016d08ce05b92d71a6d02de20480b704ea08cc69b824b06562f2a119c27504660bc4a21423384ea514c6f98d9f051e02dc01e861d046620143ef827b1d461274292944b1ad6066444a427b9b3e514c6f9828f0c3a00f4119880510a602dca5186272c7639ea13ac0b71b3e30d4709803d0c3a38c414d8275022e0bcc14982330ffa208c407809106ca09ec36992a10bda3a5473d82d90db215d408884fe8537367c61a8e131c6202dc313803d0c3a10241ef8d3704964d8c6f98365051a1b4c74a86d9064a1c1a13acea31b3e30d470982f3016e00f430e879103de0a4c24e82330a1614944028e951ad61f7ca1893c30b1e4f546f940b79b3e3aa44578bcd1c6202dc08bd4531be502de01e8ab9100a148c7518803107a1f7c3fe8823101e0a4c61a8e130da20bec00283cf01220d9416a92ad04ea4a8416c8333066a19bc339829b1cf6045c05b84a716c235025e6cea907b60f642918ea30a5252346b548af9b3e34dc4578e312892148c75148af87be4d8c6f98c351c2600f414688af06ca1ff440792a11cf62d8429b4bcb87b60f64a284b638a2a35aa44ac3db07b2386a126c82304321b4408988950f7609346d84b618a22148c74a85751d452d7e2e393e0962b0d341304b058dbe0bba56ac2ab24c9151e2a384409573186c7134a57854a36ac08e496792ce149c28d90a692cf) (ReplayFast.packedGroup 6 0x393c517832b0046100451f85951456291c3d187531cd21644167866d26c625fc6d288d1111e4ba4a8c8929019223ea6d2c7a30ee21dac1c683b5073e53fc49489f1041e06246d24e69948e28fc2ca832b1cd225fa72bc4b91cad28ae51f86090bee1bfc52385bd1cd628aa738c13f1ca939ae5238595065625fc5048e698f460eac937932926893996200840722e214a48d64a2b880e16547278a2f11f6136c6df888b10ee399451591ad1c9e28bc47d84db0802101c80f852922e128ae195812f145614aa732ce4f145e36fc444889d09b61d4c3d185951cca28ac3b54e659c9e28bc2008403080a399428a851322c939962008e5ba04a14448054e578802100c80c8511200d39562018405080e406c80f84b9202d388610093ba9c330ae44d04e039b7255626fbc4d91c31376e47784db09ca28447278a168d7f1a7435f486f8806101c386886e9bab0ef44584c65874e4d2a60bc3ed200926a620184070e1a1c3c4d44a3987da3bda509c7a32bf64944a8c4a0b9c9e28ca504c2bb059d28061df8c6493f3122470148e38806101c47149978ebe27d24a3c7a90656100c203872f1b7a21be387886e9273100c20389871a2a265a490c403080e251c68a89388657154c4fc8555141224845008027080200542038a390b52284c0a18c1722f614748dd832b1416453260bc0151412009c49085a91426050c51c8a010802141428391890656282c8974a13940210042038a1294132804200840718d2155451a85951412284e8e390110a1245ea504c5530aaa284c0b79240940328042aa8a0892c70eb44b14a0994120b3c1af8a389413154c50985931476305c5044a398ab628e26acc40108061b2422b4a0994122894920808b11e6136c9aa4c17875625da581d14f0a0a44ca51bc205277528ae09f94fe9417282c1af82ce941f0d6407f4a0b875225da504c403080a2824aa488f294134c647278a368c231844ae74a05946e0aec4794a018aa627e24ffc69d145527ee3a987a50edd27e620184071a31197e057865e938b07c43ce49a9935234544da49ad88ae02324b7c61d283922c60c48382905b12cc06a47c385e21c1a333c30105fe40ca126c24d1ab1183626988ab1c9e0b02183c667060e49042fb85ff12de18344d687c3105a250c86d826511624292416c94304d609a44169046935b49044a189ad1df63cec133882d1dd926b62028f2d08063cac92085f70bfe199472795711e6125be1a78306905b17dc94283231231199e183924108023c944a185f7080217fc4b783510cce460c135882c92df250c200860d219a0994416d30921050c1e9208401136226b4183896f21050c1e92089ad136218240138401080a101c4e2908f213a0c1c4e482eb20ca0b2c4f08569214620b483a8c17004e0054581482da0ca0bdc4fd90a6860f49044d689c513f2101c4d6909d0a2226b41838943105a17dc2ff8591059e4c1c1aa90470cce09a4852482d93620e9c50d4307935a101c84e89b120ea0fb41678513060e20b4422934a93f718242fb870693f33bb44e2d241136225be4a1822912dd26b62fb801523d5263630e822e92d71a7434d8a2f09a6268249fc56908e5246620084071fb24614475d0330a2646da437c9d91a2a28ea2cbc59710dd22ae20184052a910b3e1678a0e8f77154cade4571840e03ea167c7bb123222ac6348a050b3223ac72b87a31bb616444c683d7059e226c44c888f107e23242ed85d50ed6074c2838570859f1eec48c88ab18d228142cc88eb059e28243d18ddb0e16375449f8a0b0baa222444e876b0dd21be44d689f9138a362c50048ab9156395c3d187bb1232376c2c8898d07ae101c2c9896b1bee1dac50586f9135a27ec44388991caa27163888351138927ee2c98ddb0f4625ac3b588eb0802101c2ea851d0a0e45c24b5c59311d6395c3d18ddb0b2226341eb88d11192223c44c85d50e1624fe2a985552a262802475c8ab1cae0b3c50487a30f7624646ed8591131a0f5c01186050802101472789ff09b623ac064893f096a164c143896b261227ec464926b11324cd46ea824114160d5c4e249fb8802101c3b8876b0dd23cf2455c9fb059e28243dd8919115631a450284051c9e500c4ff48ab9156159c2dc48ab915628124eec13f038d22ae2c8898d0f76246420284071aaa1e3420184cb13fe1a7c3af89dd0b2227ec2d587a3131a25ac1cf81dc859f1ad41678e650b26396c7108591131a1a743d187bb1232376c2db8a050d7a437482488b31156074c41f889d27d9399635a87bb123231a450285991cb6100420293a9059d3886201840509b2388272dc591131a1a744758dfd840e139486e4ddb880a101c3aa8dda8f77395c3dd8a0b0f3e37542c8898d07ae101420382030b5e37f42ec8887111e226ca108dda9caf16444c68403080a1a6434f84cb13fd37f62ac89f91bd628023ddc2030f4610142038e570ebe27740bf83a10eaa1eec6fe4e57880e28144408e558ed22802440c5af04061e8c2aa92f511021762727c403080a36aa710d54913fd1646ae682b90b21384e7098e211259392e19983289c6f1e9c06e84dd0d36193c9984e31868a098250ac20721b92786202840713c21d7c50a4e25a15209ac7bb48e391c6345447945919c4a1642713c7a90f5a290a712c2b72b9938862cd8a409c373b0475f8eba9c33)))) (q (q (ReplayFast.packedGroup 6 0x27e481681c11f62024c01b81711e7203dc02c87d286cf0db41e9828b0c1217dc37f85d70a261d5c2c98403097239bc80c81c322760d9c52084db09b223dc51e82bb059e0eac4bd4367897615b427583670656100c203879f2bfa2344464888f11321c3c26d84d924de238c16782bb140a34544ea436d93f2068c202840706d90f4e4fc81a3080a101c1e9856906da0f4c14586090bee1bfc2eb84010806101c3b586ef2c122904473915f097228cc45588f19c9e23fc2728a4491cf1bbc2018405080e14542758a3b2c5e04fc72b8a328ed718242fb86ff0802101c8bf8405080645943abc76b09d61d5c72788d28eaf1d5c469ca251bd628423abc403080a101c455962f0eae23ca3b5c403080a101c51488ab1c9e58bc47b875789ca570a2b4c3d3051618242fb86ff0802100c202840718d21dac2cf918922ca45fc2b4860d1451167e0c49609077e367a1e9c28b0c1217dc37f85d70802100c202840707a61d5c3b588d30dde24b4a95859f22f6458c27584b9125228ea469c401080e46248bf8569124a16cca95476b8c1217dc37f81a30bae10044fa89ed0dde16748c447578c1217dc37f81a30bae10042018405080e1d7c4db89f513ce1bbc8b243d38c1217dc37f81a30802100c202840707a645942de875f13ce1cc64558e4f0d7b239c27289ee87a7068c2eb8405080e1bbc4fa83698ebe16f2145c6090bee1bfc0d185d708021014203836922d245bc377850d2c1214544fa828b20121d7c18a436d8b6e1d7c4f143698c1217dc37f840506da0da420391a30a160a2c289901d03823ea4201918d0656469c4fc801502e204fc79780f700b2486c30e91eb21250db61b48405080e58242888529027e406a1b4c6090bee1bfc1b483d30a460db21e9c3690c1217dc37f8405080e468c285836d8b7a0a2a1b4c6090bee1bfc0d185d7065610042018405080e159c3af89f5122a1bbc2d991a3234e144c80e89e1040605c46f5845b13d21934386872a85171004202840722d6468428891a884c71ea42ea41d58802101420391670a22466a0d1c9f903aa068c2eb82630dde169c3cf8755051624241cf955d0ede074e0e9836c8517068c2eb826307821644486826f121107560ea83d318d2175c13186090bee1bfc1b18027004618142008405080e1bbc2d383c125c20da42c882ef0516448c882836522b206fc25a43d398d2098c30485f70dfe0d8c2eb80230c0a28742ca86ef078216441458993220a09bc4b841d58bae098c1e082cf06a607542eb826307820b3c4e5836b06b226ca0eac5930b6e07542eb82630806101c1e9870b277d0f4e1e085910b6e164c1e986bd13361a7c34e8a291c9e28f21e9c6ef0f3e1d541e9889911921daa35ec3c10b22100c20284070e6258bc35e89ff13291cc60c183c1059e164c3aa8e4f12d61cc41cd839f12bd1cc6377879f065655743b7820711a2223c41f85d526f612ec15d88f087831d541048d3a83ab098c2eb83690dde1d5430485f70dfe100420381d512ee273c1cf836b2aba26d4104813f059e0f0496e43c7872a4b6a1b4c2630bae1bbc20184071a2a0cc43cf875503aa28d40c18977073e55743b782091192164441a93b71271075613185d703aa0da41cf897a86d3075438686ef0f3e1d54aae876f040e082446488f70b225084455899b0d3e28a2131c5d704c60da452042638bae1ea40d1892d04c621bc1e9832b18d20f1c2c985b71466288c26a85d5110e224c44c884b0d3e26949248590878f068c4968405080e35543c6840309950da60ea8367947637ac50d4263880a101c3a887571aaa29020d1c6090bee1bfc1b185d70656009c00e80230c0a10042ff840702fe0f1c2d487a904061764443888911261fcc425873111a6164414589a512320bbc4ec826306ce068c0978fd7048225521b3c401080e0da41b390e521d214448734919878e234c16785d704060cac3d485a90bb222243f99297069a26f2469c5d704060cac3d485a90bb2224c425839326951cc610187a910de0f4c44c8731134a16441c991dc8e631a7c34e8a331c9e29121e3c5b30c1217dc37f87550bae1e7c1d086ef0ede233c45d819906c61004203897f25ba234c1e383e10b220cac48c85f70802005420381790e5e1cc49ce959523d64c1c387864d2b222482469c79f07421d54377876f11a6212c1ac92cd059d25fe3aa85d70f3e0e84377876f11a21fdc0cc8027002a04bc0a1930112d70d641674929ac5e28ca47dcf6d20751f3627594e48b2f13542cb46bd8d361a7c4ce45d786561f3451085d71486137c2d29413111a229c4b586bc8baf175c3e68a210b4a0cac2018405080e4a3c51784d511f628fc3af89f1148e1e8ca858889113a33dc50448fb8f9a288420185d7251e28bc26a85a506560aec167926f110e21b49ae8e188baf23ec6f387cd144213842d2832b040e175c446869301664f1c4d084d327ee28ba35ece270d791f36494897f1c4e290c4b58da50f99379e30485f70c0a17fca884da592fe290c2728da4925324a451f859512fe389c521832b2bda17546d2c8fb09b222ac5174a2b89ca1af2494ca2b1bce24a2515ca47080e10143af89f112fe389c1958a2a92ff0cac202840712fe1d7c4f88a470f4639a42db8da49cd325fc52387a3080e10143af89f1065631a46d2c9291457080c1d0870892ff) (q (ReplayFast.packedGroup 6 0x28c219cc0dd067123362fc86070d1d22ae11282232475226e2d485951245216630585f910b21d3a44cc969141a0e7c4ed486f844a088c1c1838503da1e34124484d843e08843e9ce251d7a3aea3dac8f5060e23923b0c0f10d620922194c76710de1ed43e983290ec2266418385b7078a04fc6a04761934616744d1832913161d84426486f93461f4c194890b07920c1c194898b0ec226642d1884d90de3ab23dac86f0fa60ca43da884d060e0f223dac0c90f6921be1948209131521364d189990652262c3b085991d5920be2cc93ba8fa708843039657043e1d843da89331dee022c4c747cd84421eec7b782671f391eee1108223051e42bc13390f68f6b0ca415e476bab4e3e523b0c9570652262c1d589a28eaf089410f8731a2b241dc17d910c86530ca41a989848de717e430386bd85761a3a194c6bd06522624112821f06b2260c49982cb12ae08a441746bd865226241ac8983072e255a194c359044a088c6ea890b0c1617e44c183ed13460ecc35e86f30e0e089410f832920f51bce4d186bd1216260c1d9860b043e17e4110816f06be1c0449986eba18a41ec1328f1c8d7b260c378835f133d0c1e0ca83068d7317e4305964f2c711aae35582b28d1b0d7c1ac87028c1b1eac19c4609802a084409e93b9281e02fc087460583120f140e745ff802a3a0406293ee8bef0054084929e89071ac424145d994e2156453645d78c3a55e22cfc38707061646342885e8adb09a413590468a6b0a9415f44d38f261e143a744bd8e2a192a25dcfd9119a1eec475446b808a0232210c7b10671033e06793a1007e5062203c3830ec910161348fd6880700543ae87611fcd100628e850722f50db628c85170a0645fa195cf95228a06747fd4307844a088c3b1838a859f16bc3b8428b81e20d7c07382bc84c7187c346421d9d02071a00ac5f70c0a4f5c00a402784c20512011c20709ca4f3200ed5912b29005600e828b003a0054202836d0046100c4e488ef251e0ae4508899101be1a7c12082a324d621044424023859e0aec477401d942e005413188f8802b03d400a828b00460d7c163401586da2724202840106da0cac00a801d01ea023418385ff04c2008c30480270bee1d1410e8591059e26441ad824105d647ac4d88eff1dc20bec77a421d81ea0872202c943129a0a2e14580228803008c1958071060e158c4a1801d06da17fc1308023065601c418385f708020054203835d0e8a1d340b991eb2b210fde2d283d087a71ecc68e436f8f62380a1b6c35700450b4638887cc843b23bc102832b1bb61ec42ee821d111a284434984d3109a2642145c5631ab1098e011832b0116158c183421d81ba136c993951883ab1ed43d982c283471e8c2ec402380460cac0ea81498b4e52a2011c149043a0cac2eb802303aa169c131888b11760b3ca68834d1351052619585d7004607542d38263111622ec0d1814906ce27020a4c32b0bae008c0ea85a704c6222c45d8367080e10143af89d30292175c3d481d50656008c2d382d104c5087619585d7004607542d382631126212c443926b111622ec0a4828b034618240138405080e0bc46328591059e08741758367130e27043af89d318de244435c8dd486cf1c3ca68421d8656175c01181d50b4e098c449884b18ca0d4c16741d58292175c1958023080e10140d189f50ebe29042ca8263111622ec4a341498bae1ea4145802303460cac2008403080a101c37786f70de61bacb0489f510de1d7c520859504c6222c447887b03aa11ac0a489d907aa0874288856d22ba12f444d421d880e10140d189f50ebe0a2c01186090bee1bfc8d58e651ce216f20a4c407080a27d43af8a4106560fdc2018d1505ba28ec275918f0a6a4464210814904390766275853503b24cba145c0230c1217dc37f832b0802101c1459177235a46c428981731cb50b46444889d2bf90a2e01181a30bae100c20284070dde27d4519875f1156393c2658a4111fe291434c85951429008e1e9836d0a260b440118367051618242fb86ff0346175c19584010806101420385bd0ace1d7c48a873113ce12e41b7901913c205c46f5845b13d2193438688d486db0b440118367051618242fb86ff0346100c2028407232a12e42de875f13ce393caa486bc85a30d9c2eb86ef080e10140d189f50ebe16f4011c36707a60a2c30485f70dfe27e42eb80230802100c202840706da12e425d82d10dde14442948a23146640a425a9549151d0b461b386090bee1bfc25d840705a246ea25dc1a3080a101c70985a7132d0b461e9828b0c1217dc37f836d0972068c1958405080e142c6d884bb05a2279c3af859e85a3100420392e1065636c40b88e4f05a112ee2018405080e1594b178a1086db100c203836d0a4614448c9436d8806101c8ca850b23310d9e4fc836709760db4634828b0c1217dc37f8403080e169c8cc91bb097218342cfc8d309d628a225dc401080a288c25a80c911fe573426d8a0a86db0d9c0d185d70dde167c4fa436787a6068c2eb836d0b720d9c37796090a2214a44fa8189077e082c09f8e55038e28cc06488f086cf0db42dc83d3051618242fb86ff13f20d9c25d803b080e0cac8db81990eae05e479c47578806101c8ca80590eae12cc7d84757812615a607b87d289770f4c20186090bee1bfc2038367232a0cac8db81990516) (ReplayFast.packedGroup 6 0xa6407e930a87af1e7ca74439b8f4a1b9a19dc7a30e110cd61df946286531a0491242cf84d648e2151c26b2b550a7629090f284e71e2c1a542718c0e595a0ebc0c90ecd052e010838d0296075c9a5827083af03f411282210da62584120860b0bf2181c300884124d64cd44b986a50da225b20a5c1d700420e3407e897512c209040a5871104e24d2c19d884483af075c138c2bb12d1075e010838d2696212444781d70412538c4c041d7844a088436989750c1617e430386010ab21f420e9c0e72405069e27083f680471eb40114183a69649b415140219036169c3b380fd0e02075c138827300420a740d389db0306219440d821f03a641dc1478f9b096212ac0649145225e44fc47284db0d9d075e010829d034e276c0c188651036088c87a876703a716dc4f582091d59069e432881b0e0203f410f85f90c0e088c1378329209a43d43478767096612b435a84891ef643acb2b87bb0c3a43dc31b82152519060e14e886510361c0401080fd0306245c489826f0eaa1e9467b81d32775060e0c1829d10ca206c380802101fa069c4ed826f02fe4f0441d8839106a1fdc40f88c9034a25644748a07059e0cd20d3c70101fa206c966884124d6210c40b88352782075c44e88490fee2194768839b10ca206c76886e9053a1c0410f90770eae0a3c0d389aa87370a74432821f0c0e08843b384ad2cae4b6c28e95b312750b3e07391e10ecd075e0c1829d10ca1c0407e85f90c0e2b0c4f282950d1e1d9c9a8876083070084380881b10ca0a7416780fd122e248c489875304de4ddc0c181d7107620e441a8927107e207c420857315861df423187f5123d0b3e14e886510361c0401080fd059e280c4f587a504de496a167c29d10ca206c380802101fa1d4c0c082cf13b609bc9e0883b107220d43fb883f103e23240d2857312b223a42318a070fea0cd656189fc859f2194210881a853b0a7440d87a5044a088c1c183850ea20624183886516221e941f28843113a0b3c2cc8922853b00841cd89c30f9a0894111838303124ebc0558021122e206c1838a030b460e6c4e1817d070a1d4443280fd07ae0884259910d21ea430419a829d0f461dfa3e6c8650e02008407e821f0c0e0884b2b893d04821f3481f486590361c04010822504460eac1da88991162245a40dc701004208941118a0d10360e441d489f3116224aa40dc70101fa087c303822312a6206c12089d7073627cc137904d04ce595c87b481b92a6206c47e8701043e181c1108223207e42bc1478f6f0212595c77b481b81fa0084664477d8f4a573c96688dc834f089410f81a71da204bc3be47d186ae54423dac8651ba51c063e88701004203f414c860b0bf2181c3008969130224bc48289650f4a0e549a5884124d61ed415e881b266a25cc947886f084e25b2437c86f1b8a1d9a437c01b0c02022c21f481ba4d603f4112801b043e0884300822304822584369886f209a206c56182671e0225cc87b8d7b251d21be112822101fa09044b0829d28421c2c3f5c15106951f46380802103324a2c4c08225043e25a44b287a5259a1d540bf85af1092210442187f7106a22746e092f30ede04bc17e86e9065e256a3dac0fd05320afa380c981044a088c1c18189120a008438083ad12d11c06112822307060624183802112d225e448286bd8b4610861008eac804317e430386bd00410e6e112822104460e141c1878b0fa10ca607e8221044609bc1cf90ae804303f414c82c100421ed449740218c16089410f85f90042181c110822300260ca4210839b06be0d641a9870102f205bc43787eb1baa033482996570f9a56d42908fbc90df03f410f8221044609bc857904d048208a41ac8353134d108646f8953040e1e8c437893b08420d4c49b486f91be089411183071baa252448080af05a9108607e8225044609bc87182cb06b224d2194c32901fa089410f80210442088c0098dd5070a0e0c066878b03d623ec1a5842112a609044eb442181fa10841da8241121d0e6e364839a9037087c1108223215e099482647eb81fa087c11089ab137e08a4120903e8f6b03f43058225043e17e4110898106be0d644be870112b60d4c3788961048242dc86282f320951d8648980af11c90ca61ac832888430894111892f076a0e7c49d8dd512010e6e10f822114710ca6194895b13560e7c4dd432986520e6c1d88964865326041cb89f280fb054c03e42498f5a1a6c3f593f681fb0ca407e824908421ed426d88de88431d8415c894509b2252a124c0fd0652108440d88df05720394124892f127a252c34c878d041221bc49d8391116921be183886f115625241c689010b364d5240dc2b511bd108621080fd065224f415b88cc8843108407e892f07224d542d38952884303f41948421065203f43da934b1092223c49d8307129236fc4a947b58ec22512210c38d10de24ea07ec329119a088411182b70d4e0acc06c87b51036081c10f82210d92410c07e86930842223450687a30b4e176a40dc7b50652233415c88fd05720adc474881b11c11ed619488cd056e0ae444288e911c208243d888fd07560fa4421889d0b4e33dc75687b4910b0ca446682b70ec22212469c7a52bf5221610384db12e627f43d888d3145a0d5c4e68a31110a0eac421889d0b4e506c75689e5060e289a469c20724922124447855b29c6))) (q (ReplayFast.packedGroup 6 0x25668ef8c128cdf19bc6d6492f9aae25644978d890cde0c9a4acc9571aae05cc7198183015a51bc717808f1a4e51cc2828e2292af0bc4aff495585e2484a4a6c183296202b24a3d46d1cc524be4978e3d05e6387a4a1c63f0cc924ee33792b092731b2496949378b8e1724b2849339aba0be4704452f8a5e48fa497c2fb06023802496c5c50b8e2454a3689171ad124ae2e385c90892594246cc5c70b8a382ca368e7890d32a8c74447db847e13cc1348ce68bdf12e473e45039c16383425c8e088307060c2ca85c5092b16a42d38b40847b1a6c26c87ad26a6035c5154183830612542c981f103d21f6c0e488690a1e2364972823d1b39060e2d385951256060c2e28c6b045217145e04495892a164c0f881e90fb6072406585c70b8a140c6b495cb1af217bc562450398261434281850b1af235b49038d5a925721a418f88d8924f00e4acb48d9924e164c0f881e90fb6072424a85ef0a4e149446c45ef982635e428685231ad2356c22785ee924f1f6c6088ac51af123662588e5c8fb721a40df87db28de04bc0478d350a0605cc69c47db90d206fc2d385950fb615542e485c5199e07ec364892719b21a6c9a382071596236465c41838b2a169c2e28c2081bf037c34f818290d3171443489238b4e1654610486983e2164c0f481cd0396125443487db1c5602aca0b85c50b92169c2ca8555199e3abc10380dd124624ac2b885dc92571ea43d88cdb06b6325a491c5c518d60e8c64b91f502e61a344914571911a1a4c2b848698b2607c424a941710d124a62e488ae90d316542e285c91d5e136c43449278b8a17242d38cd909b2333a492cda102e6351a491ce331b420c0475549218212247e01f8d030119125624a85c50b4e165466349199c2a0be46d049179d420c146ce4915922a35e46a382fb1aa524566be8e1f05f236b2489c5a90b2a2cd2488c6030bea1a4224ad37d122212342488e4926fa244424a848d1aea34c2488c9111c8a125c73b49119cee126c6ba8d2e921f015c02c8002921b0034681490b8c26185c6d649098ab64ba247fc0dd27b523ee37c85b30edd233e0028e3904ce361a41fc8fb215e3dbc147903e83b3234441f88cf10f6076243fd35709aa21fc443950a90eb1b2c43a48fd8d121a2c30746fd814605d4ae046fb8dfa1bec30748f98c421d0c62e48f7832a1d8c7588387079e07443af42a185421dec9db48f5815e5002479c4e10fe716ac9aa41a58fe60692478c401125d23be35c817a91c316dc0c588e091d71554629481b9a9a1d3c40d88e98c3e1a3a473c06b1d05168e2d1936491cb06543b1941109fa0e1a379c6f30391238e41d81c888cb037410280b3273e119407d877727c61f8a470c20d2649237e83d82fd20b92376077802891ab0ea49aa48cd840e5572464c20b03d6071c45ac0bf018a1ae2455c7a507563a7a450c82b099e583a44cc4a524c617cc8e24885894a18a41694879880224f2437c6010c7e18f4037802890cb1974201875b032d08c60f8823090b30264a9a4609826e1822426c0c1021d00be017807a8c831904af04015802a339203fc01500fd1d6e00a875a831f00540c74243802a090a41dc01527dd20e600a95f6903f0054aeb481b802a3f9a3fbc015253d1f4600a8ca48d53005435447cd802a21e2041c01501051eee00a940a8f1f0054a06477f802a503a3bec01527711d5e00a92ae8de7005461846a1802a1a8235ec015244d055600a81548d7300548f34157802a055a014c0150051183e00a860e8bf3129c9b944018ec21bcc01287570bf203f414c8401057d17e6010838d077e0c1c1dd8905130225e435e89688803008400982bb079109c637c85a70edd009601083ed004a09c4200402581fa1d5c1a7876104e20094120877d0d72022c4e3402581fa0a6401083ed057e1d5c138876100260c7c18e802502f217e411082230efe0a3c7e790b50a4242c23bfc2211e863de42908f748bf3087c1108fb92096148482340258c16009410f82210d72213414785f91f72412c183851509fe41123bec021071a03f413789bf13ae0efc18383bb121e274435e89c28ec303f414c802107da0af23abc0fd053200841f682bf057a004c1e6459b8b36375a35cc2210446087c303d0b31de63b8a200c0fd05320af408482bf002610022fcc3c900411006010821f04420f2418385bd11363bba0a5c08b28c1004e009814b057600840b2835d078a1c043c781051ad5004e3b380210576052c0b281d7063e05e40b7808b041a032400984008ba71b143658272802700540c5801b0bf2004c20d85d30975100630580250bf234dc20d84ba84e707bc4e241d7844a08841b082730e01052e15d81d7041a3a04ab0810f24d207ec0a5860b044a180411186c50ece1b2c200878b07161c041a7813f0e4a05ec0e4855f0aa6164c50c89f7078e277a200c0210c16089430382210f3a0d2c1b0813f077e07242db87648297052c010860b004a1ecc138835d078a1c04183878b09fe1ae41ae8021044a087c2fc801310b2158c0b991f1135e08a4ac983fa8677080c19d43e18a321002126c3e104991c460738d0c8e130e3469442cd841255b20a3c14705990ca615483288e034a0c01046e7807a26322a3c6450a8d1b4637088a084eb03bc13a43b98c3a0ee2367c4a324ad15ce25994928843026c98843f7802a) (q (ReplayFast.packedGroup 6 0x17e4742432784a601dc2458183064e02b21fec45507fa01dc0f88dad25ca144c6ce44558a5201da1fec183015a045403b896f100a214c30e825315fa36a49c1431582e201d2129c25300ea05e4744425380ee1024317850525ca3a1a127cabf1982136c55a41f783062a9405641e98ab2314a098c1831b5202b203bc45500ea01dc0b78d5a80ef115403b8ceb1ca101de0bc807583e201d403b84551b1901de0f8807503d205cc1298d4680eb07a408a8183015a093c03b8075026217441358c291b9504c60b9861d125604c402c81f7042f03dc24c921a8263357429485131ce64b94731407580ea07a403b817323d101de0f4807719fa1f0c0b98d5a80ef01d40f4824f08aa34ac2e485c5030602b42fc8e4501260ff40188217262e392407b83150ba224ac720805909e201dc09887be862b185c22c424f849e115467c424f849e07a40b98ce2849f14a42898d1325ca341a03ac1e900ea093a129c5131b3a4b9467a424f830602b45be8e4902e607de6b285131d0e4b942948e9280eb24a40c180ad16fa07c408a824f1a0239146ca861d03ee17442ef890f04d62cf46e580750ffe138ca2c424f830602b45be81f70ba2177c0f8825319ce3634019831509161854205884f10a21ef441291fd0f8215a426e84b90ca61f6c127456983e2339c69e8dd3049e360491684f381360a649b042538bbe07c408a86170ad2122c01e840b1b96213c13587db09e61ef48fe82530972108c6e9805514ae33ba2b4c6170bbe045467c845904d62cf43ff87c109ca194a0fbc1e9030602b425981f688b307c408a8cf91b1a243cac343158c2a177c24581f1246e243c42794350f7a09ac3ed8c7d049d07de30f874d0d920edc34841e983ee07a418a8e5108ab060c90e80ac862b3a2468581f11b420454204861d08b2107ca2d82652af2372c07b85bb1a7107ee3ff87c11b2507a60f88da11a160c542e885c91d12115474481f11b42342c18a85d1126e399c0c180ad03f607a408785691ca216ec25985c50b9249c42f78c988b7717142e484890916352a18ac1150b92177c487826b167a185c03a87ff01ea1f0432986b510d107de18a87c51a2607dc0f88ce7022a1c9c3a185d12b8e16ec2ef8dc3124e00f4671879519f107de0fb81e92b1a1e1a3e2c1f703d205eca3785071a0d1e560c1946b015916ee0f885d10fb6571a18ac5bb062a1e1e08a84678ab603fa18ac183015a171418a84668cc7116431e86628bd717d433145bb8b761d0c2f5862f99d618bc72e8d790a0a51bc750462f99d6147428394711ab517ae0c180ad28d6119a2ddc72703e204540fb878703d21e542e8874f0bbe1fec3ed85bb26b224522ddc0311b8515a625790348a5f00c41328ea683e324eca1b92d703e113c62e485c5030602b42fc8e45012612242b48e4887ff49340f8c1e9030602b40f885c5112d0bf631e845884772eac6f04115822a0bc499e4115847605cc08a892d05fa18ba193caa51b290bf608a892d05fa08ec1828c130f8614441ff42fd8a5e107c11d8327022a1e546bc80390b761f0c2e8890b05fa5614393817909e209ac96042fd822a060c05685bb0476321c7428b7d1a8614bc49681fb03d2114427885eb05f91f0e2e3874d089e15922ddc115064e4b7a297c23b064e04543e1852f1256304c18292df0b8e17242dd47c3822a24b4317cdad0a2a351a2ddcdb5088617c43e5452f822a35741828e7289e30454689830519c50ffe08a8e5d060a356a17ec2fd1ac908ee1ff823b030602b40fb81e9296205ea1ffc3ff09e205bc6b644f187fe04540b7892d0a0e35e21ffc3ff022a0c9c284891685fb045417e43ff822a3aac1828da085fb3a4c1828d98822b4b942dd811505fa0ffc6ce85131b190ffe317823a85fb045411d8183015a52c461682fd05e207dc0f4862d0e0e1b6c6c28ce102f5045608a852f0476060c05694b1185a0bf4178862d0e0e1b6c2788e14822b14bc4ab95c70ba21f142dd8039042e060c05692e50b8a17242fc8d6111f233e47268e45121e0ffc08a80930f7e01ea32ad27900f514be31388f905fa14bc70286db0f8514be11d8183015a30b44ab85d12b8e099c30b85df29624b9417e82f10e0618b466587270e0e195436d889f1c22385449987bd0a5d23e62dd823b185a4b9447c85131d2d23e62048ceb0b751f160c180ad0b8a08ec0e285bc8b7708ec0c180ad29620bf41788c1311f2354a11dc92f124a08ec17885bb29561f122ddc183015a36a42dd492f92ae249611d8183015a24bc4928dad1c7a0bfc6bc894d1d561414a358e5c929b05cc6bc4925847624946c483051aae52e4283892e80f700c402b826500f5249611d892f06020c0c2838924925f08ec1938d9d1d420c04717432789d24b94a37892c84770bf4193823b25ca2eac70f423b864e0bc4949893b05e208ec96f432792aa0c9c18182f1125e08ec711492f8b8a171c49d892f28da255419383030a2638ba497c2fd1c020c0c6a94919809e050a337c01f05110bf617882fd05ee0bd417989191af236b433792b0923357fc48ac183015a4b941938c13011e36740b98d1b1b4251cc2828d8c85fb0b2417881f703d224bc09782fd122a1f1471e8ce11bbe05ea48ac92f05f204bc1649437122a30b497289190a123672317c62f286524be164892f129a304c4ac96011229) (ReplayFast.packedGroup 6 0x271250dc6a7053203f41ef87b3107207c250cc1f10592278c1304a17868a07c250ac5250f7d28463df852925c128361fd92c70f7e0be47f64a0b8cf228263ae860e926f2d7c38f860e8e6b311c49b8735214d281e48a80fe940b10b43254a0389b632423bcc207119a1de474649ff809250ba4fec5951d5d21fe2d5887e93f3169c63649f78966170a172c2e507161d8c27c49f587be190493a49d38bf6274a27ac75b09e927ce28985291f6127c627889ef824a4b124f6cf4b1eae14447a749eb86ea06c41e449e98a52149c8c049e78a3e148428d918893cb190421e49e38e421c7430749e1853203f41ef827f06ea277e35c818293b71d6c0c7858e93b30a2430182ee93ab432c4ea49d78d0607c24eac4e11579274e301872493a31cdc39f81f0939f1c940f849cd8cfa183a4e5c31523b127261ba80a32949271e39e874b03e127161ef86b910d1270e2a087249383082c0e349bf806e260a4cacf9d1e9226547c749bd816a02cc52849bb815e2c7a4dbc13b0efd26d685c8511217926ce85c89b19fa214a486249a9935242ba4d7c6210d2926ae04d859f050526a67ee90f721d618dc4ca49a7813203324d2c6471c61268e878848f21dd1246893849122512686130883b02aa060a4cfcb7107622e9a4cec1ed03ca072a4c2c99d130a2c7a4cec3ab07522cba4cdc1bd0366060a4ccc5630e49265e92185b8932b00ec4c14993a7fa0ea41d58ae293231ad46c9498f956a1bbc55b498d841647da248d12709210c16182914889234514248913c931700fc99089898d7217ba4c3c04b096203424c2c3b5191d260e30a9408930305d40b2850292ff05d44bec1650305085630a821515f925eea56926505b654ba212c0570c6e10924bccf931f2212e47ca49778a0603424bac83b030525ce0858103030525c6954947692df07b40f9812c92d725ac53d496d8eb616224b5c4db180925a63c8858e817700d405d41e983d203fa485c70f12150c161828ffa92cb0c148aa4961862a0baa432c0190036005c32c886492bf1614139495b8b0e121a4acca6709b62e724abca9309b631ca4aad52d153125363ad858e928f1d6c098493f87b6100c0f8493b97c62b9ca708bd6926f311c18282f9224124ce62b84d918a124be6058559180d24b62d78599165124ae0c88929831a00a2493c0a509092496193952e922f49d441549158e4e53fc2ad85a7237d243ea948b6a9217090490a48f9827a04dc473c77f021d237e106817b11920714ab048d987ba05440c148a9a4ba0e1244bceb12aad21d678e80f7229121a610880e50305208e72588df1f79207e5d18a672c5633ea20bd287082e05ea40ec3f705651fee15283ce80d301a403281828fb70ffc3e5c1ab03051f16248893e8f8738ec17d8dfe8f7f1efc3e1902d0a4640323e1c50b0a1a40523dfd565206d1e7605181828f2b083c0c483bd038d1e1e30f88368e93189c6a682190daa1b5c36f868e8e331c8c0ae881d183600a43bf81910305000e00188e68c83000c32046fd80061bf2379c0030de51b7e00188748d5f000cb05463980062f32317c00318c118860018c808bf3000c688439980060e622f7c0031ad517b60018d728bbf000c45445d180062c122e4c0030d5d046600181188b8f000cab945c5800658122ddc0031bd115a6001881e8a07000c90b44f18006581a238c0032c0511be00195e288b3000c99f445580065712225c0030e310ffe00191ec82bf000c0af43fd800637d2193c0031cc10c5600186de85b7000c9c741258006049216bc0031df1017e001805e8593000c96542538006488a11dc0030e910806001924483fb000c90741f78006483208dc003023507c6001879c8307000c0fe417184020e4c9fd93008263000cb039482822b156ca5440ad973a2e6c5b28b870b2e2e82047c4cf18cd01de00188e7087901d69cb891280870f3c9b540038086000a003c5e508e1000e003807500064ec46a340078006001c047807704a6126401b81150c3a02b42058855100e30ac14786391a9d02b60c180ad28de01dc30e8253000e126401b8115062a102c42a880718560a4ca588e330a0a38ba003c00300ee01d40988d172936001a021c16f00e9001e0b88d38800708ec22a8183015a000c55282c8800711540fb800300ee01d40218ea11756387c003884f251a4ae46d640078226094c22a85c900ea000c71f8e73097204543de882323fa529c0038ddd05b60b5a021c45503ee172403a80031c7e094c9728e630972010c42787bd23fa001c0f883271c21001e2f685e7000d010e001862125ca11540fb8077025e01d49468d9d00863a741ff43278226172403a80031c7e398c12981150f7a208ca5382d71b9a0b6e198933283ef094c03b848b03ee0b2622c92e51cf107c68fe87bd0b9201d40018e3f04a6060c05685c70b8a0b24a368e630bf2236416d94a703e258746e642db84a6171c2e288d91ba6140c25c8946800f11c400384228477144c03b41f1847637c2001c183015a2a9403a81f127620b6c129807700761744001846f109e1ef42048075064e529c6c8844b19d6368216dc5d107fa099c16d41f18ba20ff40f88d9504ce0c9e16d85d0800701dc2e883fd04a6102403a85c90912126424581f71a5e0c9c001841f021237bc92f432780ea099c9d8832688b3060c05685c50b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159446f4313857602e4189857b02a20f74a44821105722c8c5148b288af70c4c0a883dd04220ae436f8ab5069e0d0493e431399da52243b3821101721b242bd89cf06261e445a0862908b63404a9d87f50a6e161c3b18de5116a0f22189c6c901721d9ca448ced0af6273c10883131a3a2db46f2928f084e1c942e94313815607bca2983131aea092a5b6cd750d9634424e7c2110d8a49a4087927f0d96038ca9d8629146a2d042af89ce8af733b4a44821101722db405584690af6039c3fa928f0d4a437c29b86cb0496327c2c391f71461327e10881f11a3a1c942a0817a8af72db4a448ce70f021e343c88b4108420ae4313825d193e06c42bd4c9f820652243b3821100ee25cc8fb88b501721b24234810304220e3464f8d0518d604c400e4ce796da33b4a44821101721b2469389c90362174ca978725134a339a693cb6d08d202ac6938d29a8a60c4c1254d2796da33b4a4489731a3b054c39286de96db33b4a448767042202e436292692ac23a0493f82b90d9601dc12e8ab5271634743c5867916da32f6108810f01c63a04ab086091456014c1b083090efe4e4c65e812c96db02e43648211071a0f341e49243063a16fc0bd855316da01d47774d1da4d207c43928211021e3a04ab0836115260c74b2680530a7a28243bf4d1b869e0f3268bce251d89344e87e828f212d2b5e56b85a90b4a2b6a56bd4a9172e2b5c3d492669a23116c1088b5d1a0300341428002993f55ec5b6d28f1736562c6334b5d88b61904a9d4a3394660f22591d265001a0a1403447efa5c64d8400b84408b2f11c437f457b86f20f22142d49f1d01075e5b98b6d16ea2d742cb8b7881730aec0868105010e02e40a888d918fa0d3c0eb40b981162c7404580872bba022c05c82850aca3442142c2bb026b021c63e8111820a04344be40b9850a0aec0438c7d091202040828109021a0ae436480f502a647dc55a83db2886523c11583c905e2066409f88e30496129c01b8d010052044420588550fde1f8409a80b90126357a142c76701164a1c04380810212043436586c505760a1433d94890d2a17d4591947d0e4a4a3c9b9924307920f1409f88e30af605e468886de9647022c94382850576021c63e8081020a0424086815323ee0f6ca2183c9027e238c0bc879728ea15323eecb9b164630ca142c7f5057202040458087020a042408686cb0d8a0aec14287d1291231f4680818300521e5ca21822b0272092c3ee8179294202dc64dcc9b0ab2327a688ccb1016d34362e2960d0c1d0a16a29867d147a07c4a4486950bea0a12685c71f0c9534263078d078e3e2812681c8111ebd3406054883b03220f2267ec24101bd33ee2de866c99f30f6c0c149b399de33dc13489b299ef44c48ad8529200533be78e8cef1e1d33d679b8f1d1e1e47d4677c5291da533ae02383fe862706fc18983cc99cf054c6828c6b02f6154c2af85bd19cb3384671ceef125b24b42d48b2e99c32b649828b9099b701ac0a9844099b31fd42204cd58c2e1092665ce8124d2332c0874ccfaa0a48f251ad56106c208440bd8a35021d332e001930f0bf61102664c287014647da65cc03d1971331e01e8637197133060b282da9973099c4c14ca598e62e745b28b91051a037a64bc61718e1324e4c28189175531c60188c7098e72e745b28b9118e62e9a212c269084932461088a2c991341047744c87891e139a51ac139009e1dfa189c31314693216111808102ca060c2ef80a3125132061338f5a98fb02043c78c7792560f2210bc0590c2a085a63ac3c5079a05942f74c73958649b41f44c7184d61dca252c4a52069218e30e8265298d139e25c84e710c6374a637c0250ab6253a636c0c701821ae2608c675182131ae1e683c90612291a608c095097247e4a534b23848231c258ec02512812c666088b1d16320e7c5914c698d0a07c2633d3d1172131961b78b9098c34b6c6244c5d96e22e445ce8b65074633525cfc555173d311e9e88b9298630c2c3694c2d887210ec615c5f1292105761ee815d0e46060c1c081f08b0b07ac2a8858509fd02b60c580ac956f2e445cd8ad90b5a0f42142cab7050a177c30181530e4930a61c08272984309540144b1d87220eac58e4c138c6231dc1cf8c9298230ea41da839d18f12f36037883a97572eac647839f18e92eae1d5839118fd2df6a7e83ab2a012dae2388315065d2d7e1d183af07622c8a5a0c6790d2921fe6428c8f190631d443f8c88966b19ec9014b29869e0f12588c05307ed2c1602795dc9597028ca4e4a93879a2a4c1e4490181460a2216ac94f1202254c4a487a904060b52562c7a70e652afe2388704957b279c81b4ab786ea47dc3924859808e21624a3c94703e12826184831d0259277e1ed81f10403080450441f58f2e07d42a741078eba0e2a080c101020e00fc3c780bf13bd2ad69b089c928a603840c14aa590721d3a549c309071529b63138a578c421a3a51ec6851479291e3b194ca948b18843b24a43a6c219f4a8286fc948311c479f4a3f8006110251ec377050928ee27892c4947305dc0b981c8946b0e2c1e4447788ee480a519c8e10ec928c6001843e945f007c0794a2d80d2096a515c20d039128a63c583730695289e3879516944b278c0f84a238abe5932510c3df03e21c8c4fa4a1daaf62e446848ba6938b0a6407e81b1018a) (ReplayFast.packedGroup 6 0xaec01083470dbe188434a86270172254c1a586d3065e1104023961702a9254e081810b07ba0aec01082dd13ba254a1a3cef719da52241ee80210f160d1c1a08973070a216458c8c13065e06ccb128eef092e123483e90c704ca3c7a5bec10302160ae4415948907ba1b2c36282bb00421cf44e3855d0c421a5405c84410fea585c29b8b29248627760628b189347052c364845b08c2522416ac2110abe0b524cfcef72b3e42cc1488e249157174419745b198de4e2c15c948904ba31bc0a586c900260aec010899f020622ac4d18ef7174a2e9c5c88b9b0f3e0f94421889d0b61268e1088985175622d416d48ab8572522412e8c6f02961b2400982bb06ba533477b8ba717222e6c2d58209277622ac3aa8ba111ee2e1a4cfc2110572522412e8c6f02961b2400982bb24d23a04940810f00ee03849b08dcf107e1f743b3899f06c225e44ee898492f33bdc4d189791739267e0a592810d920ae400982bb06ba2df462e899f2b160a3c7ca4b7d9dee2df40a24cbd974e0eac5c84c9f865e321627e84ba86271cdc1894c6f829631bc93486c9015635d4989824a98fb55840bd4c6f99da52240a586cb0d92004c15d802118de18a434a862118fa1c946ba855f146931f610887170ac6117c6ba82d498df33b4a44821102961b2c36286c900260aec37d846108b64c4c1b081670abe0b5464f89730cf21a54313832f16db0dfc09382ee817301ac492952f05b602e2408c389031a25841c2449da1ea3e6c147907684630bc419784fd07f63cf477b414b96da12740828109021a1b2c36282b900260aeca44882f271a052c46c8231020a0434009808b010e042415c8179190a32c4591414ba912022c40882b9271a004c15d8109093a20bc9438087020a0434010814a9023004c15d8109093a20bc0438081020a0434010881096db52240458013004204340828081010e0aec084849d105e204415c938d06ae4a1c0a5c165190a060c3e6883f0b82052a408c67b102225f20c9c19303221d92594c3dd02aa00a40c1812706952c8e8298b231f060a347b24b2385220a4c82a4a3f947e268c7ca8f93091a3e6a4d1c28f13452c7613395b8947f3d6c839849b20ed254e365833f06820b740c186210dbe063c3b249498c4e165a417c3db28a62c6440dcd871a4a0a3c6f14811831e249a3b3c8111a063d72380c48b1f4d1276084810d00260c1e0108081010e05bc121414b992612743ee4025865e4e4c1774013857600940a5835d071a0f341e2870100260c1c3a88953127a2524104882e8297052c01286c90d161a2441c82110f660ae41ae8357079a0f1406483db031228b440d8dc52ac21b143b3832713be2a9432585610ac610ea40dc35d107208440bc816510362a9455a92a4939f10a4947493597321e8c976491381923a0451548e1863a12b425988790e22116c93495611d020f244e3832711c24a6c2204879877e1e4692185bc8ecf0c7c3a4414b804a1d9c0a5835d28860f340d888b512e5085e05581ef0f2234a20a5c025042e18a40a5876719da1a845a0821124d2558408780e3138e226a10bc025042233b4a4487670f661b2407a82b90df621e436292692ac23a04940810f16462ad403b80e300fa226c1ae873d042e0f144cb8a38913708440bd8609287121e60128767010e31f4108810506ba0594a2181828df7022c2bdc56308c10c4e31086fa842f0f3417885c30e8a31aca1c84f907f60c4c10b43fb90f25674aca4313828a3bbc24d84972b610b56740926924fe28fa10bcc6b0b86244c50890ce8173062c94c40559d2214a46b1402585760c4c01280550192346a02ac02502a20c4c10880b90d923a0408782b90d96038c02a8d1b069e15ec1e28a29044220ac304845b095a28aa02ac313042202e408780e30d960ae474086c5004a05441ee868b0d920e344e78d1b069e165c1e28a2906e60884415860902f628ac2a98593095a32ec02a8c61045238b46a283fb0352394c10b8f6a80ab4b6c5c8402586261a2c10880b90d920e3407a82d5004a02ac25584b10192030406384b30fea116c23083cd0792478c2af82f107b64dac58e8b2903da0de42e386c50d96165c5ae8055063a007443cd595258e55dcaea446f8b52169c571402581720c4c36482d50d1208449348e81021e0ae436580e3145a11bc2bd85d3095a28ac304813f10f2009449a8c6f29f6254a2e9c211021e038c93f953b0bfa180465e457b8422043c071927f1d0249a45ae84ad1456182409f870088df0ae43448211021e541407086cb24fe3a04ab086c50d160e341e683c915261e2c3b195e50b7a12d423784432afd11be22f864b0aa6277c43c889b25b50b56189868b0d1202e41c6857b015612ac06480c1018e12cc3fa83c907b64dac58e8b6d03da0de42e9818d05721b1436582d5126e00a4237806f0c8e09725b6c0c916530f241ed8972963b1ae416ac02505a915ee1898689042202e436492692ac23a0408782b92a0a28b42bd84ad160a28ac0bd8c6b0aa633922bdc0b90626273c3c58211021e0384365927f0d8a1a242bd85fd0c0232f41e4924319f515ee4e7878b0422043c07180e10d9649fc740956124d21b14345868900ee2c74307875b13be171433683c90c1215ea4e7c6890d961b143458b1d24d207c415c8211021e54140718e81126e2a4c3048a2b0af7)) (q (ReplayFast.packedGroup 6 0x5334106942705b605044db414b80260aec1188015004226143fb94cc802b08c400e868b0d920ae400986b501ea005425184ad02963a04a0b815502d24d820aad5bb093a55f44cf882b105e09ac49a414b803a0054118868b0835005610882b900261b2400a801d029612d41e782311d02505c24e957d133e20ac94782dd0d161a24010810f145a03844f1866d0dbe160468a815506ae56120aacb2306ae32c20a5c0130d92005474082dd04620074345868909121b2c36282b90576008435a80f50b26129c388814b02aa07749b093bd2a0a005c087825b041a278c3c841dd869256ec4178615126a31c44a9415581ea3bdc23c826d18e5052e010882b1dee2e445b28b9d174e1e9434f81dd170e0b5c47e86410ea208249dd401580260b7400e868909121b2c36482b90d6a04340828015251e0da425a83cf093a052c9c694230592021c0aa414b869256ec41f863719723d6c4df814b02f22c8a1b4c01d094e004c3648015020a043416e868909121b2c36282b900421ad407a836908f201849c6942305920d0c20c818286d34d849de8cc90146007c16b815f258a27041b44479869256ec41f8cc7105d005615c8063021a0074009884d096a0f3c24e8041092a004c00e84b5020a0b7401084790029010601081cd039e010441d484d802600743448231021a0414362871100c60b7436589e5282a00844268419810e1062426d1f725d508c600e86c90572004c15d82310962032425993630212116c415884d13262c647778eb10929213607a8013003a122411884b10966042415c86c908b620ac2bd8ef70206042c06380c109561a2c34480210afe1b4442689e316521b7c218875a909b004c15d82b90d921b14365801d0d1608c425584b1019212cc084810b020621324adc42d085e276a455c18f0b15213607a848908b620ac2bd8461092a19ac36886fb02ce4c4c2cb836118b222aa368c1ef12d115ee860912f20ee218c78c4231803a1a2436482b900260aec01086b501ea08c425184ad010615ec415808b0da24d84a82821110991b4636895bb105e24d464b89539f220a3c87649359d8222a61478f00905f41347ad907320de321c83846d196323ac424a85b10bff3d9c14890568b630a4c1468f848af7004c15d801d004208c42568083105e128c34586890d961b1436482b90af6278c36f808b1d025584368834b0c9628142d88443133e2c8c1ab8bba8af7008425680830946022c2bd899316323bbc9b584958b2a12522bdc4a3095a0084041808b1d021b442fe8ef70af6192c685878b29ba0844087930f0bfd15ee2fe84430af61bfc40dc35d1a991b46010860f129a0b5c9de8b19133e17fe24e857f8b2a169c5e0457b80422a9451a4231803a1a2c34484890d961b1436482b900260aec01086b5011649a4ab0846108b6154c415823113c60d2c36f831511fa18cc50285b1133e15fc04189930af515fe00986c9057216c44cf8021003a49a436286cb062a23f474082bb0afe264ca1386d1295e3cf22d8c37d277915fe319875109121ad477b857f25360df42bdc3492b76260c4df80331c350d267c7906d051e43aa118c2b90d92022c22d882b003a1a2c3628013057603d42d884b5079e0d242fe8645140a15ec37f931304620d822d8c2b90d92022c22d882b003a1b2c362801305760d243228a05086217fc40d85b11325206e388882b133e4ef46659243284917fe36586c90116116c93483490c821d4421882b9105611842a9801d00260aec77b857f0b7a16c674080210b431824a13457f8b2616dcad192db12690d26364808b08b60b5423041558bfa00841e78155032611e40c1929b06920e0a0aac15512b6060a20cc5fd032615fc014818d25350d1e5af8b0707562c4a16ed4531035052e41f8b1d0b9641ca00ec01d1aea052a0ebc0210bfe072a0a5c01d2716004c00e814b1d020a5431482bb0d2a075c33e867907122c6214ac021041a020ca3581c683af007431486950cfa52240a586c90572004c0eb899f1b8e49920ebc01d0c521a54009867d02963a0433c83890cf6522415c82bb00420a544a68a3f03ad0a56a3594270b85075e5b38b9317124dd45d6401d803a16c40a586c90572004c15d81d701564d8c1a382dd1dee2e9c5c88b6517361e941f28843102e227414a826f170e3ac42d08ba085bb324ca668bab05ba167a1a3c103021633b4a4483dd0d960ae41a294ad24ca25ec36f862112e630dca9741d7803a52242d8814b0d920ae400982bb1d02084446c834f25020384071953f26c2373c932899f299a2e6c4bc87668173320c65094e11649007615c814b0d92116c41584610aa633b42d886cb0d8a004c15d802113464d8c0858103003a02e446c93130abe0d3c6b781191a9a1e2c1a088a9068e264c38485ff031610ac0eb434782fa02ac0108ad70bfe062c0c2842b0a0228340eb40b9803a268c081810b0572052c364845b10561184a4485b107ba1b2c3628013004203d439e89c706a215743a286210d2a02e422087f52c2e14dc20c85811652490c00880470b7628341fd401d9346040c08582b926c6052c364845b1056118467685b10d961b1400982bb1dee2df41a38f3f11b24c4c2af81190f160d044548b1903160614280801c868f1b2415c882b029605140098ef70206042c9b18ced291216c41ee86cb0d8a) (q (ReplayFast.packedGroup 6 0x2d0c11f882b266a4a3c5a84055907631da026c5a915d9010e11f825d005700141644015802a154c15d802b079a0d3c1ae83c90572004c026859327ba010c6354015842200aca1c82bb002623c41e483db026a05ecab08c6d042200aca1c82bb002623c41e483db026a05ecab08015079a0d74a0c82b9069e24bc1e485c3009a02dc03a94f918d64dac23d885e8057005400982bb00aa00ac2a9817902e6037c489402b80260ae400a8055042223c401581050f1e04c446c80051f022d3206fc593021502de1b78bf480ab02dc02a817302ce084415d811301be0f141b083db03121c8c4b981c90b721d8c36f40df80aa05cc0b381790aa6005418d834f01be49a405593b30495037e10880df26fe06d60d8897281bf084415d82b9002607140da9281145a1b2406f4113816e015400a8564816f01540b381790aa6084400a82bb0572004c3a6835706ba0f141ed81891bca28b499e80de80ab005400988f1022602dc02a821684370b6c1e2405582a6084400988f1057604240828081010e05bc0988c7511c61e5c18f854d0422004c20b85b9045615d43fa94f900a902de00a801311e224bc05b8131042f084410b8d0511f1085e108817b11be22d47f84131842204143c7897c8227004c47882bb06ba0f141ed8189022604c4108815328320c9c304413185760d741e2811304220f6c1ab82b9031228b400988f101820054a1b948914624a3c06f88eb181a2fd45f88c06822708440828cc0821752a45fa40dfa9f20514ab440c18f661b1c39d893e809b52a45f38bff180254cc575402b819249a40648e812ac20c9c44d40158116005400988f105760ae401584b1095a103c74095610422043c55a80e30efe226c2af8a39079a0f2418482e5141100ae00a86290d92022c15d948919da2d0434a8e170cf61fd41088ab1003a157c6ba88571d02004454995030b7228aa00ec45f19b605ea00ac2bb05721b24365801528860f341e2820d0312022c230845b1056000c2b1836102ce37945148b5c802b50dc36586c50d92004c47882bb057203d4178831d063e022c230845b105600743458015085610c447e804d042e22bc06484b309e225b4015404d88620b5200ac2bb0d92118422d82b90d8a1b2c2af9437002623c400a8645009a042c0819363042e032406080c718d61b7c1e480290d7204c41bc8a08809b1b2422d8645139e17f415d86c50d960ae4415804d0d121184184831d286e3a04ab09269280e1b7c51e8a330bda174c635887901c219b2026c461063e0c74178943701ea157439e88e112260f241ed9243138e365c015c4951dde0fea00ec6c90116116c2309437057652242af8015001a01ac14282d5042e249200ac6c908b61184a1b86c5002623c415d82b90fde11043fa82d50216085cb0b853718d6062c06286b91bc9004e00993b125ae3a04961800f05724d8415d862b046e013400a838d284e044a00ac01500264b0c00682b904b618ac1a78236802b004c315821f01be1a2400e860f0056005400992d7276249a4ab086cb2586003436285c5250210f200ec0130c5608dc19186c927623cdc00e92c3009a4b5c7409427002a558415d86c5042205ec2a98cf70056342c29d8ce1043633d2015c013258601349d8802b25ae5584108817b002a159210dc2dd04d242f42898fd081bf004c3158237069e00ac06f86cb00264b5c9d892690c561a54310867b19da522411b83231e6e0074961804d1d02509c00a82b90e4a14f42e1849110c1037e00992c30c5608dc1918f37003a01345f2402b81be1a2424486c900264ec479b801d25ae49a4365862b046e4b0c026802b0d8a087c35a80f5064633dc552821b09e20b5c31b8fd684371b24009862b0d96087c06f8689046e0c8c552801d2586003c15c936127624b5c740830b070649a441c86df09123cdc00a804d00561b1435a80f511fa1d9431984bd26a20b5c29d8c2c81bf004c00e862b046e1a541a8867b0fea1b2400993b11e6e4b0c02692d71d02509c00a82bb057218ac11b8323043632646198c830fba037a10dc9b32b162ada0a5c6130849005600992c3009a4b5c9d88e81002a0e34a1382b9001e4d8415d862b046e044e58c830b0705005600992c3009a4b5c9d8801d05723cdc364845b1056118400793610c5600ac35a80f5002a12240a585fd0c66158c11889a9132a0d248988f1b2006430c1fc80572aaa50d43e786190436456c0898317221d0d264c18f0f2172109430986ff226508c600992c3009a18ac11b86c91e6e0074118913120060c8c294915a8463004c9618f3727620ae4364845b10560074008862b046e052c2fe842d064633d4962826904610b76787826921710b5e3a28cef19ee08c413484251306184c8994231936a43120a5c0131e6e4ec4364845b08c24b5c16a40158572004c79b93b10d92116c415862b046e4b0c00694890d2a005433d8c3119b10076a1b8012802b004c79b93b10d92116c23092d724d21b2c961800d0c56522467686950cf618843fa8aff1385004e00982bb0d6a03d415c86c9003a12241188015095612c406484b326c604243fa8985029608fc415815502d207741358ca483bb4134839906f09ce41c20b4d13921ee451c273914082ab3c4478a8f1309ce3c020a5cef72afa15ea00ac23100260aec00a814b1d02558401089851756) (ReplayFast.packedGroup 6 0x12be350864a88f3145c23c44a5894a279c5e544a5a3024614293900e8923027c37e44798a3a2af2219c30105ee419a215c0210efa270220cc50f142a45fa20bc6e529aa492a201c12703050feeabe935517210b7e16f838487f300843bf43958db60e1a1c9cb7115b2494c5c8436982a643443cb8d0c869339b47ff907505f2442a151d15320ea3c5c151913486771e94b1f43178f3e1bc4396430789e225b215cc5ab05710b569708a1125fe1efa15dc5a505750b465848c49075a316a164c12507310aee2d385a916750ae63d192e72a150a561d38b5a850b24dc0f8424d81be24ea11bcbe305922f5a0a0cbed1afd037e06f814084630e8419d422b84ba30ac12d41698d4e190a0a4c2210f16278c129411386e60ba203fc06924c9005e0c58168802b15dc2dc401380260aec00b8b4b002a2d6c108838d11e20e9c1d68395168a2b445a4813f07b60624464822a802f004c15d8015002e052403f8bd7071a23c46008bed07660f6c575818906c208440a888d9064e25cc08285a080ff004c00b82bb18020aec009801702922ffc3d4807f002a0e3447882b9046e0a540898aeb0c9a080c92a888b11760d3c1184237979e2fd45ff87a90abe2fe4377834f17fe1c345f3872f048222e2089c2bb0026005c03f811317e908c65ff948117cd044e15c808b0225052600982bb002e01fc1ae8bd70f6600541c688f105722fb40a486c7080624fc225871704622fe20a4c2bb0026005c00a838d00fe0d745eb8bed057205242b08bf906ae08c65e78be711ee54845fd883310fa0b420a4c015071a004c00b82bb00fe0d745eb8c0107662bac1428bed03120f6c15c821106ae28b411881dc80ff0aec009801700fe156c5ff407f8aa60aec009801706ba2f5c5fa801305760054330807f02832bac1d98c00802f1b2400b411388c2117c79b882b03b9020e2ad8c0a802f05040418013002d020e00a82bb0572004c0a48211002a0e3400988f10bee04fc0418112845725cc9c94113871a52a42c9822b1402044c3184141846e0054009824d01be043416a8553002a0e3400988f105760ae4045846108be3cdc41581450b960d3c7778a35009612bc91880d50b821fd404d81411d620b5e1c98e46849b154c00a838d002623c414a824d00ff022c03f8460852b08442fb813f119205ea11bc6c9002a004c11b829485ab2f8c164c3ad15cd005e104801682930e340a48be32952541c5f685930cd6248a14ac35d04990a161088109060d093660683a717b108de00a838d0572022c37d856308be3cdc1ab882b03ba05141ae807f049a172c47b85bd1ddd01fe0458015071a01fa115c5ab1819050657884d515dd020e00a838d002623c404140178f624924424888f002d020ea54859301060324a83413b8276050401442178f561e9461341ddab5215b486d82652149075e259948882d307bc13981891489044ea0b80c91d01043660683ad15d9042e31484a30d29037e1d383a515f501fe6ba8e810529005e97494e315f50056364801700262d3400b801305762d2c0868b5902aa210493580df1092223c42288bb10f61eac108807f002a03d408995810b2605a479b810b02e6059c221954703ae2424568416988b6118420f855f16a636f428685308227156c5ac410d86ba004c00b8b4d002e004c15d8b4b2696210493580df042201fc00a88f101ea1bec2b18f3708be042c2aa8b530ed2506421781210c122462085cf1722a642fc46b907480ff004c00b808b1699005e3648113002e0aec15c801300fe08fc415928f021501fe03f80151dee3cdc086933c82271b2408941558f560f92098c55b0aaa307a089c07f002e005415c86b50226154c098928f08b63cdc77b88cf042205cc0aa834f067a35d479b801505760ae40098e81038e01a493285f10bfa1c14411893a82ab3cdc4678ef701ea324412d825d1d02026400685f10bf6226442b8287091205540b4826b03b904c615c801500fe044c41584431dee043411a82370be20b52086cef723ea0c8c67b8cf505ba09a44d8407f8d9205e403f410b98162fd45e88c050f564cd493683e480ff01fc947801700260aec15c808b0262475c497810b0b4e303203fc17900c60ae4415810d002e005400988f1057601fc1b092770116021c1ee8f890e3224ba03fd3b101160ae44158105021a005c00a801311e2233c7c4892f02ca05bc8fb87cd00fe50542fe8645254e039e09284fe80ff1fd421980a50f76049c094832f254e1b54b124017802a0aec15c801306ba0d5c00b874d0ac615840bc822b10563bdc11a92811859005e1ab835d002a004c47882bb0572085c11882850d8e1984073822b047619643308211002e10e421e953f00ee506403f810e81cf001467982651b0d01fe0d58864802f1d0c33080f50fea4a0425280171b0e01fc66f87c2802f4a04b0b87f50cc2039c32c865d06ba084411d80171b8a031c1ff88ee850b005415d82b90026044c77b882b045508c6108823523ea31f210bc35706ba059493b86c90572022c0828211002a004c47882bb119e1f340c1821704574a3c098421781161ecc6568cc503e21d3c31086d70eca064c09ac18d0f7504c65fa8bd117d233f4602407f800a361c67985d70455005e3ad868300fe121492c86e1002e558455c843e8227118422f8f3710563bda06fc0130572)))) (q (q (ReplayFast.packedGroup 6 0x142e291850b21412fe677882f71dc90e8662f8b0b0742310a359cbf905d30ba435986ae97f30e2440881ed0d662a2a46bc8d72a9d10ce21990ab05e6448a5fbcbf705ee366a5fbd12105e6429a3cbc78b0f261e5c14249278cf6249a093c12705d52fce9c491e3142926a62869178912f225ca324305860a26a484d83031f8518be99991e308ad06f611f8005037a06cc034862e836f06dc4bb462f837a06cc3174685873a0ed463f466fab6e4bf4815851120250df6342837d0cde17425f8c011003e34fc11c482985b220a407f49f387ee0af24f6c9ed13e63e847d243fbab4a0fea0ecc1d92bf92fa60f6838297cf0eb49aa48f5840e23d24ddd35513752a365468b4c94272e445d38a67169a284c5ce4bd782a617125e8d4650ec6555a01dc03b00663b4a037c6b900dd2f3e148947697032e445d28b81174e289c56c4bcb87b628ec3af479d813e1e725e0c011290d2e4e06580c30d71058e0b18b898a062a3a5beca47079e1d7a23fc47f25552dd60088a3a937b15045064985997a2d32086c985021911fe4de847e8bf314f42fc4b6d87b21d2214acac7168a0a545a549bb93762a625b3ccab09b62ab25afd6430b71298e52584db15e10e9657683a117dd056e0ad83a4878f299453983c714c52d765248a730462298a59fc4e1169d0e96077955085a30e941684b29a87e31a46e44b1d8142060a589c42d14160a12560cb4515822dfa583c4f10c892b5e26d9568958f2b1c5cc83a316fd2b3e57580b114f1277e32589de94fb303c26d8a7c958f0ec41d58b6e93ff27fc024881c85731d5415c4ac1876a2b4a55ed51f26992ade42b801107312ad627884f8934745548968511229514c64d185309567136c2ad855519992a762ad8555158d2a6e1768708951b299c0578ad880ff00ac03f4a8b82460baa52fc2bf1291243e5bf890f14bd2966ad28c66916b054c8eb960d04c106fe0df80211169291698d8460947f4c344fa86aa947b0b240c14a39a7121c6251ad22d2852202c0598bf2942b1ac450a4a33973628ae2708a66944b03dc5334a1581e20aca508c2a512620d3415e4931854a24c2506c1f10c821c92502c2a70305280e15e82c701ca0aca17ec2fd25a5198e331866893d3048c177455d8aba4c3206bd5f301ae37424f3c2b7105527960d883cc93bb1eec6a649db855254f2332c0131511152e90c91e30a92152c323908a857f0f6415f463d8c7a1992404c80911d1275e3d982c6939f048c17649c589ca29c24e1cf5903363ee24dfc385070e09fc49443a5874a323c1d98b1e857f0f7c15ec2bf057911e623c84a4936f4ad426749b5831252923ddc6030f750e961d383a5165d26ce1d68e20871f507c1c78c5a936332047b742f9a2120be47fd49a98602556a182c30520e5268e27084d515392656ac9958e92fb25f48de8509207125f628385212055245e48b84d909ca2b024bdc377078925e61bb83c892d3004c0ac495f9e92123c7fc49539faa408c1338fc2927f099c8ab42bf80260afa411c823060224de17991129047422417b905e8ecf1474283912a8d7b048c35e47098e12208a380c4990e01139e27389370ecd24ee00b81c6926f41fcad88267091e45b249acda3099d1b0e361954a925f5294159492589b62fda0f1c1eb03c5246693a86aa8f13133c986474fa35e31920ddc7970f121d3a0d8c1bb0362060a122c2451055245e56784db19a5100e26a8c188247048c20147bf8c8a1a8c3254419970233fc5d242d585aa1efc293841892274f445b74909969a302c3278c0891fb0dbc62442c992be0b22093c127024633e417448fb81fe2dc43278c56913719fc242444d889a4e2237ed4b711361bf247cc6b308e119fe33f89d68d0719fc34189c691e3432c55984db197d238627084df14dd237e54684e509b22a2a46bc2f70602418a434d17510d2467a467cb7509b22dea464c3b50752313245cd3671a191fde3fb83ce8b5b16b4597489ba96e397c29291c2821b04345fa487d87ba289243cd1451f56066c810486989263eb2432cfb3033640ba426d173204214a48d9483389ce3dcc24990d2905f4b1425d426388aa098a404c5fb0be619923fbd38924151fd68c190310a5247023f7c5a90b4e2cba053c021014e1f0c95a47818f161e043a745eb8bfa17aa3e4c50b236d1f0e2e9802883cf079c0e343138e7e0c4a3ddc5f50d1d1e465688b5b04622d223a1d62509691cee59f84db14b11c66a678c3509ca533a354c6a909a1016e02d8d8e8e232ebc2728a688e0b16042bb84b48dfb462c29391868df72cdc3278b388de345547ff852722a111ce45b87c908e5135e5738be307422f520f1c1e3038d119626b84648b3b0ecc47d41d98b3a0762124c4d9049109c63d18270848700841214569841615a206fcb5f01bd05263c18148821719ec08546e58a4227a236ac0bf13891b3600995148d8f192448b46b78042232216fc75d05bd044e37181128cdb012c830466b8406495232fc6db1a4519761ef88688c8b191447e465989ba4d4a2a3c6e316d901ae03585468c8b004c3b0402b847e00aa318c64703e1184600982bc8c1307fc30845f780661b322ebc7a70d6d174e0c695f88b831e9c99645a18752197a2bcc1290af115ee10595de88ab19dc22a456d84d220222aec4cf105514c65018a9a89cf4324863848f1ee1) (q (ReplayFast.packedGroup 6 0x2d6c5a3836b16b11c0638088688bb317645ae47c98f9203fa539c4430999299660891448c630974321929b0c61298619082d4841329845328a7314e21c3c1048e8c9523184c32945778aee2832543ca4d150e538454848d782e6235c0e74ad38b4a169c62f4acd9da6400c1358fbc927f430449f90768a2b45548a585151ffd259657e849912c91c063808c5892df0acc4b7881c8e7716cc39d4801a0063ef47ee8ed31e92185c40047a18faa3542096c83b025917163d085c488f3154c23c42e589fa0b921d1c3a317d91a061de93d885631a0415849cd8446273250fc7610026287a4a5c7610026252a4d0c2211341262e3b0898a8b0b1e2c2c24a43a8a6290a3edc0470fb5171626e92d085cb04a4172452f8abe05642e284b3096212ac15f82c1058e4b5c267821302e605e41ac83530bfe2b4c5e08acd060a14bc5608ca50bd63302569c4b10966072c0f6818b0baf171c16a45c58aa605642e28629095a110c20784a32a2a132c96182c702e60d640e78acd060a067c07f8ad3161e29342eb86d8959b16c439d8acd11be1bdc1d78133200917160b98179058e0d6499e83530582084c1ec855f02b2347c3dd895d0b8a116c93a89ef05a917161dc84a70b8a116c93a89ef1516334e3848c4c999b1c240e882d494ab29547cf4c45a7b207340c394a482bb4c3c4ed815d2949295687c828f20f5171696785c48bff4a542e245b1a98a311224ec5b10bfe1272054c1eb03e602a239dc73b09ca295439d4c799ea63edc28a8fae96df56847734a3587660ebc5ad48c19076073243ccf9b1e3244bc8608a3522ad093612688c1068d0e8e1d18397076231e20cfc19f10f114060e5818503161402460c8c904991f265bf8b7716de1bbc4604519823e526461b82e68a172bac57b82cd14950f8628587c90a320f82652cca508b500969cc802486fb0df40f84935926a2852665c66f132a09acaca4c4d932a3134aca4cc1a58a0b5265fc76b028a2d125f4c6b101e22fa23b5ccbf19821daa158c2b12a09332615782c2963b249c58e9630998b059404489768b6316c424e4cc185260a347bf4cbf9ec241441489072979b47448ea8bcd03991e5e3c1879692cb00dca2a448fa03a123c7ab477582460b9a333c9650cce1dd47e342f785ee3bda65ec2051d5932e67cd80f71e31304689b913f21ea3044860452f860a14ba368c4290d5a132a183c5fd0da20c1a656c55f0e49204633c83db23f620441eec3dd06821882297d0731e2a452429790ba995721d47cf49659ffe259483a4ca7a4061334356843e98cf319c62b4c87990e149c286901e994b478c0a24c9d80c211aa649d143228e1ca48a44c6f899e20ac63745098a1214848a7432ba37e428c7d9902f22024cec8d2419f833e0caa648cc8723561454810446da33a425c87e91b308da4082643d025235a143c8d9461ba05e46fc28a91b48a5f186c2974c758e364a9a4a0c401128128f663a8360926f30bc5b88241187514fe69085fd1a650ee649b83b92112184c843453d8a7e14f451e4c8387b6282c4e34c81841e0102075c0eb09a131c61ed82e6960716f425a4477805203ac23b480181ee2002371c35d23910be617386e30711067e0cf81a11e9901be037802885e70be417f82f31fd528be10782428f132f1c2d78ae08bab31c426f91cc8ae315c42ea425584aa0d823b3c76716050ffe92383ff145e050a0b8c7a502e117163c4845a847f13f4618832e800b08fc00285fd257a171263fc173065d31f6ab384df194d0c4ea3c831328fd31de105877d11dd0e4e8d78393173531d64f187ea98e7316c62494e1161131be26684cb01de56624a6d2c9291617f44a649d58a764c32478c9d511e12fe60f681e5038d2fde0508dce867f0cfc1a08be986fe09cc0c1430197d20c02181c3031f950c061808f4104ca43825f4c30104d6099c77f42f798de2fdc17b8bf9207a09a483442f585ea3f0a470ca6709ca2e8a354c02108ea1aa45f4929a8e23238438848dd8f521e8c3d68cdc81d703ac46e4c71a39e327252ac4d914a91fae3f5836098df3bdc5fb8bfa98d31e5c2a648d78b8635bc46b4c6789ca2a2246bc173138118f646b954c8373187c31e41af837206bc0c144e78e1224cc47e4157828a139c24c848b1a2d02a6054815685fb0bf42304c5da3c6097c43e4c59a2da123c7d14c4d8a5e3f5a28bcc2b0a2e10ca615cc2b184d310e836910705f644ca61bc6e319a10dfe0c1837f139d30d629d8ab4926f0ee430d86172315142e285893697ef0bcc1808f0d04d64492285c50b17ed146613585188f933c9c49b826b0f9130c627892c8935309ac78a43e1abb226a21b6c36d07c12fde8409088935345f4286918a926f42ac84f90848f93470c8c385112371146677e8f230a1a3ca21b6c36d0a32148c4d4451986da1f248c2451797ee145c28c8937211130ae61585170a3244ca615d1550a4644b23b4c76924320d82609c7831825141611f91e3000a153c3c188b887c336bc1f091890a0a46ea613d15122b214748974c0f869e303c19746bb8c9e1aea60fc18b0b1530667408a2c8baf193c2eb4c07a8f6301a609c78b0f260a12607c30d112e0b52605c82b04ba28b4321864703d607b416485508e634764175814d02f510ce2198730980f0974516854700552ffe75892f697f73bc485682692095) (ReplayFast.packedGroup 6 0x9a11bcc4918aa2f642cd8b0883b3076411b43a5874a1a14597839f16350e961d28c0c88e72b8c56041a183422b9a233d1571e3209a4860419183220d82203c6031419006e00d843e86e33a641598a152a8506461e18375031a06441b88c212789100e59383af19e10f8e1f682bc877f01b421c95430bf60a244b7430386020c0c5fd43a1a5662d6a1bfc2df0c1d0d1e08780e505790be617c8730865718a4707400192a2000217acc1509be100a179c2f320c60bd48394135832204d217eca3515a10b6692183412c850a5e3d185dc849b2d542cc8b5a843349d415e411982323e7210bc6a31a0d08264118c4283b323241a341d78a760b52096c761005204b406641bb98e225820dbcacf0fe62a120aec0d3008e06da012c025014e1984163835f0049029e01280a702af189c1ae870704321b5c3dd8a1b0c220d745b640a7804a158c0dd84d30f020d5c1af835d2626118422b862f02ea05940428089058e0af43d98d8b07a605744fa82b30e262bfc545920313c2029a094cb4b0fe62d6a092c5c90c4e1d5cb12860f139a07c42678723147d00960128c3903b200940b78089010a05940ba817903ae4cf43b08d1f12ba05643dd8457024a1e343cd86770252536421382c7055e0aa41f683530d7a47dc38489bf1076269c07f88df19261dac26b41298f36115c3b09525098613240c1883b031e269c581412583b200940bc895d08ae1eec68f816f011202140b2817503ae1d8415f82c705820fb41fa835323c6055c0148209097604ac2a284f7024a04a431081f1054e101a104d5250e4a2fa426780a717e5076601282fd058e0fb429741d7804a064e1ac82c6804b1b1401282bf0d9625220bbc2bf050905760318803057e0af40eb89f50565046676082691edd009635a8761004a04640c9815d02ee05d40b280850112015415f86cb0d8a1b2415e89ad03060fdc15581d90d121a2c14b89f504120f141b082e1147908260448085135a05d43b0805502ca0afc0c182bd01e2343c24483f705564ec450482090ae611e425287f512ce331c7e942098bfa1c1427c41d982ee0af401281750ec202240ae808500aa059415f8183054e0aac07883f705321b2408c89ad03264ec4587948917ee49d460d8361141213dc2dc88e300ea11e419541d7892252920bbc3ed02bb009408c81930ec20afc364845700c605d40b2808903b2009408c819302ee085c04481650d92115c36286cb057e1d840ae86890d160a5c642836113c605d451e86c70c92251c25d415d82ea018c0b282bd06c20afc3b0815d067a075c0ab802882bb090c2e182bf27621d84104867d092252940ae87c2842f009408c86c908ae018c15f81930ec20fcc10b803f02ca076210bc025056e290c1f981190d92115c03186c50d960afc0c98177276202241a98243042e09344b08123062a007c322842901e50936384824d08ce2c8a14bc68b0d1243645838c68849b03fc5e98be32a5229d210bc5c30412074425d42098e122b4c24e884d17b6138453a41d9998a12cc2818029019a06140e541d7983632120c9c6c9262505de08c8025069e18bc9d88761065e0d640428089057e1b1415e8157005204ac25d4157803e124440e411982f2009207ccb0d09b62932012c6c9004a116c230855f02ce1b2c07c83ed079a0f141b082bd0bde0aac51489f481f3009422d931308c2154c2af817702ce1b1436582bf267a03e40ab8361057a064c0ec8341062a1b7c08c893b06fe072c0eb927483b30d840b387eb280e1c7493a8645056617bcafa88d68327064c38480df09fa3bdc16c92dc83272a1c1268ef70f91055e012933d08b61184989855f02ee059c15f80f90d8a1b2c1a982b702ae064c0ec86af12c2062441e879483b34cf41dc8cd2832713c428085771869055e230845b267a055c0e886af11ee16f416a41578e1203fc48787091dee332c2788a3b186a21d450687c70ba616040ab83a081f31b1436581770aa620ac8f18345067a157415586df0e1217b4164858719960762012c6c9069e0d6417886b508b6118498991e30aa6157c0bb82bf057a1b2c362829903261224344866f125e0ee4012838d077e151c1598bf301b207b493a89f50bfa18cc3b285670b6e072405584ab183e13a410b82090dfa194c452880708e614cc10283e31092210c3f4881701f22cf414b4533972e1de45cc447395ae2d4210bc4610aa6116c8f1841f194a3bbc37e821708e614cc10283e31092210c3f4881701f209ac14b453389b6169c64a447388e617342e785a710322a5456482670a6511ce2d38a9e842f0f044928217040a0fac42487e901f242cc135847319110f0653b8a79150a0f0454145479392476c2f6402596d60cbc0128a0d0a8e12cc6cf492fa5864b5ca1b800f17f24e4c497466f8aa6478c178866f286e0ee4626887589e228ec61a8a0d17821c12337c2f10cde0ee411f8c4c8cdf0a6496192d70616004451d8405041229842de8a2713da56543378fd72c862c6443a86130ad9064ea448ced24ea26f450685ed0566064c1c094a4944f2d2c5a38ad116b6289c5ac41d981fe2dfc5bb8b790f3e53fc38681d895c728d41d88ae296933ed4763826b1ecd1016aca84050cdd26f633c89bd0c41244e09f85c28e6b1cd44894b0f82ea02ac1258cc48b931c842e448698262267c5dd436b9692))) (q (ReplayFast.packedGroup 6 0x152a021c0132a8e010c0ee84351961054600081a10042084408f8359068e004c0a8817a8343084408f8359068e0004009831d02f60af414c80fd02a331b40ac411fa66e050c00082110026047c11a815106a60d7c15a81a105d1054608f82110342047c11a93370042050c0008211002605ec0a88c6d0726043415e8ef7080614d45f98c7c823f4cdc0a180010422004c1a3927f021e5584740835306be0ad40719391023e096c1c091f5070609f477b85cd15b205fc5c343af87da0d1a0d0c10319d5050e00084611aea0004230821100260d1c93f810f2ac23a041ac835306be0ad41f683f501c64e44516811f0702135c230804f028604840108f37075e06844cf946b2c2222ac2bf849c8343413c3e982f71dee068428043af8c7a32fa1c0d50516c6177a1bdc153011e2ae20d4c1a91c5a09ac13494b517f50d2e4848bd90106447a174d41902f61324658814d0cce197c1a442e38c8210fa14fc6d3280e1102139c1610b35047e9c88731023e180ca8282f8845b451c85d82691e29063665b864f196905f6052858704e5047656c8b2d0c9e2caa000c1790001039e4db8bf2811f08443e680e6809353fca158be2804f16a42d38afa800305cc17480270136276ca1f81030aa6084400980012c56023c2b081530abe47dc721817d00920d641a983ed046a24c413e85cc8093026c4ed962b0446004c20b85352a8e27240248043828a010c77b40d590be26ac3018126811f0ba4013809b13b650fc08185ed053e023c1a982b505c6274c42f4049809200a40c68bf0811f009c174809b13b600041088103287e17b414f808f139203541a785770026159422d924f0bd658d463f40d584220ba4013943f020617b4299809b13b60a7c04780010446004c2b2845b076e14d430f8a3c811f35d4174400185d2009c00085610a82040ca1f821123ee0b8c009809b13b60dea000c2e9004e026c4ed943f020617b414f800106a60ad41fa885f0b22101a000c2e9004e026c4ed8103287e17b414f8167023a0844000844913d6023c1a78577069e004c96b943f065e1ee4a428b6b0e4a08b4506408f8422040c4f59629287e14cc1b0834b057a1c7414c89ef01be1c0c2cc8cf680030ba4013809b13b6040ca1f85ed053e58a408e85530422004c07a8e43021a27ac000834f057a2e0477b804928ba30b406a808f26e212a42eb400199761c0c8ad8f1d218a09a42798000823b110c08e437b8f7208b413942e38136276c15a83f50b2209ca14fd43f0e7a1d2c4e3822d87022ca208ec2e9004e026c4ed943f0446040c918822d009652ec90186b90be217cc31685ed1b92217c08e8acb07020dec4df82b5138e0cbcaa383610fd61c8c21c424b86b20af2013c0270026056e3a6895c824b113caf340c7802617acb1a402785d24b5c013404399e2322c1d48b26804f0ba46ba801302e6009c2b180c7008627dc0ad404385d205cc0b380270ac6157c0638d7508b602ac12589730206084400983af06a60af4021829f0bfd010e15e80211aea02ac125850314064f1450a87850f1a1b0ca6b84fd115e00344168589032e0b8c0928042875f0ba40b980270ac6157c0098c3906c235d422d91e3018e02ac12581030422004c1dc89f70f7616144f78c4c818f35d422d81030422004c1f69337069e0c7c8f18a0313ee31ac3dd879905a9009e1748d7502e6154c009866f018e0d741a78359057a2fcc2ee80270966056e61c8c0e818f19bc1748d75015605cc125816712e6004c063835306ae30e41d740c78cde0ba40b981030aa6084400980c70e8a0d7c15e8bf309ce1eec09340c78cde00841748d75015605cc125816712e605f41088503002615941b082b507ea302c0ac80c70b9a056c49483a48b9b3bdc2e6466f85d235d405581730496059c4b9801307da4cdc18f89f70f760f24a6a82d48b3303d42cc458586a63332021c4fd05a900164158643008600142c24417802603d440f8a5884fb09f45b8893302890ebe0be85650aa60af41b08c730e120cf450a841704fa164c1d7462f8026257430f87390e8e295a2eecad917462e741018df68b0f161c24245cf86be24222e6cb71174a318c56c45c9925a12722cdc0530fa1064614c80fd03210ba610882e906b20d1a2ccd595080a00047eb45778146048c1bd89d885d3004c2a8835f157615dc2a883ed056a0d4c15f816704220ba42cd85de85d315dc2a883f507da0ad41af8353057e05cc10880131d0249fc516859b05d24cf438485988b3723dc2de45998b2614043b588cf12ba267a280c50101fe2b9c5ef8bc9168a193c35f45778aa20d7c3818551056a0d4c15f82111832154415a82110aee043c07093608aef4cf42a883f507da0ad41af8353057e05cc1088013021e49fc07085670b321c244ae85768b332ffc359883702b218a467d4577919e267c77785a915cd159e3b5819f060a2b9a2a8c211068d151e1568a168a67028c1bd8e35139d105e369841705a914be3cb85508a032f7426c8bde89af23e49f34403a28e26a4839437f8e9e31f40a241d9a3f60dfa06fc0df03b1056e0ad827d11f630ec5b88c2f1266090486b427d84fa100c0a244c981fe23ec61d8c5316e230bc0f484c886d70dac5a244c98f52242a1d7c66901563bdc56c88dd24cd09f65a683af15b1025604a867504f9009ea3c952f18fa) (q (ReplayFast.packedGroup 6 0xd7406f876e81f70014525820701f62bdc57d82971116221c418926b037e068c0028a4b15ca2ba4568824111862bc457686c104b643542af93ff15e5068e07d8af703460adc57541bf86a62bac0d1c0051496081c57d8db9052d03ee07d8af9000a292c10394db111a229c35d8ad081f7001435a835f0a1502f600980bd120a2bb40df820d14c62bbc20781a30d8211dc5e081f6817b2bb400281d714c602f457c835f004e0f4457540bd83ae00145318af11496037410381d3017a03ea0ebc6a50d6248bc10e40bd8ab6081c0e9927b01ba1ea434c86d9097e221c43684c1083e016436c888b10f6024c0168793120e240ca9b8af30e1a075c05e84ef0fb1075e2d281d7022a2baa0e9c0dd0d321e4c3f1869310da223426086d9083e1564a9b8af28347068c0e9820d15ee139410ec0051495074e0df84a315dd068e0e984cf0996292c20f820715da109c579855515f6068c445887b274a2ba4108c353057908365768013004907de2c986a5120a07dc23a84b518961b44206875a83ef165457a41d7800a292c1038afb06a6530457441bf89be138457b8013149506d63d68fc0835b4d844cf41a188aa23a201bc037155e4f3a0cec7a50ee1054626584d103e62c720a1c035045d04e60188dba826b088c35c812985120a1c1fb85ee824b0a945089220820b4cf41ae8104821f10145094105a3ea4b5c961800f294a19f4987810f020904462028b80821f078c2f741058cfa18ac961800f294a041415282b70d9647d496b8f3727624cf41858013004a1b243539643001a043c3a8810d125a044408fc10d15da30347108bf4822324b414c85bd10f1043e185964307be00849fc828505c64e24951810d125a28742a9822d25b62552082d33d020700140c941019812139453d40f380220064046405d80ba03ca072c53b1a15038e1a2825c81c3386c5b78293115103260948b4e818f01540c140c5818a3d4443240c59ffe3e640ce9150817f1dd409381890eba03541c4404d8b920132045c20d0439013602692db17e9010e6438c908037517c6004005857e006c06480050002084400995f1011602fc0b78137037e48cc3ed8021008502fe0458001019202fc062821101c2008408088ee811718bc002401b8116000406480bf018a084406380e10042006c47780430f95038600081110191031e00080c9000a084400981250ac6157c0b981670bd6040c4f7899b018e0b52064c00500262024000808b2ac23a04193800101163a04108810f01c204d2043c1ad03ed010e00080e101c61df49c8401b8002058435b4005800a08440008165011604140c189410f1d00160008005069e04fc043821100260d642a880c5019202fc9d980430036059c0818973057a266c0c591e3126a154c1ac835d02720c8c1bf4043800a0d64000813f0aa2021c06480c50026010c01086b7020625cc4cd883b2a8e14d418993b3027e4b5c6074043800a0d6400081110aa10016002808700020844021813d026e0584072927f2a36239a021c005010e00041088043018a02fc00d8ddf023e008410880870002010c0628005017e006c0b3810312e617bc4cd8185031620ec0a1856106be0d5c27d82bd0eea039c1df41438002031405f8211003603249d9813983ae159208fc211010e000402180c5000a02fc0a1801a800b000409c80bf019203140028137037e21649198173064e008463b4005823e377c0b38553010e04e40008211002608d40a8800506be0d5c15e8103271217bc3ba84e6800b054401080010272059c04380c512e6061441d954703220d4c15a83f5000a15920c8c2550579054600081390287059c0da41398002084408780e11d02038c09ac3af0855006e47794190c02006a07ec2bd06a60972047cb23133e55ea043c0010422021c2b1845f083e047c09f813d026e023c0008563023e04dc09e821124fe239c07e840106be252c4a2893d2492136455e411f800208440bd86b72ac2044636a83e2811f06fc072408780020844043813f02e6058409e813708be023c072c7db24660fe2047c001042249fc0878e8111ce0384071842b044208941f6829f06c1021e0008043019225a2021c0010422043c1d78bf880030afc000808f0085000604382110086039408780010236011c0b086e30a0621bc49c40018026010c043821100020a6407e80e5021e05ec6368262811f004c0458808810f010c00982bd06be2572040c9010565010e009811106ba30e400080430102021c045816f0222059408f865d053203f41a7813501ce03940c7808f2bba12ea047c1650116084404785c70bfa1b74a50411f8496044602181110272000407281650cba0a6407e813506ae039c08f807d06be0f0c108877524ee05bc045801302861cfc39b8a6c82871c2447584e68273010c0b281110cba0a6407e8135010e039493b808b00020ad40c895750e0605940b7808b0422004c5f2841b0bea023c4e785150e1223ec4be411182220d7c15e4111808649dc0b7808b010e00041088013022207b415e83e312820d4c09a877506965774381870917ca2c241ce8c40823f022c97594152a3617f41bd41118222010e108811f06b20d1c6ba81a10042084408f8359068e0d3c1ae82f1028605440b091f5008e0c9409c85030efe00a40c1800101ea287402191e3021a0a8c6158cb10af2) (ReplayFast.packedGroup 6 0x71600285610ac607143419258838b243465384cb1b5633220ded411038a08bc6d181bc845f49f4343878d24b2132a0e2c3db291228c200ac18907b613f400a801909f64b143b18a47270a17f451887f6802b13f41ed80150b7215d41c584cf037a28c400185fb2a0a329a0dec4cb05621332087c05d0ac2158c1058005021e13f40e281bd16bd071627e81890392006448684fb08761d8c52387f7270906f608781bd03e6158427e805d03120f6c105801507160ca44e341bd8ac201741ed820b19da27ba087c18907b617b402e85630312082c0878d830e8a0b52087c05d0b722fdc3af405d80ba06241ed85ec80bb0014087805d01e20d7c161410f80ba0d7c078861080bb05cc0c4820b00ba072c1de810f0e9a1ecc2b08563000a1d8439e82bd01da1a9c155843b0d16277a087c005041605cc0c4805d03960ef4163405d800a01741de82c70ac205cc2db805d038a06f408780050ec21a243458839077a07cc1ed86df06e605e4a19822f16220af20dec5632879043e6cb84f909f60b9430185f506f6286c99c405d80ba0aac10581730312071c065805d07ee07cc2b085d309fa158c336835f0ac6154c0028179021d017610581730312071c06185630cda0d7c0f985610aa600140de859f00ba13f4087c74d0e8a043a1bdc4f905ca180ca824377a4be1fdc6d543638c5211821a5c9c3207d074e18a81d2868f00d41479476867f17844b8431384c217f44f442a38c4a250a071c78b0f0600ac071427f8f060d040dd427983e605744bb803f272108465ba88568413304c2a441fb803e003c13f881c834328e4160415f869e4b3a02dc05b058101ee30b807107c629546558f9f267255e40b686290411016e33e8cce807304148358039216e446c0af91250c2e016c786803100ae01ec7c680f702da0b3c2129113051e1ad487481398c524ce203dc10520d6057c8928039216e099c31b805b1e1a015c002861700f604e43e787d7104a2294916865305321ad49b182c321d20fb4146911082db126407b886282c7018466b4039807244940afce1d01a31b240d0409582da058a01cc05b1e1a00e415290e905560a64082906b1c3a03447c6815f051a44441f6829f224607ec88a8649295a06c41e68c6b07920bc429b8363167a445c04a87fc83f7446c082906b1e1a09ac326841f271222bc88b848d09722e74a918ba882bf0414835805b1e1a07ec0af911483f70414835805b1e1a09ac01c82a521d20a6471487fd101e22dc88b8b4d01a23e3432494ad1c3a221429b84ab222600945a7911b12e6125c2be912281a30414835805b1e1a09ac30b8039054a43a414c82a3051e050c3fe88050ffe203c3ef87c104f2179432986b501a106ae30b826b03f638a20afc617022f09ac02c813880730af401c8f0d00ff0d4ca11403986264494082906b1056445401c8e29022e1ffc07a815e80730af401c8f8d020a41ac70e8293051e06ac88890e906ea0ddc1f783f100fd057e3e0815e81a30414835803502b21224068947683570414835828f277a43a20afc313224a0414835826b0c2e20ac88a8991058100e61f18313224a04140af8ff30e1206ac0cc80391e1a0844a114039820a41ac01c861704d62cf43f687a1100906ae1f1810502be1c240028313224a41ac70e80d3091206ac7868b3d100a214c91b833e835700144c0932082bf00141f191110626449470e80470356269c54780d325b2025c24490e9068e057c7864347820a41ac146826b2ad60cfeb09911283570cfc02382211c3a082c0d5806900520584281433f800a04dc5e04163800a058a193c00505810c4e31f825d12720ba61aa82bc8547024c04882a3222d0236002808c85471fec874429f8ae612cc4b44105a67a0c6c88892d71f1a041414892c321d20a5e00780c6820b4cf418d911106423fcc96b8f8d0336016c082808b0179041696b8f8d020a3cdc0128a7a820b016c78680d181ee446a063c10526c1016e9d880c7000a016c0b78179224203447f9829707c6446c4b593892c420a7a14bcf8d1fe64444197870903362b9c0e7851f222612b494340d1a43e41ac70e803f08d2034414b911309121c24a2b40c7a0d605bc7f98179224205d40b2805b018e3e34234829f8a3e444a063ce1d05260a3c88890e9018e0f8a02dc005004a011470e816502ea016c258897680b705d40b7808502ca4ec48358005004a111c88a8453224a01143b08e1d1f1a0a7c15e805b05260a3c88890e9018f2724502405b857a0a649d8906b1fe600e430b86351c3a0a8c06390b704ce016a063c2bd0556031a151cf8d1fe644441978709048635c214fcf8d1fe641ac1ac83ed22221c24517819b05262b9a14bc03f2966487c4418458850b0a14171427d9136007c1cc42638996480c12ac44708864e4211ad2d50a9908be09b881283cf07bc0f3422dab2a26541328fd680331d8400880191a92238a112cdc915960722111c021179908761468b4c841b4c4415881f083ef0fcc0c141d786a6084c09340c5964603120e6c1c9063a0732040c1ed031202020e9c33f024d03160e780c5017906feb13841483471ad407dc005058d02f60028a4b01f602f42728af681f70014525820701f6156c2aa8af915e62bb403e81532512107c57880dd15f6009c3d195530bb61dec34d888915ee22746c586e906be))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c098817902ca40cc2a78cb084374ec47e680792072099c7ed8061202a04c4046803f1eae086624c90248357086c00986b5041a06aca4990371dbe0864353826b204a29ac24b9617130e40520d5cedf054a3f8c1139005051a07ec81c826b035640648f1959b168a0cf43844219802635243538219045e27fc7e6422f8432004c1068edf00ae086e36490388433004c1068edf054a3f8c96b8fcd043240141468b4f04d607ec81c4219a5ae3f3415582a50026083476f80d31aee06c43649039204a09ac535834317e50836098891e83f735dc06841c5800a05649d88fcd038a3d5c1638c17052604020e2d3b11f9a1224946884f23fa1ef401f84ab203a07149b79018839719240e541d580da19249d88131011a3f3401f8f57039740940a1c1cb028640e20e8c0450119072e6bb86c90f0e4a5412f823a8287072c036814304d62b541308edf02be0cf41a1813117b2392c1f681750436346a0e5c28f2c523f8a0a1c617028620143ef885315fa405405d84a303a102ee055901d091e072c05d80f71dbd07463148221168219ec36786cb18b9072e80e813127623f340308c6f011a2284007803f203237ec7ab84b91fc60a3c60241c58972529c6e98fdb1fc6487c6fd41a19ec604c60e59015204a111c00293b11f9a01e481c8d7702620684163826707e607147ed413182620adc60b81d100fe3f6a0e8c1d1114a201c44f87bd039640542239019204a01e481c93b11f9a185c13394a71cb2407425b83cf11323f8c7ab828d028504c60e8889f104a072c80a844720324ec47e6807920720af414c81310ade3f6a098c16502ea02140e59015057a11448198045000a1d849d88fcd1aee269415582a507a604c20e8c0792072072c80a844708a240cc8128045000a1d849d88fcd1aee07441338fdb00c226940ba8165038a0f4c03f82bd05560a94098c1831fc620ec4d38f57051e04c20e2c2c1058e07149c481d4826301842288447134a4344098407f856e01fa0eac35911bd074603c903903964054223901927623f3481280050c2e364c35a81a0839700142048024838b0bc416082c705560ab41f683f503a6392a03cc07925723f3203dd2d71ead01e603c80050c3e1b2422682c080f3195c80a861d007a409471f901900f2407424584b90816213c3de91fd294e374c7ed961d1fc501e633d965680af3f6c8128057038a40546ba81c5202a185c0188f57091e03dc21286b50d9d015e01890251fb609a431b8617044e015c0e58f5701ee1094ab782cf00f21ad47f182930f9e19f4802882504a20a64a7a807a83973f6c81281c51aea40520e2c03104d2185c02b949500ae09a431b81bd04a20a640b68f570c2e125c81b9363053e3f8c802828d0dce0b3c3ff84e316c106f602b826b0c2e00c440588250faa214c44f8079117a138c19641a98b5616b20a5c0f70295053638d84f48283067c05e412d83da07940e44007a3fa1ef402c84b9000e108a033ce99142a019c1b8410f8d1612bc32241079aea0092064c36517a9030616382bd0d4e0aca053c38f18b6312454488f3189d027e6e48901038d025e1d1827b02820e7c1d58c3e80bf005400287610182049a00ac015031203240b285ef014e017c3c0838b070e0a9c1f1405f814e043c06481650bde06241ed87370e7e017c4e08097020e206a04bc09f0419017e1ae80c9014e0014105810f02ca17bc0c483db00be00fc04b8459025a4fd401240a7800a00541af8761014e180c2fa86db154a1ecc07d40a7802a05341b980c9000a082c087835706ba0bac079801106be05942f783db07c60abc75a89d107a61c5432280a7104e00620a7ca7d09c2135453f414d802a03240b285ef06be05343c08cd1054e0af20a6c20b021e06240648005002a0d5c1ae82eb01e60d7c0e8876902ca17bc14d84ed0432115a064c0c906ba06f2064c35f000a0b1c00a84d30f02053c064810f2c960534b26835f06ba082c1ab818907b61ecc0dd83fd071606a415e8281143607741b188ea829f0d7499e40c986ba4cf400a810f27220d7c1ae820b07b600140e284d30192275c0e940c9802a07143c08357031203241c58931029d071600a810f2c9605341af835d06ae06241ed80050dd2197c14a8127038a2d2c52e8b5b040a1e941f38841108649ac44e81cb0716274413686a70d4a2d0c47f8b5083972d6c3a88763049a1dba0e2c015021e0d741ab964b029a197c0a784ed295903261af8015031200143c08387071a2d34163800514ba0d7c1e987150e26191459f80c8829f049c3d9835d06be2b1c00a810f2c9605340a7964d27220f6c0028761057a1a9c15981fb14761ae415e82810f660f6c3b081bd0f022a9425d841308220b8c5cf83770e6906f61ed8748824f0d7c07d410f826e04f41af816113e617ba02ec1890a320e0a00ac17300ba15842b183db041600140878015037a049c2dc87630ebe2df423e8483138d049e002810f038a4e240ea805d037a082c08785b9000a158c2b080150ebe06241ed81cb06ae049a0e5c315098e17b2093c3db00ba06f4105810f038a16e43b180050ac6158400a875f0fee57a409384c70e7a07c20e2c1bd00ba16e408785610312082c1ed856314621ab43b189c6837b001410585630ac20174087801503120f6c0e48a0103960064a0883bd037a071451883571bb1) (q (ReplayFast.packedGroup 6 0x3b7475c8ed51dae3b3c30982e2853f0b240cc83210636056c96b92c300a203bc1918009059e0a7c7aa901320463f8430c82e3893202441488036853f0c8418d815b25ae4b0c02880ef06160b240cc82cf11620b8c14f8feb1fbe0a44a3442e39e8e3d141b28bef06b22eaa14fc3210636056c96b92c300a203bc18582c903320b3c4588a2501ee09a45558a7b152e193c148839115520a7c15b8a98859f3d247ee8ff520063fec048861501ee1d02164c3210636056c9d892d7258601440778323001200141ac82c882973d248018ffb02963f42164c10d1da63d247ee8ff520063fec07b80910c2a1d045558a99155a1ca4a7041d9a912076215cc3592ae90a8e4af8ffa82b7056c15193b10c4a3cdc364866285471b24312831b06b60d4479b80ef05464c0c01286cd14050a8e364863b0546280a0adc6c902b50ac60028024855f03dc7fd429f86423f3c15e834d04550a5e334835b24250a561a18a2c831b06345d0428785223c12140c5fd1b6d001e02c800683df0bd4009814e8003054c281800083c307bc0f0427f857e1f6a13dcce91395025615f809483af0d640eb415d857e05720a6c60b029909b63c9827e84bf019456a42178cb6085a128c67d261d09362f886a884770f6c589422f841e3112110c677102108761108504843717e451d41f58c5a2afa0f0c1e10591033e0fa88b880030004067421980422302106c2bf171105362fe814c83f70e7c15c41f78d4a43642af8427108e07d45eb864483bf001452e41d598a224cc26d866483a31e7414341cb8042082c46041c5809e1f9a02dc05b17b106ae20c8b7083434d6c5a64151997245120a1cc79028600242878fb0828714342938f4e8263143476c41259f9204947e6850f2141049628685271f8903be14b92c2813b05640028aa1013a03bc64c86c9056e2e6c619869f024a02ac96b891f27ee051461e87e2824b0fb40028c03013a0adc6198b9b0d9203bc64c8aa1040e04940988ac310421fa48f2807106b20d4c99e876b12620512098cc0307da09b4137876b18f647d43ca4125954203746018b2511ea3282077c6c90d4a2e6c04e8c03000a2a841f682b725c630cc06d8ca1291223d459280ef25ae243448f9265028903be3b5862b23ea1a545fc8b34813b32841af800524be1a94a4492fb056e4b8c5cd8c0307da049407784d1240620ac33d86950c56050c0ee899f1936034c04e964c81df001492f948925f6049435283f3056e30cc97187b70d6a0fb41ec81ed01de2b5409884c502a2077c315933d250a4b5c2f492c316820d345fc8011274e0e6443041519736300c1ec814304f2267a0a1cc03123e0d4c3ee883e8263300c1f683d902a2132c23d8eb102161a5463d862b04de0e7c87590f7215e331c82641258d4a0fcc15b8c3325c652245cd8c03000a0fb41ec8179024a03bc56a813102a2132c23d8eb10d2a31ec315826f0c0d04c60f981ed056e4b8c601800507da0f6451885410a761b7c5a086290c4e18ac4cf815d19950496a4484d1240620ac2a1867b163a060c34a91d308fa18ac06981ac822f3da482c82912b75031e10588e281770afc98782a51bf624c415e80a3068607da03dcd131f5501e63d487b11919016e54480af1611015e4ce84b317f100ce14e861a806300fc084961e801300c403d803100ae40e499e91f3001e4ec476f902501ee002402d90150066477c1859209018e00e47f1836501220a4419f85f680af00c49d88edf204a03dc004805b202a00cc315923710aa1f8499e92c32866482400780c7179e3f8a004c0310c56016c80a80090912124c348867b203900c602d9015001240940188131038900c67e68edf03f640e4018805704d63d5c3fc8fe3000a002402d82c7004a087460b405b83f6016c0d08ede80b7002402d86cf2039016e81c8f371f9a016c71488050fbe015c6ba8f5708c602ec812405ba0723cdc7e680571aea3d5c0388009051e3f8c152805a800f024c01680f7000e52fa018c61700ae00240e59019022e0a3c1498fe3182e14d2004c0791dbe004c00486c92072409413582691f9a3f6c96b933d1e6e04947ab9209004a3f8c07b829114f50026364903900f23b7c0048f570d6a4b5c7e6803100ae185c3fc8fe3028606ac32988a5100e38a459e828d200a07446ba845a83a30bc4364903900f23b7c96b8fcd00ae35dc324806d1056478c56a82b7068627920d5c6c9207201e476f92d71f9a015c0098635203220ac0d584b10049050e96b8fcd204a11a45a69015051a401414f9037092e260c5cd86350956228480c400982863f3436490390d6a40940048fdb0c6e085479b9014801301e476f902501ee1b2481c81431f9a004c35a8125144a297479b933d1fc6405422d82f10522185457e8215093250d48f19005109e179c00483311bf20c420a1c6c9207201e476f86b500ae409407b8c97203219240a1407980f2018c80c81a1041901e609880792032074410640798262004c10c807908d6405203cc6b527623f3403c9039198e07547ed42198436086480a421b89124a1a10cc0130812083480c82191eae00fc9b7420da7623f3480a803d00f240e430b80130d6a18d410d8d9313062294403889102621224533820d01663d5a10dc6b500f240e49d88fcd202a18d420f861704ce3f6c03089a504364a3442887c10ca2) (ReplayFast.packedGroup 6 0x56b45d385ab173504263c58200814731f4009925e81373dac76582651ef1026615f820b12e902460229614802b0b8400a8360811720ec14d40518416090a01dc051065d00de9c482bc8063148c0044007811600dc24480071da64a1c7fa803b0062056a01dc0370912001c769928700763fd2045c0071da60ac4022803709120b1201dcf4909323fea01bc0071da600dc04582b108a212b47fd8fff0b96400201bc0071da64ec47de803b1e9200d406890030c2e02641338fd100c202340078011008a37ec7fa8fdd08160a3c0488855006e515c3f082f1068e14fc07a81ff0666026c2e782c681370afc03089a50dbe01fc606875106762fd204cc0071da63d8c00280991fea001c76993b11f7a00ec7a4803501a2400c35a8ffb042a55ac44a8635051e3f447fb96291fb902660038ed302f20b1c7ff835f2af5022e0038ed30116586c158408b800e3b4c01d8f4927623ef40689003173602746018267057a0a3c7e882a51fb900ee0038ed31ff600ec259803d857e022a01dc0071da600c47fc8109007e034480193b11f7a185c01d84b11fea00f4205884f23fa026404d8fdd1ba612e49b78ff68137001c76981092bea026c128898a813300ec25882b08077001c76981092452034c04c8eea800f001c7a48d75000e3d2496b8fbd1ff63fd4068900300763f440de922d05324d8c7ee8071159a0ac40cb8b4d091609bc7fc8b871d6214da01dc07101a2001c7a492d7159a400c7fa86150562028c5cd803b095650d445080591fed028e7fd8489092e122c8008ff90cf658dc6d980090a223ff2003c007023e3ef2003c16d01a2400c1358227015601c47fd800703a22002003c0a3001203440b6802d0156001c24482a306560f3c35a82a50295001e05180091ff603dc068900302da18a413581d91ff2001c7fb933901a200b405586b52c52052a0ecc005094629a2051cffb01ee0344801816d0c5209ac30b8227005a02ac03881d91002028c7fb8773000e1ad43678ff883b302ac0e8c10b0545028e068900301463f4421286b52671028e33e80211bf6192446280a30c1e282c1ca416d81a2400c1358617044e02ac0388ff51ff603dc0b68499286a3f4440080592c523fda01dcfbd0076065c7e8403b9da600ec1578f4880773b4c7de928d10aa201c59e826b0c9a03d442887c1109e47f430e803b08121fe47ee81d91306364c3198ff700da074425984ab20023fe43e28dd31ffa12dc4ea84610879074615f87f91fba0bc40698d4903ce12dc6e98ff90cf614dc0e884c31d621b2c2dd96370e11079e036843d14464c320eccfdd01ea1ad40e88ff91ba613747fd41d185e2587c255853700222444b238eb11535065e7698655246d034615f80d082b73fe42458ffa82a300142238024829b0afc0e8411f80a24cf208ec2e904b504462ba8da2820b478c15e80c117e654fa077c20f038d00ce019829d0a4e143c8db40e5894a1b9423c8525237d02b637885210a364562045c98124510146045805106360c2c19192d7276203bc79b8005004a053405681110d92039408e811f052202f4458829101222fbc1b281051e163c243098964823b3c0c2948f0682230c8c18d8051011603bc79b93b1029a0c8431592d7258600340028025058e0a5c1ad80e5022202f408e82871d9104465fc8110829b0c8c18d805101164b5c9d88f3701ca066c08fcec30a523b2a072cf1d0a523c3a056cf210a523cd2045c321063618ac072811f25ae4b0c169800d061603bc45881e717f2022c79b802502b21a54b1686790cee497c36f86c9134a0acc060809d07e61c0441981c704d202b208fd2d706420c6c072808b0c5603bc961800d0416015c08886c50d960d6406089a5050224ea088cd1f0d1e0b041638b150d55022e96b80e500e20c6c190808a81cb3cdc158800503260c6c07780e525ae3cdc315805106160c8c10f801303b211fc15c8f8f0a523e7a072c21f06420c8c18d862b1e6e040c3448013004a03bc07282df074a1b2436582bf0d8a13c4088811f258600340288013004a154c1a782810455047e552820902b5044608180e51e6e0c6c07782df002600941d285fd25860044007800d0c560c2c1918321087e10f40a6819717ca092c15f80f10bd9039608180131e6e00940888f3725ae040c009811f01ca1914012831b01de0c2c0a88649142a0d6430841518c8a087c31586a1002601c46d584d1049a129c23a81f9070a1b7c49687150c8e1c7c0a884670bb1047e08186892cad039608186892cae3cdc0818013004a0394088c3590219039679b831b06460c845f2811f06163cdc961800d0206004c012811108761b4c322821f0c561a84028831b06460c842a980e5045701c41ac835d19ee2e0416e82690a2642f2088c11f0206191410f862b0d423cdc961801106360c8c190810f0e42004c0128645097a342c0ad855300e24b141ac811082b732c4406411f9e6e040c009802525ae0c6c95d92c3001a269436f822b021a1d44008805106460c840ad811e84570d3415b822a823f004c0128071053e32ac16a8013004a164c1ac811f059202bc2948f8e85932c7c51b8b2e853f294455682d50b2626cc1ac8a9882b713fc38286de80a30d74961805105620c6c96b93b106420b2404582c903320c8418d815b27624b5c961805101de0c8c004829f1da6))) (q (ReplayFast.packedGroup 6 0x49c3938adb0df62cdc0008b330e1a2b1445f888f000a063c5294001964a0004050400b8b0209f2000cadb0016054c86c855f01d6084c1418001056e0d4c05e91f5160203f41f18b17048220fc12cc67d0299002e0028a53024e1c9c48d891d166e054c2af80eb04262b6c1a9817b0df62c5c1ac91ff16162c040058b31084e03c46d38d1903ce18e40e2858308ba0edc242412784b2049c59c425984b20d7c59c425984b22cc45928013004a0af408584ce84b3004c52984db16422c940508b330aaa0dba0c7c5592bd9028659080a10abe2c840c78b3904ba362c3308a450505063e590872704c2157c868870b0ab6001452982050f560fac42288bb0e4e157c399864d04c2117a075c35f1672084c56d800514a6021404480710abe1d8410380eb166e1bec71b8b31084e56fc45a8b1723fe2c040788da7142a079c0c78da281d7157c109800121b20adc9c682b7160202f456d835306b20fb458b92770482290c41f40a1800a294c04480710abe1d840a9825916624a244dc842716721e4c68c82a704fe03ac26580a109ee58c2153c55b06dd0a0e2af815302f64e441098b2104fe0aec1e8427f8abe0014529815309b64da4598426196721eac0028a53040a0fac424888f084e2cc42ad951884bb2cdc0a9800514a601f420f825d16624a24592425d8f5e035a12cc20501ba136c19c927b0c1a1ddc3f18b3910da4f9403e423795be2b7452482071bed06865d18ba714ce068456c40f5840e193c1248e3700e21ad407a80f721320b1c1f682930805082662a823703022c220d8cb71174e0e9c5c8415d80261d8423b41578a7636aa084c0130ec20f14084927c8247055c104801f02460a9c141415ba61e0b6a0abc2a92a4d04d60b0856881cb082c18a813480d301a4130403188f212940728031205d04ee10189bb11aa323c54c92bf11ea22240ed87e48227076c2d0409582c205ac13f405f82ae35d436487b300261d8496b805f096612ac344868b004a20e4552824b012a1914370835f002605e42a982bd099e04ea04ac09500261d8402f86890d1620e436287b30d92009455284ab0c960d7c15e84cf0226120408ec5610875044e32585fd002e082c2b0802c812b004c36287b30d92017c34487610d1620e4255811318de02541aa83f3056e097414e811d0bfa005c24040958026009434487610f661a2c55281790aa620e412584b325ae025432286e1002604ee1f08a12812b0af415580130ec21a24345883904961ecc552802525ae096404a835d0796087a04ac553012a05cc3848322812b1d8401d8095018604ea02fd4890026243402f811d056e0aac3fc802501a6044c96b8261295a0d440ae81b10e1222c4053405f8d9200f400980251a92044c36282e900be0d6c1a882bd2912056c01d8047285e20720adc01325ae108408282d880bf1b2417487810aa600f400980d306be0af40ad802501a6017c96b95f5012e285477b8a1285d31b2401e8013004a243496b824b0e2a1c5c21f835f05b30af49c4925f045b05140a541138026044c6a4890d0d8a1ecc0ec92d70d92009401e822d0a7e06ec176844b06aa0dcc16c82bd126a5724194422d8d8a1ecc00981d906a20bbc1ad830d06120094a448d33045a1c5c39e8c9e845b0af41749243142a0ca44c2955704590ca677b8b9d14ce2d345d08b9b08ca2e42089c35d00261b143d9811317820d5c0dd411380261d84344868b1072092c3d986c503b212cc00b835704f6044c775432383aa23f218bc1d30e110b0e1099418848f001c2848514815b02b400341b3887e13140f34019a716006404482c480334e2c2dc8019089e188c98f857a80334e2c2dc841d041600143148e171562042c676948910ae00640e481cf0af613fc00681ed0312158c53983ed1c0e010c1e28125028607bc1a7828f04c2181c535414787ee0b0a049c20b000a592c0428089059e0142039c03f036607c2016c0030875002e38783d50c9e139410387a70d3609242e08e37195e480401688ad116601cc41888bb10e6051c39683170cb21bd437680930ad619c4123800b066e1d6215fc92514f100ce15f803320b60022098d29d001204c476d42bf8066186c004850d204d000615f8000852b0afc14a4321857e25fa189c2bf06250c6e15f898084230afc1084315857e1e7213cc2bf04f10a1615f828484fb0afc13e4311857e2ada0e9c2bf03a502fe15f80be810f0afc043430b857e151a17ac2bf0ee90ba615f837c85cb0afc31842e3857e14f2170c2bf186108fe15f823e835f0afc0d742df857e0ffa10dc2bf04350b7615f8bd685af0afc55a42d5857e266a167c2bf12ed07d615f81f485930afc51d4123857e048a0d8c2bf03610ae615f867e855f0afc2cb42a5857e2daa151c2bf14810a7e15f89c6853b0afc516429b857e2632034c2bf00d10a5e15f89ae85230afc4d04287857e1d2203bc2bf00ed000e15f800284cf0afc3204265857e1242126c2bf0de5092e15f86de84870afc357422b857e1882113c2bf0731087e15f85ec842b0afc2e84209857e16ea100c2bf0a0507f615f84f083f30afc23841f1857e11620f3c2bf23ed076615f831483a30afc0fe411b857e046a0dec2bf03e1060e15f8182832f0afc4f8416d857e2862031c06319ad00c6292803082b7017c1e2401b963202f416b801a8297) (q (ReplayFast.packedGroup 6 0x1c744f18a21139a1aaa045ce17063a0fb4113401582b218a45a0824b0e261c5438b808b02b218a45a0824b0e261c544e686c907da08d40fc83c5002a0f3210ac6291682092c42b800d134901160cf81cf0ed602f201ecf3702b24e2c36586c50d9218a470b869519da522433c822b007a20546ba829f008a09541a28cac808b0e341f68045028a0d1402c40458aa6311a01ec27d02b2004c31486950cf22ac470b810b1e6e1b2c362803d14d22ecc1038045042a0e349da8bad270a0a0a10acb4f0cf20c143b58b7301a63524af4803b07ba0852022c15927161b2c3148695045619e408586c50d92011201ed38b02b21b2c3148695045619e408586c50d9201140ac80130d923cdc36586290d2a08ac01e827d0cf22ac470b810b008609fc9c28001033e0a0e1f68c6a84ff1b2c31486c5062100f6486803d134a051213ec1590d9618a434a822b19da19ca130c1cf0acd01163148857008a117c6b38545042109563b58145169d08d613681f8844f4e4406041cb853209bc1f190f0836351ac02740b98b2612d204ec09d0171037e145962c8043037c1e68020834305e4314835d0cae215c00986290ec21ecc3448193850e2a920bfd4a9191d02869358835014105ae2ea8dab24bd051e35386a529dd04ae065805282531e94b1e89fa822f43743bd89f8820720ac32184d0815b56ec08b828d05263e1a045c35d069e1c92028c33d025500866ba802106be3d8c07d8085008a05bc028835f06ba0d5c22880050116269496784ed07a5022e314810f10ad00867b18085025202b47b18045004205bc0ba803b23de022c0818147290a057a0a3c00506b2043a081c103015904a6056834f1ec61144022830d061e02140948246825702140ba825b05560c8409083128253008444b812b04ca00a2056c70302de3d8c2288f7d015904860428089125502a6115930f062a52941548c290305021e0278087160a04fc1ac8325063a05cc3f7810d184d021e04380a9009e50e436586c502e62c1413e8c2b06da57241d28121044e0adc1a988f6810f05ac09e813702520fb44f98086825305cc05486c9009e2c1413e86cb0d8a4cf4094835f2b9230aa094c17302520d4c13d8517140e316a094c0050ec205bc15e95c901ea04d40c88ef681eb06c45d3800514ce1de45d240a982d605bc002804f23ea1eec68f89dd015256240948aa3058e0d4c1af91d90c7a315c5ec8a8901fe2dc407a8c5082530c9c68f958902b20014267938926e212ac163835301ce478c95b8ce3034102a60b5800528720fb409e8137028e021a027c04f01a202a208dc6cb0d8a1b246fd89df051102a60b7817308bd013e002802504ba0954027862902161d84221827d0236256c217842d0252362c38b93390f7602a411a412982521b2c0bf4129804a09f46f6804f0c521d8409486030d1208ac39191d9032619f433c81f90396125424e843301fe24545f141f987da49f2094c68f0c1e1b140fe8c7482370014012825d009e098434481f92c524c3c0b0816b04320c5408d82b70252043a13ec325050d08660b0816b029907e613086c5000a009412e86cb05c21a24221844502a209546f6804f0c52042c0fc86c5004a110c027810b048a0af40878137103907e61708761056e279c1f683f303f210a4218821906b20b7a0fcc60f12da07e4552886903ba2c8c4918b552ac62d4a130c005004a110c314810b26721eec68f868f2592091448c82c084bb0014558802484ab0014083402fa0f241348379071005e3b9a058c0b1016602f2120c4752c6508e6393898f0dde136c6614217955a2a64a708a50840b0b9c61b82ea838b0bc418b418f94d636ac388417f87ea1ee2093c4432715043e36286cb0ec20094364868b081e08e408784ad2c261a2435a86110532049c0bf81c5031e4cdca1c83c906120c7c4b7825106ea087c01941c581be0714777899327e507160b7845106ba0abc019418f927e063c860914d0122114489b885d22a1049e364868b004a103c11c84a3095a584c34486b50ec24dac18383c90036183c0c78217024e0994a52410f894612b4344868b092a11bc9b583c900361b2c3628ef7060e0244307810f1a161e2ca6e418fa28a41dc86091571f363c6465c8035806a3352093c01b0d961b2436280251e6e12b4b0986890d161d84060812702fe125424e914d127e328c2838790824f07b425184ad0d160c1c2c781270f160954087417f85ae07f46844127929a162a08cd51d0995044e14e818b05c903f633d868e80b3157c4cc402f971e12e43da885a800f0f3423f810d01a63e647ce802f00e211fc06983cd021a49dc0038b4d1722299c5d38b9b15b21e949c385b50225001e4d88c9d02de3e3c28f8006805f034c1e6810d08fe3e747cc86b51d82046402c8f9101fa18d423f80d3079a04345c88ba717362dc456c802f15220e6a08cc3cd021a0af414c80d308fe3b047ce81191ede2e445d38b9b16e22b642b68613073501661e6810d08fe034c9398f8b00b203f61358f5b23ea17a400385211f3d016623f810d169a2e445338ba717362dc456c87a5040a0e6c17d8818805f016444f88a30f7a1f5418c943b1f2e14b4017800727d607147cf851d1f1d03ae324806d052102860bf826f05410006050801314a6081c093800116661c347468b3a8143000459981270aae) (ReplayFast.packedGroup 6 0x37ca03ec00514de01f456f8207041600e40c58bc50b4e1e8c06e80e5038e16dc0558baf0e22048c444886b02662e541af8023026e156c2b8849f03f603642318b8b05365902099c00514de01f456f8207178a062c06e80e50b6e1c445d781231126212c4698b5681bb2f141c6813301ba2e52099c38d00fa2b7c0028a6f077a2e2c3aa88cd06be008a06ec005178a169c53792db11e64d542aa8baf11c21c641208bb880fb01f45dc817d0046155c09980dd171504ce0be802302a62dec37b813300fa2ee42ab800514de07fc0cc81b50b52232c445888910ee227429584e909d62f145de81810b39054e03e8bb902fa008c3868557000a29bc0ff8199178a16cc3cf86ef11962204395888b177a193443d8153069a0eec5c188e52c824e942e184a108ea107c5da8ba327e21a5a0bec07d177215541af817d172906060ca87630b1a1d7c3bd85c308c611d425f8bb481bb08c45e2407d978a01f45bd80dd0cd6224c4258359259a2e520a9c5a929be2e5206ec5a902a600142ad8ba300464a241af871917ce2e5203ec7a30b52054c0028a6f03fe0ecc0c0802300fa107c5d19289176a1c6406e8871257e1dec444889d04e1060637c83b30b52001453781ff0ab646420bed30516ad05c65d38b8715b205c45c8401385ce004c17a415d86364c820a7c0392c95051e3b389a2827f0b24019413d9dee11bc5324137984a169c61280051502081c09b8bfd06be0d4c61194c117d504dea5481370aaa307209bd4a9026e156c61141378e2e302400289b90b620f42072c0391dd503260118829121e00248ac82ff215502564ac81d5045225aa01acf9f1956431478e907b006a456a02ec1ed000a0b1c06086cb0d8a26941408016804b209c012403980ba00e40e1808680bb058409b813d0cfa039201cc15d012a0d7c09f835300ba0fd409b820502de4f2c097820b050e0344024836b0072051c15b811305ee1bac0648606828f058409b813d029e0c9a04ac095000a0094a358086812b04fc9e5820b02ba0d7c0b9816f06a6025419386c9028e07b414e808f0382021a0a3c161028d02561af8161027e4f2c09b813d056e0fdc33481d1012a06bc0c5849d015a16540c6415d82c204dc09e82bd029f0fdc0a3c1af010d04d6352815c825307ac14a40bb8cfa02ea08bc005022d049e15c817c823b07b40f040138026051a08dc16504e5027e112809e822f079413c40db85c6065a057c67d0441028690f80f3007e4c840f889b51039022e08e84bc80e31eec0ac8d1f0e8500f638182810dfd00e601c92ef0011008e0118ae1178e2d641da803d172e046c0388013176223cc538403d96b2008c3c48bc715c200f45e1801314e2022c47a92bf03b60694444408b978e008c570803d1786004c5388b59015e0ed43c482b716d2036c0458b8d269e02843f8408b811600f45e18bc700462b840098a7116b202bc9a18bb7056e4b8c01e8bc3178e008c570801314e22d643d18a470b462efa045c03d17862f1c0118ae1002629c45ac80af26862edc3db84e117622e9435287a303b219142d186d108ea2efa01ecbc700462b845ac803d000a2712038c0230f122f1c5708129024e2efa011c08b03462f1c5ac80230762283a011c023176216ac0388bc3000a2f845384023804600144e2808a8047008c045c0711785008e5e3820f16b2008c5b482b514e2081c09a808b0b4e045c1c688ed01de04fc07f408b96b206240454135840e2d644a780ab0196030c5c985c5176e03c44c4818301172e340c5839f276a2efa011cb5926822e34045869d004637f405585930d0101c60098a7100e22ec409a81a7172d04d60098a7100e22ec42708207056e2d645b480b3278e1a4c4468bc702471e8caaf4071829e062409182bd172e492442487e9002629c4103894f174a06042a98bbb02a657bc14d8bb701da136c93d813500e2592a0c0d2491092223c3d894a92a32164c2ca8bb726da2efa0a7c12316b22e5c5c68391029e2f1a091c12307da0adc0098a7106b20d4c47b8bbf0b2a0602091c20f056e0fb43db835906a62e3407f8b8505962d641cb8b6904de004c538812309b62edc35282330486438a091d1090246072a0c0cb5907da0adc5e387a3040e0d641a980ff29fe23dc1d88bbf0ea61dbc79988d1177655ec4478dbf0301053e2d3814e830307dc5db414fa6aa4b6c0098a7109b62edc5d281f7177504a60c087b1002629c410383ad02524b6c2908608824f004c5388bc7075a4d5496d84db174a2edc35284750996109c5dd411b97862f1c5cb8ae12756022e0028a70807b0ed410185af21ba1dec9f440018002009200ac6c9023e0512000c1590d9618a400080151056478c5a0830a802b4e2c00081590026588479b8015007a1b1436486290216385c558811b020e022a08dc263029d022e4cf826314d500060ac86c90c5206fc0ac86cb0c52215c0068001134a0a5a000c10b0c5200f442b8011001e35d440a8f37002a056400986b5143e1b2c36286c91b56063c0a78ef7133e06b433e811b294a0adc3cb8bcb0a620ea400c8000802b00f40ac80130c520e345a082d304961c2c00a808b0aa6049c6d583ed049e14c43d583e5108a22ec11c872e81174e2c00a81590d6a287c10a80130c522d0412586cb0d8a1b240458091037d022e1f183ed1682117c133808b06c2)))) (q (q (ReplayFast.packedGroup 6 0xc3458689023e00143b0802302ee006465881dc8047001c9c8800f0006043408f8005004603044bc8ef680471d4400780790d8a1b2c15e8003021a1a2c3448007000a02ec01182831a3624b45f9895519520554421889d0ee2156c0bf4023857a043408f80050ec2100c01183610546178c12b87090eb6016c104402380f21d4405d82bd000a1d841a791e317e60da44aa8ca902aa211442188bb113a008c374803b17a2091a011c76d1b7a32ca00cc0bb0d8a1b2c15e868b0d12047c0b6802b14362a4c0c882a50c89004626782bc801b000c003800f000a2b645c88ba7151a258c5d083fb12b255f48f094a90aa64e42001c6c9001e082c001800d0022522400c811f057a08b415588d900d1006601b80a28023001400680030316249c0b580072546154c0c481ed001e58b405b887f17564f42006c003023e001c00780050ec200640f692a3030e06140c4818b0aa60034095883b00de008c1e28097002200943a28190804b1c2436586c503b23482011c005041607b40f5868b0d121d841a7835d02d2159429786cb01b500360c486891202003c105801500ba0034aee4019800a003c003820b023e1d8415e86cb0d8a00640f38183043e2e4c0f18ff1032e12b4253812b0236278413b84ba80331b14365800f057a1a2c08f820b000e094402b82ab003217f40ec81fd12de042409580cb095a073200cc003001e0af41558019000e4e4407693890d921b14322808b0ac9006636486c50d961a2c34480050ec21e5c16e87be8007047c1058007001e00143b080190d121a2c15e86cb0d8a00940018285004607cc9c882512ca6015c07480670a7600a409580cb095a073400a4029805225bc50483730789008e10581e7004600b2012c1ed030e020445080eb021604aa011d62d0306129c2558ff08033003c15e86cb0d8a082c67694890032336c21c8077029e150400b40198416133c33d91d3000606ca00ac469095a18140e44011aa8a3182003c08728d6164c0b986c900720584097800f23ea001c1a78325061a0c7448985bd0d121a2cb21957502e23bdc0b4821d0d9608fc0a34007a3ea021c2c981730d9200e4007800505a200441e680071dee129cad680f501be2562008c08702e61b240028039001e1d8400384890d121a2c253801100271ecc0c94011914231bc01c83cd05a247d400280f5080602ec04a802e801f0d4c1ac82b7002200e400986c9002205bc0b9803506a61edc362827b0072084c0028161041a0d64007886700120adc1f6835f002a021c00c86890432023a00cc47f0b7e1f4c47b81aa802b2f6417b8b4c8027491c12d40118d1a009400a821307da0d643db8353001e219c1af800917b21c240099315017a0adc603801902f2154c36480110742008a012c01902ce00240028179002a0d64007886707da0d4c1af8213004a1edc433870900264c5415b8c070d9202bc0a6899f0fde00cc0644025856e084c12c86c90ed607545b8899f04b60194081401986b2003c433800907da0d7c023801506b2003c4338009056e0fb43db835f04261b14364801902f64e44a0c8129038a07a40ee8b70803300241f6835906a60d7c002807f01e6009200ac359001e219c00482b707da0d4c1af8213000a005401f892101a6243408b941904b602fc38481e9003100fe00a8359001e219c00482b707da0d4c1af8213000a00fc0ae8bc10902269c9089419026a096c17c870903d22dc40ea9582807f00143b08b930186053c0398987006100561ac800f00120adc1f687b706a6084c002817902ce080416780cd00ae001410080cd10ce1d844c480bf0e122dc4b0f962d0226075400a40119dee1f4c181830103360d2c1348ecc801f002415b83ed06b20d4c1af800d0022096c00793b102de00fc0bc8025006a011e5ec80830ccd00d61af83590069009615b87b7004a00d63db86c5054500969d886c5148606ec41f8709126d003e08f8025056e0d4c006825b001e00241f6835f006a05cc15b86c926c2023c04181dd169900d6012801100120fb43db835906a60d7c0028053006a1b140dd81f50e1100d615b80ff00a6003412d800f0d9250f40e7890f035a009c7774025856e0d4c006825b002200241f687b706b24b5c023804b004a0b0c36286c903761a343848b71028a10140ea821b02ad00ce38185bd0e1223dc0094025808e4b5c15b8353001a096c008800907da0d641af82130aca32c4951939101aa0be41a4801996e21b240ee4009800a041c019825d056200cc1f6800901de062c00c40098d9200cc20e8025056e0fb41ac835306be1ad4072800d001e096c9b085c3057612740044033804a0adc1f687b706b20d4c1af82130d6a001424482b1267a041c08581b10d8a1a243648287095a00d49c89419032e00ca01ac1cf04c600140b38443029a098401a8c07053a038c384811d01f2050c09885a901ee127453a4035839e002409e899f01b1002605e87030092002401a819b01360362012c3ed000a1d840b78165010a02240bc80250132015c049402582f202240b2816f27620adc1f687b706b20d7c002876102ba1c0c07282b1021618a43628689004a05445218263019e03141308ab31539039616282b081bb06e408c40d9958211cc17e40138026090a03ec0fb178a01f45de8595000a29bc103835f0046232c444889d036a) (q (ReplayFast.packedGroup 6 0x143b084b1095a031c0878021055601441ae8321055e015401d40038d960024362800b0d161a24001817502ca05bc00280f302f2003c3b080230026006c00a800c80271e5c1b48c6900c607f400b8d36801b0014005800f0012008c3458689000605e408f80d10ec2006c00681930025003600795c9057a000c0ba816502de0014079921f02f21d840b1806105560234019800d0bde0a1c5f285b71a59006e002800b001e002401186c5057a1a2c344800302f2047c068835d0026057c0a482ab0bfa005c00640139962007a005c00302de05e4007811f01a20024943800b069e1b2c009878b04a6006a00fd09518c9006e0a5909520fe147c4a940138d96003c15e834f000a000c943817502ca05bc0798179045602a45f98ced29121a54a508627105d002e0078009000624840ba816502de0014079921f00161e2c1368009023e0014011801305e64c54053401383f20f1433e815a80171b14365800302ea05bc007876119da008c49d8017078a265c126400981a2001400580130582002415e4013800a007c009800b0562009422193890a6229ac0148d750002006c35386291e6e2d0410a829f0fa6093c24d8114804b007c00d80290016117c01286cb0d4e0ac431482d31682133c0de806b029d00960058005003e0004014801b056218a479b80d305a6085426781ef14d61f4c05a80b329ed007e00d86cb00521a9c009800b05623cdc0028489094612c425684cf009e007c0e7810f017600943248443048a07f4322402588be154c012802708de125405680e126d609ac58c802e804b1274a5482be803f006c00582b1095a013c25184cf09621b2c01486a70d6a004c0028f37071a007c08783c9079a02ec9b5831f092a00942ae82d708be154c01a92db057d009634482b10d4e18a400287610f2e08eca9b401f80160ac4256804f0052288c002800b056218a4009801b00521b2c25184b1095a1a24027802d0d4e009422f855d010207240f282b3262225ec00f831f027d009600582b1000a18a4009801b00521b2c25184b1095a1a24027802d00623504002800b0026006c2a9838d0562128c26786cb0d4e0b5c01282bf12464b6a018c3792c91009600582b10886154c00d84ad009e12c401486b50026001479b83c5063e04c40a180f713fa00d401283c6805b1a9c35a8f370ec2286c43e8177270a0abc1b082d7000e082c19a8443013e00c401a802d13f900d6092813102860a3c07b9103192e43ea018c3c1005b04c407b81428053002c0148f7d056100a60058151002602140b7808902ea05e400d8005056218a43b09627020e06844718021021e00f402882ab00760154190401b81f6004e002800b05623cdc1f682b70d9e133c47885b1096212b4009849d009e245c0e7873a80270ac415b81388017002c01684a70946006c001808702f2004c1ae86cb0d8a297c0184013805200143b0800b00361a2c00181790d1200d4007801306c100d600d800302f2002c01684a7010e128c1a783570e0600c2019c24d27020102016c01b0006001400d800f002225ac4aa8b670756001400d86cb001e00444aa896b00162d9c1f48843113a0af40b281790d8a1a2c3448761005a00d40198cb1019e024403184b48067003c0b78175006500d63b08593033a1d440bb8a1b196100b6002801b001e00444aa802d0b2652a2016c01b000a003c008816f02ea002c0168ca90067017c1ae84b5002a0082016c0050036003c4aa896b16ce0fa4421889d108a22ec1eb81d5069e0d9c4ab400d8642003200dc00515464d7c00288e102022a8c014800b023e128c255867b08ea129c00d817901fa17c42fa80fb05820fd41f683f301e24e242a18183005a24b4012849c805b1ac43408081002e0d1407340298016001430f86c91546390c06e84a30035002e00285d50d9600142ea80a3271633b4a44800b0d4a1d84014802d0cf658940078003057a05bc46d8031022212ea016c00f002100a600285d502f2000a005c6a518de097c268806d23c63a6441589a50616049c005821f0a95009605d8eee8037047c158876111c22a8c08082c1058e133c078938926e20fcc1f684a70cf612ac0dc87bb00e2009400d892d093a58a4777402582de0d640eb870918cd006e9ca849d0b962c8a003c0390af5000e0168007004a4a8c2a981ed023e000c0078005003615f401491e10d92034c04e847f004628ac0d48b4880370094052810b0cf6001c95181ed023e000c00780050ec2121c29b86a500a6134400d83cd139201541a784370209006e085853700a6249c25380a50cf6121c2a9803300365294026403383da1a94268868b125609d421b8c830ac900b601281ed2c5a00b4014c6c9004a065400780072546154c0028a13001e000c00d83c9000e0094951811f1dee583c014402d804a07b4b1680072546154c001800f000a008c49694a912a900ae9ee846c8053003c00281ed0d8a134401189550aa61fbca544025801a001400180d30d92047c00780231466170c23f82bb169100660588019016a06da00cca4f0fe6296a006c6c9023e000c0078005001a043415e80230032154c10f8251055603c477b8955050624b45538217197a05fa00cc005001e000c36480230d961a2c344876100320d740c94023821a1fbcad7813b07a22c7a00cc0070d8a1b2c364800d001e) (ReplayFast.packedGroup 4 0x299c1609389173a1a6c991823d1bfa02ac23180b88017002c0688007001205145a6400b800e00040688009000a047c163814507da0b04005800d899e285425584a7045e55f429c400b800201f420f800514ce00345ce400781a200241588f37095a12c40038091028a002a006c7ad01ad002e000807d083e1b3c00280090582133c16383ed09623cdc1af81b502721dac0ef80d716a1001e00280010562002416383ed1e6e03443b0845f010a05bc640819f017a1dac33e8265261e529409083208007073c0a0400180060ac431480090d961b140058001096212b40d8800d0416288c003812d032e158c1578042801b002400780030002003415881b1095a128c25882bd0532047c002810f266e0f2405d831f26d600ac24a807a801b0ac40d884ad0962047c00281cf033e043c05e80bb0ed5000600586c500060ac431486cb0002003401c8a2300220a5c108878b0216359a008c0391aea073a006c00100060014004811f01a60ac431481b11c2e1dac05e85c3033d000600180050002002c00482b10c52003c068838d05a6004400680d31c2e31ac00c85bf00ea3eaa006c2b10c522d04125820b00720ac43148b4119da522470b801d00b20d041a781f88017000c15886290d9603440bc8151037e05bc04280890d8a003c15e82b10c52))) (q (ReplayFast.packedGroup 3 0x1dac0438002800f00040058179001a001c0ac400d80020014005800d05820b1c1f683f302f2047c068800906b20d7c0b78047060a23ec84c9147051a0a4c87f8fad05520282006c00500020b1c1ac89dc8017002c00081588017003400585530012000408f80d1028a0014158840f088612b425882c705820fcc1f69389044608dc0b9819e801b002c2a98009023e03440a2800100fa1eb40028a67001257b444688a725222d941668b91040e047c1f68df7169a00345ce400b8012047c0688145000e002c00784ad0962000403e811f0012001416383ed05824e245338b4d173a1dac991822f1519003e000807d000a) (q (ReplayFast.packedGroup 2 0xb1c1f683f307ea02ec08f80090006002c3b5835f06b22aec5ec81d30c79002e0038001000a0b0415584b3118e51e4a5682d48007000c05580070002001416082ad05560b1c1f683f307ea02ec08f800906be0d4c1ac808717e6074c17988fb18ae2a241248c508007001c0008005058e0fb405d811f0012) (ReplayFast.packedGroup 1 0x50012000408f800700060ac416383ed017605640d884ad09620112001c0070002001416082ad0556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38275 : (runProg 6 (evenMask 217) (s38275,get4 s38275 0) p38275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h42 h48 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7124,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4532,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5372 u86 86) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6408,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3735,Z7251,(R u76 Z172 76)⟩,⟨Z1064,(R Z4796 u86 86),Z1064,Z1064⟩,⟨Z1919,(R Z5679 u126 126),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z6618,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z380,(R Z4122 u84 84),Z7479,Z380⟩,⟨Z1306,Z5093,Z1306,Z1306⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R Z3013 u126 126),Z6782,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4310 u86 86) u126 126),Z7759,(R u15 Z622 15)⟩,⟨Z1493,(R (R Z5237 u36 36) u84 84),Z1493,Z1493⟩,⟨Z2338,Z6176,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6940,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R Z7154 u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4616,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,(R (R Z5411 u86 86) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2569 113),Z6494,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7282,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4859 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1955,(R (R Z5760 u36 36) u126 126),Z1955,Z1955⟩,⟨(R u127 Z2834 127),Z6672,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,Z7626,(R u65 Z441 65)⟩,⟨(R u92 Z1328 92),Z5139,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u42 Z2152 42),Z6042,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3062 127),(R Z6841 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4364,Z7804,Z691⟩,⟨Z1510,(R (R Z5272 u36 36) u84 84),Z1510,Z1510⟩,⟨Z2356,Z6216,Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6995,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7180,(R u65 Z63 65)⟩,⟨Z922,(R Z4708 u126 126),Z922,Z922⟩,⟨Z1817,(R Z5522 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6536,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z277,Z3864,Z7349,Z277⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4882 u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2002 u47 47),Z5794,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6720,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z502,(R (R Z4214 u36 36) u84 84),Z7709,Z502⟩,⟨(R u92 Z1371 92),(R Z5186 u126 126),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2223,Z6098,Z2223,Z2223⟩,⟨Z3111,Z6882,Z3111,Z3111⟩⟩,⟨⟨Z715,Z4424,Z7847,Z715⟩,⟨Z1538,(R (R Z5306 u84 84) u126 126),Z1538,Z1538⟩,⟨(R (R Z2399 u106 106) u126 126),Z6260,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,Z7218,(R u65 Z117 65)⟩,⟨(R Z967 u84 84),(R Z4771 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1870 u104 104),Z5561,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2690,(R Z6576 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),Z7396,(R u79 Z328 79)⟩,⟨Z1273,(R Z5071 u84 84),Z1273,Z1273⟩,⟨(R u48 Z2045 48),Z5956,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2955 113),Z6748,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4262 u86 86),Z7736,(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5210 u84 84),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u76 Z2278 76),Z6140,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3165 127),(R Z6910 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4476 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R Z5338 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6300,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7129,(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4544,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1712,(R (R Z5379 u36 36) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6416,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,Z7256,(R u76 Z182 76)⟩,⟨(R Z1074 u86 86),(R Z4816 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1924,(R Z5712 u36 36),Z1924,Z1924⟩,⟨(R u118 Z2782 118),(R Z6636 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4128 u86 86),(R Z7581 u104 104),(R u88 Z391 88)⟩,⟨(R u92 Z1315 92),(R Z5105 u36 36),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u42 Z2140 42),Z6010,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3017 u106 106) u126 126),Z6808,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4322,Z7765,(R u79 Z647 79)⟩,⟨Z1497,(R Z5249 u84 84),Z1497,Z1497⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z6945,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z7159,(R u65 Z34 65)⟩,⟨Z875,Z4632,Z875,Z875⟩,⟨Z1797,Z5418,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6504,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z244,Z3826,Z7287,Z244⟩,⟨(R u88 Z1159 88),(R Z4865 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1959,(R Z5766 u36 36),Z1959,Z1959⟩,⟨(R u127 Z2846 127),Z6686,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R Z7690 u104 104),(R u65 Z450 65)⟩,⟨Z1332,(R Z5152 u36 36),Z1332,Z1332⟩,⟨(R u42 Z2156 42),Z6062,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3085,Z6847,Z3085,Z3085⟩⟩,⟨⟨Z697,Z4372,Z7814,Z697⟩,⟨Z1514,(R Z5277 u84 84),Z1514,Z1514⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6224,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7015,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7184,(R u65 Z67 65)⟩,⟨Z934,(R Z4751 u84 84),Z934,Z934⟩,⟨Z1852,(R Z5532 u36 36),Z1852,Z1852⟩,⟨(R u113 Z2636 113),(R Z6544 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z288,Z3873,(R Z7355 u104 104),Z288⟩,⟨Z1235,(R Z4893 u126 126),Z1235,Z1235⟩,⟨Z2022,Z5823,Z2022,Z2022⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6728,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4234 u84 84),(R Z7717 u104 104),(R u15 Z525 15)⟩,⟨Z1381,(R (R Z5196 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u92 Z3115 92),Z6890,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z719,(R Z4432 u36 36),Z719,Z719⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5313 u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7224,(R u65 Z128 65)⟩,⟨Z980,(R Z4775 u84 84),Z980,Z980⟩,⟨Z1879,Z5579,Z1879,Z1879⟩,⟨(R Z2698 u84 84),Z6588,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,Z7422,(R u79 Z340 79)⟩,⟨Z1283,(R Z5075 u86 86),Z1283,Z1283⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨Z2965,Z6756,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z602 76),(R Z4270 u86 86),Z7742,(R u76 Z602 76)⟩,⟨Z1456,(R Z5220 u84 84),Z1456,Z1456⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨Z3196,Z6914,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),Z4492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),(R (R Z5342 u36 36) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2516 49),Z6312,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3397,Z7098,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7133,(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4560 u36 36),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1754,(R Z5384 u86 86),Z1754,Z1754⟩,⟨Z2541,Z6428,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7269,(R u1 Z200 1)⟩,⟨Z1084,(R Z4825 u126 126),Z1084,Z1084⟩,⟨Z1929,Z5717,Z1929,Z1929⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6650 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z406,Z4140,Z7587,Z406⟩,⟨Z1319,Z5113,Z1319,Z1319⟩,⟨(R u42 Z2144 42),Z6020,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3037 63),Z6830,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4332 u36 36),Z7782,(R u79 Z658 79)⟩,⟨Z1502,(R (R Z5258 u36 36) u84 84),Z1502,Z1502⟩,⟨Z2347,Z6200,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6983,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7164,(R u1 Z38 1)⟩,⟨Z888,(R Z4646 u126 126),Z888,Z888⟩,⟨Z1801,Z5429,Z1801,Z1801⟩,⟨(R u113 Z2577 113),Z6514,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z262,Z3830,Z7302,Z262⟩,⟨Z1171,Z4870,Z1171,Z1171⟩,⟨(R u118 Z1969 118),(R Z5777 u36 36),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2852 127),Z6698,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4191 u84 84) u86 86),Z7694,(R u42 Z466 42)⟩,⟨Z1341,Z5157,Z1341,Z1341⟩,⟨(R Z2210 u47 47),(R Z6076 u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3095 u28 28),(R Z6864 u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z705,(R Z4384 u36 36),(R Z7826 u104 104),Z705⟩,⟨Z1518,(R Z5283 u84 84),Z1518,Z1518⟩,⟨(R u42 Z2365 42),Z6236,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7026,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7195 u104 104),(R u65 Z71 65)⟩,⟨Z940,(R Z4758 u36 36),Z940,Z940⟩,⟨Z1859,(R Z5543 u36 36),Z1859,Z1859⟩,⟨(R Z2668 u36 36),Z6552,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z296 u86 86),Z3878,Z7361,(R Z296 u86 86)⟩,⟨Z1248,(R (R Z5057 u84 84) u86 86),Z1248,Z1248⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6735,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4247 u84 84),Z7723,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u92 Z1424 92),(R (R Z5200 u84 84) u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3124,Z6896,Z3124,Z3124⟩⟩,⟨⟨Z723,Z4450,Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5317 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2471 48),Z6276,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7240,Z141⟩,⟨Z1026,(R Z4782 u84 84),Z1026,Z1026⟩,⟨Z1894,(R Z5608 u36 36),Z1894,Z1894⟩,⟨(R u49 Z2717 49),Z6598,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R Z7437 u104 104),(R u79 Z346 79)⟩,⟨Z1288,(R Z5080 u86 86),Z1288,Z1288⟩,⟨(R u42 Z2089 42),Z5978,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2978,Z6763,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z606 76),(R Z4280 u86 86),(R Z7748 u104 104),(R u76 Z606 76)⟩,⟨Z1479,(R (R Z5225 u36 36) u84 84),Z1479,Z1479⟩,⟨(R Z2318 u47 47),Z6156,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3201 u54 54),Z6922,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z750 79),Z4508,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1647 88),(R Z5354 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2525 113),Z6328,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z7104,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7144,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4586 u36 36) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1761,(R Z5394 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2549 49),Z6436,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R Z7275 u104 104),(R u65 Z225 65)⟩,⟨Z1129,(R Z4849 u36 36),Z1129,Z1129⟩,⟨Z1937,(R Z5753 u36 36),Z1937,Z1937⟩,⟨Z2806,Z6658,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z4148,(R Z7612 u104 104),(R u1 Z426 1)⟩,⟨Z1324,Z5127,Z1324,Z1324⟩,⟨(R u42 Z2148 42),Z6034,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3051 127),Z6835,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4350,Z7793,Z671⟩,⟨Z1506,(R (R Z5267 u84 84) u126 126),Z1506,Z1506⟩,⟨(R u48 Z2351 48),(R Z6208 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3260 127),Z6987,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z7171,(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4688,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1812,Z5510,Z1812,Z1812⟩,⟨(R u49 Z2610 49),Z6522,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z269,Z3858,Z7343,Z269⟩,⟨(R u88 Z1218 88),Z4877,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1978,(R (R Z5782 u36 36) u126 126),Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u54 54),Z6713,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4204 u84 84),Z7702,(R u76 Z488 76)⟩,⟨(R Z1364 u28 28),Z5163,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2215 u47 47),Z6084,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3105,Z6873,Z3105,Z3105⟩⟩,⟨⟨Z710,Z4416,Z7837,Z710⟩,⟨Z1525,(R Z5300 u84 84),Z1525,Z1525⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6252,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7037,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,Z7199,(R u1 Z92 1)⟩,⟨Z962,Z4765,Z962,Z962⟩,⟨(R Z1866 u104 104),(R Z5549 u36 36),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2678,Z6560,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3885,Z7387,Z300⟩,⟨Z1260,(R (R Z5063 u36 36) u84 84),Z1260,Z1260⟩,⟨(R u48 Z2038 48),(R Z5867 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2946 113),Z6742,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4255 u86 86),Z7729,(R u79 Z555 79)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R Z5206 u84 84) u86 86),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u48 Z2248 48),Z6130,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3149,Z6901,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z731 15),(R Z4468 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5330 u36 36) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6284,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,Z7245,(R Z164 u36 36)⟩,⟨Z1046,(R Z4788 u86 86),Z1046,Z1046⟩,⟨Z1906,(R Z5662 u126 126),Z1906,Z1906⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6608,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z4040,Z7443,(R Z374 u24 24)⟩,⟨Z1296,(R Z5086 u86 86),Z1296,Z1296⟩,⟨(R Z2130 u106 106),Z5992,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2984 42),(R Z6772 u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4294 u86 86),Z7754,(R u92 (R u76 Z611 76) 92)⟩,⟨Z1483,(R Z5230 u84 84),Z1483,Z1483⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u63 Z3237 63),Z6931,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4516 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5367 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6338,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7120,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7125,(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4534,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5373 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z174,Z3739,Z7252,Z174⟩,⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1920,(R Z5708 u36 36),Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z6620,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4125 u86 86),Z7483,(R u88 Z382 88)⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨(R u42 Z2137 42),(R Z6002 u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z3014 u106 106) u126 126),Z6783,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4314,Z7760,(R u15 Z634 15)⟩,⟨Z1494,(R Z5244 u84 84),Z1494,Z1494⟩,⟨Z2339,Z6182,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z6941,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R Z7155 u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4620 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5415 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),Z6496,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7283,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z4860 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1956 118),(R Z5762 u36 36),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2837 127),Z6674,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4170,Z7629,(R u65 Z446 65)⟩,⟨(R u92 Z1329 92),(R Z5147 u126 126),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u42 Z2153 42),Z6050,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3063 127),Z6842,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R Z4366 u126 126),Z7807,Z694⟩,⟨Z1511,(R (R Z5274 u36 36) u84 84),Z1511,Z1511⟩,⟨Z2358,Z6218,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6998,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R Z7181 u104 104),(R u65 Z64 65)⟩,⟨Z923,Z4724,Z923,Z923⟩,⟨Z1846,Z5523,Z1846,Z1846⟩,⟨(R u113 Z2633 113),Z6538,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z282,Z3866,Z7350,Z282⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4889,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2015,(R Z5795 u126 126),Z2015,Z2015⟩,⟨(R u118 Z2886 118),Z6721,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4216 u36 36) u84 84),(R Z7713 u104 104),(R Z510 u106 106)⟩,⟨(R u92 Z1375 92),(R (R Z5193 u84 84) u86 86),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2224,Z6100,Z2224,Z2224⟩,⟨(R u92 Z3112 92),Z6885,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z716,Z4426,Z7850,Z716⟩,⟨(R Z1547 u86 86),(R Z5310 u84 84),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),Z6262,(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨Z3321,(R Z7046 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R Z7220 u104 104),(R u65 Z118 65)⟩,⟨Z969,(R Z4772 u84 84),Z969,Z969⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6580,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z4000,Z7412,(R u79 Z331 79)⟩,⟨Z1274,(R (R Z5072 u84 84) u126 126),Z1274,Z1274⟩,⟨Z2046,Z5960,Z2046,Z2046⟩,⟨(R u113 Z2956 113),Z6749,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4263 u86 86),Z7737,(R u76 Z595 76)⟩,⟨Z1447,(R Z5211 u84 84),Z1447,Z1447⟩,⟨(R u76 Z2288 76),(R Z6142 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3166 127),Z6911,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4480,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5339 u86 86) u126 126),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2511 49),Z6306,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,Z7081,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7130 u104 104),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4548,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1735 u36 36),(R (R Z5380 u36 36) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2538 113),Z6420,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3760,Z7264,(R u76 Z185 76)⟩,⟨Z1075,Z4818,Z1075,Z1075⟩,⟨Z1925,(R Z5714 u36 36),Z1925,Z1925⟩,⟨(R u118 Z2791 118),(R Z6640 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4130,Z7583,(R u88 Z393 88)⟩,⟨(R u92 Z1316 92),Z5106,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u42 Z2141 42),Z6012,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4326,Z7767,(R u79 Z648 79)⟩,⟨Z1499,(R Z5255 u84 84),Z1499,Z1499⟩,⟨Z2343,Z6194,Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z6960,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3561,Z7160,Z35⟩,⟨Z885,Z4640,Z885,Z885⟩,⟨Z1798,Z5419,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6508 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z247,Z3827,Z7289,Z247⟩,⟨(R u88 Z1161 88),(R Z4866 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1960 118),(R (R Z5767 u36 36) u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2847 127),Z6688,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4186 u126 126),Z7691,(R u65 Z452 65)⟩,⟨Z1333,(R Z5154 u36 36),Z1333,Z1333⟩,⟨(R u42 Z2159 42),Z6064,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3092,Z6851,Z3092,Z3092⟩⟩,⟨⟨Z702,Z4374,(R Z7819 u104 104),Z702⟩,⟨Z1515,(R Z5279 u84 84),Z1515,Z1515⟩,⟨(R u48 Z2362 48),Z6230,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3271 63),(R Z7018 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7187,(R u65 Z68 65)⟩,⟨Z935,(R Z4752 u86 86),Z935,Z935⟩,⟨Z1853,Z5540,Z1853,Z1853⟩,⟨Z2645,Z6546,Z2645,Z2645⟩⟩,⟨⟨Z291,Z3874,Z7356,Z291⟩,⟨Z1236,(R Z4897 u126 126),Z1236,Z1236⟩,⟨(R Z2024 u104 104),Z5825,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6730,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4242 u84 84),Z7718,(R u15 Z531 15)⟩,⟨Z1393,(R (R Z5197 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2237,Z6108,Z2237,Z2237⟩,⟨(R u92 Z3116 92),Z6891,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z720,Z4436,Z720,Z720⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5314 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u48 Z2465 48),Z6270,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3328,Z7050,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,Z7226,(R u65 Z129 65)⟩,⟨Z986,(R Z4776 u84 84),Z986,Z986⟩,⟨Z1885,(R Z5580 u126 126),Z1885,Z1885⟩,⟨(R Z2699 u84 84),Z6590,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z4008,Z7434,(R u79 Z341 79)⟩,⟨Z1285,(R Z5077 u86 86),Z1285,Z1285⟩,⟨(R u42 Z2084 42),Z5968,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2968 42),(R Z6757 u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4272 u86 86),Z7744,(R u92 (R u76 Z603 76) 92)⟩,⟨Z1470,(R Z5222 u84 84),Z1470,Z1470⟩,⟨Z2303,Z6150,Z2303,Z2303⟩,⟨(R Z3198 u54 54),Z6916,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),Z4494,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5349 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2517 49),Z6316,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3399,(R Z7100 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7134,(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4568 u36 36),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1757,(R Z5385 u86 86),Z1757,Z1757⟩,⟨(R u49 Z2543 49),Z6430,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,Z7271,(R u1 Z201 1)⟩,⟨Z1093,(R Z4828 u36 36),Z1093,Z1093⟩,⟨Z1931,(R Z5724 u126 126),Z1931,Z1931⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z6652 u104 104),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,Z7596,(R u1 Z414 1)⟩,⟨Z1320,(R Z5114 u126 126),Z1320,Z1320⟩,⟨(R u42 Z2145 42),Z6028,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3045 127),Z6831,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4336,Z7783,(R u79 Z659 79)⟩,⟨Z1503,(R Z5259 u84 84),Z1503,Z1503⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6984,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7166,(R u1 Z39 1)⟩,⟨Z889,(R Z4648 u126 126),Z889,Z889⟩,⟨Z1808,(R Z5464 u36 36),Z1808,Z1808⟩,⟨Z2594,Z6516,Z2594,Z2594⟩⟩,⟨⟨Z263,Z3831,Z7304,Z263⟩,⟨Z1181,Z4873,Z1181,Z1181⟩,⟨(R u118 Z1970 118),(R (R Z5778 u36 36) u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2855,Z6700,Z2855,Z2855⟩⟩,⟨⟨(R u42 Z478 42),(R Z4194 u84 84),Z7696,(R u42 Z478 42)⟩,⟨Z1355,Z5159,Z1355,Z1355⟩,⟨(R Z2211 u47 47),Z6078,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3096 u28 28),(R Z6866 u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z706,Z4388,(R Z7829 u104 104),Z706⟩,⟨Z1519,(R (R Z5284 u84 84) u126 126),Z1519,Z1519⟩,⟨(R u42 Z2367 42),Z6242,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3295 127),Z7027,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7196,Z87⟩,⟨Z941,Z4759,Z941,Z941⟩,⟨Z1860,(R Z5545 u36 36),Z1860,Z1860⟩,⟨(R Z2670 u36 36),Z6554,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z297 u86 86),Z3879,(R Z7370 u104 104),(R Z297 u86 86)⟩,⟨Z1256,(R Z5059 u84 84),Z1256,Z1256⟩,⟨Z2029,(R Z5836 u126 126),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4250 u84 84) u126 126),Z7724,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R (R Z5202 u84 84) u86 86),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4452,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2472 48),Z6278,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z147,Z3686,(R Z7241 u104 104),Z147⟩,⟨Z1027,(R (R Z4783 u84 84) u126 126),Z1027,Z1027⟩,⟨Z1896,(R Z5609 u36 36),Z1896,Z1896⟩,⟨(R u49 Z2718 49),Z6600,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z349,Z4028,Z7439,Z349⟩,⟨Z1293,(R Z5082 u86 86),Z1293,Z1293⟩,⟨Z2095,Z5986,Z2095,Z2095⟩,⟨(R u42 Z2979 42),Z6764,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4282 u86 86),(R Z7750 u104 104),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1480,(R Z5226 u84 84),Z1480,Z1480⟩,⟨(R Z2319 u47 47),Z6158,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3203 u54 54),(R Z6925 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4510 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5362 u86 86) u126 126),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2526 113),Z6330,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7106,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7146,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4588 u36 36) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5403 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2550 49),Z6438,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7277 u104 104),(R u65 Z226 65)⟩,⟨Z1141,Z4850,Z1141,Z1141⟩,⟨Z1939,(R Z5755 u36 36),Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6660,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4153,(R Z7617 u104 104),(R u65 Z434 65)⟩,⟨(R u92 Z1325 92),(R Z5128 u36 36),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u42 Z2149 42),Z6036,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3056 127),Z6836,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4352,(R Z7797 u104 104),Z688⟩,⟨Z1507,(R (R Z5268 u36 36) u84 84),Z1507,Z1507⟩,⟨(R u48 Z2352 48),Z6210,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3261 127),Z6988,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7173,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z4692 u126 126),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1813,(R Z5511 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2621 113),Z6530,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z270,Z3860,(R Z7346 u104 104),Z270⟩,⟨(R u88 Z1228 88),Z4878,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1980,(R (R Z5788 u36 36) u126 126),Z1980,Z1980⟩,⟨(R (R Z2882 u24 24) u54 54),Z6714,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z491,(R Z4206 u84 84),Z7704,Z491⟩,⟨(R Z1366 u28 28),(R Z5164 u126 126),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2217,Z6088,Z2217,Z2217⟩,⟨(R u92 Z3106 92),Z6875,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z711,(R Z4418 u126 126),Z7839,Z711⟩,⟨Z1527,(R Z5301 u84 84),Z1527,Z1527⟩,⟨(R (R Z2396 u106 106) u112 112),Z6254,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7201,(R u1 Z104 1)⟩,⟨(R Z964 u84 84),(R Z4767 u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1867 u104 104),(R (R Z5550 u36 36) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2679,Z6566,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7389,(R u15 Z308 15)⟩,⟨Z1261,(R Z5064 u84 84),Z1261,Z1261⟩,⟨(R u48 Z2039 48),(R Z5868 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2947 113),Z6744,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4258 u86 86),Z7731,(R u79 Z556 79)⟩,⟨(R u92 Z1433 92),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u48 (R u42 Z2254 42) 48),Z6132,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨(R u127 Z3162 127),Z6906,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5331 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6290,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3719,Z7247,(R (R Z165 u12 12) u36 36)⟩,⟨Z1048,(R (R Z4789 u36 36) u86 86),Z1048,Z1048⟩,⟨Z1911,(R Z5663 u36 36),Z1911,Z1911⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6610,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z377 u24 24),Z4044,Z7457,(R Z377 u24 24)⟩,⟨Z1297,(R (R Z5087 u86 86) u126 126),Z1297,Z1297⟩,⟨(R Z2131 u106 106),Z5994,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2995,Z6774,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z613 76),(R Z4296 u86 86),Z7755,(R u76 Z613 76)⟩,⟨Z1490,(R Z5232 u84 84),Z1490,Z1490⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z6935,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4520,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5368 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6346,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7121 u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7127,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4536,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5374 u36 36) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6412,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3756,Z7253,(R u76 Z176 76)⟩,⟨(R Z1071 u86 86),(R (R Z4798 u86 86) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1922,(R Z5709 u36 36),Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),Z7485,(R u88 Z385 88)⟩,⟨Z1308,Z5103,Z1308,Z1308⟩,⟨(R u42 Z2138 42),(R Z6004 u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3015 u106 106),Z6790,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4318,Z7762,(R u79 Z645 79)⟩,⟨Z1495,(R Z5245 u84 84),Z1495,Z1495⟩,⟨Z2340,Z6184,Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z6942,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7157 u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5416 u86 86) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2571 113),Z6500,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,Z7284,(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R Z4862 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1957,(R Z5763 u36 36),Z1957,Z1957⟩,⟨(R u127 Z2840 127),Z6676,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,Z7631,(R u65 Z447 65)⟩,⟨(R u92 Z1330 92),(R Z5148 u36 36),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u42 Z2154 42),Z6058,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3068,Z6843,Z3068,Z3068⟩⟩,⟨⟨Z695,(R Z4368 u126 126),Z7808,Z695⟩,⟨Z1512,(R (R Z5275 u36 36) u84 84),Z1512,Z1512⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6220,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u63 Z3268 63),Z7000,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7182,(R u65 Z65 65)⟩,⟨Z925,(R Z4728 u126 126),Z925,Z925⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u113 Z2634 113),Z6540,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3868,Z7352,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4891,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2016,Z5804,Z2016,Z2016⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6723,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z512,(R Z4222 u84 84),(R Z7714 u104 104),Z512⟩,⟨(R u92 Z1376 92),(R (R Z5194 u84 84) u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨(R u92 Z3113 92),Z6886,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z717,Z4428,Z717,Z717⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5311 u84 84) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6264,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7047,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z7222,(R u65 Z126 65)⟩,⟨Z973,(R Z4773 u84 84),Z973,Z973⟩,⟨Z1873,Z5564,Z1873,Z1873⟩,⟨(R Z2696 u84 84),Z6582,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z4002,Z7413,(R u79 Z334 79)⟩,⟨Z1280,(R Z5073 u86 86),Z1280,Z1280⟩,⟨(R u48 Z2050 48),Z5962,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2958 113),Z6751,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4266 u86 86),Z7740,(R u92 (R u76 Z599 76) 92)⟩,⟨Z1452,(R (R Z5212 u36 36) u84 84),Z1452,Z1452⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6144 u104 104),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3175 u126 126),Z6912,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4482,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5340 u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2514 49),Z6308,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,Z7096,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7131,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4550 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1750,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2539 113),(R Z6424 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3761,(R Z7265 u104 104),(R Z190 u84 84)⟩,⟨Z1081,Z4823,Z1081,Z1081⟩,⟨Z1926,(R Z5715 u36 36),Z1926,Z1926⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6642 u104 104),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4132,Z7584,(R u88 Z396 88)⟩,⟨(R u92 Z1317 92),Z5107,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u42 Z2142 42),Z6016,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3024 63),Z6817,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4328,Z7775,(R u79 Z656 79)⟩,⟨Z1500,(R Z5256 u84 84),Z1500,Z1500⟩,⟨Z2344,Z6196,Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z6970,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7162,(R u1 Z36 1)⟩,⟨Z886,Z4642,Z886,Z886⟩,⟨Z1799,Z5420,Z1799,Z1799⟩,⟨(R u113 Z2575 113),Z6510,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z255,Z3828,Z7291,Z255⟩,⟨(R u88 Z1162 88),(R (R Z4867 u36 36) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u118 Z1967 118),(R Z5774 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2849 127),Z6690,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,(R Z4188 u126 126),Z7692,Z455⟩,⟨Z1334,(R Z5155 u36 36),Z1334,Z1334⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R Z3093 u28 28),Z6858,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z703,Z4380,(R Z7822 u104 104),Z703⟩,⟨Z1516,(R Z5280 u84 84),Z1516,Z1516⟩,⟨(R u48 Z2363 48),Z6232,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7019 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7191,(R u65 Z69 65)⟩,⟨Z937,Z4754,Z937,Z937⟩,⟨Z1854,(R Z5541 u126 126),Z1854,Z1854⟩,⟨Z2647,Z6548,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u86 86),Z3875,Z7357,(R Z294 u86 86)⟩,⟨Z1238,Z4901,Z1238,Z1238⟩,⟨(R Z2025 u104 104),Z5826,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6731,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4244 u84 84),Z7719,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u92 Z1421 92),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2238,Z6110,Z2238,Z2238⟩,⟨(R u92 Z3117 92),(R Z6894 u104 104),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z721,Z4438,Z721,Z721⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5315 u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u48 Z2468 48),Z6272,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3335,Z7052,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7238,(R u65 Z130 65)⟩,⟨Z1023,(R Z4778 u84 84),Z1023,Z1023⟩,⟨Z1887,Z5584,Z1887,Z1887⟩,⟨Z2700,Z6592,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),(R Z4009 u36 36),Z7435,(R u79 Z343 79)⟩,⟨Z1286,(R (R Z5078 u36 36) u86 86),Z1286,Z1286⟩,⟨(R u42 Z2086 42),Z5970,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2969,Z6759,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4274 u36 36) u86 86),Z7745,(R u76 Z604 76)⟩,⟨Z1471,(R Z5223 u84 84),Z1471,Z1471⟩,⟨Z2312,Z6152,Z2312,Z2312⟩,⟨(R Z3199 u54 54),Z6917,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5352 u86 86),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2518 49),(R Z6324 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7136,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4572 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1759 u106 106),(R Z5387 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2544 49),Z6432,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R Z7273 u104 104),(R u1 Z213 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4837 u126 126),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1933,(R Z5731 u126 126),Z1933,Z1933⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6654,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4144,Z7604,(R u1 Z415 1)⟩,⟨Z1322,Z5115,Z1322,Z1322⟩,⟨(R u42 Z2146 42),Z6030,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3049 127),(R Z6832 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4340,Z7786,(R u79 Z660 79)⟩,⟨Z1504,(R Z5265 u84 84),Z1504,Z1504⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6204,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u127 Z3258 127),(R Z6985 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7167,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4676,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1809,(R Z5465 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6518,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z267,Z3832,Z7306,Z267⟩,⟨(R u88 Z1216 88),Z4874,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1972 u104 104),(R Z5780 u36 36),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,Z6706,Z2859,Z2859⟩⟩,⟨⟨(R Z480 u12 12),(R Z4198 u84 84),Z7700,(R Z480 u12 12)⟩,⟨Z1356,Z5160,Z1356,Z1356⟩,⟨(R Z2212 u47 47),Z6080,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3097 u28 28),(R Z6868 u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z707,Z4400,Z7833,Z707⟩,⟨Z1520,(R Z5289 u84 84),Z1520,Z1520⟩,⟨Z2368,Z6244,Z2368,Z2368⟩,⟨(R u127 Z3297 127),Z7031,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7197,Z88⟩,⟨Z960,Z4760,Z960,Z960⟩,⟨Z1864,(R Z5546 u36 36),Z1864,Z1864⟩,⟨(R Z2671 u36 36),Z6556,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z298 u86 86),Z3880,(R Z7378 u104 104),(R Z298 u86 86)⟩,⟨Z1257,(R Z5061 u84 84),Z1257,Z1257⟩,⟨(R u48 Z2032 48),Z5854,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4252 u84 84) u126 126),Z7726,(R u79 Z550 79)⟩,⟨(R u92 Z1427 92),(R (R Z5203 u84 84) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6126,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u63 Z3128 63),Z6898,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4460,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6280,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3357,(R Z7061 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3690,Z7243,(R Z162 u12 12)⟩,⟨Z1044,(R Z4785 u86 86),Z1044,Z1044⟩,⟨Z1899,(R Z5653 u36 36),Z1899,Z1899⟩,⟨(R u49 Z2719 49),(R Z6602 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z4030,Z7440,Z353⟩,⟨Z1294,(R Z5083 u86 86),Z1294,Z1294⟩,⟨Z2121,Z5988,Z2121,Z2121⟩,⟨Z2980,Z6766,Z2980,Z2980⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4290 u86 86),(R Z7751 u104 104),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1481,(R Z5227 u84 84),Z1481,Z1481⟩,⟨Z2326,Z6160,Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z6927,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4512 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z5363 u36 36) u86 86),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2527 113),Z6332,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z7118,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z7151,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4604,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5405 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2551 49),Z6446,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7278,(R u65 Z227 65)⟩,⟨Z1142,Z4851,Z1142,Z1142⟩,⟨Z1942,(R Z5758 u36 36),Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z6664,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4155,Z7622,(R u65 Z437 65)⟩,⟨(R u92 Z1326 92),(R Z5137 u126 126),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u42 Z2150 42),Z6038,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3057 127),Z6838,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4360,(R Z7799 u104 104),Z689⟩,⟨Z1508,(R (R Z5269 u36 36) u84 84),Z1508,Z1508⟩,⟨(R u42 Z2354 42),Z6212,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3263 127),Z6989,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,Z7175,(R u1 Z45 1)⟩,⟨(R Z915 u86 86),Z4700,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1814,Z5519,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z6532,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z272,Z3861,Z7347,Z272⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4880,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1989,Z5790,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u54 54),Z6715,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4210 u84 84),(R Z7705 u104 104),(R u76 Z496 76)⟩,⟨(R u92 Z1369 92),Z5167,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2218,Z6090,Z2218,Z2218⟩,⟨(R u92 Z3107 92),Z6878,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z712,(R Z4420 u126 126),Z7841,Z712⟩,⟨Z1529,(R Z5304 u84 84),Z1529,Z1529⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),Z6256,(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,Z7216,(R u65 Z115 65)⟩,⟨(R Z965 u84 84),(R (R Z4768 u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1868,Z5557,Z1868,Z1868⟩,⟨Z2684,Z6568,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z309 15),Z3978,Z7391,(R u15 Z309 15)⟩,⟨Z1262,(R Z5065 u84 84),Z1262,Z1262⟩,⟨Z2040,(R Z5872 u126 126),Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6745,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4259 u86 86),(R Z7734 u104 104),(R u79 Z557 79)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5208 u84 84),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2276,Z6136,Z2276,Z2276⟩,⟨(R u127 Z3163 127),Z6907,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4472,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5332 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6292,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3375,Z7071,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3722,Z7249,(R (R Z166 u12 12) u36 36)⟩,⟨Z1049,(R Z4790 u86 86),Z1049,Z1049⟩,⟨Z1912,(R Z5664 u36 36),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6612,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4046 u126 126),(R Z7470 u104 104),(R Z378 u24 24)⟩,⟨Z1298,Z5088,Z1298,Z1298⟩,⟨(R Z2133 u106 106),Z5996,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3006,Z6775,Z3006,Z3006⟩⟩,⟨⟨Z618,(R Z4306 u86 86),Z7756,Z618⟩,⟨Z1491,(R Z5233 u84 84),Z1491,Z1491⟩,⟨Z2330,Z6172,Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6936,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4522,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6348,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7128,(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4542,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5376 u36 36) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3758,Z7254,(R u76 Z178 76)⟩,⟨(R Z1072 u86 86),Z4815,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1923,(R Z5711 u36 36),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6632 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,(R Z4127 u86 86),Z7578,Z390⟩,⟨(R Z1314 u28 28),Z5104,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u42 Z2139 42),Z6008,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6792,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4320,Z7763,(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5248 u36 36) u84 84),Z1496,Z1496⟩,⟨Z2341,Z6190,Z2341,Z2341⟩,⟨(R u127 Z3251 127),Z6943,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7158,(R u65 Z32 65)⟩,⟨Z864,Z4630,Z864,Z864⟩,⟨Z1796,(R (R Z5417 u86 86) u126 126),Z1796,Z1796⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6502,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7286,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R Z4863 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1958 118),(R Z5765 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2841 127),Z6680,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4178,Z7689,(R u65 Z449 65)⟩,⟨Z1331,(R Z5149 u36 36),Z1331,Z1331⟩,⟨(R u42 Z2155 42),Z6060,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3071,Z6844,Z3071,Z3071⟩⟩,⟨⟨Z696,Z4370,Z7811,Z696⟩,⟨Z1513,(R (R (R Z5276 u36 36) u84 84) u126 126),Z1513,Z1513⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6222,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u63 Z3269 63),Z7013,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7183,(R u65 Z66 65)⟩,⟨Z926,(R Z4732 u126 126),Z926,Z926⟩,⟨Z1848,(R Z5531 u126 126),Z1848,Z1848⟩,⟨(R u113 Z2635 113),(R Z6542 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z286,Z3871,Z7354,Z286⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4892,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2019,(R Z5810 u126 126),Z2019,Z2019⟩,⟨(R u88 Z2892 88),Z6727,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4232 u84 84),(R Z7715 u104 104),(R u15 Z524 15)⟩,⟨(R u92 Z1377 92),(R (R Z5195 u84 84) u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2235,Z6104,Z2235,Z2235⟩,⟨Z3114,Z6888,Z3114,Z3114⟩⟩,⟨⟨Z718,(R Z4430 u36 36),Z718,Z718⟩,⟨(R Z1549 u126 126),(R (R Z5312 u84 84) u126 126),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7223,(R u65 Z127 65)⟩,⟨Z974,(R (R Z4774 u36 36) u84 84),Z974,Z974⟩,⟨Z1874,Z5575,Z1874,Z1874⟩,⟨(R Z2697 u84 84),Z6584,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z4004,Z7417,(R u79 Z335 79)⟩,⟨Z1282,(R Z5074 u86 86),Z1282,Z1282⟩,⟨(R Z2053 u36 36),Z5964,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2961,Z6753,Z2961,Z2961⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4267 u86 86),(R Z7741 u104 104),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1454,(R Z5213 u84 84),Z1454,Z1454⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3190,Z6913,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z745 79),Z4484,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1629 u28 28),(R Z5341 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2515 49),Z6310,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7132,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4552 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1751,(R Z5382 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3762,Z7267,Z194⟩,⟨Z1082,Z4824,Z1082,Z1082⟩,⟨Z1928,(R (R Z5716 u36 36) u126 126),Z1928,Z1928⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6644 u104 104),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z401 u104 104),Z4138,Z7585,(R Z401 u104 104)⟩,⟨(R u92 Z1318 92),Z5112,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u42 Z2143 42),Z6018,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3025 63),Z6829,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4330 u36 36),(R Z7776 u104 104),(R u79 Z657 79)⟩,⟨Z1501,(R (R Z5257 u84 84) u126 126),Z1501,Z1501⟩,⟨Z2345,Z6198,Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z6982,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7163,(R u1 Z37 1)⟩,⟨Z887,Z4644,Z887,Z887⟩,⟨Z1800,(R Z5421 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2576 113),Z6512,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z261,Z3829,Z7296,Z261⟩,⟨(R u88 Z1165 88),Z4868,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1968,(R Z5776 u36 36),Z1968,Z1968⟩,⟨(R u127 Z2850 127),Z6692,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,(R (R Z4190 u84 84) u86 86),Z7693,Z459⟩,⟨Z1339,(R (R Z5156 u36 36) u126 126),Z1339,Z1339⟩,⟨Z2191,Z6072,Z2191,Z2191⟩,⟨(R Z3094 u28 28),Z6862,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z704,(R Z4382 u36 36),(R Z7824 u104 104),Z704⟩,⟨Z1517,(R Z5282 u84 84),Z1517,Z1517⟩,⟨(R u48 Z2364 48),Z6234,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3273 63),Z7023,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7192,(R u65 Z70 65)⟩,⟨Z939,Z4757,Z939,Z939⟩,⟨Z1858,(R Z5542 u36 36),Z1858,Z1858⟩,⟨Z2665,Z6550,Z2665,Z2665⟩⟩,⟨⟨Z295,Z3876,Z7358,Z295⟩,⟨Z1247,(R Z4902 u126 126),Z1247,Z1247⟩,⟨(R Z2027 u104 104),(R Z5831 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6733,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4246 u84 84),Z7722,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R Z5199 u84 84) u86 86),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2240,Z6112,Z2240,Z2240⟩,⟨Z3118,Z6895,Z3118,Z3118⟩⟩,⟨⟨Z722,Z4448,Z722,Z722⟩,⟨Z1553,(R Z5316 u86 86),Z1553,Z1553⟩,⟨(R u48 Z2469 48),Z6274,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7239,Z139⟩,⟨Z1025,(R Z4781 u84 84),Z1025,Z1025⟩,⟨Z1893,(R Z5586 u126 126),Z1893,Z1893⟩,⟨(R u49 Z2713 49),Z6597,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4012 u36 36),Z7436,(R u79 Z344 79)⟩,⟨Z1287,(R Z5079 u86 86),Z1287,Z1287⟩,⟨(R u42 Z2087 42),Z5972,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2977 42),Z6760,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4276 u36 36) u86 86),Z7747,(R u92 (R u76 Z605 76) 92)⟩,⟨Z1478,(R Z5224 u84 84),Z1478,Z1478⟩,⟨(R Z2316 u47 47),Z6154,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3200,Z6921,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),Z4504,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1646 88),(R (R Z5353 u36 36) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2524 49),Z6326,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7102,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7139,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4580 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1760 u106 106),(R (R Z5389 u86 86) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2545 49),Z6434,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R Z7274 u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4839 u36 36),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1935,(R Z5746 u126 126),Z1935,Z1935⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6656,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z423 1),Z4146,Z7611,(R u1 Z423 1)⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨(R u42 Z2147 42),Z6032,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3050 127),Z6834,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z4348,Z7790,Z669⟩,⟨Z1505,(R Z5266 u84 84),Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R Z6206 u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3259 127),Z6986,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7169,(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4684,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1810,Z5509,Z1810,Z1810⟩,⟨(R u49 Z2598 49),Z6520,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3854,Z7331,Z268⟩,⟨(R u88 Z1217 88),(R Z4875 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1977,(R Z5781 u36 36),Z1977,Z1977⟩,⟨(R Z2880 u54 54),Z6708,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4202 u84 84),Z7701,(R u76 Z486 76)⟩,⟨(R Z1363 u28 28),Z5162,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2214 u47 47),Z6082,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u92 Z3101 92),Z6870,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z708,Z4414,Z7836,Z708⟩,⟨Z1521,(R Z5290 u84 84),Z1521,Z1521⟩,⟨Z2383,Z6250,Z2383,Z2383⟩,⟨(R u127 Z3299 127),Z7033,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7198,(R u1 Z91 1)⟩,⟨Z961,Z4763,Z961,Z961⟩,⟨(R Z1865 u104 104),(R Z5548 u36 36),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2673 u36 36),Z6558,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z299 u86 86),Z3881,(R Z7380 u104 104),(R Z299 u86 86)⟩,⟨Z1259,(R Z5062 u84 84),Z1259,Z1259⟩,⟨Z2034,(R Z5856 u126 126),Z2034,Z2034⟩,⟨(R u113 Z2943 113),(R Z6741 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),Z7727,(R u79 Z551 79)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R Z5205 u84 84) u86 86),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u42 Z2245 42),Z6128,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3140 63),Z6900,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4466 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5329 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6282,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3710,Z7244,(R (R Z163 u12 12) u36 36)⟩,⟨Z1045,(R Z4787 u86 86),Z1045,Z1045⟩,⟨Z1901,Z5654,Z1901,Z1901⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6604 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z366,Z4032,Z7441,Z366⟩,⟨Z1295,(R Z5085 u86 86),Z1295,Z1295⟩,⟨Z2122,Z5990,Z2122,Z2122⟩,⟨(R u42 Z2981 42),Z6768,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4292 u86 86),(R Z7753 u104 104),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1482,(R Z5229 u84 84),Z1482,Z1482⟩,⟨Z2327,Z6166,Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z6929,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4514 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R Z5365 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6336,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7152 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4610,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5406 u86 86),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6448,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z7279,(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4858 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1948 u54 54),(R Z5759 u36 36),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,Z7624,(R u65 Z440 65)⟩,⟨(R u92 Z1327 92),(R Z5138 u36 36),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u42 Z2151 42),Z6040,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3061 127),Z6840,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4362,(R Z7800 u104 104),Z690⟩,⟨Z1509,(R (R Z5271 u36 36) u84 84),Z1509,Z1509⟩,⟨(R u42 Z2355 42),Z6214,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3265 63),Z6991,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7177,(R u65 Z62 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z6534,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3863,Z7348,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4881,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2001 u47 47),Z5793,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2884 u24 24),Z6716,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4212 u84 84),Z7708,(R u76 Z497 76)⟩,⟨(R u92 Z1370 92),Z5169,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2219,Z6092,Z2219,Z2219⟩,⟨(R u92 Z3110 92),Z6880,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z714,Z4422,Z7845,Z714⟩,⟨Z1532,(R Z5305 u84 84),Z1532,Z1532⟩,⟨(R (R Z2398 u112 112) u126 126),Z6258,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3319,Z7043,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7217,(R u65 Z116 65)⟩,⟨(R Z966 u84 84),(R Z4770 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1869 u104 104),(R Z5558 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2687,Z6572,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u84 84),Z7392,(R u15 Z320 15)⟩,⟨Z1268,(R Z5070 u84 84),Z1268,Z1268⟩,⟨(R u48 Z2044 48),Z5954,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2953 113),Z6747,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4260 u86 86),Z7735,(R u76 Z593 76)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z5209 u84 84),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u76 Z2277 76),Z6138,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3164 127),Z6909,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4474 u36 36),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5337 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6298,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7075 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3733,(R Z7250 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z1063,(R Z4791 u86 86),Z1063,Z1063⟩,⟨Z1918,(R (R Z5671 u36 36) u126 126),Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6616,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4048 u126 126),(R Z7471 u104 104),(R Z379 u24 24)⟩,⟨Z1305,Z5090,Z1305,Z1305⟩,⟨(R Z2134 u106 106),Z5998,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6778,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u86 86),Z7758,(R u15 Z621 15)⟩,⟨Z1492,(R (R Z5234 u84 84) u126 126),Z1492,Z1492⟩,⟨Z2331,Z6174,Z2331,Z2331⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6939 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4524,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6406,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z7123,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38275 ok38275)
