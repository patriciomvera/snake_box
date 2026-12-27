import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s37688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 765688905285795852) (lf 57349)) (node (lf 1564827) (lf 981886984287633466) (lf 107759119564868) (lf 1564827)) (node (lf 57729259986953) (lf 1008926174976098350) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 122607492284454) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033517067) (lf 3162467) (lf 765693307493105684) (lf 5033517067)) (node (lf 1351139264859291660) (lf 1135039058432458864) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7583899665) (lf 8043708263219759530048) (lf 7583899665) (lf 7583899665)) (node (lf 16980549861) (lf 120959098388572) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 108858631045156) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8855139800492854706200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 122604941836296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 12818645080) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959644171) (lf 105564055535660) (lf 9003074050948594499626) (lf 3959644171)) (node (lf 1564855) (lf 9150485866255372320796) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1062972117002059788) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 103365501861896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3506497) (lf 1098955282677284876) (lf 1204359)) (node (lf 10805813393) (lf 1080969474624847936) (lf 1062960569982451786) (lf 10805813393)) (node (lf 1646788) (lf 8043681235024925491252) (lf 1646788) (lf 1646788)) (node (lf 16175194343) (lf 14966128678) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997286160605194) (lf 3408241) (lf 1062952876085444628) (lf 9887652997286160605194)) (node (lf 12953444497) (lf 7084252365015470014480) (lf 12953444497) (lf 12953444497)) (node (lf 16309248211) (lf 8855401035659521736776) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 107758515585092) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 107212584615960) (lf 93464394285094) (lf 10182836931263069331460)) (node (lf 1581209) (lf 1008906382290108440) (lf 1581209) (lf 1581209)) (node (lf 123709890977949) (lf 108858027065352) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 129755190755432) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 819750800632234030) (lf 9002920932959310135346) (lf 51129505521677)) (node (lf 680003) (lf 819754091852234796) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1004410478975811604) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 1098976173398310920) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1098981672567603212) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1080973872671359048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 1080987067951743028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 1004423674591936554) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 3539321) (lf 9003074038853966594068) (lf 5301723147)) (node (lf 133603213615283) (lf 8855247882485865283600) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184259220) (lf 9150548944137946316878) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615731) (lf 122608834773062) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 1134996726496591896) (lf 134153036005414) (lf 1677910035)) (node (lf 138001394393259) (lf 1080987066072694808) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 134155384815624) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 76971719622664) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682637) (lf 864790095440904244) (lf 107764756840516) (lf 121506840682637)) (node (lf 1613957) (lf 1116998268757737516) (lf 1613957) (lf 1613957)) (node (lf 108807751488355205487820872) (lf 1098959680724262932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 1098986069003108360) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 882786895388770324) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 123159664943190) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129757137633420) (lf 1135030263614505014) (lf 129757137633420) (lf 129757137633420)) (node (lf 16309182643) (lf 122607492595762) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 3539327) (lf 945853783786012708) (lf 1140957193)) (node (lf 1387172460461588500) (lf 1008919575892967440) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108007568553951430) (lf 1117015867252473942) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 981891931620196380) (lf 103365502238762) (lf 1253401)) (node (lf 139101174472885) (lf 1134992876326191132) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 909832137485139980) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 93461307228168) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 927841589735833654) (lf 120958896275544) (lf 778273)) (node (lf 127008023044231) (lf 1117024657037197356) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 12818513956) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 120953259130888) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 76971719819276) (lf 90119)) (node (lf 1826967) (lf 1116994973108994106) (lf 1098986069003403332) (lf 1826967)) (node (lf 57730333745221) (lf 6863008549512073887796) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980517101) (lf 122608700391462) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3178857) (lf 7231925398996240449556) (lf 13624254603)) (node (lf 61026049810471) (lf 6641512492847125954576) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1008926176184057920) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 129755191410796) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 900827137522073616) (lf 115455700910116) (lf 12013756563)) (node (lf 16577388723) (lf 123155503218712) (lf 16577388723) (lf 16577388723)) (node (lf 8191345281055680184474) (lf 14965571592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 129749620613208) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 109964249595948) (lf 103366039240754) (lf 10537361547)) (node (lf 175930450911294) (lf 1008919576698273820) (lf 175930450911294) (lf 175930450911294)) (node (lf 1876069) (lf 105013292859412) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 93464394285064) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3195205) (lf 9002776796880513089548) (lf 1597579)) (node (lf 15100813465) (lf 1135014321366990912) (lf 120953259130968) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 7896134304032744914996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 134148203995174) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 3506545) (lf 8707745989688981749780) (lf 9731940491)) (node (lf 1974417) (lf 810727101253910544) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 8855419050058031251528) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393833) (lf 107764958167108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 837759151089598488) (lf 103366038798374) (lf 10537312403)) (node (lf 1116998272919437464) (lf 7896107267041817853976) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 16980353243) (lf 12818513928) (lf 16980353243) (lf 16980353243)) (node (lf 1007679) (lf 134148204068959) (lf 1007679) (lf 1007679))) (node (node (lf 10478164982626875817996) (lf 900815587817930787) (lf 1062947375842787378) (lf 10478164982626875817996)) (node (lf 1728707) (lf 123157382332460) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1004418175557320724) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 115461338054664) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 909804097522712588) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 1117002671837872200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906611403) (lf 9298239976024551850036) (lf 15906611403) (lf 15906611403)) (node (lf 7852679219) (lf 1062972119015325738) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 3391869) (lf 5905891364) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 1008906381753237520) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 9150566958536455831630) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 1004418179181199434) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175955) (lf 85766403620892) (lf 120952453791782) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 9298239960631389061144) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 122604942032908) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 1098955282677071880) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 981883685752750132) (lf 945864786016092230) (lf 121508719730837)) (node (lf 56630687883271) (lf 1080973869248479276) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860044872) (lf 105014769303588) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 108858631045128) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 1098959680723779604) (lf 9740205138888510980100)) (node (lf 129204361715851) (lf 123159933640794) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 9298059835337991585850) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867109) (lf 1062972119552196658) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170764) (lf 119857706909763) (lf 107764756545572) (lf 87970662170764)) (node (lf 103915996995733) (lf 1008926172962832400) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 1135030266030424154) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492573) (lf 990907373118521426) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48930482233353) (lf 1116982328255512604) (lf 1098981674580869162) (lf 48930482233353)) (node (lf 1135012671898730676) (lf 7600869292068403839004) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 106994141370981130044981282) (lf 1004418175020449804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 108856349065224) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 123157517459510) (lf 120958896373852) (lf 188431)) (node (lf 8486466154191170060422) (lf 9150395804158429397038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 122610311200804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 1099008059235991560) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 1098955282677268492) (lf 286731)) (node (lf 1318945) (lf 927847087293972544) (lf 990900775847395398) (lf 1318945)) (node (lf 5973286921) (lf 9150422829054728552500) (lf 5973286921) (lf 5973286921)) (node (lf 7584211051) (lf 115461539381286) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3309929) (lf 9002812830075578630164) (lf 13624500363)) (node (lf 11745452175) (lf 7895891089861657165840) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 7896134315027861192776) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 134155385405556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 123158389719056) (lf 134148203937828) (lf 1220629)) (node (lf 1581239) (lf 7379508360984463310872) (lf 1581239) (lf 1581239)) (node (lf 1810525) (lf 122606955347976) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 134155384815704) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 15033720876) (lf 7748515314347014651954) (lf 14698111123)) (node (lf 12953559201) (lf 1117015863360159772) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 860280997248581652) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1098971775351734280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3342661) (lf 801717705391882252) (lf 1089541)) (node (lf 1335331) (lf 981894680869027912) (lf 134148204068952) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 9298086853637220974644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 103365502296106) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 3309941) (lf 945837291514511380) (lf 10537279629)) (node (lf 32439284441139) (lf 1080943082922672144) (lf 32439284441139) (lf 32439284441139)) (node (lf 14161584277) (lf 1117015866312949832) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515480) (lf 1062957271447494724) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10268876933) (lf 963877532842246168) (lf 1062947375842476070) (lf 10268876933)) (node (lf 67623924883483) (lf 9298059816646293913624) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980386013) (lf 122610311200776) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 666609712007053320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 981880387217866798) (lf 1062947375842918450) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 900819985864507436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 1004423673115541524) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 129754989428744) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1062926485121859596) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 123159128072270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832672909) (lf 1008911881861595190) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 103366039167026) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3506557) (lf 103365501861924) (lf 11745222795)) (node (lf 1482805) (lf 7600959357463881646096) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1135030265225117774) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 990902975072010314) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 1062970465587003430) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 864776894657429532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 860280996711710732) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 801722100888010760) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 1080962877555081268) (lf 1062958376327938118) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 1080977167783411756) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 12819333156) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 111057654333448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3490139) (lf 882786895388786708) (lf 1138699)) (node (lf 1053944578863022218) (lf 1135026965952036954) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 7600959383852160712768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 107764958855236) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 734170311808974864) (lf 12617318436) (lf 3422724115)) (node (lf 16443220149) (lf 1135030261064368144) (lf 16443220149) (lf 16443220149)) (node (lf 66526426767385) (lf 1135043460572610680) (lf 66526426767385) (lf 66526426767385)) (node (lf 14020102025499227553884) (lf 122609640210514) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330573015638421438472) (lf 95668450738220) (lf 909820590197129258) (lf 10330573015638421438472)) (node (lf 1135012671898681500) (lf 9150395794262824747036) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876163) (lf 990896930777956364) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 129749620129800) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 134153036005480) (lf 86441664369572614215221262)) (node (lf 48933166964805) (lf 7600959373956556062766) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792429613) (lf 129755190755364) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440943) (lf 6567707499954620760076) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 882782497342275596) (lf 1204357)) (node (lf 2214797329) (lf 981891934036115520) (lf 1098987168515031110) (lf 2214797329)) (node (lf 13490503876) (lf 8855301945472603127860) (lf 13490503876) (lf 13490503876)) (node (lf 7449960527) (lf 14965997606) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 3244397) (lf 945859285773598740) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 9150269686876188377104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 9150512912042392404040) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 1134996725959720976) (lf 134148204068900) (lf 10182728842672787832836)) (node (lf 16711606425) (lf 8855247886883911794712) (lf 16711606425) (lf 16711606425)) (node (lf 191323345494044) (lf 14966816776) (lf 191323345494044) (lf 191323345494044)) (node (lf 9445872510601273245884) (lf 1062970465587028060) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 136347495456812) (lf 7748524321546269409330) (lf 8043618171440365453450)) (node (lf 1597507) (lf 837765192095219756) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 105015978131476) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 945853783786012680) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 103363488972812) (lf 4630585349)) (node (lf 417827) (lf 123158725419080) (lf 1099008059235991656) (lf 417827)) (node (lf 15772377291) (lf 9298122882434240004148) (lf 15772377291) (lf 15772377291)) (node (lf 8657969257) (lf 1004410480452206634) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140973575) (lf 3424633) (lf 1098959680724205588) (lf 1140973575)) (node (lf 63225878454323) (lf 7379508356586416799760) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482261) (lf 9298276015816687157320) (lf 16443482261) (lf 16443482261)) (node (lf 16712130805) (lf 1099000917779185732) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147990677) (lf 123158389784600) (lf 12617187366) (lf 12147990677)) (node (lf 103916399648939) (lf 1008923974476415000) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 129755190755336) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 103363488350216) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 1116988376039227438) (lf 909834889485434948) (lf 88521223348365)) (node (lf 15369576645) (lf 1116994970222805036) (lf 15369576645) (lf 15369576645)) (node (lf 135255904018630) (lf 1062954525352886292) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440925) (lf 107758045659144) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 9003074034455920082956) (lf 4765048839)) (node (lf 1400875) (lf 1117005970372755534) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 1008919578443104310) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 3408255) (lf 1098971775351734308) (lf 13892968591)) (node (lf 64324987297813) (lf 8855337954478412857360) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 8855419057754612645974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 122609103339594) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 900827138327379996) (lf 846774597889441834) (lf 12282159239)) (node (lf 103916399665309) (lf 981870486713892892) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564941984) (lf 105015978065932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 81370839941128) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 878304194132918326) (lf 111063291723850) (lf 270363)) (node (lf 118210990497927) (lf 1080983764853276716) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 122608700391460) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 120952453791752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 1062930883167961108) (lf 5033271307)) (node (lf 59926403964941) (lf 136354475827320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 122609640898642) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570256915) (lf 783715955024183312) (lf 107759119400996) (lf 5570256915)) (node (lf 1499191) (lf 702645107706527768) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 12818571352) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 1099000918718709842) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 100066497314860) (lf 1098971775352111146) (lf 1269787)) (node (lf 516151) (lf 7600959364060951412764) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 76972794044428) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 107756703236104) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 900827140340645946) (lf 909834882774548548) (lf 1564833)) (node (lf 7047028807) (lf 9150485876150976970798) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314407980) (lf 134155384815652) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 666609717644263436) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 801717702841630732) (lf 90117)) (node (lf 1826971) (lf 123157785894970) (lf 1062957271447437380) (lf 1826971)) (node (lf 5973286981) (lf 1080987067549089838) (lf 5973286981) (lf 5973286981)) (node (lf 16980484331) (lf 12819333158) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3195235) (lf 8707628896098669903892) (lf 9597722763)) (node (lf 1351139264859242508) (lf 1135043456478969976) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 184725470298184) (lf 1008919579114192960) (lf 184725470298184) (lf 184725470298184)) (node (lf 16980549813) (lf 122610311987292) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 111056580591652) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 837753097467297816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 105013292728328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 6980100184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107389979) (lf 105557613084716) (lf 882808893003563058) (lf 6107389979)) (node (lf 1564847) (lf 9298059818845317169180) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1098983321835044876) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 882798990016725000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3522881) (lf 846770197829599244) (lf 1335431)) (node (lf 12953329821) (lf 1080971125838446656) (lf 1098989367538286666) (lf 12953329821)) (node (lf 1663051) (lf 1008916279773954100) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 129755190755366) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 1098981673104474132) (lf 9887652997285959254020)) (node (lf 16174669969) (lf 7379400270195359711248) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 9150548940839411433544) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 122608700555332) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 783715955561054232) (lf 93465468026918) (lf 86321931657363)) (node (lf 2040001) (lf 1008908581313396760) (lf 2040001) (lf 2040001)) (node (lf 1810651) (lf 111063492804616) (lf 1810651) (lf 1810651)) (node (lf 1007735) (lf 129749620686943) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 945853785262669874) (lf 51129237020685)) (node (lf 1614019) (lf 837768490630152236) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 107764756545544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 882782498684698636) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 1080973869248479299) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14832722117) (lf 1117015864970772532) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 105014769811498) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 3187075) (lf 93461307244580) (lf 3154239495)) (node (lf 102816619585683) (lf 9150395787665754980368) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154513055892) (lf 9298122896727891165262) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615723) (lf 122608834904134) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 1135014318682636312) (lf 107758045659174) (lf 1677910023)) (node (lf 102816351084699) (lf 1117015863091724312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 860268902083624972) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 990868890009567240) (lf 2056383) (lf 2056383))) (node (node (lf 121508719763613) (lf 900827139937992756) (lf 1062957276816310340) (lf 121508719763613)) (node (lf 1630279) (lf 927851479636181036) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1099000914557960212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 909835981346619400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271621) (lf 3178841) (lf 81369766330388) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 123159665205334) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 7896107285733515526202) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1004423675128807474) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 89620667195420) (lf 97862440861732) (lf 10035172900632860393480)) (node (lf 12685058227) (lf 9150512881256066826256) (lf 12685058227) (lf 12685058227)) (node (lf 999917328870719638) (lf 1135030265761988694) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 115461539430482) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 123156242333724) (lf 990895283523780650) (lf 13745439023113)) (node (lf 139101174472861) (lf 1008901984511967260) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 909804096918732812) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 97859890610184) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 963877534855512118) (lf 12617318488) (lf 221207)) (node (lf 8486466157489772093634) (lf 1135039055815114796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 6376063012) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1062970465587003400) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 990868890009763852) (lf 155655)) (node (lf 1564815) (lf 1116999922454822970) (lf 9003074065242245660740) (lf 1564815)) (node (lf 48933166948361) (lf 1008906384169156660) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484325) (lf 122608834625574) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3211625) (lf 801722103438393364) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 7084234350616960499728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 1080987068757049408) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 129757338894444) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 120952453791780) (lf 14161240211)) (node (lf 16577388695) (lf 1080947480969183256) (lf 16577388695) (lf 16577388695)) (node (lf 9224371956933029675162) (lf 12818104328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 129757338239064) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 113260637044780) (lf 1062952878098710578) (lf 12550643867)) (node (lf 1441222253865320480) (lf 1008923974744850460) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315726437) (lf 122605478903828) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 990885382684229640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3227973) (lf 846774595876175884) (lf 1335443)) (node (lf 15100813457) (lf 927851479636181059) (lf 1062970465587003480) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 8043708256622689763380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 134155384815654) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 3539313) (lf 9002893894868871446548) (lf 10537246859)) (node (lf 16174817425) (lf 900799095143497744) (lf 16174817425) (lf 16174817425)) (node (lf 16443482323) (lf 9150566955237920948296) (lf 16443482323) (lf 16443482323)) (node (lf 66528440295513) (lf 107759119622212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147925139) (lf 878307490654584856) (lf 882803388063301670) (lf 12147925139)) (node (lf 1531963) (lf 8043681219631762702360) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 6376062984) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 134155384815720) (lf 974959) (lf 974959))) (node (node (lf 10478164980977407000588) (lf 900815587818102830) (lf 1098976173398622258) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1080962874132037676) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 105013293285396) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 12617187336) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 945832894541742092) (lf 13221666949)) (node (lf 30239724199943) (lf 1135017068199903304) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722061) (lf 9298276004821570879540) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 1098983323848310826) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 3416479) (lf 6979633188) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 9150422809263519252496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 9298140911126400680014) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 111063492919370) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 6980042790) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 9298275989428408090648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 105012756004876) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 81366276538376) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 981891933230809140) (lf 108864268337222) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 1117002666804314156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860028488) (lf 122606955348004) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 1062958370958917640) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143286557491204) (lf 3359067) (lf 765693303332323348) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 1080983768276009050) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644899552838074382) (lf 1008923976758116410) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 1098983324385181746) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 15033983011) (lf 108864268189732) (lf 1204243)) (node (lf 134702859460787) (lf 9150566924451595370512) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573015638421454868) (lf 1116999920441557020) (lf 882798991359115306) (lf 10330573015638421454868)) (node (lf 9298023808194401697948) (lf 7896017197248293535772) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892581) (lf 105012756414476) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 5905874952) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 123158390030390) (lf 1062970470955843676) (lf 778263)) (node (lf 8486466157489704943750) (lf 1008906383766503470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 12818645028) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 666609713080860684) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 765688905285812236) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 927848738507571264) (lf 108858631192646) (lf 2214830105)) (node (lf 7047028745) (lf 7600923348458071916596) (lf 7047028745) (lf 7047028745)) (node (lf 7584211047) (lf 122609640030246) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 882808890990297108) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 8043465042451602014224) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 8043708267617806041160) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 1080953530431176720) (lf 120953259130916) (lf 29138736029715)) (node (lf 16711688375) (lf 7600869289869380583448) (lf 16711688375) (lf 16711688375)) (node (lf 68725718605853) (lf 105015306240008) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 120959097700444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 15033983020) (lf 882803389405626418) (lf 12550627467)) (node (lf 17248559293) (lf 1135030261869674524) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 1004396185324437524) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 103366038798344) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3162439) (lf 801717706465624076) (lf 872488965)) (node (lf 303139) (lf 981894675969933379) (lf 1099008059235991640) (lf 303139)) (node (lf 14698537163) (lf 8043744285419708792884) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 122608164356138) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246853) (lf 3252619) (lf 990873288056700948) (lf 10537246853)) (node (lf 30240126951443) (lf 7379481334988652527632) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443400341) (lf 1135030264822464584) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466164312) (lf 1062972120760156228) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147957909) (lf 981874339165716504) (lf 1098976173398310950) (lf 12147957909)) (node (lf 11585104751532957909034) (lf 1008919576429838360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 12818645000) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 76968229961736) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 123156980588590) (lf 1098976173398753330) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 123157516566572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 105013293416468) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 134153036005384) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 1098955282677694476) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 123159128334414) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906414733) (lf 7896107283534492270646) (lf 15906414733) (lf 15906414733)) (node (lf 16846332147) (lf 122608164421682) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3539325) (lf 93464394285092) (lf 13892706443)) (node (lf 29140480991253) (lf 7896107262643771342864) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 9150666037728258162766) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 864780749122306076) (lf 129749620686886) (lf 14429659287)) (node (lf 106115557187765) (lf 900805692213264412) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668572) (lf 765688908842614796) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 103364025286664) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 1135006073083625524) (lf 945866985039347786) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 123159664312364) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 14966816804) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 115454627168264) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 81369766346772) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 131956429054064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 7896107289032050409536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 107764756766788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 129754989428772) (lf 5570207763)) (node (lf 16443154581) (lf 9150666003643397701648) (lf 16443154581) (lf 16443154581)) (node (lf 1549304248486510664) (lf 9298276037806919712880) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14020088513050675347548) (lf 1062964968028889170) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893333) (lf 95662008287276) (lf 990885382684606506) (lf 10268893333)) (node (lf 1564735) (lf 1008906382558543900) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 990868890211549196) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 134148203511816) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 864793393975787578) (lf 1099008064067895404) (lf 1319067)) (node (lf 57729259987013) (lf 7896107279136445759534) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 129757338239012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457327) (lf 846758103201513484) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 76971719835660) (lf 1335429)) (node (lf 4362346521) (lf 123158188548160) (lf 111057654448202) (lf 4362346521)) (node (lf 13490503876) (lf 9150449850652492824628) (lf 13490503876) (lf 13490503876)) (node (lf 7449960495) (lf 120959097602086) (lf 7449960495) (lf 7449960495))) (node (node (lf 80999653353768227677749252) (lf 3260781) (lf 103364025843732) (lf 80999653353768227677749252)) (node (lf 1581231) (lf 9297843639466133225488) (lf 1581231) (lf 1581231)) (node (lf 14698602707) (lf 9298086864632337252424) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 945863686705791044) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931263069331474) (lf 878287699444989976) (lf 1099008059235991588) (lf 10182836931263069331474)) (node (lf 1581237) (lf 9150395792063801491480) (lf 1581237) (lf 1581237)) (node (lf 15101305051) (lf 107764957872136) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 1062972122370768988) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 136352529055788) (lf 891810588660383794) (lf 1286173)) (node (lf 565315) (lf 864786790262095916) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 122608164175892) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 97862440861704) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 990895281510514700) (lf 1409392645)) (node (lf 1400995) (lf 123158724673603) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 1008926175378751540) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 105014769680426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3449251) (lf 990873288862040084) (lf 3154255887)) (node (lf 32439284424723) (lf 7896017190651223769104) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443285653) (lf 8043744299713359953998) (lf 16443285653) (lf 16443285653)) (node (lf 17249018101) (lf 1004413780866187334) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147925125) (lf 1080953530968047640) (lf 120958896275494) (lf 12147925125)) (node (lf 103916399648923) (lf 1008926173499703320) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 129757338238984) (lf 2072797) (lf 2072797)) (node (lf 2105535) (lf 882782497342062600) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 1116999921649516590) (lf 945863686504464452) (lf 103914654638229)) (node (lf 13490495621) (lf 900825483422728236) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642343) (lf 1062930883168428052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 990899676335603720) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 765693303332306964) (lf 13355835527)) (node (lf 32438747504683) (lf 1135020366734786638) (lf 32438747504683) (lf 32438747504683)) (node (lf 129755929673868) (lf 1008923976489680950) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880243) (lf 1004413779524010034) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 103366038798372) (lf 7600842263877932630150)) (node (lf 1387137825643986964) (lf 9150485859658302554128) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215052822) (lf 9150566962934502342742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 1062960569982378058) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 9002812842170206535722) (lf 14429642887)) (node (lf 139100906021045) (lf 123155771654172) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668512) (lf 882810539720867852) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034753) (lf 1062930883167813640) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 864791194952532022) (lf 1062960575351193674) (lf 270359)) (node (lf 127008023109831) (lf 131956428636204) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 122609103093796) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 6980042760) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3293533) (lf 1098959680723795988) (lf 2885804043)) (node (lf 59926403915789) (lf 138553498820732) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583948873) (lf 9150485886046581620800) (lf 7583948873) (lf 7583948873)) (node (lf 16980582645) (lf 12819333208) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 810737552788455440) (lf 1062957271447273508) (lf 5570453523)) (node (lf 30239992635415) (lf 6641530511643681980440) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 14966128703) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 120959097602136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959660571) (lf 100060054863916) (lf 990885383489945642) (lf 3959660571)) (node (lf 516143) (lf 8043681221830785957916) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 122604942589964) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 5905891336) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 927843788759089210) (lf 909834883848290372) (lf 1826977)) (node (lf 4899528713) (lf 9298059828740921819182) (lf 4899528713) (lf 4899528713)) (node (lf 13429788191944845590572) (lf 105014769303590) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375413) (lf 8707529812508821061644) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 103363488546828) (lf 155653)) (node (lf 1237135) (lf 123158390063162) (lf 1098986069003272260) (lf 1237135)) (node (lf 7047028805) (lf 1117015864568119342) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 14966816806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3309923) (lf 9002776801278559600660) (lf 10403029131)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 184723188547600) (lf 8043744292016778559552) (lf 184723188547600) (lf 184723188547600)) (node (lf 16443547829) (lf 12819333224) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 900799095143424016) (lf 111057654333476) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 864774695634173976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855771) (lf 122605478772744) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 14966128728) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85232590957988797898440714) (lf 107215269134380) (lf 103366039109682) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 7896134290838605381660) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1098955282677751820) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 891806189405683720) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3547567) (lf 765688908372852748) (lf 1204363)) (node (lf 15100813469) (lf 1116999922857476160) (lf 1062964968028831826) (lf 15100813469)) (node (lf 58829979639883) (lf 9150485879449511854132) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 129757338239014) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997286160605188) (lf 3457393) (lf 882786896731209748) (lf 9887652997286160605188)) (node (lf 1581201) (lf 1008892088101863440) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9298122893429356281928) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 990899676537126980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876947) (lf 810737553325326360) (lf 1062942977795899430) (lf 10268876947)) (node (lf 16711688345) (lf 1008911879848329240) (lf 16711688345) (lf 16711688345)) (node (lf 16980353243) (lf 122609103093768) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 129757338239080) (lf 1007727) (lf 1007727))) (node (node (lf 10477894764999764770828) (lf 864786796906020910) (lf 9002956961756329164850) (lf 10477894764999764770828)) (node (lf 1630403) (lf 864790088797028396) (lf 1630403) (lf 1630403)) (node (lf 134156258156740) (lf 909808494965243924) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195157) (lf 108864268189704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 882782499758440460) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1080973874818842696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 1135030263480287284) (lf 15906463941) (lf 15906463941)) (node (lf 8255348851) (lf 122606955855914) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 3219847) (lf 12616777764) (lf 5301723143)) (node (lf 133603213631667) (lf 9297969740255699828752) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269451923604) (lf 1008926177123582030) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615707) (lf 1062972120894373958) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 85764860043292) (lf 1062957271447273510) (lf 3691192343)) (node (lf 138001260109995) (lf 1135030261601239064) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 1004384090159480844) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 76972793364488) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 927840490224205876) (lf 1098986073835339844) (lf 103914386137229)) (node (lf 47834058006599) (lf 981894675969933356) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 12818104356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 108857557303304) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3211609) (lf 81370840072212) (lf 40133852274697)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 1008916280176607290) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 122607492726834) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 10939293740) (lf 97863514603556) (lf 9731956877)) (node (lf 12148170901) (lf 9298086833846011674640) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951382) (lf 1080987070501879898) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 115455096979538) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 123158389817372) (lf 103365502369834) (lf 48929945346057)) (node (lf 139100905971869) (lf 7084360458003596869660) (lf 139100905971869) (lf 139100905971869)) (node (lf 942183) (lf 1004413776973873164) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 12616761352) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 981884785264377910) (lf 129754989428824) (lf 221199)) (node (lf 7896134315035445444742) (lf 7379508373079091216430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 14965997604) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 129749620686856) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 76972793561100) (lf 548871)) (node (lf 1826959) (lf 1135009371618508858) (lf 909835982286176326) (lf 1826959)) (node (lf 57729259970569) (lf 8855256909476329340980) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399416036) (lf 111063492804646) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3228009) (lf 801722104512135188) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 7379382255796850196496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 1117015865776078912) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 134153237921908) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 981874338628845584) (lf 6980042788) (lf 14161436819)) (node (lf 1107989974220161174) (lf 1116976278525018136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029609626) (lf 14965587976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 134153237332056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 117658683621420) (lf 1098981675117740082) (lf 14698127515)) (node (lf 1441222253865320480) (lf 1008926173768138780) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 105013292875796) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 93465468026888) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3260741) (lf 7231925394598193938444) (lf 1597587)) (node (lf 15101075617) (lf 927851487487967304) (lf 1098999263142838360) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 1008919578308886580) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 860285396771553322) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3424627) (lf 909808494495481876) (lf 86321394720901)) (node (lf 131954281660560) (lf 927820693310373904) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832787605) (lf 9298140907827865796680) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077785) (lf 122608700686404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86321931657349) (lf 900827138058944536) (lf 97862440861734) (lf 86321931657349)) (node (lf 32439015923739) (lf 1008916277894905880) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 14965997576) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 1099008064269221996) (lf 974943) (lf 974943))) (node (node (lf 10478164982626875768844) (lf 900827139535339566) (lf 990889781536456754) (lf 10478164982626875768844)) (node (lf 1459221259681833026) (lf 837769590141796396) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274535) (lf 81370236518420) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 120958896275464) (lf 3375385) (lf 3375385)))) (node (node (node (lf 107762072780933) (lf 3260753) (lf 990868890010189836) (lf 107762072780933)) (node (lf 56628003266567) (lf 1135017070347386952) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906463885) (lf 1008908583326662710) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 1099000916034355242) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 3441021) (lf 129749620146212) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 7379562399781945344016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254355) (lf 1080987069696573518) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255266875) (lf 111057050468426) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893331) (lf 810737553593761820) (lf 129749620555814) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 783712100156801052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 76972189597708) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 81366410756104) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 123157383241780) (lf 990900782289879110) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1135017065582231596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1098987168514752520) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143287027277830) (lf 3391835) (lf 801722100888158228) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 1117012567442522202) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717255) (lf 1080987068354396218) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 1098976173398679602) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 15033720899) (lf 12617187364) (lf 1543675923)) (node (lf 134702322573461) (lf 1080987065535823888) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 1117024664016584816) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025499227619436) (lf 115461539561554) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330573011789929414664) (lf 1134996726765027356) (lf 882798992432857130) (lf 10330573011789929414664)) (node (lf 1135012671898730652) (lf 1008905283046899740) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 76972190007308) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 120952453365768) (lf 17248952513) (lf 17248952513))) (node (node (lf 516111) (lf 1080963977066709046) (lf 1098999267974873180) (lf 516111)) (node (lf 1646665) (lf 1008908582789791790) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 6980100132) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359023) (lf 666609713215078412) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 801717702841647116) (lf 1106053)) (node (lf 2214830097) (lf 963877535526600768) (lf 1098987168514900038) (lf 2214830097)) (node (lf 57730333745161) (lf 8043645206227906461748) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 12818513958) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3178861) (lf 891816090245054484) (lf 1155085)) (node (lf 16040452239) (lf 1008889889078575120) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469747699730) (lf 1008919579651063880) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 909834889686761540) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 1116982327450206224) (lf 1062970465587003428) (lf 29139004497941)) (node (lf 1499289) (lf 8043591147639215128600) (lf 1499289) (lf 1499289)) (node (lf 191323345494106) (lf 122607492284424) (lf 191323345494106) (lf 191323345494106)) (node (lf 9445872513899808129212) (lf 120953259155548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 131952334995500) (lf 882803390479368242) (lf 14698111115)) (node (lf 1581217) (lf 810743593928343596) (lf 1581217) (lf 1581217)) (node (lf 7315693637) (lf 860285395295158292) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 882803388063301640) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 9002812825677532119052) (lf 1409359877)) (node (lf 319523) (lf 981894683016511560) (lf 1062970465587101788) (lf 319523)) (node (lf 15772278987) (lf 1008923976355463220) (lf 15772278987) (lf 15772278987)) (node (lf 7584211049) (lf 882810541734133802) (lf 7584211049) (lf 7584211049))) (node (node (lf 702640716170477700) (lf 3375481) (lf 81370840498196) (lf 702640716170477700)) (node (lf 63225610018867) (lf 1008901983706660880) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443482309) (lf 9150666034429723279432) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710259417176) (lf 1098986074036666436) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 99516339626117) (lf 981891931351760920) (lf 107764756545574) (lf 99516339626117)) (node (lf 11585104751532957909018) (lf 8855364980474223640600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 6980100104) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 765688905285599240) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 123158389964846) (lf 9003074055346641010738) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 864793387331960876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 81370840555540) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 891820483057057800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 1062926485121990668) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 1080977171206242382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611341) (lf 1008916279908171830) (lf 15906611341) (lf 15906611341)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3359103) (lf 990885382684229668) (lf 11745222791)) (node (lf 64324987412517) (lf 8043681215233716191248) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 9298239990318203011150) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 111063493050442) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 134148204068902) (lf 12282159251)) (node (lf 106115557187741) (lf 927827290380140572) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 1004396184787566604) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067569) (lf 882786895388639240) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 1135014320561684532) (lf 111063291592778) (lf 8117414155484147122316)) (node (lf 113812943986823) (lf 1080981565829988396) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 107764957872164) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 115455700910088) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3178845) (lf 990873288056291348) (lf 1812045835)) (node (lf 24741897609229) (lf 131956429316208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 8043681241621995257920) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114419) (lf 122608701374532) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422740499) (lf 89619861700624) (lf 134153036005412) (lf 3422740499)) (node (lf 134702859460757) (lf 9298239956233342550032) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549287205854838808) (lf 122605479125012) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020102025498824900700) (lf 1062972121699680338) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10805780629) (lf 98966985670700) (lf 93465468403754) (lf 10805780629)) (node (lf 532543) (lf 7379562406379015110684) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1004423672578670604) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 97859890626568) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 878307492936286266) (lf 891820484265033796) (lf 1319063)) (node (lf 40136939708425) (lf 1008916279371300910) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630630956) (lf 134153237332004) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 7231790286609372577804) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 76972793577484) (lf 1597573)) (node (lf 4362346513) (lf 123158187761728) (lf 1098989367538155594) (lf 4362346513)) (node (lf 13490503876) (lf 9298023803242437673012) (lf 13490503876) (lf 13490503876)) (node (lf 7449731119) (lf 122610311200806) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 990895282047385620) (lf 9887580933094851559428)) (node (lf 1433745) (lf 702640709660016656) (lf 1433745) (lf 1433745)) (node (lf 16309215443) (lf 8043744296414825070664) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 89620398571544) (lf 103365501861926) (lf 10182836929063844724740)) (node (lf 1482905) (lf 9297969744653746339864) (lf 1482905) (lf 1482905)) (node (lf 15101305051) (lf 107758515421192) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 1098999263142862940) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069845) (lf 138549404860460) (lf 891810589734125618) (lf 51129237069845)) (node (lf 581699) (lf 900815587817930796) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 882810540257738772) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 97863514603528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 103363489103884) (lf 2483134469)) (node (lf 1466531) (lf 123158725681224) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 8855419039062914973748) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 93464864423978) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 3473785) (lf 1062930883168501780) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 8043591143241168617488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259268) (lf 1008923978100293710) (lf 134155184259268) (lf 134155184259268)) (node (lf 140754200477940) (lf 1004418178912763974) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6641530511650192507012) (lf 1116982327987077144) (lf 12617318438) (lf 6641530511650192507012)) (node (lf 138001394393267) (lf 8855419023669752184856) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810589) (lf 134153237331976) (lf 1810589) (lf 1810589)) (node (lf 2056439) (lf 891789696731021320) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1135002774548742190) (lf 107764756709444) (lf 121506840682645)) (node (lf 13490495621) (lf 123158187737132) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642341) (lf 1062972117538930708) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 107759119400968) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 801722100888141844) (lf 13355901063)) (node (lf 25841543503883) (lf 981902377450422358) (lf 25841543503883) (lf 25841543503883)) (node (lf 129757137682572) (lf 1008926175512969270) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 3473791) (lf 882803388063301668) (lf 1187857)) (node (lf 1387172460461703204) (lf 9298059812248247402512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135804116164807) (lf 9298140915524447191126) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1062972121162809418) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 882808892466692138) (lf 14429905047)) (node (lf 139100906021021) (lf 1080949679992438812) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 882782499154460684) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 1098959680723648520) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 878307492667850806) (lf 990907379359645778) (lf 270351)) (node (lf 118211393151111) (lf 136354475212844) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 115461539381284) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 129749620555784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 846770198366470164) (lf 5033287691)) (node (lf 1351104630041640972) (lf 138553499082876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302198289) (lf 9298059838636526469184) (lf 5302198289) (lf 5302198289)) (node (lf 16712114405) (lf 12617244760) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 1098986069003108388) (lf 10134659219)) (node (lf 65424633258023) (lf 7084252369413516525592) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 12818645087) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 120952655151192) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107144219) (lf 102265520603180) (lf 1062942977796407338) (lf 6107144219)) (node (lf 1581247) (lf 1008916278163341340) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1062954524816015372) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 129749620146184) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 963872585778118714) (lf 945863679793578052) (lf 1269911)) (node (lf 57730333745223) (lf 1008919577906233390) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314358828) (lf 122606955348006) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3391797) (lf 9002677717688710758412) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 882782497342259212) (lf 286725)) (node (lf 1564823) (lf 1080966176089964602) (lf 1062957271447568452) (lf 1564823)) (node (lf 4899512329) (lf 1135030263077634094) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 107764957872166) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3342691) (lf 846774596413046804) (lf 11476770955)) (node (lf 25841409253391) (lf 5756068777307456864272) (lf 25841409253391) (lf 25841409253391)) (node (lf 184725470248976) (lf 1008923977160769600) (lf 184725470248976) (lf 184725470248976)) (node (lf 9298276040563618513076) (lf 14966816872) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 900799095143686160) (lf 115454627168292) (lf 14161207443)) (node (lf 12282388631) (lf 900803493190008856) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956933029675210) (lf 12818087944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 129755190755416) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 109962102112300) (lf 990895284060651570) (lf 10537361555)) (node (lf 175926223028256) (lf 8043708243428550230044) (lf 175926223028256) (lf 175926223028256)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 945849385739436040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3178821) (lf 765688909446594572) (lf 1335435)) (node (lf 10805780625) (lf 1135012670153392192) (lf 1098993765584666706) (lf 10805780625)) (node (lf 50033081278475) (lf 9298059832039456702516) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 134153237332006) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3482023) (lf 882786897804951572) (lf 86321394720907)) (node (lf 1974465) (lf 783705503087034384) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 1008926176720928840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1004423676336767044) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 878300893584719896) (lf 1098971775351734310) (lf 99516339626131)) (node (lf 2039961) (lf 8855301930079440338968) (lf 2039961) (lf 2039961)) (node (lf 14832853149) (lf 122609640030216) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 134153237332072) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 878307492130979886) (lf 97863514914866) (lf 10478164982626875818004)) (node (lf 1663171) (lf 900818886352863276) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1004413777510744084) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 111063291478024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 9002893890470824935436) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1117002669690388552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713357) (lf 9150666023434607001652) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 1062942977796333610) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3375485) (lf 107756703236132) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 7379517363785671557136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184144532) (lf 8855419053356566134862) (lf 134155184144532) (lf 134155184144532)) (node (lf 8389615675) (lf 945866978798223434) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 89620667007004) (lf 1098986069003108390) (lf 5838675991)) (node (lf 138001260109979) (lf 9150666008041444212760) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 105012755988492) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1062926485121237000) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 963877534721294388) (lf 909835988997062726) (lf 121506572181645)) (node (lf 47834057990151) (lf 123158724673580) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004680) (lf 14965588004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 990900775847247880) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9739988966106397196292) (lf 3227993) (lf 1062930883167944724) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 123159933378650) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 9150485882748046737466) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867123) (lf 1062954527366152242) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715085) (lf 109964249595939) (lf 1098976173398310948) (lf 10805715085)) (node (lf 16443154611) (lf 1008923973939544080) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553853078) (lf 1117015867520909402) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 122609640079442) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 1080953531236483100) (lf 1062952877561839658) (lf 48929945329673)) (node (lf 864795044787683484) (lf 7379508363183486566428) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 942187) (lf 945860934504169484) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 107756703219720) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 981891933365026870) (lf 134153036005464) (lf 778267)) (node (lf 8486430125394151096454) (lf 1008905284254859310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 120959097602084) (lf 15772246187) (lf 15772246187)) (node (lf 3375405) (lf 134148204068872) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1062926485121433612) (lf 155659)) (node (lf 8191210140627507527822) (lf 900825489529700416) (lf 945864779305205830) (lf 8191210140627507527822)) (node (lf 7047159881) (lf 1008908583192444980) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 122609103093798) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3260777) (lf 8707664924895688933396) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 7600743184681767469072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 1135030264285593664) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 134153036005471) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 123156242235408) (lf 129749620555812) (lf 7748434236364146507923)) (node (lf 1499317) (lf 1008901984243531800) (lf 1499317) (lf 1499317)) (node (lf 9224371956382669815962) (lf 105014769303560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 134148203995224) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 119857706909740) (lf 7305793456577180106802) (lf 12550627475)) (node (lf 1581245) (lf 1080987066341130268) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 122605478920212) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 1062942977795899400) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7305712370893166362636) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 963880284506996808) (lf 129749620686936) (lf 8265006124671490523280)) (node (lf 12175328519691862294538) (lf 9150512901047276126260) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 105015978311722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 3277173) (lf 909808495569223700) (lf 9731940485)) (node (lf 1466419) (lf 123154966347792) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 1080987069293920328) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259515496) (lf 1062957277017636932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 963859940656201752) (lf 97863514603558) (lf 10537345173)) (node (lf 67623924949035) (lf 8855337958876459368472) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843421) (lf 120959097602056) (lf 1843421) (lf 1843421)) (node (lf 909407) (lf 1099008059235991647) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 927837191689322542) (lf 9003001997752602951730) (lf 86322065875085)) (node (lf 1459205866317692932) (lf 864791188308672556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449927719) (lf 122605479329812) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 12617318408) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3293521) (lf 76972793987084) (lf 1105927)) (node (lf 56628540137479) (lf 981897979403911246) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611397) (lf 7379562420672666271798) (lf 15906611397) (lf 15906611397)) (node (lf 111830139851395719213236274) (lf 105015978377266) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892722831) (lf 3473789) (lf 134148203528228) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1008911879311458320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 1117015866715603022) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 122609103208522) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 134148203937830) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 819740897712635932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 122604942049292) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 765693303332175880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 123158390014004) (lf 108864268468294) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 123159127375916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 122607492284452) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 111056580591624) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277828) (lf 3440987) (lf 103364025434132) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 1135026963804553306) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813078204559) (lf 1117015865373425722) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316468) (lf 1099000916571226162) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1812111379) (lf 138549404860483) (lf 120958896275492) (lf 1812111379)) (node (lf 12685058197) (lf 1117015862554853392) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882073) (lf 1135039062526099568) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227619420) (lf 115455701016658) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330573015638421454856) (lf 1135014318951071772) (lf 9002893906963499352106) (lf 10330573015638421454856)) (node (lf 1135011022429913244) (lf 8855247889082935050268) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990885) (lf 122604942458892) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 6979616776) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 1135007172595253302) (lf 129754989428840) (lf 778255)) (node (lf 4899528773) (lf 1008911881324724270) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930605) (lf 14966128676) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408175) (lf 6272559594774731063308) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 103363488563212) (lf 1138821)) (node (lf 4362346525) (lf 981890282822516800) (lf 1062958370959196230) (lf 4362346525)) (node (lf 13490503876) (lf 1008911881727377460) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 6376063014) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888523) (lf 3195245) (lf 909830488754569236) (lf 24740957888523)) (node (lf 131403384971407) (lf 8855121781696298680336) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 8855365006862502707272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 909834883244310596) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 1116999919636250640) (lf 129749620686884) (lf 83417800140907063963435012)) (node (lf 2039991) (lf 1008905282778464280) (lf 2039991) (lf 2039991)) (node (lf 191321265094684) (lf 12819333128) (lf 191321265094684) (lf 191321265094684)) (node (lf 9335178535360133824700) (lf 122610311299164) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 136350381572140) (lf 9002893911361545863218) (lf 14698373275)) (node (lf 2105537) (lf 819750793317302316) (lf 2105537) (lf 2105537)) (node (lf 7315693605) (lf 1004400583371014164) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 891810587452260360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 882808890453426188) (lf 2483101701)) (node (lf 352291) (lf 123158724673571) (lf 1098999263142936668) (lf 352291)) (node (lf 13893197963) (lf 8855401024664405458996) (lf 13893197963) (lf 13893197963)) (node (lf 7584194665) (lf 882798991828877354) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 3408249) (lf 1062930883168370708) (lf 1171471)) (node (lf 32439150206995) (lf 7084360451406527102992) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832672917) (lf 9298239987019668127816) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710125199448) (lf 1098986069003329604) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10537312389) (lf 123156242300952) (lf 115461338054694) (lf 10537312389)) (node (lf 11585104751532957843482) (lf 8043744270026546003992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 14966128648) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 801717702841434120) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730843) (lf 1080959579020197934) (lf 891820490975920196) (lf 121508719730843)) (node (lf 1646789) (lf 900822184887795756) (lf 1646789) (lf 1646789)) (node (lf 16577781959) (lf 122605479460884) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 909834881834975240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 1098955282677825548) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 1117005968225271886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129757137682628) (lf 9298059833138968330294) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 3383707) (lf 93465468026916) (lf 13892706439)) (node (lf 64324987412501) (lf 1008916277358034960) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 1008926177660452950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 111057654505546) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 900809546141335580) (lf 1099008059235991590) (lf 14429642899)) (node (lf 139101174472891) (lf 963856087935975452) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 860285394758287372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 81369766199304) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615890572) (lf 837769597188259894) (lf 990902981313134666) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 123159932780588) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 107758515421220) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 1098993765584617480) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 81370840088596) (lf 2885787659)) (node (lf 59926403964965) (lf 136354475565176) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998018190) (lf 1008916280579260480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 122609104027722) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422773267) (lf 79169333854224) (lf 107758045659172) (lf 3422773267)) (node (lf 1098981675319574676) (lf 9298275985030361579536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248486395928) (lf 107764958093380) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 139105067245805) (lf 1098993765584724050) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87971199107220) (lf 98960543219756) (lf 1062942977796276266) (lf 87971199107220)) (node (lf 516155) (lf 1008911880116764700) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 105012756545548) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 12616777736) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 900822184887869498) (lf 891820485338775620) (lf 1319055)) (node (lf 5973286983) (lf 8855337970971087274030) (lf 5973286983) (lf 5973286983)) (node (lf 13429734148749317144620) (lf 134148203995172) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 666609716570521612) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1062926485121449996) (lf 1138823)) (node (lf 10805813401) (lf 123158390112320) (lf 990902975675990090) (lf 10805813401)) (node (lf 1646790) (lf 7600959377255090946100) (lf 1646790) (lf 1646790)) (node (lf 16175194347) (lf 12818645030) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 103364025974804) (lf 9887652990688889487364)) (node (lf 1974447) (lf 6641530507245635469328) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 1008923977697640520) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 83567380365336) (lf 882798990016725030) (lf 10182836931262867980292)) (node (lf 2039989) (lf 7379517368183718068248) (lf 2039989) (lf 2039989)) (node (lf 139103322218715) (lf 122608700391432) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 1099000919389798492) (lf 1056879) (lf 1056879))) (node (node (lf 51129505521685) (lf 810743601377476654) (lf 9002902918560800620594) (lf 51129505521685)) (node (lf 614467) (lf 123156979630124) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 882786897200971796) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1062947375842476040) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 1062952875548573708) (lf 4630618117)) (node (lf 55528894341157) (lf 1080973869248479267) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768011) (lf 9150566944242804670516) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952557) (lf 122606955724842) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239499) (lf 3506553) (lf 1098959680724336660) (lf 3154239499)) (node (lf 92487031319405306755432466) (lf 1008905282241593360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960373522580) (lf 8855401038958056620110) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056315) (lf 108858027212870) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 129754989428774) (lf 1237015)) (node (lf 103916399583387) (lf 9150566928849641881624) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 134148203995144) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 945832893064773640) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638221) (lf 837768497676632116) (lf 990899682778251332) (lf 103914654638221)) (node (lf 1876165) (lf 1080969471201902636) (lf 1876165) (lf 1876165)) (node (lf 66528037642313) (lf 1098983322371915796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 1062957271447273480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 108861718642823) (lf 3490135) (lf 103364025417748) (lf 108861718642823)) (node (lf 58827831894059) (lf 981902379597906006) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970471896088716) (lf 1080987068085960758) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315699) (lf 105015306551346) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 3506559) (lf 891810587452260388) (lf 1140973577)) (node (lf 1387172460461703188) (lf 7896134284241535614992) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 118211661586583) (lf 1080987070233444438) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1098989367538212938) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 981874339434151964) (lf 909830490230964266) (lf 7896026202252887867526)) (node (lf 106115557138589) (lf 1116978477548273692) (lf 106115557138589) (lf 106115557138589)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 2550431752) (lf 17249050873) (lf 17249050873))) (node (node (lf 516129) (lf 900827140072210486) (lf 1098993770416734290) (lf 516129)) (node (lf 127007486173319) (lf 138553498501164) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 122609640030244) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 134148203937800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2885902347) (lf 3514795) (lf 765693306419363860) (lf 2885902347)) (node (lf 1351139264859291684) (lf 1117024659922944112) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7583948817) (lf 7896134310629814681664) (lf 7583948817) (lf 7583948817)) (node (lf 16712114357) (lf 14966816856) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 108857557303332) (lf 10403094675)) (node (lf 65424633159703) (lf 1008892088638734360) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694811) (lf 105012755791880) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 122610311200856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 102259078152236) (lf 1098971775352242218) (lf 3959644179)) (node (lf 1564859) (lf 8855337961075482624028) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1062926485121916940) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 134148203528200) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 963877535123947578) (lf 990899676335767620) (lf 1269903)) (node (lf 48933166964745) (lf 1008923975952810030) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 105015306240038) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 76968364376076) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc2441c8db0e61220646a87308c9f22b43274569910615a23e5c8810ad11f2644385688f8f22142b441f18f9207c23e2c7c703e11f063e581f08f671f140f847858f8207c20c2c7b30309004e3c280128f031e04009477b8ef6004a3bbc77700251dce3b98012866b0ddc19a433786ee0cda280c5450a01135e2a384d689b3151c26c44db8a8e136a235c54908d510ae1cf842a885f0e7c2174429873e10a224bc3a1092d4cbe11d932ea64f0dfc99352778a9a49da2adc54b0ab54bb62a792eca63308ec98c531586fe4c52985c0b126154b3633092cca51b0e6c946529b8b2e4a6a95bc225256d4a2e11e928aa57b0ddc95e52b1873a4ac2935c37f24d5493e296924e85330e0c14c44798aa211e2135c23b04d509be11d826e84db08ec13645078a9a141a220c3a70881492611e924888e7154423944718aa211c223bc55108ed0c361c0830c86a30dfc1a8434b86fe0d2a1a4c37f069109c611d8270858f08f416342cb847a0b2a253c3a9094d0fa61d283e889d3153c27444e78a9e139a272c54f09c90b3e11e82ce859308f416442cd847a0b32139c23b04e50fae1d283ea87cf0e941f343e3874a0f8a1f2c3a507c913862a784e089c7153c27153418c464932287c54d0a1d142e2a6850a8a131534284450d8a9a14322aac54b0aa9154e2a585528ab3152c2ac530584764c12942c54f2509075e11e81d68f5f22ec3d7533f842a026492381e503494cf609781768f871f0c0f8533b80860eca99cc0f3263d217e43f885e900b22ec40253378dc230fa999d3330cdd4cd633783b3266720bc458533181e24c7a997c291011609ba996c7a91161035606a80d1005d0ece1cd83b28aaf14c42ab532b8daa14b43895329842e05ec0d347bf904a1efa993c6d706954c96310861f0b0d22e645d88b8a6473d4c79c81a31f594c8639a873d0e1d4c7e1cd8043023a4b941d9531d87520e8c261531b8a9e1a7c1eb84e6a6330e9c2f38586a62f011c93a434d86fe0d323f2c8170fc90af611c82bca62b1b5c1a652b98ec24ae2989c5c7262301ac987c8910f2321f43c8530d81760a3a985c22106ba1504983434f86fe0d3a984c37f0dae0d3a983c18b03a54c162f3809104e14c0e3a9866b0ddd4bd697a92fca603163c2e352ff8c56189c2c352fd846e01dc131455b8ed6156a1fac3f5240210048fa477584f21dd21fac40d07ea484a97dc4f1193d4be627784ed19614bde206858f07654bd69308794a5e71d5437752ed82a61392420c39f0baa210497652f1807e0ed2977c1f303fa05da976c2370102098a1dac59507691dd62ca85d3073608dc03b803f0ee920be43e882ea5d74a0408e47a990fa1ea2974c59f0e121a1a973c39b03464a3495a92e590621eae40b87aaa5c71cfc3a083d108e14b863b78558a5bf1d9438a52dd8c2e0dec05d828c87171d5c1c543b1873616541d852db80ee4a8296cc7f90f454b5e1d285510a9e0faa969c76f25a54b560b3811c8ff3230c3fc52d38a9608b42ad52d1819e03a2967d2cf0b36165c90552cfa1f6164c87e52cd821a129a181c37906054b2e3c58828a59300e41d852c790321fb646b87eca58b07e410580e88f6f232c3db46d18da61b442c352c38bbe18ba960c6d50a5a1c5295fc17d0a0511d62a880d908e94af6367818306694aee1bf86df2573187c3a752b78a9614cc2ab41d78cc2043416541d583aa07cc0eb52b585ae03c408f52b38b22091a958c5b300b20f3a957c245255b01a4955c7cf0f1723143c5526d82c201aa445c82707651de64148779111649b2954c7610e1d4a9e94787d0a54b216c46b87ac8efb09143e8877d0f2e4a82951c6eb0bf54a86019929f81c2027a44cc82b0c6e1df444c85f6875b0e6c1d6529d8dd619c294dc233007a09ec12452998ba217da94bc101005d4a561cd83b4a5270ec42fd929190564a3e45988988f0720bc3c187e18faa09123bfc77f115e19c23bac2630fc21dd441383b4907320e44618826a51b166402183b4a517197c37082cca51303cc08f52878b360b6412452858d4605742725283823e4a063e987a7913e1e9a93fc09f08fe17da93ec83911861e5293dc1470d1e05bc35a92798f6221fc45f52778daa142a93ac087016917f62a5855a8bf317f42af85f8a4e749c40ba813ca4e31f641078173027949be2e885faa4db15942e3526b8dbe0d2a934c5630b89498e09e80250fb2039c05a47d981fe03f410740078b5a001c2e38719a4c61f6223ac62d08e91c5e38b87330e31499e02e802ea48b08f417692448fbf154423a47878f0e1f7a932c8c3107120ce3ba8832800f001c00085ad04a9498e4618888a4c3230c3f04835906a20ea42bc77f10ad497e2d583cca4bb1de4445525b8b8e159433648358ef220d2420c42d10821f8a92cc839118622523edc8c50fb521063c18840a4af230c3ec52558b5a171a3cfc8a70f3d494e0ab815b005d05660ac8155005d49460a7814d005d493e36a818d0a1549362a6843308e907b60f681e50d8e0cdc378924b9016235c463438d86ea0e32924c2e502020b2a923c09901c5491608086570595490e0fa81fd03a549060fb81ff03a548fe91f91bd081e470291fc407080a3eba122c233048948f6815900505aa41021d7c39b075d48ee91d923d006600dc7f5523da4763d2c01e8f30a47700d401d80411e65) (ReplayFast.packedGroup 6 0x50a60a5869303e2201c1815427824a04c4017542589361392a0bd41703220b1aa11c59f0d0d50860298256a83f01940b7541783ae505c164541d8bca09c2a0dc1150426069aa0cc6c50de1505e32f850a830f061c09481cea57b0ac495e541582020b1aa09c15d09cd07b612d81eca813502424d94118e7a142aa07c3a9074e1422a06c25b25ba4fd69fa8336a567096c96e414f8a7a07f40a7814d26ce4e8c959540b8d260c0aa04c49b0a12139421d9252a80f10eca02c1950a19500e010813ca7ff10cc9ff54018f7a069a9ffc7330e6e4ff628693fb83fe1f7a9fcc7bf03514fde2919362a7eb20343f753f38f5e1eca9f8c0530b5a4b229f7c04701694fb60ff850ca7d749742b453e789364a129ddc09f0f3a20c29d5c5c726df497441452d184424b4299bd24101d1312e81d80e11f59310e11293ba87234fac1c88c43188f08942aa4c3f8f3e038a1c8c39127d6310c617c22b0aa9309624484be97d31ebc40e838c9587179c3ef439187222b0c5f44c1b8c12304638a873f0c812fa662187630aa52dc636a936e95870e4429a8c428723312c56193eb18860e4462388418ed6154a1c8d3eb18862dc49f38c1b042e0e2c41087bd102e11fc6178391012a21042898c3f116710cc2aa855303e61ccc2864841842e22cc0d4934d02fa4eac99b8c10872311fc6178481184a4fac5b883910a2630fc21983b708b10e4623f8c2f27d62dc49f38c1b042e0e2c40c87ed1042205c3ab8391116640ec23a91d708ba02645f485eb25ba4ecc3638840a7d714bc62153e9902e05f436281f1099e14029f3d2d318854e3e137826b0bce4e3a9f2c4bb08c14f8e1c681a927c31ef441053df8a7611829eed3990765196e32d86a4a7b7061c0c4802ea75705e40be93aaa7b305140b753d783164c229eac187025207429e9c7350e7a1c529e8c0a30bf61e7444e53cf8d361d3a9e6c65b0e9d4f2e30e828ca793088c98353c78b8e4f1692e87cea787126c285873d09c94f0636a851f0e294efe3b18556a77b05ec3638336a7771dac2ac53b98bba09b29dbc76b256d4ed63ab93b3871a1bc49d8c8af10354ebe12d8336a75b0edc21053ab8a1a30fa1c8c39126e6310a29cc7630a714ea636a93a7831a4dba9d2c22101624b429d1c0b3026e073a1c8c39118864e863b185350aa54e7e30492aea73b1d8c9a2539b848e4e663eb883087270e343d8816e87230dc41c983910bfa310a9cbc6e10a1d4e5634993938296136a9c8c42308b94e3e0cb850c8f871edc3e147bf8f7e234a9c6c1830d9e0cda812d02504f645da9c5c6770e1d4e261db8418a70f0edc22d48b3884610cc4598c3ea70b07dc1028176a7070f4c2c3538184da09ac9828601015611729bfc2771fc54df60a3816ea6f70634286537983fe03a29bbc17d0a264dd63628502a6e708942998554a6e3205c468536f886614329b6c709098d4dae13d929b26d34a9c2fd5367843e04bc0e75365886611d20f6c6c70de207b446387ed05194d8e2199361832e1b84286535f842e4d763ae838ca6b708ac2fe5359876e11829abc7a1104114e629c9342a6ab0e3414187eb103d4d4e30586810e1d4d460be81a8a69f033c9a0534d82f606a29a5c6d50a1922ae41188aaa6931dcc4135347845615629a2c22b0aad4d0e11285588f631ec441053358a66073a986c2290ab14bde30e828ea5cf215c41652e18d8a140296dc38f06e14b5611485fca5931e043e352bf83e2221295cc59926694ad610f933ca56702ac01752af8c461902951c3d109cd22ce36288b2a53b0434949c66105994a1e45786f4a4f71bbc2c986f0911716644455263808e498a92fc39b2525496e2c6925aa48f00dc95748e189de49ea46fc03525a923762c9929c91b7164c95148d9842a491a2abc54b0aad235e01c92f691ab1b4c95c484181022102465c37b261923262a592e087170dd41c543b587360ed2462c39b2591230e02192e6917709e496d48b38a8a4afa453c39d24bd21fe020928690fb08cc959487180864ad2120c23304810a361bd828c84c708dc1314261846e0982218c39f08610f2e1ce83ca879f0e741e7430586f20c1212bc23504ad094e11a825284ab08d412a4251846a0942147c37b051d0a2e1bd828a885b0e7c216430186f20c02199c3770665091e1198246848708cc12142498466092215fc239057d0e261ba8388870f0dd41c3482580860eba24ac3a109290f361ce83cc89230e84248449987421262249c3a10925140e2a285028f8320943e04823904a208a40ac8251029202641288088fef20943fb41f190fe07c23dec87f0f79211643f8844902f21fc43847a190fe1e823d8c87f0f61004e40b80128faf205c3eb479d902e1e723c9c8170f251e0643e878090f721f443d484f90fa213a3cdc87d0f35216643e8858914b229c45247f3914e1fca3f5c8a70fd5193e45d864e8fff22ec3ff485d91762172457c8cb119121b6465886c901b232c40647fd91961ff23f4c8cb0fd1220646b88808f0b235c3c2486b91ae21aa42dc8d710b5202e46b880a9003235c400489f913e22ba43cc89f10f121a644f8868830b22cc0c24877916621da425c8b3109520f6459883c8f2f22cc3cb4865918a2192424c8c510911f2e46187ca8ee7230c3b948539186214a398c8dd0e6122b64708730910f2364398488591be)) (q (ReplayFast.packedGroup 6 0x363470a86eb1c055366a4b8dc51a16386c6ff8d8d1c2a0b4413d929b0fa24a3c46d8e02a9873714022859d1c2a4e6e1688e27a7364a52685cdc51c2a0b44a6194d91c0e167402282490faa20bc6854e039c060bd471354d99bfe12dc6c6527f8f9a1f543e892650f364a3c93f842c9a170ecc2038d0aa9af4f840d354d380f21f543cd80a2879716ac1e554cb8102175421754c39b8a0dfc1be949d1c0637ec13b82751c46352c38681cb06d937fe6e280411c2a0b44a698e270b36091ca698e271bfe37142cd94cb0082385416887d50fa61ea444f94c2a9a7534c70a54d585a2091aa69c2f11c0553464179294a987047c33886e52985533e20283b2a99b1ab433754c583365312a4ecdc5297a52eca4e54c383360dfc1be836d1c0537fe32494c31bfd532e07980f11c2237fca64c37f0702531e0868661059d5316372836ca9870dfc1c086430c8e0b3c0868e10a9831dfc3e954978ba6525c6fd54bf8482387e70f809ea97b0dfc1c194aea9770dfc1c193b8a9730474996866ea96f07141b354b58cae0b2270ace151b8952c603b80a2a92f0dfc1c185cd0ba209cc0488e0c9c3f1e5c3e84e15a962525c6ff8e1f05aa389c1698d8d1a1600dc70a87d5048a167425d8e06a963525c6ff8e1f05aa389c70182d31b1a0dfc1be836706d20714384949c9c2b342c01b8e15105e52c4703859d292952c6a4b8dff1c3e0b4c6c682d52951525620583b29c3f387c2c894951c0e011443e87d5105e0ecc2048e14a92b387ca588d8d292a010443e87d50f52047470a81671a1552ce1bf837d06d152c670f873b0e9212ec7138e150d7a1ab41c854af810e09aa940c11d250221f21e7c4010b5601541e754ad80820474a55d281048d52a625d8e26a94f0114a2b54a58c9a03ec24a549786fe0e041be82c9058e505432b80eb1b1a389c16c80410b36091c3ea87d30f52227c08e949729470584a50c6a70651527e44f87d2a93b388c13d8d4aa937192433754998e120da2a4bc37f07020b2432186570cde389aa4ac37f070203ac07882c71bfd51862779460a9270ddc3638880a92332bc64a847f15ad523e022878307595236573847d19794f3632f93cca9171b1c378548980820902a43c76b268d521633b868125fd520e39a84e6a90307dc3ef547f82a605daa3ec0b10442074aa3dc409260151e603592ab048d51de029803900d651d696583aea4cf083ca1c9266a8e7065c370850aa8e30324065802ea8df14cc9a1c769268551b611493bea6af4d5c1c6546b82f61b1c19a48c9845a2322a34c6a10619519e3b485fca8cb0edc262546384b64ef2a30c1470d1e1362a2fc805101d51763e5888aa8b70abca2cc66505ed515e2ce83b2a8ab50e40174305828a1a4418252fb99c22d0c59684eb1671338697c92fb19c1514e5ee8bc709e22c22a26c5ef0de951060ae84e8a87f1a3c35854398216041c107542b893613829fac1d3260e062413853d984360e2a99ec37f0316083a669c18b069d2b8e5718cd3196a11fc64c4cd388fa12046694ae395e62b8c23d8adaa52f088405880cb01d12b2e29e80b30782118248bc06527b1053e10f814f2679061e29e93a3030e00ba1ddc9170a7250e41dd94530a825104a1f8a7914ee2b2c36b835d03164c5438a87170cae1cdc23b87df07a610d4a2b4acb8a7250e41dd891728a62b2c316944d08e92b2e29c94390776514c9d4945528562bba48bd4550a7250e41dd945327522f7406980d701b2301430b891714ee29e4a1581ff0a824a5a48bc1ff016e150448a891715d64fd4565929786ba4a5c98a53f584b61b3c0c193f50519515e3408586877751549d283ba958709bc3128ac287770884a1f853914f229dc5ee8ccf08f632c42a080b12616118414e8c6f01d20eec602825b016e07fc06480cb005e4f2c0e781030fde49dc406938d19cd50fea1c8539287e514c110945517ba333c058930b053a31bc0748c0504b602dc15293cb191a1fb43ae88190711515629c943919d9514e6768aef08fe333aa28c62d01b211daa20caef19da1204658542b98de339c0c1942aa52f07dc92081d101664a5aa05c14b28154e3612d938ca87f5104a1f829b0c5a036423a8477074e111422485db0c16513c1ae818b262a0754983821f047a14e41728329058a161c1e9923f1961513e23a80d90c5a51369828298a88f06ec3ec543fa88250e429c944725a20ab42a086030eca0d8c920826d03aa50fc22287df0e7e12ec389544b84b60ac48ac5449866e0e34406881aa88f50e4968835d055a15049e45441a88651049eb9445810e50f2a21c44d08e95106a1c853901620ab4301845301560d8c137943f97ba3014637825b22ca4574868911d0b22011420285ad27574eac1d9543d8bba09ba3f5c61704b60a043f387eb0fda207c14681dd26b950e61549438a58f4b1c14653d786ba4f5aa1dc5410e294ea629493a8a87314e4153829f0ec22bbc6468bdd180a087405d939f199e18242a086410e7e1c541ae8c6f04b64f2c3f68819070d4e7e3b0939e8e3f096c14087e70fd61fb440f871ea86f1824320471f851a1c7c1c6543595de333c23e8cb0a867062c98a5431843a4b743ae87ed285f20641c6542da80e065c9c7834ea85731bc5ee8c0527071b3ca065353876e14ec36a843316e24d4c283845703fe1284301938308e5) (q (ReplayFast.packedGroup 6 0x18dc2e254ed8fb61ddaa20c7ab02393c0635194409afb10841f14d71808a09226b3c03d006e3cea6a8cd571e0235646cc8d711aa212cc6b34d518b3a0114a948d512a7e4b9c94a4d5185a23564a788d7d0b3a011427d94ed1aa13c066b5859d008a091c3ea882f0766102c67f4e678fb61f3a6ccc2f506fe0df40e495409a8701ec03e95471a86393c73382d31b31399e2ce8045048e1f5441783b31c5b100c2028f009b2b13c45c84d918b3a01141234d4380f6551c2ce804500fa36446ab8d4301e20b4c6ca8d83295655426cac64905a603c4aa54d9180f6551c03e8d91293236526dfd53b0d6136566ca95549b7354a41244d959b7e365416c8e6a9b2352f4aaa8d911b720b4c7334d918b3a011494a88310fae38b46c882772a8938b616995531c5955562ce8e26aaa709dcaa1555185e20dfc1c0837d023e04740cd81612aa9551e03d807d06fe0e041be8e551ab6367402082d301e239c4a5e8e352aa2554c757827704921f543d4811f023a066c0b095471d6a0bc4aaac36b0cf60ca2aa3c04100fa395407882d31ab652f471a827704921924aa3555381e20b4ca4c8eb50c92552aa4cc37f06fa5262aa8c37f06fa166c2cb8eb51d5e52661789498aa9f166c3248247057a55363fc87ccaa9701042cd9547048d55263c28818a7c7085c9f1554786fe0df4a62c7d50fa61ea444f811f298a19c26dfc2d505a636faa9fc0fb2a7d55162ce80450489550e2ce80450f064a52aa0c70b06d554fe3268496aa7b059c035553b90462302a9cc6a70b8d01ee03d8dd09137227c44d55378eb654d635888c129a3208c1c64dcd8eb60e3203dc07d1b9a37546a3837f06fa01eca6894b71b11534603d80f12a6a22c4a9b8df50c920b5ca685537808603c41bf837d06d20d9ca9b819b10621eac08c8d0702ce3782a9ac04306fe0df43d4882f2a6a37d41b495378e120ed46f8553586fe0df4438953383360d9a03dc37f06fa0b4417782f11b1237d407880430c92534445887a9023e066c03d836ca9a31664021837f06fa19c4372836d0336047c3d3882d252901ee6fa86490b32010c16886e50ce253444584057846a01ec02b801299fb0bd41b547878f0e20c245fc0532a0d01f603e8d47117e0b8c6e848bfa9920dfc1c094150592195c6e8837f06fa0d9c0e584c484e7495c12a407d855e01f42ce859b29d60b9c75a407d917e54ac13994c91b663bb4a998cfd008a01f2a99c8e11e4d54c62e985f6a5134a5494885f69c4f0114713407d85b201f2470c37f0702195c17382c8917f09cc754407d848e191c07983a11a1608d41b987cd0faa1f4c42987a9113e125424b9289023a19bc33884ef0d1e051c362851302fa084c3a986b511c222fc029881703e21dcc03e8502aa5f0b64a75552d833602d2a95c37f07020b94a0a54e380a601aa139c37f0702538c0228273282a0b44a954273a9c609cc022839b1a1616b41c0837d1a06014c20688d7106220a43c987d724ba01ac43e930102c20b44a504273a9c609cc022952b90fa1f5441794ce84e7538c02294c906fe0e041c1837d05a20b6416382c9004a15f432b82731c963a34a94824504ee0da4796870d098954a6a6887d4a9c70abc1bf838129c60b44a0a94eb05b23672a71d4c91d360e846ad8d0b0b5a08d41bf83810706538c1639415059200946ce86430afa0104139887d1c6a1f343e585d30baa3abc2268e94a9c7538c43e80412a4f36741748e70a9c7346c3e7925d0faa1e4468585ad07060df402980370826538aa92c27b0489548e2e988daaa4313ec217551f8486547695385f6aa3717dca72889caa2f16ac31b9516aa33028c289926eaa2f0fe42e2551580d24c3c2e255139ab609d471a4ed58f364a826b0c5d30ba2390ca708ed49aa33544a708d60aa2316ac2e24835906a10b2a87c0f302395436375925eaa1715f41394ddd81e203cc6e694c91bb9542603b80791c6a538474a550780720ecc9658068aa0b1dfc41b55038f2601aaa80d5010b22163c6ea55019d5216746f554ff900a1ecaa7ec0fb0ee553ee01b8d1aa9f3051ca1f94f7a4f205aaa7ac05500d553ce2be8686a9e31c24a5954ef808a4f769ee8246a9db09dc12254eb86fe0e0475a94b51ca953a603b809ea9cf49742e254e58fae0912a71c0690b8a037431882aca9c30dfc1c194df8bce024413954dd90be2212a6dc03705aa21f2a6cd49f11b9530e9f585c6a9534f142e2549d8cde527c43e54978baa10b2a17c7cd048d4f1e400942ea50303c416b8dfb265a237a6fdc58d05ae37ea711c857106d386e2c893c710f938562cd8e1185aa091a706c4ef15cd381e95582449c07152406381f09bff03c416992809bf71924a664dc58b363c9a6c6c7810fa9352e3a18201095e12d42854d0ba986381c6e28dfb007a352c2298e230b2e525c7018d0b24ca2254a6e85fa9a17530c7038dc51bf600f46a584531c46525c68584471c1a000c70d8dff1c2236326fdd4c31c0e0dfc1c194d91c46114c2228d4b1c1a3854a6d85cd0baa09b46fd4e159a965274a618e071bfe36346e28e1505a209242cd94a8a9b701e4a618e071a16386c6ff8d8d0f9a4994708c42f09f612c4708549d9b8a527413a8dfaa9b3530c7038dc51c2a0b44a6c8d4b088e383470194db29bb527413b8dfaa9b7165c12492a724dd380e6858e1b1bfe) (ReplayFast.packedGroup 6 0x3bc49668e6501e215441cd83c90882009425386551e564bc416b944110610f262ca839b2b8239142e995c31af600ec03b854f0a9a0e9cace8ef1259a3994078823719be15d42be84a700424bc43ba92d7104e20c476187730f560f2408e82b90f95570e2a7854d074e567477892cd1cca03c42268f25088e3ab42ca8043252a56fe41887ab023a56ae1698deeab3b337c2a685512b3a35ec0448447088215d4ad0c54f0aa23c146be95a0ab3b37bc74380c5259236dc097959d1e4a09ec2cb95c11c8a174cadf87950f3a1e6c930889d0faa4bf42fd929b065656aaae0c54d0aa202442f38440ab7f00f4ace8f2504f653a40708d36ab570b44372838f06d5569e32b82ccab3b15342a885db088a11047568091007e3914ace83af10621f5cad18def0b3a0912ad1c2751bdd56762228ead07da0fbcadb8ec2a593044459fc0c5041207ec0bb40c5818a3c1208bc01f0169031608b8cdf0a9e154406283a3096e12d42548451089e110c1db8db71e56568c7788d7b1e4a3b6459f83a1091a132c01d80790ba2164c76183e307ca38842d3804f046a4b2259fc54f0a9a122c3248ef1259a3992062cead018a3cac2cc87470e721af459f86e519be152c2a7854d1272569c5a182d109d613dc6db84c3263e4b34ace44f785de3a1a062cead022e2cfc2888cdf0a96153433284b9095636dc778804301e61334ad48825106220b43d58869023a2cec27b86c5018956a62058d36818b1d4c98188cd11721aba060c0c1018a1dcaad1c54b0a9a2cea59fc1170a76568a08bc117167e568e2a58b44822f56ac74381171e2e152c2a68b3f2b4a0bc4ad195a92b7e3c94ae081c51b6e37bc13b82d31c8a0ce473255c19af609ec6f755bf9e2e152c2a68b3f2b4a045cad483550cca17ac59d8b250d8a1d5c1c495bda7621bb2ad4c2f12ac5045e78b854b0a9a2cfcad28f2b022e36dcad495a31d0e07146bd8def05aa3994ad582751c8a0e3cadcc33906d156ae2a58b08ab53045c6db8f170a96153459f81392b49045e7958f170a96153459f95a5033607ec101811103a256a416882e31cca37bc07880410b3652ac08b55a99e56568c949c2d91bdd2cfe6f792931b6e56a459f92931b6e56a42a58f2b05b22c5a59fccdf2b460b4c73295bb1de22cfcad58ec2967f3c5c9498db72b52568c1698e652b763bc42a6867b2b7256dc76c84fb167e0b8459555bb8a9e1534ac755b9a5260edc25f55b78a9e15342a883e307ca15d400f8440ab6751dc69b55ab89963c12949ce872b523c5c66f854d0aa24a4c6f795b30e1212cc25d8f251e0a3bc475685970996011494a8ec3104e56ac42995b5804a008408092d71cca15d4a9f844109f63b62ad9d5a9252637bc78b87410e721534795870f2b6635ec023844d027a3b6408181011de2399427d82d5162956cead48e87252637bc2a595b3162e2c2416a809904ea399454a8e45054a56c2ad9cafb15f20b5413a8e651c8a0e3cad8c33906cd56be1868328a52737bc9498e651d0e56a4ad182d51e5607146bd854b0e123c9413d8b08a5273a1c1ae95a902020b3494985770cae337c778854f0aa23c1425e84cb1d860edc1f155ab8aa2153c710813d002a0f9469b83ed28ed56a63a087392b5256acad6c6830e2556ae16886e505c61c241778e651e5636dc6f780f10c92166c020811d265b4cb433855a98e821ce438a82f10e1d569e5a28b170cd62d0aad2caff1676144c5a255a38a962c5aad0c4cb1d85567e06393caab3b03c4732548dab1e1312972d2e502312196432882899bf337c9d6854b0aa2153ca468c9e99bf0aa466f52c7818e1874963478d8f2e1e3266fc54b0a9e154465e8cdf08f64eb464f559b8eba0e22accd3b10ddd0b86104854b0a9e07ec2a685512b2e13ac2788cbd1672335c0bb8111025e0c541908b8b18b6321c0be8691042e1d6c1c6881d10421ffc45c87bd034a069c288851319c60b84304847b19bd0b862a7854b09d613c459c8133186a04443a087390e1e199425d8bd305c21abc13d84091d65565e782958b882634b2670c6a70a96153c67055899af6163cac48d6f2b16565c1d98831105249743c98d011af6152c2a785511a9e16b402985c500d601a4277847f1979565e01c8d00ab17562c6bd5595913e223aac5c39b2b16224441788d71a01564e2e086310c1956462778c34ab1f0ea4966558d85b2091aac5c58f1a9e16b42e39589881a3402ac3c68f028e1d6c1c6881d0f5e217445c816f09b6100435a55858dc2065c1a753b38eae1b149d952898b2a4a22325c64b0d8e0afaac1c35b26294b66078864905ae047496c82beab030eb4abfd36f0b894de60f99378aafb1da49a34e0d9c1a2bbaa66c58d299955ee1159466aaf30cac13848598f52216408e84ef092955de02c8254aaeb0a7c137552180f25482ab9c27b10fd55c640683349f1f09d47c74f639ec60b5416b8f4a9ec73d4416c8f62aadf49fc13d859704891f863cd87e0a4ff01e42e8927eaadb1e9c3cc556b8afa09c2ab4c3392609559e3b386bd2acb1d143205563871e0da2ab0c6ad09e5557e2c88244aa2f162ca8b955da78a0912aa6d54d057d556e07080a4aab301e404f55578ba2554e31b85f6aaa316b40298254aa8f01e4aa3554b8b56100402a83ccaa8f174421652fd8ba609e497e55458b5a5082aa0c4132a53)))) (q (q (ReplayFast.packedGroup 6 0x2cfe32b80110b1609e497e926f06561b946cd82eb05921a1c189836a85db195c08082ed059903161cd92f104f60312437c0792a311e0e25d80568793164494a80c5807a16443c14057812a1162008c05710de03146bd8b3f002236dc25c8def04ea3914ae0845880230f240084b3f90de3ab46f7859d1e0a56a4a4748738a7a2e321e4c3c91e0913de2ce8d70818b3c1402b80c51e2e12e443940c590de3ab402b801102c215342a88b3f104e20c442987d7018a13dc61284b3008e3bc46f784cb008a337c76195b50279309600880c509de2cfc41887ab0a2221bc2a7854d1b6e12fc1d492cd1cca3a1c02b80110a9615341788c25022a0e4433d8c3b0a263112612c0f110de3ab402195ab023d13de0088cfb09ed031659f88310fae209c429801102c221cc0238c251bde031466f813d19f707147434cdf90de3ab42ce94d4818b015c2598ef101d604040624c2590de57147564b3f90de3ab4ad495c5075d21ce6db83c9002121be02b801109763c1427bcdb70793059c69b43b580b216cc1e640c59cca193424a40579e0a031402b8ead1e561d0439c854b0a9e0f24229845107690f263a387390d7a015c75680110a960edc97c43b59e2e3c9438786eb19c5031639c87471e0a1af469b8d7b002208342a5854f03f603a40708e0c80af57147958599252a20b444f80570c8e0ed406292930cdd03167958057076a00443238599252a209c42980f3018a12521dac0110a96153c6db83b507923c1427784f718690f261da805709120eac25e8f2b0cd600442a5854f1e0a13bc29d8ce2876b3cac02b8647076a166494a882d113e20c43ce866d0cde0f246db8f1705a21b94743838f03920dc21e4c54d0aa213ec28986eb1db23c94ae0844d0bb611047228d7b00e2568c0514057876a3cac2cc9295105a227c41387f91062004467d854f0a86153477883a9259a399432480571b6e12b478283c919be19ba1e4cf171e56192400884ef19be152c2a78671186a144c09c8b8a80af19243d5859907360b5c43880f10ce219bc109817d0c960afc15e85130a0205144378873100a20543e0830500ae4ef21dac0110e72152c3a3854d1e0a1af4673854b0a9e15342778cd6818b13bc782401187923b6461285d1167e3ab40088f17251a3bc427d883d018a3cac3238497001e00142178839076903169468ef100223c5c1e48ed909f62cfc7568c25107a54fc73292c91b6e0314922483d8ba2215442b883d105a10bc00183b4818b0c54062528d984a2cfc756854f0a9a0ea49668e65251a36dc02180f12b7e0ed2946c54f0a9a0ea49668e6500223c5c6128b3f1d5a165406281250966129c7958f050c861bacad483ad105a227c3388cdf85aa37ba008c0111de212b4a558db680230f2476c928d002256cc4138c25167e3ab42ca85d1073e337c9648db709723cac32387cb0b4e5682946d5b3104e499461283c91db2174421795c31b6e52ac9468ef0a9572cfc75680432b6620c43d5854f0a9a0ea496684ab1cca52ac79555c387923b6461285d1167e3ab4ad9882724ca10bc66f84ad1de21234ae195c5807234daad9cc25167e3ab42ca95b2a51b337c246928d1a6d56cead983aca51b309459f8ead0b2a0f2476c839f0072101c46288271c4208d40298772967f4a3477895cb1e5630942f583c91db21d0439c854b0a9a2cfc25b8f170e1e13ec3758ce8a51b031410481fb096205da3e4d5030f913096062820903f6309494695c91d594a3694695b3ab523c12946d5b31c4130966128d7b1e4a4a3422a8f16a51b14447958c251af63c942298ead0b324a346f78045252a20b444f95c505aa3994add84bcab8b3c946128d7b018a04cc098812f07923b642a5854d2b8a3994add8ef109f630eaae2c74104060abc32486710dca3a1c1b8836f06a2021ca1e82a124e94a367568f2b0a9e15346db84c500864a341d492cd106239943d594ab81e20b5c08e4c259e4a52acae58ead007e571c78b854f0a9a309477883a9259a12cc7328db71e0a03c40d195c50231309606295c72b963ab401f83c91db23c5c27d8c2502663c14ad483af104e214ca9f8e65248a195c18c92e91d0d572e062820903f6572625d8176ab8f12e459f55c58f4e56a441683aea95752ac78b8b3f1e560f2476c8079018a337c39c87470a9a04cc25b84ad1d5a3bc478286bd007e166494a88272b52570c24695c52b8e108465555c78a961534335853b19d157162a5854d1875570e710823507923b641cf877300a634daa55d4ab007600fc6db95c31d5952ae79580c50a9e1534a5595c31d5a166494a882d113e571477883a9259a3994099812f0c9237bc16a8e870ce21b9496d55c58a22122425e55c387923b6466f84b11de213ec39c854b0e8e153478286bd19ce56761db84eb194d52ae6db81a31bde166c16c94ab0241548e37292d7871e0db21e4c54b0a9e15342a895c11c8a567477883c91b6e12c40818ead094e3c142bb857d0882007c04492d71af63b0c1f895a3082e2f1aa20c2792a451e662be84a68793570c6bd854f0a9a0e9cace8ef1259a39942a883c91e4a176c222844908823ab478b80251186129c32a8f2a8793570c6bd803b2b82391403b854f0a9a0e9cace8ef1259a3994078827907923ab42218f170346028c3cc87a702310f26ae18d7b0076153c2a683a72b3a) (ReplayFast.packedGroup 6 0x12ac6d483a12b82364c2e982790b1612d46d0889925e1226e3ba8e4900ae57046c98011113636a42578da10d924b2244dce490eea00443a587390a96122425f82e10c8218dc1db8cae8eeb392468880572b8200446e592931bd21dd46ec84b11bbe379444d84bb1bf1226e2c586ad0c8e510444d92f88eeb37947628df9007e174c13c80770b16102492f83b30eea209c418832b10a61e7417680a31b9e144ca9f84b31bbd4a4eae08dcb0ba609e42c584b71bb200fc6f2840925254c069b79300a5f31bac33652c98ba609e401f858b252722641d94ec58736510494892f09c9334446f94e398c8e19ba688c0570022344471c8e491d8a16b47124ec58aa21644ae08d711d8a00f42a582450faa1f3c3cd882f24ba53a41d985c501ba3acc31883b729214a36012813c9d8b0fb4adb8ec507fa3c2a937c053248d3c5e0e9813c9c93015c6888e390022174cae08d710b22554c01e8591251938e602b8d112b8200f46b88e49002238e47208f170b221d2c39c86410c6e49bc2fc928d913a1f5ca92526f8a9615342898ce49c7300442c895c1088638e4202948e9e2f00f42c8854d0aa23c5c3ea87d10f364a3c051807108821734aa9420d8e960834795c29905593c5e01e85912a4935c613d82751c91344601e80110b22015cae0854d0aa2176c222844100e235c413a8d931c72533c418879d1e2e066c04e80e11a213c5eae08e330a9a111422495c1074e1d042a7820305de3b0c1c7870906ce12f496683509ae300f400885911e2e20c4a678d709e2f00f4008859129c935c62a680570aa2176c2208071088a00f400885910fc235c401e8591013e3c5c79594a904893cae2a585511e4b11f45e74f178a96154423f8bce9e0b040409e4ef181f60afa76cc46507693a1e9b783b287e7103446240579d0e015c1f98095096e116a743c3f300ae12dc6d18e869d5b15943374e8789723a1c00884b71bde4a547568ed91d213ab60088ead1db307243868ec3871e0bbc1b84ead905249747568e050b5a51ec73f4ead8d5a39fa743c011096e37bc2568e9f1bb239d40e4870d09723ae475186470d5a5274732c2d125b537be2c8858f1bb1368e01f80331a3d328e2ee8270891f17543e544258b5a371a1f9c0570022369c212848f1b42163c01f83f30766209c41984652a96341224bc2390f9619343248da90956370a247c0110e721d1c24784b51b8636bc35e86ad0952328c2658da8891f0ff46d744259b4e015c0088497084a3684247844f1b79123e6c78d0500a600cc2548da9046a01e41cf8e0d0b16174424788892a81123e3b9848f0f9535f670684b51b8636bc32387838d5a530a212c0110d92369c01f858f00ae383494a882924ba109437287831b7a1c1c6e185c71a6f1ab46d74cf580a634da3c1c82b251e163c2e884678c6e17ca212cda7007e00442c79295104e49944178057092e363c11a8079073e383421287c7085a119c1d580950bd6116a364c40d1a09119e364882924ba20c43ce803f0b1e01e47068cf50a22152c2a78543080a119c2e385c50eb21a2c23f88851102027440b88c702fa1404378848b19c5109601f80110b1e4a544148849092e152c2a884250a7a10142428b8901322f3a24bc0110e72152c3a3854d1b5e125c6d084b50f06370a24bc0111b5e15442a78da300f238341d5858f007e10241d9882710524994429925d085e159c2e685d11b7a37bc6e1859f0e0e12ac6d4849701f635f46cb857705ce1a1c35395929bdf00446d787390a961d1c2a686650f071ab435e8ce680af1e0c02b8def098d38362d68d8e9bdf370c00887390a961d1c6d786bd0d5a337e6f782e1882a341202bc78319be015c70682e10962004439c87470d7a39942588e8709f63ab4722c3b71c893ab620a8d269d0f152c2a68ce69ccb152c2a68ee709f6339a170ccdf0f06015c70684b1002239943568ee709f6025410681fb0a9a0edc1708d2d01d2038456a4e658a96153c2a68f111df213ecace8cd69c1b00447708e651c1a1ab47674e658e721d1c35e4e0d802238347674e458a9632c2706c54b081e37be1db8cb0878f12341e387729b6f163c20685c69af7158c2e34d718b5a382269bc0e12a0d107620e8ca699f704041664cdf8f0600447698f1f00f2163466f8cfb1a6e3a9c94a882924ba3bfc356947a9a6f004478f858d0e721d1c2588eeb0d7a3bfc3568d37082a34c269bccdf073e152c2a68ca31c3a34c411a80530b8e22243b9848d19cd328e2a783b7194533ee0198d3099bf16b470e4c458bba1832437c8430f3a02723f2cda9167e365a3c1c7831b62369c04a81fb0406073c3f28dbd002221bc3e68c4505a2362c01e887c988b36c404a81fb0406073c3f28dbd1b36309638492da90df366c429809503f6080c0e78da71b6221bc1758d9708b212bc6d48b3f89f654fa437c70910a649941b7886f1b5213eca90953f0baa365c19c8d9290df1c242cf87410a9e080c2a683a9259a12bc32a83511b4236bc974823b0bba163c01f929508121a9c2c3860d1052169c318925d0b811f9603c80110b1617443f28da9095e368401f9295104e20c441592650f3a4a3c2178c4510dd1f962e8839f002213eca908843107e49943f28857104e2254a9f92f11b2e36842d18b3f1b263094622c27b1b1530962c5926f0dca366c19c82eb06dd)) (q (ReplayFast.packedGroup 6 0x316662c847d18a94b36063861d08d53f2611080cb041d3ed69668fb51f920fe47de4fb59f6a4b3620392cc9f6b3f247da53dd87f64402989c5ad04a94be697c91b305b2423297cc2d505a642fa966c41307f647da7e4c40507de3f22033ce0700cd35466a88d5aa593080c1009293a79a0b32498c21b02d524be49789310b0d4a0e10b821d04362a1a42ac87710a9497e15882de9e2f18942c348b38a3a22ca6dcc0451b713b8604382709dbb1cdc39f870e9cf31d7c35e4e77842e4d32726c6490579392616c82d71b9d30961788c249c8b0b9c1654e2581e603c472e47298a021ca43c24e0f8caa129a702c6570d0d37f60209283048d34561698d149aab167c2ee8e0c90b750fc42d88b49a9f009400c80b49637144c5c548d787864e22106cdc70b22153c2a6820d05c2235c70983a9259a12cc2588e011c56386470482d51135235e6aa8e2b0c8e0e8410680571a9e16441198d0d091e2c6c2268e0f1c4a1f2c2e685d51bfa021c1388e050faa20bc46b4e3f86ba1c4a702cd0d29b6380419c8e049c4b015c6a78d0d104e235e46b84531c112c6e6aa8e2b0c8e0e8410680571a9e1644119848f1c4a38fc3e58889163538fe2e685d11d8a383a6aac3a1041a0b846aa84bb1c1135561068d0d081a235c28c882924ba2c6e6868591091e5504712420d9c32381408881fb041205dc6868167006e1ce43a38dff1c020b8c1068e2b0d7a0b643568b1a841b34340b380371bfe380417184150b22123c32b820d0b8a171c35392e90c6e3892106cd0d02ce00dc6ff8e012b76384c07982e3071e105444887a90f220464037819b01ba0d9c1b883390e1235541064e33a952091a706c7090c19382e0e293ee9bdf0104ac64dbd8ff208e43e582bf0b9a55e26d1c67b06e11e963c587a49aab1d2c39c86409a8b4a3c2f9489b808a10249ee47838fae536a212c011084a123e2d685ab0b4e153c2a88e0b275a0f8a212c011084a0b8417281010a32015c3c18d87008e38ac247813d038a3a42247c44d1dc256ec77c83a10b2208cc0b08d41006e014c035878924ae0954aa2828505f24924a228643091e39323c1c42505c2015c008889b02c235143c185dd288a021c14282710672381468c803700a601ac12a87c9a4ae1e223c1c44d0022164411995bb0f92384c7078dfd1c320e8432385d50f051f2622681610022164411995bb1aaa1ab471f8ecf1dce34b41cf85d50c8e00dc02987c89aab00442e3888f113e0c54172874104064924a0a8643069e071433686e51d8535162c88d4f1ade34043568d449137109417082e51b460b840808def0022015c44d8dbd1aa937be28c805700221ce43a395891abe1af46b786ad1c8936f608095bb0e82080c023844d027a07141a782cd0c86114c73c83a10b2208cc73b8e750baa0114a2e4d559aaa011c09e81c51c65226e170810100ae07ec10185dd288a09b4137889b0672005c78b4da385c20b9408080571b46353c023813d038a38126d1c285002210942c882e105ca146439c87471b461ab435e85c71112495c12982f905360ca26d1c2e100ae35bc1728101008e04f40e28e7e884b146402b80111a9237e42128da3288a0a146e384250b1a379468486ad1b4f014c2e3871904a9368e2268ddb1b96175411b858d2b76377c32383a10f96209c68488d708a6376269bc08704dd146617085191a6e368c25c8e829a6f0b8402b889b1ae9146617080570a3217042268da71a6e368c73b4da79b4612cc73c4da38e12364e0e28ec29a8b00dc02993129a6f13ec28c854b0a9a108465347e5806e014ca3c46c9ab222c5a2e0d5891abd146625d82e180ae00446a28d8b0b220b846de85c10a32114c6d08045076620c43eb87e50d92091a3f2c0111c1a362c02b8d4505c236f42e0859108a6368402283b310524974a9c46c9889a369c2298da10b22170402283b3104e214c22a8db10d92195432b87e48d930b449748d9a8b831b242e045199b86015c6a282e11b7a00446c585190b83114c6d045199b4611346d3839f0b2208cc70680450766209c41887cb0fae17342ea8d93010e09c412382d51c92365a170c0111b16164402b8d451bde14646e182e11b4e57042238d930896368413b8db1080a0114a8642e180220b846c582330a3200442c88def1c1a370c6d1839f0ad2497431b8d370b81146600882e10a313b162a68551011211026f7c5d10ba6369cae08d9285c30b846d745198022362c2c880571a8a153c2a68def1b52195425584af094e368400c8025075a20a4424851901ba18dc24345198b2236c41d68e0d105249744168879016a066c76285c50bde1462762c591291d37be2f58d8b00ae3514008874b0e72152c2a68def1b4212d46d884471b4e13ec320863719c9392619c8d9a9bdf16447068045076620a492e95289b47153c2a686470c9235f66d4958f1b2d359633795950b85344698083ac99bf3554ae08d649137562425b8d5e91332fa40b547759dba13ec77a44978552183202bc0571a22125c2228da31a12038422280111bde376420294cf10621e4c03480531b8d125e3ba8daf0eea392402b80110e72152c3a388991b861af4356849719be131a24bd5c11b26174c11b8e0d0b160e9c24b84a905c236a41d08d7c892f153c2a68da109860e6c97892cd104e125c6cb489980ae1dd40088e491136) (q (ReplayFast.packedGroup 6 0x12f2b62d29d05da12fa778c6491de14e2e39f873727155b0e3cd809e991f1d4c64756c1965a11ec59956018e9a1d2c0829600ad7f13c451c56bd808a01048525657874a595ab5dc5b507d55ae692b9544ad6f195c1655657874e595cb5ac0cf08e55ace3ad8c8aaba71d6cae956b18196017ab57c68f2cb9484e909841307f23f12909cfdb07f6484aafad5f522195ab690282d523255aae7ec841324515aa6a0992faad4f16d41f156a58046007c00a815900bd53e63ad821b29f15a8e08a968e98a7051c0a28c528e3b58cc38e56a1964a084c5bb569f828e58dab3fc6572cfd5a76b4c8a78835b59ac9f081acad375a3c5be569994c613ac51e56978d1e316ab4ac69118b55a4e3408edcad231654a83568f842e59ac9f081a4a8ab1d343a5874500be13a41d49454acaf15e4b2b568d810a020c107568b809202d2b44c10906760b1ab43c05b07cd5a162f0826ead070234107568187520e8c25e567fac62130ab3ec3a92bbd59ee0ae9631061959e62068f40acef08ec11e8a172bb627cab3ac5230a0d59ce925948aac37045410987530cd6586ab38c5e104d9217e42f8820a9ef53dc35a566f8ffa497aae6c1450d2257324c4c23d0619261e4c489870b0d59b601183e6acd7085c1c6566982f20d42b0dc1450d22586aaa7c34b2a9e0d32b33c19304dd599639f87372cc557a6af487b2acc71824b30c53b0e1d597e39f8745058a594eb29830cacbb4f643358dbeacb71274272565983fa49dab2bc57f0c5d59561db84c6aca707f41a8565189125182b27c4a10866141ab26c0470279592e2eb860cac9302c4b23c53d03a959162f08d36ac871cfc39b853b0e25590601b92ad29b558fe1e8962a9e2f18a478b563d903a1ffc16f563bac66161ab1bc21b2c6d198e39f8745093a19e433156398b7e0282b1bc115113158d627284e102b60f9ab19c3a9074a1382325c64b0ce158c611e83a90cc2161a490c91d1242161a4cdc9971336161a4c9c9911326161a26cc69302961cfc3a2885d100a1362b17c2d721c558b65ee84eb17a51c7692984e689b31364a058489055e198a35bc49d25d91ace35b871d0d6558ae24e84e0ac5308a42ad562781b6083a294c5290a1958963919302ac47022c13747bf8d8a05f437787bf034d4a1e3a9821b250e0e2a1c9c1470725588645c88af2c3319acb0c561f81e637f2ad0c6812b415876296937aac3753dc3585617867209b2b02c691292508b611693bea5f31cdc3a286bc9ee74be4b02961722313d8e7b18f72ac331bb439186b0ac2f0b5c16c90e4ac2b0d5c1b082ccac273dbc16a8f9cac2307cc285560f995e13c467652a5a54a05bab06c52f0aa5582e0fe830cac130514a3c478b80d21dde3c58776ac0f1a3c26d5605a5f2419294ac0452529320e23d8c82a7e74fcc0b55603843604545f4816cac0304241075287a50e206a5e7c47b179d57fe2099164a4f305bc93c86b084e709cc3e655fd86ba1c52abbc5b32aed57ee0fa84e6abf307d42fe4aad890211ec55655c7ab8e2f72afbd07305a644b2afad0b505a6469aae8c1092ba121b6436881a8fc300f43f094e8800700f43f08002abe73d6c1698f9eabe305f49fc9418aa9b1924aa655ef85a63dd27b1cf631eba0b4c7d0417182e23d620d5c1ab03b206b2af6c041048905c61698f9c82db05c40ed816cabd70b646dc55e9900a51e246fc0f111bd579e29e845eabcb072c1b855e38eb60e4aaf0c51108c10e4e10d8392ab8b0214ae255df893e00baaeec5290e1d576e0cb8350abb33dac209910cabaf16b4aa895d58e3217127b9cf631ee50c163ad821b0609574e1c6953b0d69568639f87372b4106160c2877aaba30cec16647b98ffe1ee2ae7c523093612f2ae6c7af100a22e4a3c816b05ae1ac2ae5c78900d157263a9866b0d614afe3488145257d045e00a8116ab8f13bc5e955c5836a02d2acec0472b39570e08a8b52a6fb13bc9be55bf8a6e14d629a8370860b4f1c18255b5806a3d9aad9c16b03c60692ad5c101059556a63ec813cab474c3c03455a18a621c3aacec1c5027a009405a40a5a872129a050c6910d69000e05280030141565696588c4ab2722e445155539002554aac8c82f07e556361838105059556263e48068ab0f08840e655798c9255ce07882beaab755fc1d95557823e003c0515553916a1ac2aa7c08d04dd222e1cd888a80cf00dc033551f8b2e547aa7cc4ef29f150a62a394289aa301f46a8554b80864a5244dc58f113555062c59540aa7313acac3552985aa553aa92c0332ab537fe0208dfea89b1d54a2649178432245aa16c6e128594b2608492c8aa4300f4a924e0d8b3e3832a8cc2332ae5543601f9294a9cb162caab4e0386f6380a9d1c53d2745098613c8260a9b700dcaaf4d67808a359aa6ac52f0aa9533e10b838a96e314a45b853a78a564e9a978c39b25e121fe119887ea49f15349274e21841a3882a61c23d047652ae1b4949d86e252460c5835087e7163c1f94db98b3a36e2130c0770ba60982a3dc59929294e6e022939aa66f088499b54138d46504aa3cc691060514862908c42999b3334653521195c25242907c18d0a154836908920f09f64832666cae908fa3312576c05d07c90fd61fa8fc507de3ee2570cae108fa12046664ae195c211ec57645df8bbe1102a2ec05b041d5106641847d18ed) (ReplayFast.packedGroup 6 0x2fa448b575b8bba3b82bacc68f09de1ad2babc6990d795d561e892a32ea7081423b5607828e13bcb03575187a2107aa27d44f0559507e10c941e8f631ec49ae406f8ebe1c3a036cfeb05ae400a000c06f000201b2ba7c7690aa55d362ed8440ae970f8cb5397498b6e1d3aba3d2ef039d5d163b48558983f120423f8c1e9c1f131c70784beae8708741c65741874e0e8c2bf85710c1a115ab9dd73b08e159b62bd966cae7f15ac2ba860cae7b0f8cb9dc3e900b61f7ab9cc215013257c2accc7572b324f62ab8c5d90c19076e0ed81d92ae15b7640e8819100a202cb6e8302ae6f1cfc3998640ae6b14ec38b57338d061c5aa24c67b1cf1077612d875d0c2e5ccc14681dd03ca5122b99c7ef0fda203440c833703b24d72090c22928cd046e090800502355cc611980532e5f36341205215a462100490a5729874a5ca2b96cce519de144c5c75495806a5252b84c59d2e115bae2f596ea95430864550565b8d36596ab59c7592d6558ae34d962a8aaf08a42ab547b807251eab0ec03710f954862cb9520a8671b54b0e46b78d361adaa07c35d2865499e1d29266a7d315149f443c7873a0f1a42cc0f310b15026a079408ae5704cc26355c7ab8e2c22b94c5b50b0d5c9e94883aca97f00f4a5f572594ee24dc2778a60ac875c8cb214f8fa22e3e3c82a5723a2ee401413b9022a2ef09ec8bb57218c6e595ab3dd67b25095c7e8de94ef21d95c76878903d04ea4592b8dd30508b15c660b787b1070d5c560fe850aa9df1674a77409d8346047c007809ca0a35c548285717828a051c62d517784f2434279ad1771e695c5681290d304f240228bbc27904f63d82828d17720a209d48875713844e03a2a9cc21b2a71525e0409496ad87166cb7d47e3ad861f8ab88d03921da09d48b0558980a65622b87cf3104ea3d3ab86c59922314e66228870e89ef13dc9cc94a6ae17164491c57098b2a163c88b57078b22165c2ce92069f33191c3248f98907b20f4a9f57058c9219c2b81c6470ce15c0641c842cadff1644937406780a6019ab7ed0a7080e3d6299bd3371f0610147c6533788264cda79acf3504ee3cca7c7c27522f93d1e7a38f8f1ee15bee02992aca04b09dc81256cb80a65b2ab7cd22f08263f72b7bc5970b164432b65c597255b00dc9568246a58711b4961410b82165b2aa5fc07704ea52fab7ac0411ea95bbe2cb8246add7165496756e99f6247bc87991c32dc700e41f9939910f95b2e39f87372cc31a0cb3056a1adc65a82b5ec7ed2b3d5aae0bd93e2ad2b20443f9959eaccf086c9ae5657a07a09ec8785643a07e459c13a90f2ac73096cacf4e7796fa39dc63255ad8b221f82ac9c68f2d2954d62ce948ea66f101c8b64c839916320c63b49338b421082085c10b05520a9418f830f063a24ca628c0b10a824cda499d39d18a224cc39f87370d061c4c177965492671c344994c5198a2515664695351649314664685eb0c1e322c6288c770eb216fca2a553589e231daa2ac0a12b2618ea085c10b06ca02c42a096d682170c740855345914a18ea637c45501d11fae3ae863a82174eb408546638b5a386a085c7eb02164d14305829d0552595c2eb8745063e29dc97d86830a76590c17182ef0cc6131c2c3845328a931ae3ae863b11564d723f5c10b268a0a7415485eb063e14ecad6835b05de30145ee8ced172232c463787eb18d65aaaa60c75b0d2254d2499c7072c85042e9d6875b268a5b8c1c693450c161cfc39b88191016042c341853b0e260d6c4995455ade216d427349338d4e514c97d829d0552595c2eb874505c60bbc33184c1098e126c22996f109ce16d42c396bf124624a49c6893282170c3c0854c4d815202bc0ac47e184ea1f82085cc4d05524d14b71829d021550fe22984c696e34c9cb3393148217144440c880b103a22e441096570dca0b44b7496eb2b5a0d6c177963902164de4a1f8b2d17ea3154b778c65028a2dc40bd8e03192950fe3178c6b8346191685a84131ead18be827828388263d02085c81b0fd2207445c88190eb60dd42eb85eb0c1e025422980a901ca039c05782832d7a042c63585470d1e50fcae988810b1a21f432294c082171d343a5874524a6515410784e50b6a042c31796cb005d58e6b1c8a38989b0aa49a2881d11722084b7487bd053a175c29d95ad06b609b462691732de709d488556f183ea081407456398eb629ccb1c89e8ab5b1cfc39b95acaddf5ba4b76cc65194e4e345fa4c6b97a62ffc635825b050131363ad96eb1cee3134632963918d95bae3ad8b7316fa58e45c756e98eb62ecc5e3963917b54d1639b9344adcf16fc31d56e5874a0e8c20c56e38436085c57f56e18d8a05f42898500ac031cfc0c7960106a14fae6768ccf08f632c24d4c9a927d536fe3488dbf2cd558ee35b963aaae355c4a3c481586ee1a4415888ad10122054b6fd4792dbb078c19a46b38cd64f64a9d86b2adb70ac4443880d28d55b6602c8256adaf04e40ea56478272591ab4fc4ef2d3d55c6ab88802ace759cc9de56d58282050c3c54c8f8eb6323ab69c71d25f506b608a81acada305f49f155a18a6256849c59324ad9f54eca1f5625ac4a5722550c21b04262a82afdd5fb0bf95b3634895d2ad97035c92996c987ba017aad9c213022a56ca703ce0700d55b1e3ad968ea8835104567563f8e8a58fc78b41038206))))) (q (q (q (ReplayFast.packedGroup 6 0x12a477e44298b1a10146a643cb893210a41e5858d1d6210144328f08879710a424c858d0a9215141e58455089a131c02384911d423b3477e8405075a3a3c413882d01ba499443c842b0a2e01c4a9644918b1a152420788651a3a3a5c752886310ce499442588771b3e121459f8e3701ba35ca1e5c4290932163441c84910796103c41b4839885212642c688391d4235b42028e8f01c234aa41cc4490bb610a424c858d0b1215242a2840f10ca34747528867109621dc24185150c621b9430643cb8b1a151422c85230a5e124420788650796329c6c28e9289233a846b68ecd080a20e2214c4990a8a10a46bf8453089e11146b68efd1d9a22a441f885710f2145c24881a31dca12c46d64d638a92358a6bfc4291e11358e2098de2885310a420784990a92151468e886310ce4994429884b10ee12442428ef301ba358c6bf8049088e114476d8f191b3e145c7238d73833649d26b1c54511523b6c2218f190962145c0d18dba8853103c2c484990a921514229844f088a3474431886724ca214c42588770922120c318842911523b4476385170962068c6d244298a9215146b98d630a2a10a437285cd0c1933062a4854719825d3c65e4837906e347271ec84b10cd38a62ec85db0a0d385e77e8ee91a3a37066e084909bdb176c2c34de381c2121241cc03f115220e41d94dd78c7a1d3a6cfc5490a8a02042ea84309b0b15242a2854719ae0f446624d7b9e06104469a4d798ba2361492c85f29093103c2098d2a907715246c28483109220ea6aec5f30ac655026a9c7670c8134fe3b39756967f151428b4589877e1622439c4b71b6916262c4887309322cfc7398d3f08923a5a69fcdd71d5634fc45484551ab934fe38688430fae11546ae803d1c52367c0e48ec2967f16244398df70a923ac459f8d3f108e120c31b8eaa9a7f49946c2844b1d2d2cfe4398d5d10e612646fb8549167e121442688691d563a8468ec5472ac12cfe4398b3e8b1321cc2c48eaa967f038468e48a18ba64da22c4c87309323a946fb85890a8a151c4508eb11d421ab4279886310ce21a49328877111e145428b86e5033639cc59f8d5d03463b0c6cf4b3f8a9215142268e971af610a2450c5490c6e120c426887909e921ce24c8df70b1222844398d3f10ca2cfa6a6ce6d0a9218dc2414d3f9bee16242a48545075a209c92b92651a7e10ac004807101021624432856d1c7a09bc14293131c2d34fe2c48df710ca34fc6a6844d1ad935362c488651d9934fe2c48df710ca00fc1d9882d10f2151477e85150a2e39f4372819b03463b0c6d64873893237dc45088730b12378c432c5470d5a0eb443284f2967f15241d688291092120c31b8f0890e7228424c8df70b4a21cc2c480450766209c92b92650ada15242a284550892358c215800900e202046a9826f050a4c4c6a648738b1237dc0228eb707665dfc413883124ca1f5c45484491d8e148c2a284ad1b4a21fc04c852f10e522a62a48545167d228624c8df70b121cbc2a4854503ce07843908d351a7e3c544628e8f104e20c4416882901c249943eb8879109235e427a8517090637b4791863b115222843de87e9089a069476b887f085602041404d3f8b1237dc01c8eb71dde151c2568db5076620b44348d3f1e053ade1d992e709213a3e2a484851cdb20ac1d64e2985b221f2248c6470a8a151c24848558a8a151c32384f510aa124227ac54509e937de6fb8ea1082234726fbc407080634aa27ac6eb0a29124e2a3816709ea124c6e0c85310c520de434883690a3020c04487de893312644284d858a9215142e884289a7f059c27a48519e5234fc6fb8eb72f0a152424184850c6e361224cce292f0a21443c984991b8234fc01a805300d6059c78743cb8a92151c1e54df7af0a12646e085471e1e2094416886909ea059c69f4b3f80f210aa249c5450a8e03cc2494499af0a5df475b8df71dbe12644238549090a34fcbbe8eb7167e361679780e108a6361259fd77d1d6e3c3c6fb8edf2f0a15242a285d1085220fc42b849910ea218c0258547096e12c427a8f1d1dee058428b8b3f0926066c73680eb1d1e0ba409e44998a9215142a3926510a610a42158567001e12642588ef69bef5df475b84b71bed0f3e41983ce9bef5e047978df70c6e3ca26fbd77d1d6e12c46fb9473076e111c6c28d3f0a8a5dec0708ca71952521c56a4df7aefa3adc2588ef72f023cbc2238d851bee54fcbc2d77b1a7d54fe2a4848501c234fa6fbc84710a2214c3eb953f05a24a6c6fb57838ed64ababc0d77d088a3adaa9fc5450a8e124c248953f01d6190c1668e6caeff1524bbf577d9bee34fcbbe8e28aeff529c4158484aefb014cbbe80dd01c23614bbd94ef05a2167401c83b310621e4c03581612b3a3a3abbec59d117e5dee2088f0eaef3498403f826302fe1dcabbbc5d1085d57a6019806881db03bc07680f12bd159c6b3894df0fbd5dd6a408554aee708a42aa50dd8e6e11da844d0dd05b20b548445771979a2e9c3358bcaaedf1a7c273541d8682507286ed06105ae4372bb6d3cd0591197632e86590e9d5dae34d874f0cba13a2925d24b066d20ae425882aaed3194c328874eaecf0874b67c75b2d9e0e32bb2c215013206a2b27c6d92c9d5d8e36b8350aec304a409b80d4a5ef031c97b575f8f6e206c1c3575d8d2e1a542c34be9843a) (ReplayFast.packedGroup 6 0x373224ec5470a8a2cdc9d685470a8a336466d8c9d09e216fc781446f87960fbc0f786550e6a12721f7c42b03de19542c2858307961cdc39a85450a8e335c1f783d1194e139494292ed03fa07d41028c5d16761f7c21b92530cf219dc33a93a3187633a46738b8d09e2586a215c1ef0caa0f2c39b8733086610aa21ecb7d165a0454611442b88e211bc3ef43ef89d211da1e5c3ef0a460f2a1f7c3cb087a58340f78545095612d421583d11bee329a1e5c43d2c1a07bc2a28543106e29a4533886307de0f441ed846d194e0f2c41f841d83de168c6fb43ef887a07bc1f7865508550fbeb06843d106e15141f7886314ce29a478b8477040a10d443243ef83de15142d183ef0839218eb068545106e299c534843d03de324c431883b08e2195478b4863ac1a20dc61f8545087a07bc332872d0a8607840f5872107a2329c44786790cee19d432a86510d6e30ec6748ce7167613c4b2e8c8924f20df420988630e9d223eb068837192615145338a691e2e223a649c1ef0b46167c22b488f906e58342a2843d07a2329c1ed8a6714d207bc3ef80cf15d21204672888f0b0e18049574c3fac1a151441b8a6714d210f40f7873d0e7e194c97187df08e2329c10280cf07b62ba42408ce5111e161c2ec8457095e139241bc43d0866126c41b4b8588664ff221ecb852c1a151c5308a630a8a335c0f78c3f2c9e10cc41b84af08ae167c78b93fb087930fe2a2854719ae10cc2a2854719ae07bc41b8839095e0f4c6fb8c9e887b13cc2c3843d0a192e1ea44804101e24baa5c2d60d0a8e15142918cd6967f10cc22b4adf832e1b841a648a9a9a2234a447c59f0c8121ce1c6953b0d5d138631483db08ed124e1d3859f1bd90f2ebb486550ca2081c27241ef83de124c27083cb092607bc39a88698a365094433c1f50aa9162639b87352ea9126628d85548797124c96981ef07961264397854903ce078439085470b1231fc28d93a10aa6311c2aa8cc30ed62e141158cbf15be0e342408821192231ac3de83b70dd6069c08884c68b13124c45981ee89c3146c2a9449390d207bc433886909c210641d4849309c207bc2c4854707a20f4c53084f309423c5c2c3843d0fbe07fc291850c90d30edc270449389c207bc1e585890a92151c65e8a5114a621a444783ed09360ef421f83d709e63c0c69a8eef0a0e124c439488f90d215245298a510a8e32f427083ed03de0f2c2c4849b077a10fc1ec83d709e63c0c69a8eef092636d425b850b011e21de0c8802e90d307bc2a485472b9e32f2433c523097910fe24d962b2856138c39e869f03fa494c2c3843f0a1d1a6e279869b0b0e10e4283484990920fdc2088d2090933afc1fd8d2a8d37129434d44e18a9213844248c948d371a6cb1a4855887259d2270c1ef09c2126c42a4865aede161a1f7c8651d420fbc75f486587ee100c749485587963c0c2a38c9f08220f2c69a44e183de10cc0f78523106d11be0ff846f0a1d10ae27184e1040a1d1423b41ef8a8a10ac5338549198a151c66b8a6903de162442a8d852c7e5d4c27148638a8a339c653854719ae1d149768b3b09e23c0a42ac42b0a8a2124653442b8a8a151c42a842b19b6215e3b4960c8857151c2a2885503de0f2c2979773097a130459b83b7022210ac64e485590aa07bc24ec4e503ea5352215c4f1085507be2a2854703de127442b93a119b9215e0f792d30a8e151424e8c850796126439781e12c1a1dac66c88570dd631aa42bc1ef079614bc78a449d893a07bc42b83d10a92151443193a11995218e2a4849d09320f2c0f7885707a215149b98b8725a6320439781e703c214bcb0683b70ed21dac2638cc9198e04446e68c6b10421baca00485790ae1554254841890af07d427388558e6a5832425c5490a8a151c0fa81f7263632ec1e9862908ed12760f785890f7614bc2a985550e6a1cdc0fa849d10930f2c6bd449d875215242a28547193a324c518849d09ce1f7c1ed883e8f7707dca6a41ef875216242a4854503ce07840f7854719ae3314533884b194e21241ee83db10aa07fc0fb80cf01a611bc574848119ca218c43288570b0e18049d1845b08ae2e3404a80470a222f5ca3f976516761eec0328c3e90cb151453385472cfa335a431c54514ce151c66b83a90782577a42ac5490a8a331442a87df0a8e335c42483db14ce0ea42c48435093a161a42bc5450a8e127466b48558a8a151c66b8a670a9233141d4858910a921262a28a670a9233142a38cd707521624424847710ab127478b48498a8a299c2a48cc50a8e335c2c482052ede2124273484b8a8a299c2a48cc50a8e335c1d485891b0a58fc23b82052ede4a8c424c7450d3611c441fc4350b0d20ee23884730e8a13a610284e8907311c4239873f27d920de28385090e7e4fea36cd27f253513d60cb939689e71b6436e85868923188c3ef442b8e5a07840f5872129ed10a60678476879712641e584290c6e15242a3842b106e124427a88551dca103c35684831c7a13ca41bc5471d423a7420786ad1b8213ca248c849079618dc41d849108863b32248c4990d5a12441e544f59dfa103c70b442b8796126421586ad081e124631b858d1a3a21a444785ca885712641e584291d4212446b6842b09320f2c2148ea10c6e16343758d79088e3b32248cd2b09320f2c2148ea11ac6213443c84f50857)) (q (ReplayFast.packedGroup 6 0x3952390cdd5012a09eca8994bb1d5d03ee07d8e711baa1c8417a8eb529f654a2390c38106fe2eb47388dd506fa30241b382d5038a3ad46ad949904f63aba07dc38106fe39c46ea87211caa03ec0788e9b1b3a0bbc60482d509663ad2390c0eb06fe0e04a6382c705d23a6c0798d9c8d37165ca8e95208d0b16b42e2467d85de52da33cc21b043a2a522fdc5d30bf5044e0898de888df08dc03b8772871755b408e4301876e4bea089c01102260e2c7538d3129b61f449478301088e3b4ca7284531e350e2e2378d30860334c46ba83011e3e166c1c58ed32b823904327c0e10fc118ce9dd88c487170c0478f859b1aea01e401e81130ef90c061c5830088df044c2ce83ef291d0e2e0298e1c860335d42378ed32b82390403b838b1d4e12bc77583a1060111be6ba839f00f20e2c753830188de0c04319446f807a044c119877b0f2e4a7a1c5c03d022616741f788c510621e7494f411384660e2c753839b008a16742378d310cf23b4c0898d7500ae01e418088c50c9e4d22089c1130cf20e2c22b464f80a63882089c113288a0a14698846f07163a9c2ce8e1d118a209c92b95510021044e33c8ed31a6211bc1c58ea70b3a01141cd82331c8209d40408e831aea231441388310f263874029864f2a0e01ac3b982d101ba0584089959d1b6119e6ae08e4104ee09d478d844d1ae911be1c5846f1d4d0fbe206801087170e2c77f84111a610e2e1c583ef1e36165c13b8e831c8234c401b8e1d00a612ec6d88301071e0bc477f816700d652b43c782d30f4e398c08c83392a6518ce25d8db087df0e2c2578eeb074208cc2298d75007a09d47208e832b8217747068ed30c620044710805700f2164424785c506022224319877287173c7c1f78e4104ee09d478d8d7507160b6416a8e631a623bfc208842489335c04a53438b9c82113476985d5073e3c7c1c5859b046634c401b84988c9f53bc237c4071a610fbe78f95c11da60fbc2378d7500f20b6402083010b3608cca1795c11da60e7c3b98e1d0c67014c698446f9e3e0fbc16c83011d065704769839f0716166c04386331cc6193c2378dbc8c9f0b64020859b285d18ce04382d900825704769839f0716166c119833904e2173424cc46f0f9650ba237c48f00210fbe78f8e8300225704769839f0716166c119848f00ae35d41f78f1b0ba21f2c44495411a610fbe0438ca308a60ce475383ef1cc60b54a7743ef880a114c753430181e603c4180438b8c92191c180ce632b763baa139c75707162074b10881a83d71674205948e83b709cc122417f85621a4436387530cd60fbc3fd88b5118e497c16e95c90d5e1bb42c581db101e51ac19a833303ce05fc13b88150c6616a402082450faa1f3c3d4925d023213c42e241db8cd61b1c3a982b107de231c37686ef0a221a4445a86af0b161fec92f82dd2dba076c1c5880506025824a3c940b0b5a04fc0f58149102a183c31985cf08de126419082a7168112661198041164a322c50e8c8709321cd497694250912322432785130f961e8c08c44998bd61902237c8c92ee6210459341db8562076a1f7c80110165b7a1ebc6ed0e4a18ea1e5c67d0cea161a0f7c3830c561d3a0f0c3d707de14bc2a483cb0a8a0f5c9698c8103de199439381e10e42154c3b4876b0ec63324663846f19950fbe1eb849903e61a1433c83ee8d0b146c1eb449989320f5a33cc49b07ae195496983cb03de1994393854903c21c842a38c7f1986146c2a98cc10ed611bc65f46558ec610fe28f855287df142c399855287af0fbc1e585490a8a33145298a510a8e32f421f865507ae13cc1ec81ef0936108425a83bd0a1606560ca88768cab15241e58c951bee0f2c2a483ef14a629442a38cbd0a8a33140f784b509360f0434d94090d3e07f4a12443f8a920f2c21f8849192910fe1e5854907de294c5288547197a15146628419077a10fa2a1c8a90dd9127624d850887df07bc24e83ee89d34fe437743ef83de168c1e585491bee32521e5c3ef0796148c9ff446f8a8656f46e6441d8a5e5dca1f7c3cb0a8a151c1f78cd7083a1624653441d87de11bc1e58545083a13a467487650ec232242a18ce489d3107423784e91182208c1f7854503c219546e68c888cab0f2c2a2876d19ca17bc5eb441d88de13a445e88a507de0f2c0f786650e5e1c9c2a28721083a5b9c672441d8ec2107467444e983de199439687210d62103c357441d916e22bc37643ef88de0f2c397854503c2151c3b5876f083a321466c854307de32742df8c6a87df10740f783ef093b168c21043ef8a8e151452e8a5f07960fbc39b94d50a5e212c41f9774883b0f2c3b58545083a12742c48ca8893b0f2c39a81ef1bee12bc25a886709c910761e5876f03de15140f387210b12107463a84e90939150e0f786650e5a0784390863710e513a62cf85a30d0a14bc6108c472ee611845bd8b2b012a5a8a24ec3cb0b12151420e8a310e6a58cc1f787370a5e5dd42aa843503ee13842c3441d87961cd4b1983ef0e6e151420e84810a5e5dd42aa843503ee08ac270890d0b0d11be1e5846f0a8a151c66b876919b511be23783cb03de151435d8ce688df0f2c2a287690ed633ac2c48cab09022bac215c52f185d0fbe1e583ef0ede1d8c3b58769085607bc33287270a8a0784390854708de33746428cdb093a5dcc28886ef2762) (q (ReplayFast.packedGroup 6 0x17e2431d1270d5a4482425c649057d21262c785ad2ab5050e0a081430ee520fe80681a320c920f631196ba906f033c24847fb8d3213923d3c54108c11b9e206930107e50cbe19790fc8bf71d8c2ac45f58122179c13745af85aa0b6484344fda1460b4c8c64495828a53fcb0443c78a2657c217ac62307ba11da15cc76506c650ea126c26b01a659c208ec11d1e0e378473d83c71ad652f471d82770b2e09341bf837d05ea07146d5804105720da21e3c37d070616bc71d80771bc200f408e8f0704f613f42fd87d50f36026c06e837f049a39ec24a85970fa24a3c1568631078e17d22fdcde1023a548478345af823a3c1c6f0827b007a165c24a84fd1cf609341bf838306fa537c765836900f21b949e8411d9bc239ec12694f11e1a166c73d94bb1c76093408e80f507060df4a59860908a60ab46b580dd0fc113f673d824d06fe0df4a99449586fe0e0c2e985d11c76537c76542f5849a0df41bf83671cf509361268e5f05c639ea126ce7b05de047407a82f51e0e09341cf84451d9509361268d6b1bc20bd478394bb1c7609d403b8dab01e201041688d0b2e6234a217ac24d1ad637846d5804105a2342c1bf83832536165c3e682f51c76537c136826b1d961734038839f049e0bc478642f59bc20b441268d6b1a524a6c3ea879b117509366d580f11bc20104168837f06fa09341788f0d0c9221fc2cd94c4849b52f471d8de1023a03d413b84531e0d04761d5824d1cf604746b58d4305ea0dca08ec11d1e0e39ec1268709092a0b44a5944959bc2047424a8f06849b09347864495a97638ec13a8db8849b37841268e5f085f0b54aaa437386fe0df4a5b424da99209341d5837f07020dcca0a84c286e70dcc1748e7a86e7532412683ab098509361bf83810cae0b241758e7a823b0eac1bf8381023a3c341268e5f00fa195c6f082c904f60b446dc424d9bc2093404a83ab1a860dcc0e28e7a86e70dcc71d82770b2a011421782490fa24a3c12680950756350c08e8f0d0bf61b9473d837f06fa33f2217c24d012a0eac6a183731c7609dc022859506fe0df41688e7b038a0dac15cc6e511420912126c3731c76174c2ca839b1a1635ac01f827900ee378415c819b29621e543cd92610faa4bf4130824d04910ae61b98e3b1ad6378473d807704f200fc2e9811d1e1a16541cd8d0b06fe0df4217926125fa0984126936b0dca0bc41b5424d846a0ae415b87cb049a1dca217c37f06fa1f3444a82490bf60b44372836a878f1b941b443739cf60e0c1bf94df023a3c342f583ab297a0dcc1e3870b08bd0dce08e8f0d07060dfca6f94bd06e607e410081cf0e160dfc1be82f106d10f1e1bf837d06d90dce765811d1e1a366477d84b31dc613ec41e411d8b2a0e6c1bf838107061fec71d94df1d961744a5e8d6b007e4bc403c8827106220b493287ab113e10bcaa387a71b56047416882d71cbe39ec164857d2c2d047642985d11a1608d467c8373049e397ca648ee30c8e03cc24a970309fa0f1c3e5866f023a1a3cb0386e70b5e5372127c7f9046a192407887cb0ee6093c72647a78fae37841bf838125360b4416a87a68ff737841bf838104ee36e416882d905aa36ac3d3d4151cbd1e8e2a793ce8f3b4f34167479782ba1a8c18644a38c8e03cca5c41918322128c284478f83f2081c0bb477d8eae05f428993e28ef71b5c96f476f80a61cb62c7840d2a0d14b60c694330a5a4b0422681d28e4f09ac0459682850f165c14347218a66232236ccd511a8d19f622c974d08c10cbe844919705a642aa15ec58f2e190a1e01e827b0db109068e5846523a9052611d829881f719ac16f40f59baa03ec0a480f50482542401e832f1b3a0a1c72a94eb05b219f2143cd0b07020b4c14382bd17410cbe6ea8241007a54240a480f501f6342c11a837f0702505472a8287057a25ec5d082b71d52346c02994ed2a890af611a82bb0562092c4bb972e850f0e041c18b9505622e5a120c14901ea0dfc1be8d5b1a8652dc73841498e421c9c6a140f585a203ec6ea8cf71a160dcc1c0838306fa090472a832f172e2ebc0a48d5b1a8652f40888e35065a0a1c73882f5038a3ad45a7859b0c92085c12181a50f9a1ed43fc878501ea0af20a4c2411caa05240788d9d05de39c20a4cdd5007a54241c0832f12f60b440a4432f8482395416880fb1baa33dc685837307060aec73882ef05e236746a18eb50082542443f87cd0e5a1dbc1cf89731d2a538471a831d063e0cb41978289050e247c4cc821b0eb64afa3b7cdd502930524685472d9a1608d41c1837d13062e6c12587728483549c1c0837f298e3a6c1d08dd500fa00f4a8482d10482342a33ec38106fe531c74d83a11baa342c03e803d2a1209060798149ae62346a07dcdd51a1608d41bf8381070603ec0a48d9d1a860104a848721173225fc125867d05a209043e6877301e203cc72a94c71d3519f60a48d430e4236746ea837f17460b4ca97414981f63754685823506fe0e041c18727173225fc125867d2a1200f40a494151746395415987730f9a5404122414981f6342c1c1837f0e4e2e64125867d2a1208d46ea803d12fe0b4412087cd0ee605241be8bb502220c7418f82f31d522c0c5dc8eb504361d6c35688988cfb356c738837f06fa19f2393c37f06fa1c84738867d1ab503ee1bf8381175a1c8403e8d4301f6) (ReplayFast.packedGroup 6 0x1f0453e489b874e0ea427a852706d51f0628884f90d8a1ee4acc853312711ee63e0896f128629c408a817d05be1ee4a0d47c18f821b144b08935022a58f4a6747c18eae5664377891b11a6208ca6744d5805a007426a47698a7a2572394c7690f82072439482ef1135240e297896491cf16749cd489b805a007409e8bad138d1ca62c1802d003a226c1748f050596239c275831907211346435854709961344394489b91360bbc473d6e51385226e44d83a5075213ac1f890df233240bc8cf859d0c8e4ccca86489b87460e941d491910996463a3e0c76926391efe1c781de8f5b02649f147698a22160c0168571074e0ea4332870b05e21a1c4ea876905960b3427a89cb0d8a0c6418989272b32077a3b4c5830ae20e8c1d482f10d0e1a644e3876909964644870889b23451da61d183a5231e437c44d919c8a6b080c3a7453184f643b226ac1c90279134e09984c2891b062c1a444318b3a5432213c013108610c21fac32503bd0f3e18b82ca84834a2c2834211806e165ca8d405187460e941fa8051061e0144b7289df063e0c6c18e8a4903be24b4348821b0eb605141c6881d0f5e22e449886b102220842028d6e50746270c02890f704820e8c1d291f5075247f47808a2f09aa134c18b8311062a29240ef892d0eb6086cb2e91bd1132293408883b589861c2c25f424187520e8c8fe83a723f2270c2c1802d13be0b2c8c982d505a60ac490290a5146a13ec25c91fe80a35b944e18583005a0e9c1d480512206441c12089df0596438c1588a3509f6442c876838f2b7e28f2120d6e500a20ea41d182410cca130c25e83b5070a43b451e81c90a690ed618881de848344441d489c30b0615c41d190ed0ed2044425f870b0d0e28f4a37831912b204544964051adca014415383a5074e0a845168241147a1dacadf855280a35b94522805117320a74516847f12110146b728a450f820ed41e7859d135a185c2138909054a0c540ef892d04360e1c40c87ed2a0e014c028828e884f5b9406e82ad25a628f21e7c59d0b0600b41d289df0596109c8cd8055091a0444298806929ea08640a2816b0f5a20041d991a728160f3c41345318f2620c4a53448d87520e8c24684be884f277c4e183a707520b4c1588a35084e42b485884fb216612362978a3c884f277c4e182b1146a0b4c16a83a70752109c8f3921d244e0e3c27d81df245a072451e89590a62085c52687570f7d109e4ef89c3056227e451a85830b3a15c41d283a7075212e41d9920d10621e4c2138687091a2ee451e448d805a007409e8ba31479109e2c1802d05960074a07813d02c253d21dad6e51386160c01683a707523f4c7e78f6b076a277c1658f9b05aa0b4c1588fdf12063d5a1dacf6b0b3a1f04b7289c3076a3e6c16a82d30ed10ed6b7283a507523c0451783a71f9e3f4c7e288e70b0600b41cc82cd1ef60cac02c8a35091a0ecc41388330ee6109c1da4903946a13ec25c8fd88f8300e40228f6a8ed30e941d48f01062e0c4418a8a2f1492077ca7c892c8c1f565403545b38b665b620efca1f03be28a49ce8121055a077c5148609192513362668500854714f422c42118cca4c720efca1f03be25543728537169d077e3b48121134e0dec1518a2513ba1d4c3078a1f03be0844443880d28c62612108c5450a9228644598a1283bf077c10894d5143d077e3b483a9074e27d427a8a1902fa0a8c512875313ba04844d3837b0c1e15144568a1f03be1f044818a15028e10744954903827e31aa3b4c3a707521b1c5cd460f8242269c1d283a70c1e18742388a1285470a8c50f41df8242269c1d283a70176031c0ef89028547066c3b4852f25aa30ea150c3a5074e2e320efd6b51425048664e8baf190a0a8451481210546288c5cc8a130ae215fc1d283a7130a0db430685ef23a211948ed4121993a2ebc64282a114520a8c51187551732284c30a854912aa15c42bf83a3074e0ea427a8a190d8a144c4c2860d0bde5064463845b012a57c450f81df0426220449589dd02422892151c2a3175d30266048a7c993b2ebc1508a1f273a2eba649c3a3074e322629d8456990b2ebc1518baf190a15fc2b8860d07460e9c05895e6990b2ebc1d183a70162150422c4c818b5e13f263fc14506f21f0ca0d4c6b874a0ea42714a35874e0ea44fc84f5146930fe2f7948a976b160c2b883a3075212fc5da84bc975f0a6c5d74c3b805a0e8c00e83a9097e12f433f813c981325942898a688d331a64b1949dd874a0ea4348868f13ba3c0450a4baf853e2eba5dcc5830ae251bc5dac1390d0d2ebe4818b99142611fc5114bad874a0ea40a9c15309c52e8e1149744974319ecb404b998c5a2e625cdc9f50d8a13d450c4b99874a0e9c06c8478972f07f40fa81d0972b47ac8b1827721dd117e1d183a708bd2e363118470969f4edcba04b37a12e427427d90989607569c94e810924ed2bae85090f305b247ca52ecc2309e22c5a50ec8452599023e0478440865f422419749998a4650224c1c5d70bb21d3a4bfd68d2c4d25ee351967a92ef42e483182d5211525ce22484c6923f112425e48c1838e311a2b6c56d29e522f63498147254a4e4a45bc797021a4a120abc1570ff522d6b83970921f6162c87c48a18f9e158ca73488f84de09ac43fc5e5069921de1d685ad2afd21ce01f83b290cf0714b264865ae4e)))) (q (q (ReplayFast.packedGroup 6 0x1f8a2abc22b0a221552287c2252669135637a871b0de5134e161835082d71a440a287af100a22e40b596090d620444a2d44d1869a0d24267c5e51a6d13366598b7d0a26329a264c35d03a1128e2d685910b8d11e602192e5076511a67cc8fa10c9a3f5a1fbc41107ee3f1a22fc217042a2b3a218c23d04761b841a84419842e085448043f584361ec449843f18b320eca1e2cf7f1ebe0b547ba43a99e6a3d1a1d3c73f0e250e9605d87c32ec90e8e01c860e86330d5c15643138d861b042b443038d221ac2155c73d0e250a860ec924a83bf17ac9da41218ec64d1a07dc58d2a0a229a060c355091901461c790a2805b0e3cb214029854e183200ec051074a0ea41e280c100520e8c00e83a9005a03ec1898ba312ca12f425f83f10cca044453e812114ea0a846048a690d8a0c0c3de88d10f7e1bcc0ef85eb055602d422f430382fa1ee40d381df042a0aac48842a1818200b41898ba307e229f407d89650542273c1d483a3097e044425e8665074e13d4502831913d60ac4a35880f0ffe497a090c0c1005a0c4c5d183f114fa0a844e7812101f625941818547074e0ea4267875507ea13d42838a050d7e0c644f586932db50fd6060802d06262e8c1f88a7d0eaa133c07d896507520e8c25e866502420c0c2a38c0914d205f436292f311a2231c40b84cd11010fc60608ba0860700b41818a62862700b42688303875203041d184bf026612f42c1857104525d149df868681f700b406083a3075204bc25f402d818203ec531802d0a722d3a016c0c1005a0e8c00e83a9097a12fc179813c81f7030407d8c3b060613bc27696e514910c0e49f84eb062503ee06080fb083214e45da40fb81824d0c23c40c181825b9429783f5060624e42768a3c81830fd429796e52d3a0c0c06083a5147a0a844e7832503be11a40e581c7063214fc293931d13d629f453486650ed203ec21883f105a643aa234c0c10a5e0fd4b72969d064a077c4b280950a76148c53e877d14d1106649c84ef14f10fd61d283a9078b138c0fa96330e6a0e8c2fe841909a628f2181c52f14c50a861d183a906050306060852f08d20e8c1d296e5147a0a8452983c50806103c8fb40c18a5e11a406083a3074a135420b8121099e151c2648511147a5a74b4c84ed12720c6429d853d0a4627ac53e896514d21a4c3aa817d0d8a221444387bd102e22bc28084a3042e0fd2251c75524f606a40d392f300760b5c251412186ea0dec09089b489ab14bc53a44cf8c2a185c5298b99136911a6267852f08d2134e34c84d309e229e2269cbad1271133e267852f09a35b94b4e44cf8a7a257406085110646077c267853b14c9133e2c185710afe15e426789c709a2278c18c892f022a4f649f0891a89a31d5c1d383a9056227fca6784f51042206c52f87bd115e1b143dc82d70ddd133e1d183a90cfe130c088891b27c2533a060c0c10a5e14f44b243038cfe134a060c0c1060614bcb729698818314bc0604431874a0ea484a84cb21310306060843081f70e8c1d283a901f510c62918a6881f746ec26591b681830c0c07d8511074a0e9c0be80c114f2298c5298b99136a0dec23c832503be085c1508a750eba0e3421880b708e511e649c84ed08d35b9451e44318a8a0e941d48821103207c426884cf23910e66a6b974286275b9449640c1860603ec288853b02fa0e641d183a514f2298c4758a7d0d8a11e41ba8217062613543de881727d2069c0d4850108d200ec07990eb236e0304413843089ab2084a67447987460e940ef8325127213b420b8a3c86270e941d383a9238e132c8e94303874a0e9c1d4963309c61a645d686890e7a1d1409f81fd040a143c23c83130606201c400881909aa24fc5368a590a7a25ac109817d1c0626ec09094cf0a762a1226ac5572c661a241d283a9175a138c09f83130606200440c8807040a0e9c3a2847903fa1cf4287893914d2294c29e8965042605f426a8e031369155eb198735074a0ea4afc84e289ab37340904313874a0ea4780852f13d503ee1d183a90e520b4407d8699175a1354189870b09850c4e2c1857107460ea434384c281f71ca416885830ae20c4c35380fb263a1c2c34340fb8392240c3948313071e0b4400e81c9005a04f4088851103be1d6c10b838d103a20843ff87bd01f61ee4484889b14e10c4e39482d10a2200b400e83a707520c4c08881c9027a0e3c0ef87c1063225ac2ab88210f7a4ca43dc8a0b09ea29b22abd4cf2cd629e454287510aad1f06168801d039200b409e838f03be044428887c112ba085cbaf891b874e0ea499487b913fe13d452f47c183be14441d383a90f82502c4a78217070e20843de93290f72276427a89e68f83077c288880710021ef440c89090f821ee44b787570711242628887050aae14944b28a690f73085c0be81a686271ca416885830ae24c74332870b0d0e0c4c3dc838f0f83077c44d8a5f14e2279ca0588011032533c534853312c11ee6394931d0cca1c2c16885830ae21a1c18987b9064a077c484876914ca1f04a0547698a221efc46688d3100a208ca0594cf0ed1242628889f10f7e27ac46985331046533c4a747c18a22200c40088af10321efc53e853312de085c1c347bf8d8a1d5c37747b98e524c74332870b0f7e13e428887c10f7214cc53e431385a2144418c831303be226c3dc853314d2) (ReplayFast.packedGroup 6 0xdec11e8289055228843aa85ef0de2462c17e88c691a308f411d8349018207cc1a5873308aa156450d449782d615cc2c0823b092e590a465c8cb123210ac53d48cb91a227bc187807702d608ec4658a0d04b623444f7831721a208f48ac85850ae61a1c4e982d522d1234603b816b018208ec51388cb141a096c71890d1047a456488e821d017623bc1bd823104960bec15882bb070e274c410831d03e23e048b289410302018c6c6961c91970304513821d00ee02ec06e816b06f608f4013823b003610c41a484fd031629bc0bc89ef016a25b42a28099202e40ac17d88abaa920e1a44dc6bf0d8a1b1cb3b4809ae86243a299c8190fda20841bd80bb043a232c17f81f084bf1d5cba194cf11e505ae0608981133a14cc4a394cf103622bc40c880b1042207410b87570b0a08f42b985810af608ec0b5897504be25f4218834b131e1cf435f87330a26160c98186650d7a266a0b5c0770b0a08f42b985810af608ec187831d063e25e448e8997028a1a440b584ef09e226344c397511316152430e8e03292605e41a4897c8a6703044ce89810eae20244be889b07122064405825f12ea26441128139066b14cc0e8425f8d8e1d5c472823d04be25e43cb8317062a26344cb891d09de5aba12fc077047a08c411d82b122b2436c8949189066a3e4c12f824b29b600dcbbc87cc913720244be817903fa06344c785450d8e1d5c11e83891032202c19a8337110e25d415889790f2e0c5c18a830d131a265c48e868909de5972443c07706f60c3c18e831f12f224744cb8691060a0a244404809847a08ec24642fd85fa2202398c23d0356135408894588b5f1dacb0644fd847a08ec1a583490e7a582a196d11d218a09dc89f41e780ee08ec12d911c81830a9403b823d0ae6160411d8311110e079c15389ed065a03044eb860d12f217bc12d9166865b079c18882a70ae6009c2c0823b0036183405a964312f1079e443807706f60c8418d83231156185c3aa84fd11f60e4449280bb0d2208642d789bf0d8e226c0f38731115a1fcc40492dd065a582244dc0770c2e02ec10c85af137e50344ba45af80ee0dec11e823b08620d2c1a4889b139113f6443832106360c8c2b985850d0e22ac318823d0b0208ec27e80c10b5e05fc335860d12fa17bc8f945af80ee08f411d8a090562456412d899689fb08f4015801b027a13f433585af12d224f408a905e9157234415388ab1225234615389d0915701dc05d823d04760a9c49d8a7f043205fc503843101820d24535896702f215142898c7e910f0c4448c89ef0642221c1538a80910f250410c8323150601dc05d88ab141a221c4ce48ab8eb201dc30b837b047a08ec218834b069229bc44dc6bf02f2151495f488792820c8c541807704b64b743f888052c120ac418d89d29003254404c88fe8deb0c3c4bc40778dea01dc14f8a73053a2002442d76306cd203e3ab9742900f1d84a1b48018dea243c37a807702921ff623f8a508fd704e40e747e38fd622acacd47c3847a08eca4847c18f82259c540877d14d51f063ae87c112da5b4453747c18bde251c3be898e8e5308749ae46f5ac1a08ec03b87370f760a62379c47d090229522abc1f70bf9052606c862d02910c96367818304321d6495f407780ee4e844d9407780ee4dcc4d940b98a7a117203bc325129626f403b836d086226c44b88325134a1d5c0be85130f5a23e405c93b30bde1ca205cc325134a085c4d99373129501de013801b0de601dc2ab80b480ef0c944d286f31296085c03b85eb12e2155c15688f90c62026430489bd0eae533c1e3882113621e8405c89b308fa22cc4d7455793660c944d286f31296085c03b85eb0ae616042ab939d137a18349d994870a3a26c2379c0770ae6160437a86f3092d1bd619286f48f6340140708f648af309d47c040b9a00a405c81e85ad0b221714aeb888901c6495c05c825480ef0c9403b85790deb1bd4156457980ee08ec4b880b12c8501de11d89712c860254013801b129602d403b85788ed30aa405a4077864a26943ab877d00ed1ca615489b680ef26c421889a300ee26ca37ad3b713651bce29c89b28ddf08f434cd1ed21de0b548c345838a261efa192c9710b061bbc18889a10642248c19189b90d320c944d182b102fe58244de880306c61ff44a5811524bd1bbe18889a1064626e419289a3047a08ec18d899f056205fc86d9159137a1bbc13a8765136240ac1ca82a5004e006c29680b48d631d542f786ec8d331ac44cf8699137a19ac19189b88d331ac44cf8699129619943b28363265626c4377c32513460c8c19083111372248c4d082b1257a517cb0446b18d32252c332823d06be04e417b46998b060c84491819b0056006c1688115027a1a641c7905e8d3308f41c785ae8d271d5461f45838636267a192c31b047a08ec060894b0b0a15cc4cf838f264e0d244de81f303fe080c2c1869909fa1a1c3498325022a248a27ec23d09fa43d2349c23d047603041c79327069207cc0ff82030d3226f42c186928d330df400d83212b511a4e2c2857321460c8c34345839296267c11e802b003619ac4dc8325124604f408a85af20bd15fe29784c08863065c2184579937a4e744d94571847a08ec1ad932680ef085c1c68819101620843de817b01ba4e744de86c7277a155c9f193b5265209e413080770076)) (q (ReplayFast.packedGroup 6 0x9c00d88f511fe02d40ec41e580ee0dec2c2823d0ae6009c2c0857b0036037405d821503ca0e14118817b016a0a84188831b06460c844bc8975133624841588e5109290a860ec80768463079406e823d04760304993802b004e006c05a897d013240ac802831b064204f44df82d31fe5079606e823d04760304993802700360a8405a823103ca25f2118c2bb046202fc1a4817d0a8a01dc10a80bb01820dec455823d074a25e43cb898d028e0bf21d2c14505fb51b448e42bb8542037405f802700360bf405a83a501821d8c2a5823d04764c9c500897d0daa147c15d80990e26356431e874f0ab21ae411484278d060ca21d2c23106920a8405f80c1131e182415d434981ba009c00d80b5084d0bf6118821501ba02fc11e823b01824c9c03b802700361e5c05a8349074a0bf42a38e3113fa096c4c643a581821d8c1d28427131e263428f8147261a2472213c21500ee02ec11d80992e461c7a1d2c0c10ec608f411d9327140227f428f8147261a24a21a4c0c10ec608f411d932702f610fc50042fd80ee02ec1bd88aa85771d8c9e042a180ee0374061423181ba08f411d80c1264e27cc03b8027003602d44c081d984b6076205fc991017e08f411d80c1264e01dc12d8a0283bb182406040bf817e26420c0c07701870a1415640bf847a08ec0609327140606041528963030201dc1548a1b11da29cc9af861703ba206436686cb0fda0a3406180bf04610a2625d845884970b4c83e42318476434411e9159223a08c48b28f810b5a164401b87c70ad21e043ed82bb28410606013801b016a06040ec896283cf030411d81e58c12590a0ecc23d04764564811809912020c4447e82b1063623ea0c0c01b004e02d411d80c100ee0a141c2816bac86182415640c180ee08f401382310476006c060816b11960a2415081d905fa02d4b91834905f6286c50184f90eae097c12d81e70d8e206440d915921a2408c3f6880b115e00f4acf9463066e1bb4471895b03ca03dc0c0952908660a34125915f0c36109a1a4c5730b0205ac11d801b004e076417e80b52c86183431f960c85fb10ac144816b00ee280c12d82a9119605ac2b98581047618348b385ef14e507662b9858103b2183415485730b02076430693b70182286c1a4823b00ee05ac17e825b21a216040ec91650b2215cc30693b70bd608f48ac88cb0d8e079c150851104621d5c40488191036202c3f488af271a0cdc14086ed01ee060404a803d05aa54a4920824704964d043e688e90ee50d26060816b00ee0bf412d823b0ae616040ec860d276e17ac868823d22b2232c36382a10a22286c3ab88091032206c3f687e9115e567c14086ed012a0b540ea8139138907660608077050a08ec0b5964301620ab49db8a1b00ee05ac17e825b0476030414296430162459c15693b711960a8437485ed012a08f48ac86c703ce202441088190f421fb4405959f271a0cdc0f281d901ee060411d90d10462299c476890f14a2038c219803700a6109c8af42fd851215cc2c083a502d601dc0608289050a08ecb2180b106920ab2150c289119605ac15082fd092e17bc1a48a06892f0a2417e82a10ae6160424b83a523d5125e29b8a02874b18341a4d3b714050bf6150816b00ee15cc2c0823b04b6079c868916305fa459c306844f0c6245742ce91650b5a1014abf94a685fb08ec03b816b04b6434411e91590336232cb9185f1038e41f407882d31bf90a8614488cb02d6030403b80270476006c17e895312a2096c36381dd12ce0a843b4972285431b1c3ab948b05424ed217ec2fd0512232c0b580c100ee0e944f9825b02f6518c409881110161ef43f988c72eca1a4c4808a21269e0d221d2c2fd119605ac03b94cf1032206c3f6880b0fd2518c1d2849704ee148c877449782d601dc46594cf10321fb440d87e91016518c1d288af10421ef4144823d004e006c26a866509fa125c05a88010e6248f44df44fd91961354332828902d643bc37782750e6226fa24bc16b047a15cc2c0823b05521834b2190f323160b5422896e8874b0bf4144816b00ee15cc2c0823b22c6567c4fd83a522ce0a04306934f10010e9614488cb02d6009c11d801b0bde5c8c50380b5089620da17ec0c102d6232c14482fd00ee254c4af89510d8a096c9c6818303ba204c408880b12ce205c3f988190a06567c12f8423106e256a17ec289119605ac060807704760bf450b8a010eae096cb3996ab04f6434217ec289119605ac06080770d8a05f417e89f304b6518c409881110161ef440b87f3118e5d9428186931202108c51088370693567c50842fd82fa232c0b5823b0eae085c9f1917727650a2617e823d04760d2c3998349031610c446582890a224d1c17dc2fb12c50a2611e823b0692062c1d2809505fa0a24465834b0d7e10c424b82a90f81125e3ab86f111a6208c1c443a5892e0bf60b5828911961d5c11e823b069207cc1a587330d7e062c2188027003602d412f9723103622bc37885110ab2258c37882fb8a26299a144c23d04760d240bc818b09fa10c4465816b018201dc1bd80270036285c4ed89530a8a144c1448901016a106404c83a5202e0bec8154289818208f411d83490316254c4658431142e144c2a284fd13b60d2c35f816b092e234419688cb02d6030411d828922ce17bc1548a208513030403b88cb02d6) (q (ReplayFast.packedGroup 6 0xda42a4939f027d125e3b68496866729ec199866b0d7a29da24bc7330ec2125a406c2d1017e1524153837105fe0d9c36b87612cc51ff6aa3925925311fbe13c911a8ec7536c01b87cd0faa1f3c92b87910de74974aa282f911d919560a38898872713bc1c945b1842a258a2a4c0bf00ee0a14299c38f05590eee289888a85ff0bfc1dd8077050a106619182ac87770bfc33282d1027e02fc3b392af0bd61c2442b8333921e0a9c53d8a1b092e1d5c40786bf2b790bfe16880bf0b0a08f42b9823b25d21a1c3858701066601dc14280bf004e006c1dd82ff076e118405a836305590bfe17f8a7287774abc09f43338e1614e49df88c903e6221217fc90f090228e209fc2ff027e23ac51092d314e50bfe29982d1083204fc2c2802b0ae6006c17f86f3148229cc9b9852f2c1a215c1db97730ec61a1c09e84c685ff15249db8a510a9202fc20c85330b620d749db8077043a16142b985810af6264c501825b05fe567c38d875b0fde0eec406831706660ac44f445b1a76e01dc10e838505a202ec0f080bf06f608f4013858106d2125c21886bf0e661cfc220853d14a2187423e8a7b14721d5c40783b71042206440d864108b21e843f68881115e17ac04a81c525ee16c437680e30cca19ac84486e71ee515262998027003602d41c282d1017e0dc41b380270b0210c422086090a761172299c13f017e08f411d85490a6627444e693b706e20d9c9df81f32ec514ce2a481810a9202fc299857106ca19549d08a508cab1d843fe88ef0caa583450d46558832087432a48ef8ec2583450147fd8ec258344c8465580ee0bfc12d871b2b3e1fbc40693af271a05ec4af865512c514ce2a48419017e14cc1ac87fd14b6289c506899d043a0bfc53d8751256d1ff603b84190ffa28444fd898b101e2064405938d149e148452847fda76e106450d8991140608743ab82fe8a6714cc2d789628a6714cc2d78a7a8a6710642a487fd086214cc410825f11d715242d78a1a8a6708543de85331302285c04c851326a114ce29980990efa16bc53347fd86da02fa2a4c13f25a60a9c5394419883204fc15389128833106409f8913276e243a20cc9010a92246448580bf00ee23cc20c88f506da10c412f890d1032144c3be88eb276515269d0890e85ff01dc12d92c7071904fe3fe82ff121604fc9d08918827f01dc30b875525a608f411d93732c1a5354479873303e604fc1a888fe85ff01dc30b81e108fe4e8452d875505fe4b4c50842ffae8620649d08a5b05fe215c52b42ff847a08ecb0694d50e6a1ccc0f981f5061a0d444f0960513f5030e31880c2827f05ec03b80c70a9208f420c8901071a208440c8e030fda524c09f828f0d120bfc18688fc91db171ca51806a8deb096cb4a94628a6702fc1b6843100ee0dec4c78947133a262c4c085450d8a05f4a67861d0eae206444085330de923ae3f682792b3d1ff63fe890e91d31ba40bb48e580ba5172471c5132e71128633b84a1097913260c584c891a7456486d82772315234687a82d721b5232e06b802e8e3f4ffc38f48c7843e07f40e680a7015a1ba2455c49b284a1494b2c488b82fa4b8443694ce8b97146c2ac81f52849172605480e88abb172c2ae85c88b6b00d4a9e43cb8b6a5d2200ec01d079513ce00e84f2832b00740ca4837803a5d8240ac01d27b5204600e975c901300746264801803a56823edc01d2d491f1e00e8f168f830074a424781803a51c20a7c01d029d1da600e9426830f00740c34731803a4bfa38fc01d26a51bbe00e93248da300743684159803a0562374c01d24a11b3e00e9252805f00740174587803a161a26ad3b109a91b36364839080db01b480845f98dd617e2365d3dd1edd1a4e51c8a7709d6298230dc27704f6404a2b4cfff04f2430a29bd12504ea407a29ac9571462283c3be8a4a8a5b086cb8c45298a7a4d6228fcd0b1c42083a281c2010a690aee2b782ba89fb1b54aee44d38eb65a7a24bd4c3017d10fe0c784d285eb035c17a43a58daa14a215ec59d05790d26291964e864b021ca0e40d5803a0a1403b80d4813b00ec04e42fd8ea6586215dc5772cfd08c6022888a83bb17ac81241ad843606b20ecc7572cb905ae1bc942881831d6c05040bf817e03040b587610a82306a0b5c16b017e02c405f8231248205ac11080e882d7076405f80c100ee08f411d81810eca088c29681dd06220c6c0b589ed289627420eec1dd017e03040c082230eca14b40ec8077047a08ec188831b02d6096c8ac82a113ca0ac44e442a183064e0a0eec18100ee244c30b832303ba1d6448a41dd83b202fc06082230eca14b448686cf0a8a0c8c188831b122a23f440a88fa83b301dc14282a103ba0ab411e823b01824c9c05f876503b10776060876103ba02fc2a08c10854302fc62880c0849751f405893788463030429f80be83cf033c3ef41e5a76e26420ecd2b7140505ae03b837b0b0a15cc2c0857b06460c8418888f5132a263c4cd892112f202ec30b8545064902fe05f80c1273a05ac03b828503ce0c6c156416b847a08ec060932702d6254405f807703b225340f2823d0476456412590d083cf05ac013801b128e02d40f341e584b6251a0ecc02b003651b409e416b83ca08ec0608077050a009c00d81d9046223d405a816a846302fc9ce80c083b30e1415281e5047a08ec060932700ee) (ReplayFast.packedGroup 6 0xb6412387d3113e19246fd842591ba3c2a15fc511098a56ec3928e27048e3ae47598e570fa61bac324877e813b046c0b1804102220044710809d0a8a144422984c52b761c9471382471d72395c3e687d301e219243fc889f1cea37f415f8671033615220b1c0111c42027428887410e720b840b18e91038a364c387845310d63ae4202816128ee35020b1c0110a8a388404e811b05c214443a587410e72152c3a38551084a1c3c6c98e8b02c639d41db86410d7a39fc2fdc6ad27d5058e37581631cfd1096170801108a617ec16a842510e31014407c4131a3d109622982e11c4200442128e571ca60714761886b0dca05840b194771a5917ee22980111c42152c2a88e271cea071476186090842484468f80dd00a6104c956411b9c420274008811b0bf60b8440781c51ba5203e0088e21013a046c2fd82e11bb237e42a2880f02c63792435c38f05de0d9c0238741040656747828351053a5112407c6e51d86374a2fdcdd91bf215142888111098a203cadd8827106220b46e787250ff21eac44f80f10c9221c415f86710336374c2a4c32b2a45046e6fc80110a221d2c3a087390a96114c38786411be61bac31b8cee813b00442a2851103f6080c2a4809d1a92015c0d18111039e0edc2a58b7d0826342204ec3b7013a361c02b811101df082439c854b0a9e07ec3a386bd1e2205dc97d409d80220edc39c854b0e8e027435e8d6f0d5a32c420a8d00813b004424785110a96153c0fd820300ae068c01e811105b2073c6fe8247001603c407787cd0faa495c3d4879b2626095c08d809d017608640b58b8a8a9300442a2851110d617ec75c8d5f00ae068c08882d9098a37f4add85488bf721ac00885450a22153c2a6929510621f5c6c888871b0e015c088948d0bf5221e16c80570b8121ae2888df91bb2352402b811111861314433d5bb1b9d203e2c7954a901b014c2da47fd9d8a115a3fac0411c35195610d86548f8739742658e588eeb1fd43ba95c11ae237cc13c8dca8eeb1dd413d87c28feb36046a48d6904ee13ec66f47c39bb613ec6ef47ad9d9e13ec773479f8cee161a3b6ce6105a63792397cef905b2377a392c5fb1b86362c16a8d968bf7392473782d31bf116c63c885b48ae3014c106454981e2395a2a2c58d0b2237e2290c6470c923a7c27ad5bb1cad125e29d867b2641077e0ef864086df02f49e54361a23a405c13a90c486bf18fc6eb4353a0b209d48c043338c02181c2c342ff8c06182c40842fb837e49d212fc3b719650796080886683030b3c16582e32b09058e3568409075a20b4414889f24ba496a09fc1970dc256141a685f503ae13d2014c16305fe23ec01489190ae223fc05f88f506ca23cc03b83611202085c1c3881910164e344868181016e04fc14293410559060617f816311f602fc014891906c223d41b288f30ae223fc0bd807704b6240410b837b04be0c74187838711e223f440c81450fda07c4397828c82c700a417f813f017e058c4e98181071e27020c0c1810eba4e7c4e84181870a25d405f823d04765d0c40c880b030225341b3976302f207cc3d689cd0a2217ea0c0c97500ee02fc1ae89bf271a4ea44e4416382c602fc1b08077027e0a149cf82ac82c700a405f8163043a0854513835f12d9058e0148077050a02fc0c08a0d08620d641a982ad14de25b40be899d01321514513807701760dec0f288d9070e20843de81f1034a058c53d962912810796513879f103e5d0c53d875b10ae2a0a0c0c029133a02fc0f2817b030625b4537835f0302148453d41e580ee02ec12f81e100ee0dec0f881e5061e27ba12fc07704b61fd440981ed851a1c949d741e5828a0c744a0402983ca097c03b8285055a097c48988f50bde1d5403b861705fe23ec05f835306be23fc01481ec84bf243c15389010eae04fc9db88b30ed623cc12f890d10361b1428988af0f85079617f813f017e01dc0f282a705f60d7c1aa89d112ea26fc15089c91166273217dc2a705fe0c6c37280bf13a225d41b7894d0eaa17bc21888e3139100a6013801b016a1b9409f85730b02144446482fb086600a422e41e58dca0bfc09f80bf0302152419981e506da10c417d41e5817e07941ac89cc83cb07949d68a3883cb144450d8757043a0e3440c880b0c46125c0f28a66892f0fb4011857b092d14ae24d83e8892f10cc0c6850909360fa423843338302152409f85b1092e14ac9ff93a70d7e286c09f821d06664ed224bca1b14ce08743ab80bf071a206440580770a8a1b149d985eb092e0d64501938d0306221c19b41e580ee07949c68a02892f125c95745b18a9204fc4b180bf0dca0db4218823d047616c438d86bf11361b141a8898f02f21eb22d8c0bf0dca0db43b68a1b0b6208f411d8757276a1eb42f5817906a21ccc957476d8b0a15cc2c0857b13251526318813f08c64edc45985491302251c4c7821d0eae0e343be85130d8a208440d93b5102e22bc9bb927b0ff915263b588b3276e188c2a48953142e05f428997650f6a21ac9bb84230aae1f7a2a4c0bf0dca0db43b5823d047608743ab838d103622bc3b6895f0a921eb43e181790d7e0d423e1c3330de115263b585488edb08743b58333276615262888552866717ac95742ff8a920a9c406876d0f861cf405f835d05a2152424b813f0c460bfc9db86410bd60cca3b6c2d1017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10940b38d8e884b363c2cd805707df03c4a5643cfab763802077c41100ae008c089854f0a9a158432180ef0c92191c1e783ef02ce1f9470984a7095203ac98f852087df153c2a68d7c879f008c08984ad05ca3972118c4110e721d1c35e83cf02ce08c2170c0371c3508c601181130956004402b8203096a37646ef83cf0b1e4ce2106c05729dd080e02b80111c421464b0e41dd8b3207720f2c07104dd027617c94a080af015c10183ef084a122c39c854b0a9e1d1c35e92fb076e130a02bc20305c20274168811100ae373c0f2854480af0fbc0118113096e154424580571a82347c2e0859b008a3a1a02bc3ef05c2080c1688023022612dc2a881110916082439c874700221af402b820d071e0ca417c830d2a8a079492b8d5f046213d22d9c6ad0021080e10481fb02ee008c08984b702c20fbc24582030aa216cc326ceb91a8215c471545b3841207ec0bb8023022612dc0b0864d1a3e38242658793112616ca326c59b008a0ecc414925d0b8215c471045c19a1a16ce00886ad0945080e10481fb02ee008c08984b702c20fbc2458df91bb234246e3803928f6102c02982028a8b015c6a444f580ae361a1f7cde509ea36bc2a281611a5a008c08984b71d4638641f78571806e16cca2b4545813a398427a8daf02020b84011811303920b44b2680571add13d62458f1105b23792245c3cf09ea151424580111bca3764021858f076620c43c98d090ae216d22a2c023022612d42a285518022102440745459d46151400844f58022122c43884f48a8b103469644f59c42004427a83cf008208cc01181130956151422485c10aa2347c74f8ea31d32059c2b883a101e601e43bb84ca8aa313d4011811305c20f3c0088e210a8a164424780410e160b441d9882924ba128c2e286a70c6215b470645458b2215142a88d011ade059ca4a85b3a596132a2a8c5491a763c2c0b394768a9309eca9a45459a3e357c7518eb302ce548428cd2ab099513d617080230226072c3858e648917008c25a811285c3346473f8011082a122c2b88023022612e425a82e10b6a1e4c41883f31ce9122e2458e90899700dca71448b9ba60b646cd80230226004424784b71cfe39d468c86ad28f64dbc6db44258046044c24484ab095a1092233c02504e10f3e011811309720b82101d5031061027604e82d302220abc011811300221c94710876d1a12014c20a85b50f2620c41f984b51bb105ae1fe816a813b0abc04e820305c10afe00a94028407008c08981c90a763b0a04ec203013a374a101cd9b004612e408941dd85ae4cc20cfc03d048d06766ef950f1b1505ae26585491c46529204ec4671d2101663cc84408047008c6e393ad013a08242a5854f03f6153468480531bca01646ec84bb095e362c0bb8ddf01e600d40b392fb0cf65694008819b02c7105403587a5023101660118de51a12371c9d680110816123c3738ce128ed008e0088023081e562a011c09d02d6146408893ad0a22152c0fd82030a9a154401182e700b2058c610811516f6073c0588ccc82c705842578041022214443a587390a96153c0fd82030aa2058c0ce92fb0cf615140e78453016219049084163ab6e1eb40b3816280b302749d6851902d6008c32b82e7095e0444104854b0a9e07ec2a8819f00b20f94adb817700421eb41e792fa833f08240fd854d02ee2caa02cc09d275a14640b58023055e12bc020819d00b23af415f8445088e19c43ba9516833b3b043d695c1088a111c78581dd2a2d016627d83a1013a4eb428c816b0046195c1df823d0e961d1c2dc85870b9a12bc0208591091e08cc02c84cb09163aec3e58445088e1f343ba824480b3152c2a78c9e804712bc088854b0a9e008c6ff8e611cba01643e18c9e80b308240fd854d2b6e05dc72d84fb1655008e25783bf0782123c01195b700b233840b38d150fe901662a5854d0f5a329a011ce2500821644106848f04661d2c3a385b9033a1db47738e6100b221f46fe83a10c9a008c3e6819b0f9615142e6879e833b123c67084a30fea222416988331cba152472c40599c4a08241018111021e0104119854b0eda3b9c760887d074201643e68a390ee601c4017416b8a32044410693ad0a22153c2a685510e8213d425f8e0f2b7603ac01083e502d63a8c670872e82d701042c883ad29de209c41882d30eda20cc92b87ab1cb2338408c80590b6655dc45392b1033a067c063816a8e83146408885910a2212fc40795bb1c4e10243b64519813a0b8425d8871013a0b8425d82f3275a14443a087390a321dfc35395e110d61c542b687fc90d7071404e84bb05e61d04101838f06ce21ac1a89245062a0792435c5112b82115a3bfc2e10976015c106854b09461dfc448882f294e357c0e285450cf632c227ac4a3112220bca53848f0a2204443fa84bf05a613d2433c58f1a211dfe00884a3112220bca538e748ec7164402987628e5f37646ff8e568a93132c95845458a961534266446785aa394a212c54d0a9e1c94ac7872f1b510afe2a5854f057e11947678ec90996327a15fc54b0aa232520b1cd2709f6349208dc59b05aa5c12077c6470c92219c6ef409d8022151408d81630222010404e82bf084a0edc077442580820b6412387d30fa2227c9478549084a159c32386710dd6119a338c54f0a9a39a4ac78ef4884b533421245498082) (ReplayFast.packedGroup 6 0x271e2c88900938b271420990f0938b09dcaff45378a6e43324e1c7352ac92706106848b098526feb659138937b15d41f549bb808a21224dcc27704f6409a4dbcf6504ee3e024dac037120126ce1758e0487f70fec90b84131f950fee1fc83fb1fc926c620389af8b3a22fa4d6d47500d1269e86490ff106a440a4bfc97f28e50f661ec802e906b175441a49a586e20db44d1c2e312c920d60408465106a3b624d0c16725b1267e7b482771f09267625b845c93371794136499784f644324cad00d04f2435a4c9cf6b04f63d024c7c54b0a320bda4c6c2c306d1262e10c8aa4860b2b3456d8305158d261e2ec86e2930b0bbcace498386720b242be8ee08d3b1a7418644c58a9613124c0c6a325f525a61b8896906d925fe0eb89648d6b1d6435a497d8ea633ba4bcc5990b3a5bac88d46df86a21b6c36f49778a96153426149758192061a4b8c2e305de043a3bbc5ef0eed20962058824929f0dfc10183cf129d25be095802e92db0bbc1944929925217024b5c8110d7925a6171835092cf193430649598bca25624b2c6e12bb5258e32686e292c3167c2b6860c92bf182c301869c92bb152ca1145738b0215cc306495ba4ea021c1ac826a82bf007c0af4959868209b24aac4370fbd25366328c55129a308a382c01107d11bf611081ce8c0b1bf438245ff8bfe1d8430286fb12a71a7410147ab86d20b143d54925850a01dc0da80ad124925462ec894f8db6161a3d1c7a30d3e161a407c977101e58bc88847c98f9201aa4a6c17f196113162a684c48dbf1b7c2c3493f8aea24fa382c7050405252e1e583e68d3b1a8434e8586928f0a1403b838304ca0cfc37481fa92873f947c682771edd06560ca850c8c4f0a1403b862b0c4e007497c494185e20dc249fc57d0d4924f635c86bb040524ee1978f63081a3dca49cc5dd0b0d057e012815e926b1c341b8492f850a01dc1c182710d9e24a2496c519249124ae19f808d194524a619f81fa924f1bec3818202921f40f44879036924b0e0c374879e9247042cb25411fa65a047a490c6cf15d92476490891d1f5d248648e83fb239d24761fc84131f49246e04c8b749233413cb3c904289a3021c268826a922b021405a49139eee41bc0b391388e231d7c388491183fe07dc0e8482b90563d9c20990f8905710142038f6e88f3059ca4a84791062002c3c985b4904b059c41292cb00010ebe242882b075d243e2068f388fb351ec35687d91051243637f854a921716d48334909a1e210347b2490385b24102480c0530b5a545247fc101005d23f607380e503f513a60be86c509d123ee47d900f0b16403247dc5910b2e415247cd2f529d123d605888f091e707fc102810e91e319fc6d148ed91da2aba01dc03b0fa923be52e8390807700ec3d4879b2aad23b67928bc691d7166c6f745f9a54e17e2472c03d2ab1236613d85d10d35215642a83908f2b31c423f8c7888df53a4237879491ab1fe477848d185b2479a461c519059522c623d8cee913711ec5c44887984630b423d8c408bc7178c220425f84be21c6668847d15e121ae279850c804701e4011438b80760e2caac4855984613ac61a436b84061c3c1bf836a901f25dc16c82d323551ff686a900b04f244523fad62d178d064e0c9818f005d1f6692e855c8f8715542a981f529051eb61c0815103f51eaea4e834a8f4b03847d9479f844e03340fd479d9902234482f4799893621523bfc49b0a4651ca3bbc17d0eaa144ca0c937125c11dd619c929c8edb167494a474f81aa0a623a5c58d05aa4ab23a3c58d24a91d062cc933a8e731b5c1ab87128e5f02340fd472785b213da392cc1706ae303a364c7450b6e079c1f342438b2e090a008c01111c90f2e00883ca86bf00441af467180225db232ec01112fd193600889828b83004439345b380221e720f7c01103dd1586008976a8aa30044949454f80225a322a6c0110cb9152e00897688a8b0044ba5452180223f2228cc011279913d60089266895b0044a23448f80224cf2245c0112871109600888d4879f004495d4231802249ca107c01124e1083600887d884130044931420380221d3a0fdc011041d0296008865d0149077623a8ac2833b004447283e6800b003c002809e8227177413685f526c103be2b1842c80af0bc496d4023a53600f470f4011802203bc7518de50046044c0ce8d6f00ae110c767405780ae008c0898287089e3c2a0cec0ef1d46008c228811281df565c1068de4802303bc6848057033a19940ee801129de347a008cd0900ae008c08984b71a0a010400841dd8046044c10487390a96153c0fd874707da077468f84b702ee1af497d41dd875615420cec0230226350425a8d1f0aa2083468440ef882208c4077819d00ae008c08981dd05e612dc6fc94ef1d7107762088231033a0f3c101816703b90f3e6fc82f11ba507766e182f11b35067602b8023022608242a5854f03f60e44364816102ee12e425b864d1bf103be118805701de16cc1c840ef81de0bbc6e9841100ae00dc008c011091e1ab470d40ef83ba03bc02b819d006e166c12387d3113e16cc337419d80ae362c01a8167033a1ea445894cd002107762088023022612b4add84a9079e10940ee8dce884b015c2cd87e529de059c6d043cf8046044c25684a908220f3c21281dd9b1637640b381dc884b0f3c0118113095a)) (q (ReplayFast.packedGroup 6 0x12fa6c0ca95166611fc5a048cb81a6232a6bfc2452a6a1f348e091352d723e8a065d6f1044e03a40658176874f1cdc1d342499ace166c124949f023535f68029535206d0aae39a82aa9af70f6c34f4d799a8213926b5c17303f506f62088403081e3ef20d9c1bd036607ea27bc9ff09ee35ac86290f10ede43a26bad00101c23d826b9c0e11a0d076e2d681da9ae31b443894d6fa1d2460c16a91c49adb1afc2a1434783f60d1c5d1415982b20c326adc2bd0b3616449044a7d95ba32dc23f8c9a89ef13dc6ad8a7c9ad703848024d6990be581a6b1d0ef2a6a46fa6afd28b241d06360c685089ab7038481b4d51a4920b2c0a6817699f707549838cfa9a9b1164236867c90e70af44394d498986075c3ce4d45a3ce461416a90ec97132e3c552847f1711350639e87450e921e8a69dce2d01e927464e882ca9a6b0f2c2c34d0da1de417c0d190048b6734342fb44678bca0d1423385b299d3014c2d68ce89a6303844804d2d808600e47a94d2b8dd2017a68ecd1d1a711cbe045872e9a530a7c69b4d279a8a1f42692d6231251348605980ab0dd1347e2a793ee9233246468f8f4508123cea68fc40b082a411268eccdd1a1d27ee154802913f5246e48d8acc9a371f7c5d080d707d11b8e1a286e29a3326dc7d8415b82b6346266ec5d319b9346606b96c89a2b174c9444d118ba609dc1084d0da5220eca684c6d706cd341614f85f49a0316e44a74cfd825206bc008802e99f3085454a4cf7acc20db2673c51319cd33ae386936c942f285c63b4ce9a6221712670c6770d02161a66fc40d2a6933762cb951d0491285650a8b7c8bf3165c2fc824499b708143fd4cd9896e1562666c4b511911b8e2f286e2819b03344f24ccb944a0b2a664c5d30d35331e17495b084d309a414c4cc58c6e1572661d43d2e213306aa895910fb932fe7339550997709ec8214c7f8c5a31fa651cca31fb610147dc4ca38826101c9004c9da1da479413b9160992709dc8b54c859ed6100487f4c8188263daa63fc0d9053131c62c8961d0b5a52a2635c09916f9314622884c0989b111c263499d933a116a61fd4c7098130ee10183cb0d491fbe80887ef21b12d2e2f78b4a986b2cbc2f78b30859f2894167420d81ca039c1064c1b8bde32ca608c5ef0eaa238a5c2c523170925be09d896e981f0edc9ef4c0981ca08225dcc087176b0a4cb424baf8f8e079a574c51315d12eb625d8420974728941664ba18f8e11c25cdd35d071a5acc6764007800e198a5ccc2d3230529ee35d854b14f5265e8278997245d2e36b2b91ee8adf15f42b74a7194e243a25c5cb7d194e0eec6594b4f94ba045444d4531a3ca14c481c4b2ba3ca18dc8f14aeda0f20b4c8984ac7a21e42dc16991a8950b16442d68e3295075ab487b4a818b3648e253fc34106d129f6aaa8a70907b20f43204a7b8dc624f253cc307067607ea53ad23904f6415a539ca4d21e129c68ae94bf206d29be39b829894db1bfc37b895294930b9c26343c78ea60f1a0e1c1fd149106de0e181b703f529ae6a18a688d7b1d2439d86bc94d306fc0da81fa944b04145124a67866618842dc4a658b3e193437b860c94c74d8494e4a61ad6e195c4e8c109020a27441644a5f8a3a55f252ed6c1168105b608a816c94b7174c47c4a5989461644aae4a578bca178449e4a558e0e2582525c6bb1495254e1c0895294a70d0ca8582ce94a31cf439986bc927f24fc101489b96fa226c5c74a078ebe281a2b7c56f0c19293e249845887271d6c1c949278216249a526d18905a6427a525c6b90c9a0072524c1f5039911e620584788fb310243ec4a45806e3842492c0a71249248e1548922924359b449043038eb60c0a463c0bf118d128629284a0857715f415d4a058cbe28124bec75912f91e6636e8798947b195c722479f87061e7a39cc7650e710cce19982a900510e6610a83988c6700e43194a35926e5b4a24ac3790929226610d889881db0de4076469b84f61a6a518c21f2e8d28be37785b8945b45ac8fc9143106a47d2514d07105a644aa4d3c9a721a5149e26184c70a4e129a513c52308c124de53b96bf126d289608481fa944702fc3c044d9963e13645944a21842e4ed250fd09b21da0b4c8c245438eae150a445cb4515fe2cecad2888a9433301c5f58c0517ce05fc5f6494d929a32ca50bcb2509da321a50acaff09da2e2a509c6810ddd284636784e4941b12fc2458e0e8f471e8c1014a0b843609ca504c8112891281e408896b0dee080a502c33d0591140e0c6850292c72f1c4b18b088a5302c4294496389da2f4a38ac73f0e29140e10085030316258a501c221016203a2500cfab0826478a4ffcf6509ee3e8a4fec75b071127ee32089f98c3e188400e49f5acca201a4f9c3b908352216442837093e35a4c9c586ee81970324065876893df2d6c3be8bd693db2f345dd8b530efa2f124f5c2f1098d27a69bc845d0bea0d424f3c58d1201279611580e893c740dc874827522b90d2ea5d8974831f0d3c0c788c3069527868b1903b04ea43ba36cc6d91a85277e1c08159005e07ec084830c92eb37446ac82751c5d14860588221258a5bc49bc80e90a4225d24eec0b113b74de437e49d9828a14b24ebc2cb2955275620f96a88d3f1a7c2dc49d3a2e65bcc82649d186fe07ea4e7c67b00dd272e878827722c927262d695d52a89) (q (ReplayFast.packedGroup 6 0x89c0bb92ef05760ed40a69763053a17d469b86c90afa1492563d20708263efa532cddb1889283639d837f0e8633dc1b347f5854a0dc2065c227158e1fd49df8ec301951dbe79c876f206d26f67c0876f22b9032e05f80ca84930b5412449b984d609b400f89bc8feb1fd40748420892f125ca2447f581d2328c51c80ca857705dc0a882bb1aa11b7687991c31f6215c489f46c9a69628321fec20103fe0ff235bc73d0e6629921feca251479054e1fe81528d3331845b9851318b903a607480b101d219b60978ac68b93163433645938802445c2c99118880316442c6858b22350ffe7cf8f7105aa3fa21fec3fd1b7e0ffc67141539b6e054c66b910c82a72c6c16a8f9b0802466a074c3b701d2172425b86dd017e032c2298131024a1e04099817302a61a64a958717185e089c18a8327053a354451889b90d6e37042758b950fe9054e2e486dd017e032c22384b708a630bc09984b10552037419389bf10aa4bb40a986c907ba221a4dfcfab21da479450089be8d33172436e80bf019603a425b84530e2e04cc2588699185e0c541938dcf099a51cc4a646dd871e1724092813102660d9c36e833b86fe08f419d878104611b762e484b702660e3c1b38ec30dae0dfc6178173022203a415486dd012a114c07288fd088e3b7438781790fbe1d44717cc832d1e226a36ec0cb26f208ecbb14271a8e64c1413886dd0a0d36feb098fe699c7440490c82d523390ff61fe841516363e5c16a8fcc99af0b548d34c8594b644524dcd42d282d172656382270b9202fc6df46938a621a4c3568d7d23e609ec82049959f1e26e44ca4b1b990a10541fe8f688b930c742e449b993723e3a563d3852e252a0612396ef150119b6356866c8f5b3f9c7ac82d91edd17261908227270a4bbc3d680e907820dc41b3853b0dae13040eb835104761722529c37106ce14ec36b806e946307ec5128a5281d30c9c0744693a3b247bc8788023207903a618e86930976168c11386870b0a03a2275c4cd19ce13ac6718b1b19ad03a69c280e88d2712d425d8693016228c2349c227277e19dc341867b076e12ec18a83211aa24e14113947f062a2b1c34980e981d2089c6dfc049015223a2563c665055238bc50f8709158e33b462f8c8b171e5acc6df4ac7958e18dcafa4e2f872231045b68c0b182e308c10b86910b7e574a2e4c5c911d138b6b6696972ba5387633c8e1d04322b3a715c205021e232a67cc21319f1389eb2188729c4b4e1c711c5f52c85388613b9028928f0a444a34e1d8cf22c9270cc27722b92846012849f142101b60368fed11d640826d1d01904ea447a416cd4524922342337c05304a10eb61d694ef105a20a444f925d0cde4464a4d90e48cdf171c2b285ad0cde433a573cac9272a2b9a201c029005e100c05a4d0d86fa3432461cda3118534d63268d349c2f06c409e46a18a76131a0f7c6a103dd2bf69418afc9c273f7c7cd82d51ed53846829903105aa4022706c21d26ae038a2dcc2030b7213ca704d1e30b5a44e20b5d1e1230e47748e691e902d644ea479c29911e61d3a6ffd09f20be41f47a98ff30b22193a686c78f0651205640a8d0d034637fa700c815213937fe169902a902b43bc169918680d71e44005806a8807205408743af88060eba6bdcd412c75294e0468a52948b166c522402384f6008a2f0c355279109a63148d7a81a3034413442978bc20a5a47fc23d11fd24e611d8938948300a41548a40849f0b5c127492f925e09ba6b2c58d1ac913a628984e89bf3101cb4846118c22184c3e54df79bee41025ebcbdf17ae144c5ad4467976a119a39cd3b90e7231126fbd16904ea43d2673cce7172127fe07089fe9be71cdca404def874e592a6f6c81503a533067d691bf227633048f44de998fe0ab26f3c017251937965da8202825304dc094802e9bc7353cb264de18bba4cba6efc4750559376e2ee8b712771149629284a688cf119c1014ccb8bba4ee4b118ccb16e1042616582c902124c2214bc2972c45376614a82ac9baf1d3c1564d418e6a35024a8c951069d37560eb84c09ba728941634dcf9b8628026e5c72b0fc5371e105874d0fbd370e20784111f5d370650084cd23c10f4e84e90ef05b247b20c4c3d30c5211c2049c1890125063e2ec837f24d6063c1c083090c991e963d2904091a3426c46890ec9b4b36946114dbd9e663cc416c8f489b77232c3e387de96f32a8c5bf847f16f136e67b984131ec50eee24483ba90b743b48f391392d863eaa26dc4ef0d1e051c42d84da9b6f48547ef4db586524a1497d4d5b9ab60af487e858d21f136c66f381a31b1136be8df955521dd36b6184833d040536ae46584769b53424c16c91c49b4b31042408abe9b470dfc1634955805e232c4aa465b8b6e196a6d0d0a705a64652484c90921d1367e25e8103094d362e6c58405080e3f9a6ced09302ce3e8a6cdcfc105aa3e5267ec1b919f934ae045805b80b6036a051c0710145040e08184c699e334ac0174ce799ce33c26ccc52f098d0c161828a8c95bf0b9456f4d9785f20ca26c9c03900863d2a6c8c7872a891cb67d991f10e5a47126c7c1ff03ee07326c6c1fd06760c32651c1bd19452a4627884eb152135fe8788d7da1da1ab487a48739afa35fc87890c521d23d94aa2878710e535fe6b38d5b1afd362e7e08d87882648226c2d24503ae) (ReplayFast.packedGroup 6 0x8c6ad842119460a0c21592fb28aa573c261848917150d066fd8fc085070a0ca7791432df63ee2141d0f7219222fc7b5402385ee0db491d82d10856008c14184430a22000418082a926f20bdc1b680cb2d421dc419596f105a20f041df83b70efe596c2549453126e51544b884e51af236ec1c3873d0e8a17342f4881b04b21fa445783410a3e170452e93eb2c1e1ab4a268cb28b8348ec00082a90e96297429acf6f02ce419228fd23b0552249429a863705010d0691d8341081e48ec3a584111edd0d06207853485070aa49bc80cb08ba27a42fa86e105524de4065800101ba0efc1db9453126e25e41d489950dbe133420085a70ffa170470d82772df6218a011c42b0045032eb9f85a10ae6311436f402386da0cac91d80dd077e0edc065844f088612a4011840105062f1c28f87b710fa09ec3e69225235223549194283adf20a0c1a0827b19010d0615480e881970db4195923b05521e3c1a086e12ae241445e3895901951d2e13d8a81244246c491c9153217a1f341cf80790b36093a29acff920663d144d090568a3f444428f8f6a82bf0b44000809501ca039c05480af0162057c2108ca30856131c22a84c30a46122429a8b8b28a914d665184211ab60aa406e89c10a46249429a8527005e53bc4ef804f240248143a58fb882bf0bdc07384510aaa02c41b6844726c2114c05780a901ca00041db84c10912057c49b92fb28a65154367892917161da4463415f81ce1554072809512a2484c0af84df12521e7a0afc2a90aaa1dc4000815f0f3d254615484cd124a48ac31b92288f3f5be44a880012d420aa467389570f3e149c00096a104ee1e7c2df917490c32ecc5e9939510c2208c1c38bbc937327144dc49dfa2565bec7ca49c5a9de368ca5f96fb1f0526e6a778da32df63cea4c4c53d13b525664ac89798752104c4ca495980025a8415480dd12ae2564a5f8c8492b345ec2098f8a92af339c5d98bbd01d25b323c7d37905521e3c62289e892a3231c065493f970231ec655877d1971249663c8b7f19521df465b48c7841e104c7b6937f1f15083e107923491175bec7ee487f849a26e22e0cfe3222a5bec8a8448f8c6e2402011d22f0046413a0e1c1c30b82070c2474855860e02340fd47698ed2339a3dbd01b1e825bec804479f855233bc6458c5f0dd653020afc95902be24a23c7c6fd12d1057e0af8bb5127e09ba3c5d5a519ce13c4266476989e2222a371c16720cd19661d2973f10d505fe5d38bcd176205fc5db45198a321b8c101439d873a01543c5414b98a62ca40a58b1e89fb13f42f1870e89bb13742db86590d491cb6ad185c68dbb06c46b541b38392288c0d946c98e461aba336c5a512d516166a28b2b17551516b11887f0b81149e8868637221d147e88690c9221e18dc4f34023804644321f4c3cb07d112e613a917487d71e5ca3483ea8047008c90d44a19a6e13442be89d088631bdc37f8c3a87c725e4967422784ee3e32098d6b10261083e889827722f5065e4e2841323dd0546641889b042e06943db881b299e4d7c677414d817e2542074cbdb0b7e2f72046c08d068655ac5d140ad8cae0422053c09514d500061138001025e065c05680a711d24ad40a680e928fe231c0e58e0f0862161429382f1124a15ec0a8878f25de4e141548321064e0da4352946d0d921c0437c8203258610847da8a38832f19b400041319312277a000c31501d2108400040cb977a27bc5ef400181d2328c1908327019615140b9811101ca083c05f8095044e058415480a908561da428f800102f2056c62e40018a8a05cc10780bf019602a43b496b1009e10ac0748ca3053a0c841938125026204cc0728095044e058406e851f040221541f1941507fa075c51881970e5a12f4637853b0dba27b419689cb1a3232743568747261e00021f1c42b0152044415484a109725cfc2b7896108aa0f8c6cf9363129912e60bc80a90222025415484b90a46065c3cf845689731b74054811101ca025415480dd099a27b44ab84b9089635bc62e8df903ba34624abd0ef227646fc2b88fac894305e405f80950a76255c305844d0c062dc40cc84a11b7631724abc4570bea4c9c3cf485590aa5c7a28fc1fb0a3e03d403d85711a2d1e7e0bc8199086631722a2c0cb041e02fc113854502ed153e33d97348a8b02a405786e88a4b2e6487443738c6e272a19dc33b1f3a10147ca433b8826101c8ca420f871e032c2a28133041e0dcc11381730a9e0494098837106ce0cec292879f287a5d8a292c0e908421514215811102f2032c04a80e905520c9c6518cb12d6614922a2c38f01d2083c065854505e21154b95454581d2083c6758370857750f4442420f8196039410780cb010e0214012801701d20c74190888506ce28f40eb833b0985083e15d813306420dc42a283670262089c506820f02f21b5c29d8321064e10ac08880cb012a03a4154842108ae328c5ca84b30d024bb462e84351a82283c4ab96c7148d317671796b327d52e5629d870f0ea203a42d28ca308ae10ac0658095055238bc1348435147235ea2a2c2bb02660c841b38131044e2834107817906e21b5c29d8321064e10ac0b9811101960254074842108ae328c5ca87010cee1514b588a390ed115162a2846d18752e5638787510a4b5a6c63b42bb844e51fc190831d06ce0dfc1b880cb01d2)))) (q (q (ReplayFast.packedGroup 6 0x25ac194879725f5050614e82a52de2000406e814102da078c596811507a614ec24b845d196217d4356899482db1b6c6dc8bc68283125c4774097804603a4152829d06e6025c1b386d726f2106a04bc51f004603a41b9939d028217ac04b829d054a00041548b7d15fe2ddc5c78b630c2e1f8c20985bf13b22e4418b8b72812f0a9414e81410bd61c34381923b00020e7404b8c77164a36e408a95b105b6104c0b690ba85b75c3c7a5416d907e420413a8ff8812f0a9414e839d00025a8415480dd070e207441087af0f7a0b6c51d8a37165a32bc08a816d2b661d7444c80972da90b6e00082a52d420e1c40e885d053a0e741548db9055e56c416d8b4100022c3c30b87e307f216fc5a183172eae122a16dc8210f7a20743ff87af05b50e7600082a9178e2ef45cf8b0917b61d7430b84d12c050506152829d0282050e5be81e316b5050600096a1247619640f18c7700022cb408a82a9195e28dc51d80dd070e207441087af0f7a21140a08463090a56cc1fa8847012e050a0f1cdb92b6225e20a0c0010552037452e86cd02da56cc498809703c60504a0d851108ba17042118a3717ea32541ce92cc8cb30d9c195923b00020aa406e8bc7177a2c245ed8db90eba580c08a95b1082642f48408a5b1ff1147e1b9802301d20a941b386d7053a4de428f841b981e1c3438186030c160edca32841b08b20f2c2fa96311109147e01180e9054a0d9c195829d06e64e74611851f0bd600041548725162e31045f386170fc6104c2df89d907220c5c605451f975214ec2e042db822a56cc0b682db082609d484044d188261f8a250d32100de56ba1e9d23b0942430413d906886e74eb4268802301d210ac1b980a126f248ec15480dd0a3e23446e783d31ab60aac1d988310f261a4c4128f6505b23eca1e9c0bf089e11142d083d30cb2133236dd45312c60c5c0eb87fa8d9b00041548b4e8d273fcc8378f5300a657a228fc4d1004603a42158373014248ec00082a901ba2bac6e7851f2e42595c61a8b7f0802244c08a89011ea5147e00082a91792147c31b909e86e703741b983ed076e19866ad815f09ee53bc86280531ec90dce1b982a9184648fc443844f088a16846f781e686e70a74154837325f2221c6e781e71c462e9a28fd5c3160d134607482a5004626241b844a191f6416482b9021091e3d22074c0b101d1065e6e989d103161b6c250834e829b13440c594ae81d3065c0a680e889ef48fc0af950729de3d92253c45308a21c5a1d6d11d137a4592155cda921d1057e0af90e8832f03a40118197054a0d9c36b875f0d42114c9cc419781d2008c00082a5053a0394073836706521b5c53c8797032e1c3438194452ca625943a280a50981065e000832906ce1b5c0cb853b2641065e1869653047620220c0c087158503a61528181004603a418b81d718a2130a074c1970046060407480e501ce00041948855085602549d6800105520dcc4688aeb1b9e4bec9f382aa86e7000406e88ef09bd0aae4f683731249060615280e90f3a02fc011800101ba137c15583ad03020ca21d6c0dd0f3a137c6e780010d4e129c6ad8421075a367458844a7a5f21e74154844703ce0e969d6888685570004abd935b06521cd4404830c83031e5c36640e98fea008e01182e32c9203a401182e306360c7c187818109ee4eb4350860b0c064de40858445089e079c1d284c1055600049ce96a12de20abc15494c70cc2043425396310dae139c1e587510a3e51541c6881d100a29749f584f12c12315228fc2d109e913de1719734830303a401182e3029b065cb9a40e980460b8cb24802305c60c6c18f830f05a210ac0c0829d00025a8427b80dd09be17ac9bc800105524eb4a2a9453070e206c3f4814d1ab6328c074825904fe53bc89a8fa31b3a1f920a6c5a1089e053461f44f781ba26fc00080dd275a514cb218dcf0bea1a4c65841818302065e22a943e8303000418d82d1061e0c7c01182e308565a849d684f528aa514c1c388210f7a4bec11e80af01521b3cb2d809505520a7407280e711fa28c451281791a3206040178197099a056c0d4889a89eb037426fca0110b50536b9f8c45029906661f683b7270e38942fa84f682bf44d4b7d8fa281d329c44dc8361117e3d92050c22126f20732011c31b063e0c3c17b829d00460d941ad810b03324eb417b937900020d949ce96a102160d6c350853b09820f041df80a1126e5154180945313320e1c40c880b01d21704b7640e98e061bec30187a281430f040008365273a5a84085835b014209340f3844520a22f1c074849f0a3d03a615480e917ba38b45de40a18a764e740af84450bea4144050415fa6f200041b2939d2d420d6c154845d074a249c05084dd2426057a245cb39272a2c820ccc0af0152039c072939d00021a8429d96550982114c223848b2642079c26f8937060228d4455819909e9137e07280e7091612240548001273a5a8415486e1190629749f58387103a208440c885d0fda51843a588ab0332057c47e84df24251d2e3a58c6317e658e4648474ba4260f9400881792e2e32f47018bfe8dc34e74050415f9906057c1c345c188ba17d44bc451f8142056c4c88954814302845e3415f9032202cb7640a187da0aa464193eb13fa5acc40e88b901d202845d94023853a0c6c18f830f02be2624168800101ba) (ReplayFast.packedGroup 6 0x3e8401b805300d21e4c44985c70d4e006a2e5c0e11361032e0658de28b13439c73585c105a25874b7187cd232e499422384b7096216248d091af234a382c22984fb00e25ddc8da45c1838a032cace4589838a39ac17780ca8b0b038445d878d2bd1123e070848e8af326140e2817502e6347a2abcd870816103491845478b2a101431b88648a3f1d8432043d98e3a28441ec44ff8cf20e3227ec053033113d636b95fc89db1f6c19444df8e620ab226cc03d29a606ca268cbc3155611fc5e444a1a282431416a9128892f1334660448b86420ab220dcbab174e120455443ebae220fa60ea809700fd0eb631b84050b650e7620995d686e70dcc1f443798f2a2b3203fc07f15f210745ad407f80fe2d6a198c423270d047e32480f1023d061619892dc82df086c27796ce81f31a5434b833280ff10ac54e83ad043201fc3b5884125a619049d085110a362d442f58b6127662d6203fc41b07d62d745a6839d16ae25244a283790eb21a3c2778617017608641bd81470a8e599ca18881d104220643d7885d03e222040b7946100fe13fc07c833100c2018c0c243eb873a2d5c14d8b5107d6106c14f8b5d2cce207442e88d72c0d106e42b8b5e87d70e745ab8b5309da0a7454e829b16a2051ca0f87af103a1ca414f8b5c873b0e741f543e987a216242ab8476873b0fa45a9960d085616241ce8a9c87d30fa41f5c5af16b90fa6240842b15390eb65ad87372c190e7623f8b5486e70f441b94379a5a62d421b9c7370e8a57ea186c26f11090bfe661853085b70b1c16480252ad50afea0e8de484c7174c13142bb9fde3fec13b8fea85071d5c378420d8e6e1c52104c51b0936172c2ac873d2c21078e10183090ce106ce01e8244833300dc703416d95b602645c0416bac461f7a0abc2d72af105461778ade828307fc715413b86f20dd46274135aaa23ee2095cf390af23d92063cc95018e2fd2064c3bd0099008e06480bf0a42008c00d831f062e04ac064829d028600046f3943d055203742b795ab01964de409a8d5b247e0eb4330923d1ade1f847b288bf218904d6154973f0002215c9d682bf017e12dc258844500961684435813d1bde055c0f383e5123a13340b540c9804604ac00d8317063e0a94064939d026a4a5c09d8521275a328c51c413ba616505438186fb273a0edc9d2894b0a4227340a98a38826b008c00d831f02560a9418b80c9053a1c0c37d939d0222000415f96a106ce4eb4bab83e901964de409a816d1e0a492408088c300963ed463b8001055232bc0a5838707ea136440e40cb80023022064c2a90ade0dc41b495ab01624e940e481b1053a280c065845901925d342fa8964825704ac09d80bf0a4104ae09d802300360c7c095842b275a5bc414e8141096e48fc22d85f52c862f1a0a0c00108560aa4230845d0962012c2fa87fb1e0a590c4b185848277006c011813b039204ac0a0875f274a280c22e80c909f90506011813b039204ac00d831f054a0da414e93a514064a5c230845d019212c402588ff28e6178c4f4413b80360c7c1528a528257006c18f80230002011c058812a826b379c15d406f94a201ba095c20d0279006e00d80bf0a42006c15280010256008c14e81510282379ca1e93ad00020ca417c80dd026a356c1d6813b10e60d840cc971c826b10ac09a41998ede09d47b288bf21d104ee1d6890f0fc2242200dc2a5000204ac194815102820aa400d93a52de2148494b823d0ae61e5c1f5939d2e4a4e249098a3880370a94000812b0652008c14e815102820aa406e8de706e20d9c49a943d273a180c37d860b0e0610fc09e801b0096254c6ad965f0f8e5ca433e841f1f6a27543bf828314ba4fac641889b09a6327a095c02305de0b94168829d02a2050406e812b19461982095c12b017e04ec3c089e505a2000415480dd076e0efc222892303ce299426f94531bee17ecb8e41518282008c00080dd015202c42298d5b01ca082416882ef017e25bc02784f682830a940a88023000205049d2853d02720ca4b7893790a42118422e8581004e08f4258844128220c320a0d3ad0002008c0a8829d02820ca417c842b2de2066409a845b247e17d4713413580020ca406e84b1026a36d426f41999d860d9c29d93df0dae012c78284a082830b44177819905de02fc09d812b0f0227944ce85f52c8605020a8c2a5016202a4011800101ba039410482d105de02fc4b7804f02a2356c27b41518162008c00080e504120bbcb9a842b004602c400083b701ca082405482ef017e25bc1688047012a044415484f506021b3c0ad88fd02f205420a0c2d100020374a2984de826b12c402592851e0a0c046a241278bca09ba074c22103a6049c09a81b281433fcc4819004812f426c81c81a323c1008e000802301d25bc49bc82a5053a0dcc04b80a1273a5a840a093ad02860ca405f88ef28aa4bec6da879d2e6a1a84b2d88b7253a373c1c3860b078211146dd93091032325412c96bd17e9050e05f8e7914a20bfc3884141a75a0dcc04b802311a24e7415497350a76182c6f7888703ce111491f8c22812f0dcc07480970a82276a04bc02301d20a941b9939d012e05049d6836726f200040b6814316d905069d6809706e6008c07482a506ce4e749bc8001028205b636b87030c06182c0b6823d12d60ca4b5492fb079625ea0b6c3510476)) (q (ReplayFast.packedGroup 6 0x89c3ef81f7040a05dc0c4846302d610b4832932f210202042ea8499214e114c7fc80e10c1d10b60fb94670aea00d417f914b221a014c997917501021754a4b8499108648043c9845300d2038482742ff82ce2cb20b5c2270c521f7c0fb809b28ce08140bb80d303fe11c41ed83df031211d42bd84631fb63dbc7ac82ff1f7a529c413926502d6525c7c642ff88a63d1422781870859089e31487df03ee026ca33820502ee07fc23883db0312328c17f8411081e3dbc7ac822708a63d1422781cf085b3f840d18a14844f18a42388411081e0f6c0c487df03ee519c23a8fe502d6089c4b142ffabb2328c04d84630c8a010425c82ff0abe166cb7b859124625be47ed84b508a648a431781a300f20384437842c85ff18a423884b92bb201041ef83db19461a9c0f387df08ea118c17f816b09b2114c3178431089e068c4e944d98e1a14cc64e42ff8b4e15d412287cd0faa1f443e792650f364a3c92e82ff0c5e114cb7c949729ca4cbc8ba42ff91ca120407085c31fb5026e31487df03ee079c23a82ff0136156c15644b99f9e104c90d443189b218ba04dc2ff0c5211c41ed818909fe328c2b5847503ce0f0c3ef81f7040a05dc38880d30b6e371c2bd85770aea1c540b595d90c8a10c404d819b08be5a2c31784b90346104c5008fd91f12181413a8371061e218204dc47502d618a423883df07b6062465187df03ee1c4406982050af6026c1688329140213643178049100e1d2c01744d98972104c7e78f8904ea136225ccfdb0c9e45d2218c59b2dee164491896f9086212d4229868705e20faa04dc041194615ec2bb856b08c6091c6fe87cd0faa003c07592650f3636ec024862f01363f3ca4b8f888137038420984b901351c5617f84750c52079c15642ff8c5211c41ed818909fe328c23a81e70fbe07dc10281770e22034c18d8311054e0e3c0b587150836327422982fe8e2b15dc2b58a1f105a042470244ff88ea062431481e708e20f0c1ed87df03ee08140bb87110aee1c5438e872509fe0c6c18882a7071e05ac5e38c23193a295441644ff8ede13fa392c1890e3a1c943b4876f99621d6c63b47698c521f7c0fb820502ee06240f3847107860f6c38a871d0e4a13fa3a5d469061e263227fccb1165a31dcb03885f09fd1ce601880b524751c9623a81890c52079c23883db0fbe07dc10281770e2215dc18d8311054e0e3c0b5891107d6353c1658a1f1b491c7631487bb0fbd1c56a6a8c9e8e23535497d470d8ece20f2381c27721011bce55c809916cd19c616c9208886329b42184633922211546c7416b8c5215d42fa816a84c710342c782628c1f525c93e867080a301447ae40ef80f200cc07080ef2b950f4e209825680a342fc028906884c7541c004863284af164431b92690d35030e44a926104c5014601b841320f616b42c8805300a23ff407089012b5a59040348631210a0f4c3c485dd2146495c12a82852c2e030a028c037082641ec2d6859100a6183c86086372a8224041ce88891122224c06e828524ae1e443eb82570996587417c816105a2428c02883292ace14ca307d07b0c1e114c855460f806e104c2d6859100a613dc12b82f929de1b9c30782d10d4e0584028832889ef164420987dd105e2312182c0e10822491a15ec609063a0c3c18d831f089e115429e86f305a20aa431884f729de0c1438182bd0b1e0bc487843059ebe3ffc07083048e0721dc7b78cf5201913de16884f706da0bc417782e30656356c91d8703048e401c8638f671a6243e2381c7cd0f9e1fe492e86fb0b8a1a142b2912b2ae641c237dd1952412055c85344f7a06e3e8c8e0913521d20384029859109ed1bce2278ca28de303844f346e1a46e415c0d190be8db72afc23e8c2c8d2f07fc0fb81ce88cb05b449f43cd83aa01fa077d2651066015423280ef079913ae3038a2f066508e611c94fc82ff05fc5e5442f904e20c441492570f261bca1b5c09506d601f4217869705de10be04a836b00f61b6c746809506d601f4727836b085e03d21b5c3b70e7607e466c84530dc21b6c08e82070e861d3439d82010e920df425884b709ca1c3c28592fb063a04bc1b584eb1d011b8635e86db812a12ec03d80f507024914685837d1a760bcc34b94a7106220a43c9925d0db60ca435384a31d091b6e68581610996345a34bd4bd04020df40e288848d2b3584790429788e20a5c239469383fa080449440ff81fe385a33ed13f04f6405a338c03d04ea53a2330c03d04f6387ca904659807a296231cc193261117ee0008b2481a3161c39880d08bcb1cd418488c2878f31f463a83c716e916262cf95712c9624f44b040c3882616440618df70f4a410453296fb0b9616846b740c38a664b14011401ba1ce44cc8d9859100363e8401b841300a6030c81a80e12bd2172cb2089010f12465c13a827b0c62495c8ad91b52aa2113c2d082850e720ab2061c5e502c2030c84891b31f4216248c645e5a1ce46cc89985ad1f42104c00d859109961e243c99257112655442e282850c620ab41c7918c8187439c8d991330b5a3e84209801b0b2204442f1879d071e179426587890f26495c4499551018617122f2cfa102ce46aa2f1c4130b2216b4b0e87e505c21f343e7816724ae4974a1085c52c121a4431c9552803746cc00d840f2355006e06e9133236616b487385911cd6) (q (ReplayFast.packedGroup 6 0xa1423f80e11fe61134a229097292e41f2011c069004507e682090f504f647ca0bbc06909a103ce28986c502fa085c410881b0f7a205c45787b903524dd42808283260603cc2f7838a82c70abcb34411d8096011c23040f58c8a1bb2062d1bd23ca15248764069818a03d403484bb1b1237746f58d0702ee351c25a8db11a16014c0b1811c80f301e42e893f082ef341c034826309763624103874d04161cec0fc8453096a111c08e855902ee19043ef816714b903d606288e100d2098c25d82070e7607e43a480f5096a12bc272811d0ab234cc6818d1302ee0b4c97d840f063e308a07ac0c500d2098c25d82070e7607e43a484b5095e352c2ac84e5023a05dc97d831f0cf603d2100c037082a296207ac26306fe07e4100837d06d23a040e88e85082a1332062c37f070603d406282871a7a0adc796827b04ee360ca578e4a850f34f415b82871e590ade1a180692976114c725864f1b050a1e79394db0f9e497468585ad2a81031607a8343018a34cc01b82871e421a541a582b704890d2e1bf838304f609dc6bb94af1c850ade3e8928f06860adc46d8f12856f01a425b84a91b660adc08e428780d252ec22982871c861f846bb428780d2114c0708d76818b03d41a1834b06d633fc0628d0305b223ac3ea879b07020a1c69c4381807a01a4a5d8d0f089e09d4a5881a31a5d031601e952b1a26385416a87d3113e0314a4d4287807a0dfc1c185eb0c6e09ec1438d1d29be348a1b5c0f5006e342c02985ad06860e041be811d0d7a105435682e10b8e0b4444883290f2249b21a5cd0b0b5a03d41a1838106d60d2c1e4811d0d7a343435682d105c10f261b5806908a6342c6818d3911d60eb63e7925d0c6e1a121a5c40f023903d66f58d0701ea104c1b58d891bd6342c6fa871d023903d66a38d071bd6098c9628d7301ea104c56b43438b22371215bc60f1dd909b65be8d9515fd01ae16c806a84c70edc03442498b2e1f920b6c16d15422bf207ac73b03f217f2062c6ad023901f647c82b708dd01a60348d33049201f403480c501ea341c68182630ed234e2131c20703f20e0c1a194991a1e34f413a84050e4d092603e809500d2031410381f907061d2c1778d071a26098c69c83432966526468786e51a7a09d4124426380d2341c03e80f51a76152203ec0691a860dac67f407b8b1e4eaa034c0f500720314685838106fa5404034807d0db201ec6a1836b1aee360c6ab840d05aa1f9433181610d4e25b2034d5011a16014c07a8039018a0e041be8263081a09b406e8001069601a4353879310620ca416882ef05e24ab46c487411be909b607a80c504c609b41c1853284db342c01c86310e21098e68585cb1bd5031606294bb1a2e09b407a8d0b0b960eb407082631bd50eb604a89748697014c01c858f0b5a103439640c5818a09b404a834b04f63742062c0c504db350c1b58d58818b03d401f8e85018a0f246f840c59d0a03d41bf8383075a17342e9826d018a37221d6c0f5007e3a142c783ac8db31b641b58d4286970d2c744476984f6167402282450faa20bc978474b86fe0e0417494148d931b248e14743876e4842239c8cb08e5058e01a816702c51c7602987250d5a1c72392c4150b691c7698787468e37470c22891ea8e2b03845554711881a2122386d32300fd1bce7f9909f0de241ba113d6fd0826089a366c2a915551b2e20388c48387363c0e146c99c3243a2349c53b0b29197e91f84cc8c8b1c6c36440ef80aa03ba31cc4b1209518be25a905680d7010447594ad00d61f52307c7d3113e1f5402082d90c8e216471c45e5aa5624b2118c70904610e8605f863881a3009c0684239874208e22ebc1ff0d2515e61b585788b87006450843478e860d1a093c127271d16ce3a285e48b2b0d5c3bd43fd83e60ff224cc2a90931032e1b580ca8af70b446a4455d8f8e346a0c7c5d7031d156e0238cfc89ff16542d944f7817e37b21a3c65f068d138e1b58d1e89b31b1456a44d18e5e09ba25cc6f3174d10c63ac8755197105b61098215042e2a2a0a8cb1b0d9502469d0852f29aa08a411281f325a6126462289330b42167c651855308621ccc04888b3280e14349c784d116f211340b6815112e505b614285530e6a328cba7837110d212e448d816d01321bcc54684d315a512e681e9017206e3ce480284f72aa102462978c450aa61ccc3a8893325a6535411285a119461264218974f0b3e15bc0f9823b0bd6131c08184bd1b3e4c5c24487c308b20244ba683dd12de0dc41a682cb05f221cc25c84d915462e045c1866b0f49136626c8ad915ba1ddc56a44d981321e9481e90390d5a24fa25ccab916ce309c4718c20893352ec04b802288635d6cb8d43438bba52ec6924231a976243432b82931bb5025e14e85dd265e35542cf8c450cf61bfc37b8707273a52ec000823b288a299413793b90bea195c1a182e7002e00949858ce104620b2c1e58ba113aa107c04b889a885b2f3c5ed42ff85fe32ca20cc4e509c616dc1f343df8d9a221a17fc8b119a1089e7ac84051ea905ae0b384fc813718a404d847107b60f7c0f3847502d61c3420c41898c6e08420b5c2270c521f7c0fb809b28ce08140bb8189085a05ac90d8fd105fe42ba216c5750c52026c113856b1b8e15ec50384630aea15ac30686a70c621574448884f090505ae31485750136) (ReplayFast.packedGroup 6 0x49dc1618105004200941ab85a301a219ec11e845d181e07bc32d86a50aea1d3422041ef9a8210d420c40f98cae0d5c2d1823d09bd036e32b85a301a21c2c380823d08ba036c37780f881b7195c1ab85a3047a137c1ab83390782375a068c2eb0e021be4047865701b60d5c6a782cb05920ab40f783430b460344b45434381b60d5c32b82eb011e353c16582c906720ab438086f903de1c2c11e868119c21f0406885990bd24fbc35184391c1d0b2606d8701047a270c2cc83cf0c42338206dc65705d6023c6a782cc811f023c32b836506ba0b341648021004a1c0437c83630612078c15f80db06861a0439743438cae08f450940db852a036c6ec424b852209aa047c681011d036e31180da811f023c32b823d014b1bbc28f408f8a7e029404793e503a9029632b82230b2a0b9c9ea82cc811f0ab4047844708ea14e43a1408f88ae0ab4055820d0a72195c11e808f27ae13d41489319014a108490840a5a7fe5144270958f0ab612fa047c2ed260a244414c405f8e0e1bfc37b87090b3e017c101835f011e0754052865705da01dc2f0930b055902963848707011e075425980a50e121c1c12540a58dee1bfc02f82030e12167c1af83430e0e023c0ea80a50cf6490c29c84e50ef60a26b8884ea814b1c1c384808f175a0752047c45308421bdc37f805f04060d7c2cf80b10e1202fc29c92110cee1f1a034c0010915017e04787070e12017c92086090ca21d1405f86f70a720dfc052844508ee01a2052c7090e0e017c0ea84bb0e0e017c22c408f8e0e1c2402f81d50f0219443a280bf0dee08840e9860306fe10a4047828880bf02c402f84bb089a182432887450e1202fc37b853906fe11c4034c4172421017e3848707172e24443c086090ca21d1405f859f0dee1bfc301895f06fe02c405580b31a82161c0528785099201a402f84028f0b1c2405f895f043e088c213c67b084d0296ac780a5281e088c770862a8f031c243839433249e12cc22681d48ef704bc97d4779855200a4377474d88521d3203bc28500ee1cc20f0c1e127e512560f0849481db0784076467f83c2220a33ac1e10f6519ce0f087c483e307840f8464d83c21e122e3c1e11159166638086f90405162636b8e3e89d72abc5e3848117b510be02985ad085d10964a9881106510dae304921081f3111432040a78f32350200ac0f9002a1d9c35c84250b3e0aa401486730dde162200ac2a9005203e42cf87670cea1bbc33f85c70d72109422a8553089a114c21085eb19460a7c1538327062e511470e84eb1b0a166405980ab0a06156c04d892106d6029c00a80da86d7134435f86650d4e0dac246864d1332285c32fc5431965166633f811711e2032c04d84bf07ca126c32f8e011b5d03e652880f8802b0054154802906d257140df80111a0103e607c835e86ff167c37f86030796161a104c2090e6a1ccc1bf403b8346546416c803a87e316641f887792571183e2cd860e82371bac08d4777ae6e4aa20e8c18b06aa07423a6d45105591d2e06a82ac8e9300441f24741842a13a239dc2d3170d1cbe01482ad0e623caa379c6f30e2d09e615d827904f6416a396c87d15011c9e85b8ff704f6418a315c62b05591c16169801a8de73424387462b8c560a62376c115040d0b3e832804321f101a603482ce8b8301a42e046e780d21cba15fc069057d070e03481c281d301a407441e380d2078a36ec06910a91b660348a78832f01a40cb454580d2151235ec0690db90236034808c8a3301a428c46b780d236b234ac0691a6917fe03485fe8b7301a42dc446780d2119a331c0691995156e034855a8cbb01a461d464d80d229ea322c069174506de03481b68c0b01a44b345fd80d21ada2f9c06914ad172e0348a688b8f01a452545bf80d21e8a2c4c069140d1586034898e8aa301a4302454d80d225da2a5c0690e09131603484c48a9301a44ae450180d2252a268c069127912b603488fc814b01a4052419d80d20672008c06900210f2e03483ca86bf01a41af449980d21972212c0690c990f4e0348560879301a42a843a780d215321c5c0690a950e0e03484ac870301a4212420380d2080a0fdc06903f50dfea12849b2e290df603482a900524aa42128ce086d7478c7d591bd1c121b9a1a5cb0d0b7e2c2a1a1c29314c90ade4c98fdc83b716440ed42978cf6008a141c0690b11098ea2885f5052d081e84f8283213a417c7a980ef2142165c1319093040e18dc1438ff300920d0ca6d827720fa111c93a90970336174415b8891111a21ec94785f30dd601442578b370a2d0ade82f8f5301de428420986370b2e0ada1a1c0ef21423d4c82f84130c6e165c3e7925d056f1a14837428787a64f14a90428381de428431b905f04c6424c07790a10886114484b88d91fe5098e7a9905f01de428484f840d20de085e31b89ba841709dca9842079ea6037407790a12136104484f863701de42842c5906f136a417a077cf5301de3fcc229909f2126081c82f40efa0be02546ff84991bc203bc028820b0b42111410b8c45089e0e9c04887df0e85085e84f84130066025431886f281df038484f8413041616842c88033012a37fc10b80ef2129085e034909f20de240431886b7188a08c437f83cb1271082e84985cb20dd03be22280ef212d081e8378f5307e634b4413926524ae10343889551135e))))) (q (q (q (ReplayFast.packedGroup 6 0x24740cb83290ede2754a098c9f0caa2cb20cbc767002a27ecab3417f838a02fc0bf80ab0ab505fe1918311038a06e40e393d50272230405f812f008e107c3888dab08e6232c31294510e8a1cfc0448a352426113413181972a9e0ae464e817e8e230a9415388c124211c3e3cb8328882f41043d291411f6643d420b91f08dff470489a8fa30dfb16b43b140c5818a40e237bc4051091175e2fa90488b8714f49c043cd812a0f320cec6230339082e2cb820a849700e4388408b8116092a2c7c021136515ae02f808e82130114084454583e6175a046c1ff011900ae01585c28a5723c4529450782222052282c58f2b0113ce2a281fa893b0e145cd40e981d2561a0c7c5dd031d02360f9808c87cb041426684812e590d26282845307ca1d2408b81bf247e5c7a0c8c029242210cc41c81910ad60efc22c83490e7e4e9c28381170a550d26219924d2e7607fc24e4191886606441a487c71b762e141e084f32e7e115a377c53b0e3d1b9e21180950db714bc22e46bd81320a020e8c7c701360742357ca85202d1a561c789a48ce7021cb45465b9e723d9413d8fb08c8b1d0c22b43cb855200a41e542bb871a4d7415d462b82e605d40fd4629807e359c7b38033200d007697c86250c52007230dc6f306e1178e2d186570ef107b63f6880b03d901e61cf80788bbf1d6c3ac8bbe8bab1d5c45487be866b089419a45bf856212521e6c1110a22068c1e645b783ee43722d8c391163230641c98c3684830644120406b82ce1054035455d882a1c7224bc4150e8d01e6019858b00f110666c883f2851319cc3f9828c83a31f7c66d855c80d35144156822d28a2098c38486ff0dee182c301802900d20c8c33b87c71742107c2df844d25f60a22099c6f703a104b625d8206824704cc0978ec31b9e048c31f863d025a0c9c2a4412da75a5dcc091812f1d8600040b9817509c618fc3188029025a1684258860112d610642669473062a2532096c123275a5dcc0978ec30c620494266829f064e0c5409f894c824b46fc8f08fad23da1f648f44123aee605d400093ad0246049490880692ee611d406c862d26ca11142ed844d00d20a1400083211e564fd424b41258ade0004014977319461684222804b024a36ec570412382ea0004761838f025a048c3a586bc8b330e3ca55417782e605d40bb456588be2dda2accddf2421123e019858b0826123a076c0ed0ee506c60d881bb03f5151e0228d928087010c02095b4845308a4a3f42098a36082215dc75b0eae33ca13cc2790576419c13a908289eb2d1c65a806515e51386a6c88ea89bf1ccc2ac44c984060cf41e444b3872e1dc2245c27719b900ee13d803a84af54849e2825688ef09ec1f4444185d256aa1bfc5fd0dfe0e2c1bf443985e24ba2216d73f0ade293a214d1411f6643d42f191f0883343bc89d91e920763eb46258417807a271a205c0a9010e020c31544099a9e49d43a7433782f607c4409833685f7186c29b400ba95a1f5400585b0859b1fdc2e34217880a085a0e8c6ff0405055611181d080330ce47708087130615f412582cd2ba2191400c8155095a0bea0c4c5d504ee0622201c01d12d500fe01f8039008a3cca1f4c0e10b2e06cc92387d500123b521f0c01f2ae90f5e10e8219160907b60bd825b03d90f3e1aa8cd2879718244f8880681eb1d541e588b901ea1abc467872b26890f2e3aa88a3119a0f5a1d0cc192bc62c62035c58d00d50d8e356804105b223ac70d87d30aca227ca6643478b3229fc2684343816602ac16443198632102c2048fe48633481c20a8fbe85db5b5c09c82f109810b2e1ac96d6859316dc1f085c3005d0816ad284f119cd07be2cb88eb0dd6349a0f1c4b709761c3a0cec2a9005225520aec1fd03ea0814248819c8263059c39d412185c61dd2084c0372de904165528ae915e1034636d8c22802f008400b801f004a1b9c1d095a6814b0b9c36e8a60812f0a94173867b00020ca4183809701a212b404280e501ce029417383070cae19141a3830901ba008411e86e5015e0e84098804f06fe041491f88b502123e8ca9a8f710a8e3dba084d507248e43a2082c8b50d9248fca838d18812f0004173867b06520c2405282a90042195c11e81050e0e1bfc2cf86f7012e1a549a3841f1f6a2754b888bc6820b4f7c052c2e70042195c082875f0d7202941658109004a119a082c2e700020aa40108329095e12d425d8307014a4a1409087370dfe0edc97d80db088e03440f38c9d01f310b45e340db8a620fa2068c0e701ca023425640a5860e0c24173800100420edc25d867b095e12d414e9285268e4bec05282030dae266c96484ad07d50296154820d08a6025c1f54021a75a1c2c38486f9139e0bac05294b506ae1c2c3848d850042000419440a5814a0c242cc40a58d021c24052802105d61c2c32b823d0dde1cc418c96c4814b034438082a5014a1c2c9a3800125f6195c17595d10e120c1c25680db06ba0bb437e40dbab6241449098bc681a3029432b823d2d4e1a043e340a585d64a1432b810d2c2a1c0437c941307961a8c2cc823d0e120574ae8870b0d02126c3e084af06fa1f1c280801f055a12b46a6402185d6008405287010df2078a052c70b01a2168c32b82eb00420b3411e87c7160600942ef845c8043168c32b823d014a03e42cc865705d6574438580db021a) (ReplayFast.packedGroup 6 0x13ac06582ad1bd2513c142847501b209644958339089a18a40948da5015a01b43158e1d15ae31dc1c3881b0fd20a0413f80e11b36529c3c38dbf078a16b4129809d00f501b66d286291ab60cbc7b18f73118a10bc41887d700da038456b4129807e0244053921100be0ab423a844d1bd224ac2ee944f04ca0364a2880cb063a0bbc1ad835907ca0134b9f892f0a95032e04880a72422017c2228dde807f017c0538091007e11142ac403f8122029c01f9210809f00740dc80ca807f00fc18b8091014e017c6f482ad0526013c184944f068a080c25982c50bba11d4014891f26ca182cac782690b0d013e18a8317061e1e5c97d8d451b4900fe02f80a7055a11d46f4804f289e118c01f826528a202446d2831d063e0bdc6d28ca30ede2cb409d81111c3a0f0c014813912de08bc0ad801102964bec0bc817f113207846278c7301be22f2027c463014e017c6f4944f055a11d401f80911b4a0b944b9403f85a200fc0eb891e807f029c02f82ad04ca0a146ad8029012235bc22684eb007e02b41d9882724ae013c6b7879d1a8a0ebc0948c6b2479013e01f804f1a8a0ebc91e84a10f4a03849899612815b0cec41582d51b15017e09b84530b420c8418d8311064602441c7829b072a017c056945302be08b433b866302e5057e6228416815b017c1c781370b420c6c18880a7015a08b42b78c45105a105c20d405f871e04dc18d83110122308c02f80ad045a15bc41640ad872a0a6c1c7813708a60c6c18883230506295425d83eb0462198a02fc09106460c6c190829b18460e541c784530622057c1418a55097619dc02f866304da02b41bf415f8646024418d838f072e1684188822d0c1a063c4a6413786420c6c1888323014e02441c783951946057c116856f184620b497d857b2b5608a400e81370a7a48440ad84f68453514c56b826d0132032c39d415f86460c8418d80a701220a0c52a805f0c06057c034c06906d5057e01484590196484404d8ce08267260419440a7814e02c40118133275a029c178859f12460c7c1688453012a0a9400080dd012217acb50923f0ede11340f38bc719064d54a7791c10b22057a099c023054a00041418709017e08a4236813312be0ca2114c023014e0a0c38482a5012e000405f8745015e02a40ac9449065103a624d92fa814f008c2cf96f1054a000405387090c06025c05f869d084d029e011859f0cca5bc49bc93ad054a000404885eb0ae65cfc2b7828309262ebc18f830f05e212cc07486050d121a940538c8314ba08a417f93eb0f164a1a048c52f185e02421ccc42f118904aeb8e812b06c210644f14091a5a614bc2a985550e6e07dc0488f2a845b141c152838f0c1608b43b2853b07321c4c2bb86d51b3e09a41b54507871e113c11686090b421d94190831b06220c8c15283990aee369441692fb04d24842271cbbb179a4ecc5e244b996ea2e0c9d98b7a87cb0e54117419183220f92236c5fd09a1105e91f845302e5065e67c898a82ef0c8c29c867b0ebe05dc90885410b12513a0bbc53f0c12065a091c1af0c1218fc193831d024618f42a441238c7a0c9c18e831502460a9c2368371040e18c400084e302ee11546a7930d11861e74611417786e200040b08177082e12e420e82d90f622b5a271c37108a611142278001261a2b5c62584cd26c22532236c31d054e0dc46e741738256104cb8e412382e6328c25d84b713ea048a0b9c60902e505de3148f39200a40f481b90170b3a33a20b9d62902ea0004097817309c60a9c3188161024612dc18e832715ae0dc43148601053e18fc31e81770a92356c3d2977102565c74674836086ff141c1034069805201a4236837e885b1a0c216400b8b2e059c00596ee8e8f111c238473b871e48f2398c01d262d0ae61db82b886630254198472f9e863db47f18cc91f151c8629e85e08e3f086c6b48dcc8e3b05141878c568e230fb44764655955a069a312c0531cce09422eaca9509022d022c1c7ef04f63882239c5972e150e6605f8d70845300041548a5d27d6320c10d9536834f2f6c9d08be304522f84a3792d32e9e01fc5df851d034e2f62114c22925a62efa114d3a117c61d4c1148bd507322c2c27784731792051c0b78665113215fe1db865488e708a45ea8399161615fc239822d177e54e442b8be08aff0e64585822917aa51bc5f095390e422efa239cbe307322c2c1148bd500fe4b4c5df953917c2069c5ec88b314be11ca0d3c75707322c2c109838d103622bc41088170f7a05f428985832dc2069c3328489022215fa239cab108fa2f421ccc41d17b508a62398b0b073208a425884b725da1cd49868bda845311cc585822917b50e662398b0b00022ac45ed937300fe0854a36820917c62f640be85130c4a2efc3ab85d50732199432ac1111b3111ce5ed937300fe084c2398be30c4a2efc5ed8655299e208440b877d0a264ecc9bb80950bd6108c36d8bda8cab08245ec4625a5a62f6a2adc489250911ce9d08bda87b32d1c5a58b0c86a3533c43693768573148c59f4263809219cc48a8350838f021c15f41b9800205d40b984e2835f0004014814e832f19ec3bb417f95b22b341fa8a8c808f571c1ec9452803b4eb402381b9035e071c0e288c102fe51f49ea8139017e04bc088801d015604a200ec0bf0022065c6d588cb003a13b20cbd2112882)) (q (ReplayFast.packedGroup 6 0x14c40b3865a82471d742ef8bc0822714dc17d8568821f0edc266408b871e040466383390376022c36e82c6820b12dc38b40ef85de013a074c5ad082a1d8a06bc5530b6e1552069c5911d5a0b82065c01d2c99029e2be86530cae553a04fd2ef000200a467886e9021d027664e94af0a610026004809e80f707fc0fb84df0a15010e021906080d33d541698f9480ab00f4ab7403f8e3e4df402a803e80bf00542ca403f8eae0dd4bac960702de1a3c2c695110b56199c444925d10661f2c18988a70c32171a00ac03f054e01ec210805f002a0af429e8934802b017c03d803f053e18f431f82a70c12005418f831700d200fc15388410c120054154807b0842048c70e8ca30c7a17ac33284d10d7e197c63b4015807e210400a860900be01ec21081230c7a18fc153809d05e2152204ed2fb098e040c1778133065213243cb4069897a294469f8103074e275c0898d9e802b01a401f805f055215e400a807b0c7a18fc2628439098d01a601f807b084221046518069013a32cc02f803f00f61084091863d054e0aa4014817706ca17fc194409d80be00fc04e86091d85027602f8c2501ad01a603d803f1082017c03489eb007e210403d8069098e1b9401f82a7055201ec210812310823874651863d0c7e17ac05340698dca00fc15382a900f610840918e1d1946017c31e863f0c6217ac17783691846027403480a78cca15242688d6d18ed027635b85e480d3356c3148e111506384c03488c519ea20c48a5914f0f0644b202fc0a700be04e401f805f00f6108415e803f0c7a18fc02f8561013a029c03d829f03aa511406580d3130e292424640d3813a00fc31e80a70c7e017c2b080cb0e7a140c14f81d5288a2e5c48892b7063e0b4403d842102460aa40149585089a0634248812905ee167c2dc93c325f60d22065c03f053e029c0ea944500be0d7c5cb863f256e032c187831f05a201ec2108123089a12fc26e810525f6269ca778a2c819701ec651405f80f6328c01f80a7276e01ec2108c2300f6108401f82a7013a0aa409180a7276e38740cd863d0c7e18c42f5805f002a013c22680ef0a920aac31984911ab6032c659944108f209cca1a405f8bd600fc153807b0842027409186010c0e017c15480a7276e387407486310c52034c0a540e98d7e2eec5e685430cca2944bb840d3807e01ec053829f0bea0a8a065cfa31eca3ebc4dd8f76814f00fc304807b1946032c053803f00f61084091829f01a65114a1e8de7057a1162069c03f054e01ec21080cb014e048c31885eb01a60b4418f82f3025611542d78125097a5c7c07484cc81a70aa40b6804f0c52116431885110a46052c27140cb889200fc03d842102460aa4226829f0bea032c153812b05a218a42ed816d0c6217ac0a58bbb179a181c02f8bc70d7e034c2a1412b80f618a4210803f0c62024c0a589ff0d99034eba783292ee20be409540cb80f648fa053c03f00f61084091829f0c62029c06985f5089a18a491f82070276052c03f8b07079a032a0a5d71d06c221244f1413b93c2358a094c10d298e0c3c1e440d3807e01ec31e863f0c6248fc103804301a604a41c583330b4e04ec8e094ef21e104ee28290e9026f2a1489a4129814e035a082c03f0c0e180415480291a8218f431f83d314cd035e03d84c681a700fc03d80a708b2005431e863f05a2152426340cb822a024a053c0cb089201ec91f807b084200fc15e851102460aa4153816d0c7a18fc2f5854d0c02181c291833300be12e404d86bf19662884a20407b876e01ec01f82a9054e048c0b685a10c7e00a42f58609088a032c22780d3063e18044b5805f0806199425d86bf0136029ca2040d3807e0aa40658609054e01ec06984450246114c2d0829f0c7e00a431885eb01ae4d8496b93b9020a4bec24d8e290a1207f46bc4105a0723eacb88871481af05b426684e308ca035c9149149209a3f648858cb30b2200cc48d8ce914162a1206bd45519664ecc65340d3807e0aa4153807b0246032c222860902da168431e863f0052373c96b8ec306e20bc418f830f057a13049b080d709ba0d7c4a786bf0136510412f94350eb6077c082878b01a5035e909878b07ed034e34c8be92b49032e2d7803e815b0d44b7084fb2765024e80286af207901ee01f863f256e0edc0918453053e18f431880ad05a20c7c18782bd02720b2cb6b82ed24764ee417883a701260d7c26e807b0d3e0cca03dd2fb24262f1c03d8090812700fc222829f076e114c05682bd05964ee409c86970126124431e863f05da0e9c244830f063e182495b81230b420a9c15480290e7a1764533858707820b2497d83c3055250d4a208c8f13fa564c40e885d09ae2b9c62d8c9f17d22ce2056c03f0c120a9c15483b7024618fc95b8e1d0b4200a42f580ad2882034412f860100be1afc2a186650cd625aca1a40ad807e111422982a9005212440ff81f701ae034c0c340a78a86097a04ec609007d02468279009150a406a03dc06904ea3e248bc91210de245d2034d0c91ed64434378911080bf00fc31e863f054e0aa4014842506bd013602981da807f4eb4065805f014e0244156803f2886484201fc0a700be0ab401f802900d20bcc173804d085a167c38384ab188a592c4794069814e00fc04882830e0e01a422c406d8d5a125a01fc03f0122029c02f85eb2422) (q (ReplayFast.packedGroup 6 0xf405c95211142049a0a6c08d0b220ccc1c2816d0c623ce480b8137806e024a093c6310d3503b60468631038218a48748849218902e600a808d06660e140b686311f6244fc049cce9139205846cb40918bea02e2018c0310122591c00a829f012200c419d82d102da18c41ac82ef05e248ec2e189950752044c13c840100a608d45428ce9073a1a1448089c91aea086412e825b0176222463389f701d902460b1833306760244046809500621d5c1c4881b0fd20a7c1688631003a081c0938259029a0a0413e82af05ce53bc020842901262a1437584512275049e00a86311a320cb401a8a8521e6070411686c8812300c40e58c43002a0a7c1ac81c5036a0ccc0b1875706760e2440c880b2e6e0bc4b768c4d0a1900c6199838502c61d5c19d838910361fa400a829f0dca0b441548631068a09640488095262e49d4a57867304fa00c419588b529de091c3e687f90126250417186fb150a41c48958157228d024e3188137011902460b186e5002a0a7c2d78345024e0964199875706760e2440d87e905a218c41a4827d0122024a093c5f50a22049c266409185a2005419d8333070a058c3ab8389104216bc18e829f068a17d41a488fb05de48ec40d87e904b209f412387d505c61b944a0836d05021ef4318809106660e140b6801505524bec136825f0efe06ac0058f3f08d221642324349855231ac56b4345802a16bc1548333063a19e41c281630eae0cec1c488210f7a5cdc37286310692590c4ca83a9022625041778345080248ec6984349802a16bc1548333063a19e41c281630eae0cec1c488210f7a5cdc37282d10c6202541a2808d1a320cb412586c918e207021a2c69512d213340bc81a916f90cee2d78bc683e34edc5e341638676058c00a851f0c622904400416386764edc00a829f2f0605b4199837505522b745e68cb917062fec64d89fd043a02f440e8821103220143f681ed06de31a4b9b8259061e0c7462b8b31028a58240b181f0867732cc3b080152e6e5982199c2a70b5e31da049c65b006e024a0c6c18d26e631da189d3a118ed05b600a816c846f08cc11b827e819b17d4442407ba81e0d742b58716807f32bc03d92d318f24dcc01f841d165d01ee9d08cb6807f32bc03d83850dca249410d8757071a207445c885d0f5e208c51f8a430412146c650974f007d01ee10d8757071a208440b8b7f012a32bc03d8ca926ee02b421185eb0db501ee657809504361d5c1c68313192e01ec56c80e1019a215c65a40cd87260824650407b8a3a13e440c87ed1042211440e885d01ba27940668a5f090e02dc03d8bf7196a211c244861d2b3e4bdc419926528c2532c958846a86270c4c3728385124a22cc657431388c6086c3ab838d1042205c5bf8caf090622cc4238ca924ca4ddcaa380ac807f00fc65a42fb8316143a115c01505f608ac14e8e248457005417d964326f208ac14e8023049a17d4173834d0e7e079a115c01505f6590cb78937900020aa414e802305e60b9c279822b024a297217dc2a9034e037400a808d0c6e44fc7d890f308265bfa17bc00105db4eb4a2942e185520f7a165c51526990b2625d802280f308d403c42c789c2159c0f7422d8c6e1bda08ed5892a89040e13d8150811340e48f282871f55016622b84610112131c08184bd023a00bc1ea80588383070400a90f2838343b47b28411038202342c584bb040e18dc7b28035011a43b411690c48383023487a83b70bd635f431b81c1096e43bc38b86eb197205b465b4253a1da10447b241c1a1ea02348768f65040e15748624127a6c2049c4cd9404811b023400a91ee811b3ebc0468dcf058d02360e0844721e2165c7d78037011a09143e8928f23b24a643ea87910f9a499489e805304a6478c6e7926f0b6a11fc10394970e624592046cfaf227a014c8788597006e094c4e5808d0e62091c10387d50f22478c6e785b4858f43c481e965707d107068e0923f03810b160b3820684a7094c162903d08a647bc8788597058e272c0468dcf1f5e0374b7d913c858f165c7d780dd1b9e49bc89e42c5812a005404741c1a1e254d40e094ee84a747047d7913d00a600e420380dd1359070604689ca811f47bc81e90f1171a3ebc6e783e8811b595c168804f05a2595c878820714e60b6404691f10cae023cac684ac811f0b648f882d10bd6070499785e70be615b40478673191107065dc80870bd602941ca81c1099e09bc15684d104a5070605283951772165c142913d058e12d40e091c11a9e5adc7d782c50f0e1b2a163c0a50cae021c2f582c72382111cb4585a31b9e1f7c2b582250d0e19141db816c858f0eac3b6882724ae115c982834509a20b1451e8329043e353a162cfaf05f219ba15ec51f0a8227c2144c01505110aae872903304f646c2151cff904f642f2144c53b06f90a0e3a38fb484e700546a9425f88ba12a422d42538a3e15b2118c015255d08be179804e832b00a40ca937b022d08b620a816719d108a62d1858e83c3178c2d18d530b1d077e27894a6831f0dec144418d842a08745ba418789b22b7205ec0bb017a2fc20bfc5d5165905ce4388cb282db18c46a99567148227e20afc59b08e5056e88090d7106a432a0a5c52b0a9d04ee13282be82730964140413398362f1a095c2f1004504a600082a9165a31dc5fa8caf192a4b1cb334125840e) (ReplayFast.packedGroup 6 0x4544402f804600ba0a7c001155d0536011858682970004553414980022ad209bc00115c904ce0008a8e825b000454d412b80022bba094c0011599049e0008adc823b0004546410b80022aaa07cc00115ad03960008ac081bb000456440cf80022b6a066c001153d031e0008a94817f000454c40b180022bda057c001150d02b60008aa48153000457a409780022a2a02bc001159d00fe0008af08053000455e402780022a4a011c029000300049b98023000200542944023804e000411080b1274a14f42909379017e27743f5823d139a59b425d81528003008c01f8001019a0bc4152836700ae025c6c688f50651025e01180cd054a0bc4000842b2d42199434486b906521a8c04b9725143654dc53b4097807e0334152800100460bc435c83291282025c02b81fd28d203941b380af032613b467083c3007e1d1400a80cd053a015c2a28023054a250437c85e9088e031c21a842300020bc435c83290d461a2421596a10cca0aa4054849d2a6e20846028a1d199d02a6011866508560aa42fd8c8d190e5acc26d4057853a008c066803f054a2504380809705e202a40578885095a0c3411d81c7015a1b3c2ba857d0be61a9201fc03f0046015c066c0bf1b9e0edc01340bf884202fa063c1bd0842009a05fcca3004d00fe9bc80150002008c14e82a5012e0a5c01f931504560ca46e78797004e107c05f887f2c8502fe21580150552069c17b8b2a807f0a940118097053a4de400a812b017d009e1548027007d02b604382bf061612b2053c08d0c6e5ba2013c42b004d00ce26a959a804f0aa401380f9004e0aa41528c830002297410d935d103200cc0568027006614ec15280a70552226c641800114ba086c9ae88210f7a28e400a8095015e02a406386cf095a05e40d280cd05c1031e29d82a9014e226c1528c830002297400a8c9f018e03360959732818f308c0a584d3196102b69bc82a5014e0aa444d8023053a025c0638bf5025207b412c976318c9029e00a80b10a821e9c16489dc8067009c15482a51906000452e821b26ba206c3f48821102e04cc15482a519060bfc64a800114ba086c51c8521113602b46538033012a0a0412c89a52b0a319437a829d17e900ce29182a91472148444d82a50002297400a8a2708ba10ec0198c2306e21bb4b2184b104e1009e0678027006704ac1154027819e4de49688027054a005400080dd019a0114011829d011a18dc09b903f227e43cc45f80330fc204748e1916705f212ec25785a3049a17d419480a703a1033696882a506e24de400a8023053a025c05fc70b019a1172013c2a50b02009c11e80bf029204ac18640cf812a0a940008b2d18ee4e94054821b2cce1d745be882110321ef440580cf194e1df40be8cb3034a044421e810b03ce1a0c22386a0819f118c06e8485109a21e45e382a5274a2df463b8001165a086c06784f908664d940ee8bf5024e14449b18c6528c60b2a093c1ad1cee308c4d1958481db0eec27240e785ce3812044c089011901160228f64814b00c401f4045814a3ce401e8045002a196c0738fb1011a1644071927f053e17d47d340a5808a03b400a80e7014a02347d886370b222ee433980b7088e1cc42288d5303363e9c1038fad0ba207bc7d985a3095e3ea4b0f82d105a638147c940e7814a023402280ed002a3ec431b81a70cb6021c33984470e62114448881dd188e1d0a052c08d008a00547d886370552069c04680151f6218dc32d80e501ce3ddc011822f014a081c7c9804105a6373c54240ed824e3e8c04682171eed01160468f8101da3e8c91f8045002a3ec468c86370ba613fa076c0ed024f00547d840ed9f0226dc2e980ed011a164431b85f7113a1f5caf6812c81db02342c88f810ba618dc4db85f7112e49747d980ed1b9e3312076c6ad1f55034e35680d2801300dc07080090609038e2c894db03663ce205ec6370fa21f3c947925d1ab902e63f7858306a502de29d83ca81272a342778ad280630a7c018816d06660e1400a82a90c62024c093881d1042206440d87ff11721e843f688af016e5cdc4e180ed029e086c9db8c23029a32cc56b81f1017a02e40b180e302ad058e0f480df0a5902e69db8161002a02e20abc1d90d66282c395868d0d1617c42f6828d0b8a26ac4d440bd9966086c1c280bd17ea038cacf8c9481c719ac12c94ab055e0b7416f827704ea0bf40b380e2829b053405b414fa76e2cb43188a41029d053600a863114820af2076c16d276e32c205ccacb25f60bd4015819c816f024c0188333070a0054b9b89c306e2147c3108288812702e4018816d06660e1400a8631011a03b405b804f1a32081c1968035012604de2c8858b21e502de154816d0666049c40d87e901da023405c809500620964140827d0b1602dc19982a9002a05b409388190fda2accacf8ad12f062b5a05bc259055205b41998385024e20643f688210f42023404a8631043a02dc05d80e3026e0a2a05bcd372c8a02540a680b7030202f20a6c33302da2fe43ad8be5002a02343188e0d2bae147c2b68bfb0cd64502093c9fd070e087456d40ed81720254018816d06660e141548aab17962e7410e875b1b9a02ec40c8e0d0fda00540468631009e081c01a80ed21e60704862822d21d103b62c894db0dfa1f3c147925d0b52171205cc0310c6202340768591029a)))) (q (q (ReplayFast.packedGroup 6 0xe1c007836b256e0ddc08b85011f6a1144420400f8c42000c31880a507f2104c00a800f1772346400883e72d0e01740844011933e0fea007c61f000618c405283f90826005400783fb02063cf2007c621002a0f9c1f083a88007005431882430006111c14f82a7001e44149108fd1011a00f46889170801f090c00182a706ee111c0078049032a0a7c05b803122263dbc008801d009e06e42d7810f063e08148864011a226419401a808d2196014c11a8015222e0e7c1bb8049016e07a401e90d712d2020405581bf00ce004401780eb0026210ca4b977708c613ec11581072211019e9ee815a8063090c00182a706ee0d1c00a829f009202dc0078631006217440338fe10422083c046836f1a6e52bcb228381065a42ec19583b3235a48dc07883ae80cf023401885d10486000c1538377002a0a7c05b863101de00f403a95630b320cac03e81e100cd01f613b820b0102030a03ac2d105e2547c13b8067a10207bc8bf403d868e01241a480872c8a0e04196827302b20ca41db822c8063090c1db839c8007003c00a93910062079411c803d001e090c00a86310006487c91085f92a421a6c91187d50b9a174c25d879b22e20a7c857826f0346028a001c1e50062003c00a8631053e17d41e480e1029606f403e85972a421a6c330864f00061f342b185cf00ea01cc8bd91230342495c0c78067028a508203ec03d22fa454c3f094bf00a6157c0af82d100fa11bc47c91b101d60cacad34239802a0e4c13d8d05244107960f29049053e0e9c2fa839283cb003c00a9390806340347b7800f002a445c14f845d0bea432c86b805303ca1612007c00f1ede00c40f2c411221900c600a824308a2110c9c38030801f0b3c121844308a2003c7a283a500aa3f42007c08d059e165c12182a7002a0d1c14f844308a200dc0f2839304f60e04824901d05560e7c2e88053001e09ac82b8e150f9a093c11c86391ff109ae25a8242801f003c038826b06560ebc31741e5859e165c121829f0886114431883bb04220154070864f0b9a19840f29170859f00547f28631072e0054121844308a24e1a121c01504860b3c7f2840707950c96008802e859f023419282432a860f14077832504860b3c31892891a2a173469490d6864b0c9441583cb884200c2192c243078a09dc04680ef0796420414f88e706490f2e12188e7011a09dc1218015116a02dc14f8325054e250c1b8819b08f245d2192c3c5064a021c0778243016e34dcb42826b06720ecc7b9955484870f1405b8015240e43e41218277011a45b414f8bb906de0c94a578fbd1a6e429c1958339232a03c41d7920905e20eca121c3c521f2005490388b5079622743eb82432bda0b4402790a68797005490388b50c6254c494c916d1a0a47ea18cc82b04f60c621e2c015078a116a1e4c0150c623f946648f8c878b108414f85f507260eec1e28631014a550c41543c5802a18c4903916d199243e21ddc29f074d0ece268856c875f291416a954c87030b8cb0b83812b710e9e00a863120aa3d1480682110ba617442eb9026874b3dbc13d8f44873b00547f28631072f0294208922e872700544ca4361834e0d841c6cbc308fe042a02ac59700a90bee1b882fb06d1064e1c98193071a11fc60c4393982e4dcc1c68c190326305c60988b3182a2d949d08c1d18222e921c6c5af182d0d76133835c81bb19ec3af86f280af015c06e89d9018d050e33d814284bf0a5c12f86ed07490a7662c80dc81270a7404941238c62048a1c5c0152c85063610e818c837304bc0dc4387802a190202cc01500b1065e0b0819686ff0054bc14377802a5cda1a3c01513850cde35c834685af0ddc19b411f85ae047a13cc2d909c108b629e81cf863a0f2c09782a7043e08b41b4818b039e09e495a43458e064192116c08d008a18c420980a4826f2df404c80f8815b08b40568344815304dc054847d19a904de240847b026d0df63ac863a86f30e3c0224263838243a2120ca63048104262e58116815b087405640438a8e0424021400180020de2049c001012501ee000826280b3000403d4023804601620c3c001030d05fe000817e832b00040ca4173800205ca1b7c0010e610646000819080b7000402d41978002065a1b5c0010e210d9600083e482ef00040bb40478046011a1b0c0010ca90d7e000943486bb008c336435380461bba1a4c0010ce50d16000856486870004204433b800213d2199c02306850cb6000895a861b00042b540d180020342185c0011a550bfe00084ea85ef0004a2042f580021d0a170c0010e710b7e0008b7885bb0004b4542cb800214ca0acc02302b10b260008f2a857f00046f441418046050215ec0011b490ab60118dba8553000453e42a58046232a14ec00115210a5e0008d80851f008c504428d80463502145c0011a9d0a26000891a84f3008c690427580463382138c0230dbd045e000811684bf00045c4425d8002382a11ec00111d908ee0008914845f008c474422d8002117a115c0010931088601188368437008c40841fd8002513a0f8c0230f8d07a600095c483cf000457041dd800248420ecc00115c5074601186d08397000493a40b5800202d20e3c001055907160008a96837b000447b41ad8002241a0d5c001120906760008ac48327000455b418180022ae20b6c0011575058e0008abe82af) (q (ReplayFast.packedGroup 6 0x824297819326e600a42a98555019a1cd40fa80ec81f7058c011c02301af4eb40dc40238902051c08f814702f64e8423f84810eb222cc093821d26e6107429783b7002a035c23083c30046025433280fb02de1c7c5b5877d187105be57d84e9163903ee07d97671865051e297817b08fe30a460f88c92ee6064c58984ef02de051c1fa86650afd05ee9d0847f02f6307c61892d303264dcc5b48183041230aa0c1c0150efa0cc41a8417b89020dcc08fc8b31842047c093d2d30325047e24093a1005600549b98b670efa1b9c1a840fb984230ac58a837309de30ca06fd24525f2179206cd55100a61f22060c671214d02ae2a080592609021e0ac81e9039625a439f834280f7111c228845307560704022808d22c6475c0c4871a80af056404380ab03de0db41b88271067a0b0403b805680cf192413c406180920b7410f822e80bb00ac2f780a4805732cc015841d166100be14281588057049c052805d00c631f439488210f7a2f340158c69005e01845c1402f8432066c04c817b06da06940b38044805732cc42b806100f6315c0938063179a029463e8b83013211fc64d872910421ef440e880500ba08640b08cb319720ca42779609194a0abc1048cad2c1a14bc0be855500ce1cd439980d7034a07cc21b802b069a0f74088802f05e20f04263407b979a049c5c1809900c6029463e875d00ba32cc18b830f1972309c27781152d1e32940be82091959018e9698cb280c34dcc659405d802a01740528fdd0c6e3f6a02ec12700ba02ec0308c7d0636309c0318cad00f631a40c1812704320c441918c570b7e32e203dc063195a01740308c7d0636309c09380bb014a185c1bd821906220c8c62b8cb908621a440a295cd0fe219fc33a92dd0d7e05f412c83cf1705018e02e806118fa018c634831b184e049c10c8cb3014a0c441918c57197210c4ae687f125ba146c12c897e80c701740308c7d0636309c09380bb014a185c1bd821906220c8c62b8cb908621a4415895cd092a1fc40c2867e80c3049c03080a50eba1ca440e885d117201ec16880d91972018c652816f0e3e5184bac864708fe03ea031c0d9197201ec052805d024e1ca440c881d117220143ae80bb06f6018c10c8cb304120c3c6568c5706060514b0480c1113219342c6817d023d036618f807b984e049c052872910421ef440e87af19660384ad99373170501760938219014a2fec03d8c7d0eba1ca440e805d01be11d4a28862d01b210cc1e18cad04560054613821119721c7cae68ca518ae1e5c14c95b9165508ae09380a50e5220643ae8375043232cc38e88990c9a04440bc817d03062e0c634835906690846052875d19660c5c62b81452c6e51bc5c1407b85362fea01fc03f090201ea095c4810255083e7b786371ee1000e00183608417000c12f4001800600020bfc00302fd06460018190840b000c1ec41a78006069a0fec003057507ee00185b083df000c20541e780060cea0f2c00307410786001834a83bb000c17f41d980060bd20e8c0032e59073e00182de838f000c16541c580060b220dec003057d06e600182bc836b000c14b41a1800625f20cac00303f905ce00181e682bb000c0ee415b800607620acc003038d05460018770829f000c0e2414d80062dba0a5c003181905060018b34822f000c5c7410980063392083c0031681039600180e48207000c58c40f1800630da068c0031601030e0018c48816f000c63640a98006300a051c003167902460018cec8103000c593407d80062d2203dc00319dd01d60018c3c80df014c39240678aaa37cc2a9405d80060aa400180a880b7074402bc5e90299015633d806e807b0c2428c40318692327200fc65b082a14c2001c2a70005003e80a82d31fd9000e00183b7001d00461b88044801f1084001c015053e000c31880a5080a104c008800f1e7620ac56388d90d363edc2e985f5266d003e008800f06fe000c31880a50826103c05b8015053e007c018803d1e823dac7ee88d91f9d00f600a8631088617d42198bd70e5d00c600880030c620294209840f002a0ada00fc0030c6202942098045001e0ddc00882310ea2188c139837f000618c405283f90826103c05b8015003e0ea45ee853d08ba10d40e78b09177a053c38f8be917a62ecc134830f0f560efc0a6401f8022005414f80908023003c3118273000618c40528413016e0ddc14f885105060044223845100920b7424882a5008a09740188369003e34dc19c85750282127cb9e4031800618c40528413081e005416882f11fb23f7c7b58fdd058e3d5a00fc369087e073c1944011800618c40528405081e104c7dc400f800618c405283f90826103c7e2800f000618c40528413016e01142028377002a0a7c0778011003e0dc41b6896905a20b8c042807b05c23e0c415848b158d007e05580b3036a06fc02d892103f500462fa8d37061615d41f3815d0211003e007876b047a02dc0b982f70ece0d7c3a880030c620294209840f002a0a7c1d485f508ba14441c4881d10361ebc45c88af2c4a0344187831d00ae0a7423e89171665003e0018631014a104c20780b7002a0e1c310800f06d64adc008803107ce007c5da8fdd1ed63e2410585d3113a547c3eb82d106e2038a018c00307f2104c00a829f0c620fec0a88f3d00aa1a6c7e185d30bea3e12008c631014a) (ReplayFast.packedGroup 6 0x1fa441087a10f7a02ac0c68759012602b412c8c7f02ba4dcc0e740ad8502067c13f409381324d5412388eb006e4cfa048c0ab000e029409481ad035603e49d0802b13fa207c452809101260df407a86150cce19a430888470909024e4fe8823274200ac1ba80a50eb21aac31a86ad0b8e00cc0c385110aa61554bb9873503ea50940494091800e029409489fd103622bc40e88b9002a453404882fd0b7a222c29340ab80ba02ac02cd3a10a7602b402c819502b902b69d081368157017429d805d274205740588c7f08ea51449b280a500ba4e8405580ad26ba206c3f488210f7a179c12c8195002a329c5be817d04fa06940888637019e0234ab4835b05560b4c01140cf888e0a2c70786a107b609d2058c31300b900a6391802881231d641c4881d1172372c35a4031802a196c91d80d90cfa4312003c0b10062001c9d08091019e001ca378030820704ec133821a800f001c193803081ff00549018cbb21ed03c600a91a904f640c206bc0151fea42a413d9060800f001c0588159012200c418f80f105260cda003c0d7016202440188007002a0c7c01180f1021a36e40a985c101fe0c6448c40ff82b20a4400a804b096e03fc02a837106d206ec1c18265064903c60588103000d035e018831f01ae03c2086c0b1012200c4adc81772b6103c6058800701e2040e0de817281af035c04880150b820ada078c031016202440ac8293066e008c07895b9101d03c601880b1012205641498337004605dcad8880e81af02c40ac8091000e0574209847518fe18b40ca9569067e03c4ac1835901ad03c605880910062001c00a8023066e36e4077899681af02440588031019f0c7c1b840b1871e02466e780068063001c078803080cb462c13d902a806301940678007035e0c740088371011a105400a923f006214c2032c007012202c40038411000e02c40f393a100ca0054209922e8163001c65180d70206033c0ac80b1002a001c15b840f01f5040e048800681f700541d28fe481630a4c0249373068501962f7820500ca02c206bc0cf01ae0562078d3a10121037e00a8263206e09ec8e140dd83860e2a067c00725a602460958090800f03749d0805d002a033c7f28f7d1ee216441bc8159050a001c16893730021033e06f80cf25a60372067c0cf01ba4e8402e80a518f606340fe847f103632643f481bd04b2038414040df81ba4b4c18f93a102b20a14078946f06e1037600a8cb101ba05dc02e832302b20a1406f8f71219a445c02980f32aa2164c45a87dd09761e44485910e81bf32c406e817706460c7c0ac828501e20da4011805d002a08fc07d80df01de040c33282d5021a0ea4adc83fe821b005408395b9055603cc898410382b20054081810705260cdc91c80f322ad041e00a899501e6044a081c0151fd20ea435d86b9027503ee658831f004608fc06e832302ee056414280f1062e017400a82d305b203ec08380f31fd2040c7cf4107802a455c89881038d761ae45028627040503ee1b48159002a46c491c95b9140a28f44ca84d1037e0a54b0040df802a3d6c85e80f320f1037606e8cb106460c7c18b815900460a14078837106ce1c2c3af80df01f63dccad88c7f02b903ee00a80ef096e0d744ca40df9962056414280f1014a18dc00a83710e1610043af802301be03cc7b883ff1fd256c416c83a9009e3d6a06fc023002a43348ab82d905aa41e406f913081e7056414285ad1b4d0376658801506460c7c0ac828501e203741b840f1802a050c046804500ba43cc89f84a30e325542076c5110321039612d828103da1f9a06bcc7f02b50346905827722dd031e9018c9321ed02fe08684c081474b4c0ac40958636013a040c38f0102007429e815481030a6c969831b062204fc190828b2c9a008c19180950102028c03e8aff015f009c5a28c111675028e3768015172206840518b930cd602bc10381d10bde43cc16991f3147a462a057c1970cd6045c5b9944d2b9a2332051d3ad04d9020603f86ed0101025600a869281030e1404a407d820e009c03e88b3028211f49d680a480fb069c051807d26e6034203ed3a100fa009c04c877d25a6020204bc43307a220ec23884a513e607c204acb0925a62c1203ac31b0045009e072809701ae009c03a80af018e04b405f801506a21df42118095270e05fa05fc85701ca02fc09680c7a742031a05fc0bf029e025c03a80d7004e02bc07994ce81cb4b4c06340d7829e035c459813308f64eb408e40d7802a06d415c817e819b4e841a981b481870ae40da4075a6e6031a014c6a90d61008e06b8127004601d406b93a101861d5cba1802880eb033406b80ed029a4e8406180e50052087440e885d01f601d428e974f07225834a6a82090e6607cc07896510a1503ee40d88af1042205c3de87570a2605f4a0c9377035217ac19840e581ae4e84072841d1639039607d80d7019a0054076802901ca2bec29783b708fe115c589842308660d4458a40fb81ae107408140eda6e6035a066c023070a00a405280cd07220394081806503f6040c278802900ca035c0769373029903b6081838501ae4e8406194cf03ca20841048145102e01d40a5855b2dc1039620e80d6819b215c06b402981ca008e9d680230722215c0dc4023804603ec014816d275a060420e92d302ae54e40c94029804603ec9d0819d25a6))) (q (ReplayFast.packedGroup 6 0x75c08f8097034e03d43e687d524c21e44066811705b23fe485e82612101033691d801507da057c04b80f50f9a495c01181090c6e0334aa89156822b453caa88fde82131f3c92e87cd24ae498400a802305b2045408482611b7a55447f6412782b2020c00081dd02474e8417d411f86720b6a08ed14f091e3f7a08bc05124621eb4406915482230fb491d80f50f9e497416c8111198a045616c80cd022741e403690b6821341ac83f80e9021104463d6810d9ff211dc85e40d781ae095c6de95452041035e066954522ad020e03f8083063603460ac803326e60edc0ee408380fe034402482e3016a072c228823b0106035c14d82e505ce0c3c0e2873f069e30fa068c2e3002a0c6c0ac828505ce0b44172923b0e5a1f3492b80d1171a196caa8867c81a301fc17182e505ce0c6c0ac82d1002a48ec39687cd24ae0a14187831d063e0abc1db80d1008a02346e19551227104267c88f4f0c1e3e1a072c2c50089030614886dc80ff01fc14d80e502120302085d143026a4802060c0c1194654d437f40e580fe0394084c42100010396060807f05360c74187831f247e0abc21080d1834e048c0858bb117762f2c58383d7278e5822062d20524123f04074914680ff01fc65180d7002a030404681590622013c92280c501a2037c0fc867d0d5a16b443340d1808a54d48e291350d5a080203fcca301ca05641ca832101ae075c01180150182011410384c307fa52d404081cd018a01fc0b380df0ae219f203fc07f022a0342072c31102b1035e18d815881a3024c58340c181820ba408085b3002a0344922844103ae5a242d2857d038e0e3c25e81c91d860a3c2a88329052a18aa068c421060e0304174838f019e071c0ee93a106e208840d840c1871e030401082eb01a202c4af28d8481a310841c780cf01820bac01080e4818f411479d86fd2031030606b82e3071e00640de80c1015e108408940af87da02ba060c023002a0f8c084810d0222030437e80d100ea031a089c0a5019e0e3206bc11307da0e3c06b82e3002a0f8ca9a80972b7204841da4113871e033caa180d6821b04240608557082a0b6485240d785c60e3c08683ed0046042402180c102221bf406b80ff02b2059c14280d8821b0e3c067810c8223451c16c9070821b0b8c01180c10086042408882d9021a451a088c2e30046030408490710086043602981db050a071a084cf5505b23f0207dc2d5231503c616c870481db006c356919481cb0bec0ee40c3a32a40b432c912a816f4dcc07840af819e550a04fc09f040d02ae2928206815318dc0d3409f85a644a204cc323064200b204bc3a9017241444ca86ad020d01d635680f280bb1be401087010cf6168c257803f2ec604ec133826505220a4c328828d0c5619741de809e807f078c9774007a75a001a016c421083e0c041e881d8800f001c0678015005614ec1c78716805714ec0ae8001002a033c0cd802b08c202540e3923f0642081c18d843c805700040678693049a066c0158447005900ae2d1845d0516012433b82ac800f000405180bb0132057400380a50056017460880e518ca4fdc6534007800e025c0544007807e12040ae80070342033c04c93f702121d0433580748153319424080b6812f000405180bb013208540cd81ed0f6a03b49a640938642024c9698b090dca005405180ab0d262c8a049d2d306420c8c58480a300fa009c5a28b4301520c44590869101262c8c040872115fe30440da8097167502a603e8b450bde009c00a8b390d1e024c59180810152045c3908afe815300541aa8aff018602ba051c0a301f62fbc086814901522e7c088835506ae2d8c6038c1108fe30049fb8bfc8223044c07d8bef021a02045cf8149002a04445b18117813240fa089cb9f01f62fbc08680a9002a17bc3498c06822303ec5f7810d0102088c0c5853d03a50436969810d06422c3a086c111021a4b4c603410da7422e7c19193a1180a0054086831106360e3c5f58023013a0ac4b048379011a200c0b386ad2cdd044619186e525a60c4418d8a18821b05649698bec820b005425d810481f70e140ac40f9851a139a001c0cf000503d60af824481e30774067c00102b103367f48f5b05b23dc2059c0e1041d02c618382e32ac60dc40e382c3016603542e540ad850a00c201ac03501b102ae5a2802700fa0a840668b3a8127185c1bd87550d8e0b349594091842a084c013405988ee4512019c3b7000300040198059002a0adc2098996810f03c487140598066000402c841101f50166207800080670004651844700661144024829b08ea05749d08c47010d00ce6e7800080530054847905d04f63fc2006c01514ea4462000c29b001a02440c680ab000e000463b8475274210cc9b98289078d003604880ab014a1ca440d87e9001a00ac9d0815d18fe016409c400d814a001c0488729103622bc0c680ab050a0054006803300524534a9b8093197e3f72019c0a5001a18d400385bb0b7a0244055872910361fa411b882308fe0dd43ac86ab0d5a171c01986c10d8a1b0c05687cb10ea02c464a9365194d02c628885530aaa1cdc0fb829904b21af428b40ad947628ac4598a32801b02ac052800701221ca440d87e9046e207c4528285002a0df407a86130cce19a404987cd24ae1844006825522a5024e00386690cd6024405287291036) (q (ReplayFast.packedGroup 6 0x1c0928092800f333413680070dda009a00cc0530b22008c006819901ca287a00bc023001a105450f4003800600f400b80450046003400c804f14e5006600a88b5247e013c01b8023001a02ac0108047143d005e01e80150006008c0778017004a007c01482170061005e01e80ef00060044011800d0032368401f9535294e209c41892570f26005c011800d01de57d40ac8285002a014c26582510b6a058417c90bd06520d145dc8336807f008c00680af1b41006601e8159050a000c0778023007e012400c95348093008c001803d01de0564142803f001a28a400c86fc807f010c00683ed081a033c0268a28807b000c651803d003254d47de8015194654d406382571f7d00f6001803f00320054651803d03d6031c23b9206807f000c00c803e808f0564142842f01e6077c06c403f800600546b388b5048a1f5441783f3002a000c65186fd00b2031a01ec015116a00f44cb9535240100f66b38015007a03fc1f98831085e1f5c8a69521203500f6a9a86fd228500ce017810a80630034034400f80660562001c00f088e056423a83b70005003e008800f09760054011800d143e2934022841500421bf40ac8285024a00c2010c00d013d003e00884bb00420054011800d001e009400f8029007a548479882d31e6d00f62c883ac80530034af9401f801a57bc7a6400f804200442d18023001a007c014800f02b208fc01e86a70cf61aec083810306d100f638781230601003e00a8023001e003408682d3206611dc8d8400f802a008c00680e9001e0a1c5764029802a008c00680290e4e0b4c043401f803e004400a831525de12d49b3837102b201741b3401f803e0042014c023001a57d437e95f6804b00340b8402180220fb400fc0cf03ba12ec091401ba7420dc200bd07705a644ba008c01500460034008838f008a1e7404684a1009e351439d8dc30036196400b86ad0962337c8e2401b801a07e413d80fa802f370c01b808d02be003407a865909fa1f3435684ef10a6006ca5291de8023004400b804f002a057c011800d01e2010c7b18f7300a20cbc49d82d5073241b200bc011002e006621080ce802f00540088d6701ea1f544178017194654d4011800d018a0b5407680c2802f00540af8023001a384cb5688c5081a335c6c540118046004400b804f0031005e00a815f001a03c40778f631ee601444078db905aa1ab4079906c8023008c00a815f001a004404780450942351420a86fd00ea07e2008c00d0022005c02584b701a2005409e837101fa015499095ae802f05640258015001a05d4097837106ce251c36b976303fe29bc01f4011804600340788f631ee6014416a906d005236e437e400d803e0034008809500fe020c0118321002e234496980e5013205fa00fc38f0023007c03f800d002212d404185a30cae114c02484bb00420c5c18a80e727420c3410684470396016c04d820a804301fc00880830976003425a80492d6e0094030832902b202d41db80332686077200fc07f0022168c32b800d0106008411480b10d761ae40ac8a0500ee080a008c01100fe0034041801902020dbc00e80cb088e114425382411b9e5dcc087807a8033008c4688045011a081c0728dc3006e0b648a0802f01b10046006815900fe1144041801908a60124027801101623b7405f874e802301fc00684510106013c6ea400d8022020c03f800d002f00542d183230622039ca5a84b50b290046008800d0106008c03f801506220c84045804b0202505409e84b70bc100461c7800d803e0234006807f0b46007c0418015007a005c70286bb0d720c5cb5b80eb004a00442339642802301fc25a84bb03aa00440728088802f00f400f807f001a12ec04184b503aa005425793a10cf64f4c04b8307062a36d41b280c9002e056402380c12c85025e006867b007a01fc00f8083096a12ecb5b832901d605846e78097015a056204bc1d50e1a022691d955f0faa1ea40748207023244ec0d19016807b003403f801f096a005425d80da803f020c006807f04520c5c50284d10c4e0562006c00d00fe020c04b804b020202e418a813d0336007c046801503f2022402294db01d21f54810879b2a49007e03f8083001a025c2588101009612dc05c8315027a357c18b82f9020a005400f8045011a33ec11281510142038c0ac9643052600f2050c7cd24ae551489c91370c8e028205cc07f012e12dc00a815f2492007c0fc80b91fce48c482b915500a60c1205cc01503f2022402280e92281022600a9053023a48ca00fc01502be011404680890a6219f400f80748113011401b808d0c86005407a808901431f3c92e87d3113e01b42e4913f0dd644ea04bc0150046081c05088d1008a023457582d91b8609ec37e914081170284022808d050e2baa006c015010601fc0ac800d0096040425b808b01aa1d3c39b92f91dba186c1b4812f03761b64194400d82b20a1400a815f0106008c09383ed019a0be404b87ad01720b64006923102d6455205ccff920ee0a8c31281b2812f020c0ac8285024e033418382f9002a025c06b81110171035e1f6923b002a008c07a87cd24ae035a04bc08302b20a1409380cd060e0fb400a815f0046042404b8111824256c414881b70981042616c923b002a03d43e6925702121ab408841099eae554483940cd87da48ec00a815f0046) (ReplayFast.packedGroup 6 0x15000600041c78dce80074eb4000838f000a000c9d0829b0642077429f814327424b7c02f87170da6266c04e964325f600743408275172e0ccc07c4005800614ec000838f0006050c0038005275a017c38b829b03ba0274015826c8007000c00093ad000a0e3c8798063014a17bc0ee400786420002002d2d3000300049d680b68003001c6e78007001222d400082d10006098c02280390009002600181c0800f4eb4067800105a2006c0ee400580060234131804507324312000c0230636008c00082f305de000c1298003011a098c0228d7f21ea00e41f840018046000c0ac93ad0002069c29393ad0012000c0ac8285063a001400583ed000e0034864910d1ed600d4831400d863e0c74016800b80fa009c0008481160d001e00193a108424dcc1d582dd0772111c131808500ad00160018285063a0c7c91d8005219244347b580d907da00040f04005863a01f4013800705c60bc400280030165001e0018dc3000e4312004c0030a6a103c05286370dc6083a003c00304c651dc022400580063ccc0018feb2022400c80692812011000e00182d12aaa005400280071f7e00dc001831b05a222d490391450012091a003c00500060b4400382ef002a108465180a70149001e00182d12aaa001c001800b05e20112005c00d000a001c7ca800b00060b4402196ef0fa6227c3e6859704663f0432488dd1f76112c7db839f0ba21f2c7de85ad1ef1001e00388e70005001e003800305a200142cb800d001e059c00883ef232900460018007001e0b4400280432dde1f543c8872500d6014c0018005228e0bc489a400f80060b4400280432dde1f3492b831b0065001e0028003214e0b4402196ef0f9a495c18d800720e1002e00580450022000c00582d1000a010cb7787d5105e165c0079495040d003e008800b000a003c046816700060b4420a82492269003e00182d1000a010cb7787d5105e003a008c01100260044001800b05a2001402196ef0faa20bc1f9808c80230044005804480230014008828724010046002800305a2010cb7787cd24ae0c6c82280072031003e00790a68017004400182f1000a0b4400594ef0ed22462005c00305a2010cb7787d3113e00340058fbd1eaa0d047ca400b80060b4402196ef0f9e49740068017003209ec00581312329002e00182d100865bbc3e9889f00150066822904700da406200bd0a700a201b4838401180060bc400280150022480485a9231132e57aa008c00500223ee4009c7691e81004600182d1000a010cb7787d5105e1f3492b831b07e600ca007c043044e0ec41438ff48017105401b800305a2002c0698050800b00140228005011a003c00182d12c3a1f3c92e8005002a0044179801280230054002800305a258743ea8791001e081c89f806f23c9003e001831b001e0b44b0e87cf24ba0042009d13f23e601b48f2400580060c6c00a800d05de0bc4002845102b20a1400980171eb23e747f28fe700ce3f8200bc0171fd23d6c00f8fdc802f000c16880171efe01447ef80410c6e103c5424017802e006400fc40f06c500660068f9b00ce3f6200bc00305a200347a88f4d1eae19242d686370d5a3592009c00305a2003401b872d0faa1f4c3d48791113e004c00f8019002d007e8aa923100a2014c20885b4803300dc00182d10032007c208800a803f00348d3806724510066006908d023642ea009c00305a200dc39687d50f221f3492b815f2aa200648a6801300d641e200cc7cd24ae00dc00182d10032014408a8415001500663e692572aa2007c03580192291007e83a80198dd602f2002c01500060bc417782d124761cb43e9889f000a00640068fe91fca3d6c7cf8dfb1fb90066002800305e20b4400a82ef24761cb400c8f591e8a3f6c7f3803b0c1e3f842548fd48033001400182f105a20054177923b0e5a1f4c44f801904f602a200cc00d1e923cc479b8dfb1e8100263e69257000d001600182f105a20054177923b0e5a1f543d4800d000a002400bd22f2362237c85e4009800a000c17882d1002a0bbc91d872d0f9e49743ea87910f9a495c18d80090027455c028806f24650026089806b000e4532002c00305e20b4400a82ef24761cb43e69257063600140ac80cf04f60a141f680090546002c4cb4009aaa2406c81083631fd9001600182f105a20054177923b0e5a1f3c92e87d50f36057c0088009000a413c0988ff8801300348d380092065001600182f105a20054177923b0e5a1f543cd815f063a0a1c93f80e10c9e4a84a928005004e01cc04880132446110c37040138fa6227c3e687f90c92212c72681450c960b5a008c00305a218dcaa085632a3d001e017955080070044001829b071e0e540228007011a005445a803701460034119923f002e013c00c80df0cfa14c4b21839b00a6096400f824b0746541ca53861702d2059405d8831031e05e407b888f00e2004a00fc00d00c9006645a8023003254d489a4019806e09143e6925724c2003466f954523060acc15882b5206e470c03c92fd237217d48ae4017802a008c00680ab0042014c66f8017010252bc00c4017804600340558015024a0e8a003c023001a12ec526832106460054011800d0042001c25a8081119252bc00b8019840e0b4c4694017801a0bb450f4007802e0c8419180150046003400c80dd143e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37688 : (runProg 6 (evenMask 217) (s37688,get4 s37688 0) p37688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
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
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h48 h68 h84 h86 h88 h92 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z6902 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4494,(R (R Z7760 u108 108) u116 116),(R u79 Z749 79)⟩,⟨Z1828,(R Z5499 u48 48),Z1828,Z1828⟩,⟨(R u102 Z2782 102),(R Z6244 u83 83),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R Z7079 u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4726,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u40 Z2049 40),Z5727,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3008 106),(R Z6518 u30 30),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,(R (R Z7262 u82 82) u116 116),(R u65 Z440 65)⟩,⟨(R Z1363 u28 28),Z4918,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R Z5956 u68 68),Z2318,Z2318⟩,⟨Z3216,(R (R Z6678 u108 108) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z632 15),(R Z4270 u86 86),Z7488,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5155,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R Z6782 u30 30) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6931 u83 83),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4542,(R Z7815 u116 116),(R u79 Z786 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5546,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R (R Z6284 u83 83) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3827,(R Z7126 u30 30),(R Z271 u38 38)⟩,⟨(R u88 Z1216 88),Z4757,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2115 106),Z5776,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z6551 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4060 u86 86),(R (R Z7302 u83 83) u108 108),(R Z485 u42 42)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z4987 u48 48),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2378,(R Z5995 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z6702 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,Z4318,Z7611,Z686⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6132,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R Z6817 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z6991 u30 30),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4578,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,(R Z5581 u48 48),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),Z6336,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7172,(R u15 Z315 15)⟩,⟨Z1268,Z4823,Z1268,Z1268⟩,⟨(R (R u106 Z2185 106) u108 108),Z5826,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3125 63),(R Z6584 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4118,(R (R Z7352 u30 30) u83 83),(R u15 Z513 15)⟩,⟨Z1482,(R Z5051 u48 48),Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z6028 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z712,Z4378,(R (R Z7694 u30 30) u116 116),Z712⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5371 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2668,Z6167,Z2668,Z2668⟩,⟨Z3460,(R Z6847 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3724,(R Z7043 u82 82),Z146⟩,⟨Z1046,(R Z4678 u48 48),Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5649 u48 48),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6432 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3886,(R Z7221 u82 82),(R u40 Z366 40)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4879 u48 48),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2236 u108 108),(R Z5858 u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,Z4172,(R (R Z7439 u30 30) u108 108),Z565⟩,⟨Z1539,(R Z5087 u86 86),Z1539,Z1539⟩,⟨(R u49 Z2511 49),Z6070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R (R Z7723 u30 30) u108 108),(R u15 Z730 15)⟩,⟨Z1811,(R Z5415 u86 86),Z1811,Z1811⟩,⟨(R u113 Z2739 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R (R Z6878 u68 68) u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R (R Z6912 u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4506,(R Z7767 u116 116),(R u79 Z753 79)⟩,⟨Z1832,Z5509,Z1832,Z1832⟩,⟨(R u102 Z2793 102),(R Z6256 u83 83),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7097,(R u65 Z227 65)⟩,⟨Z1142,Z4737,Z1142,Z1142⟩,⟨Z2083,(R Z5743 u48 48),Z2083,Z2083⟩,⟨Z3018,(R Z6526 u30 30),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4012,(R (R Z7280 u82 82) u116 116),(R u65 Z449 65)⟩,⟨(R u92 Z1371 92),(R (R Z4948 u48 48) u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2343,(R (R Z5964 u68 68) u82 82),Z2343,Z2343⟩,⟨Z3221,(R Z6683 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),(R Z4276 u86 86),(R (R Z7585 u30 30) u116 116),(R u79 Z646 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5168 u48 48),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2541,(R Z6102 u82 82),Z2541,Z2541⟩,⟨Z3351,(R (R Z6788 u68 68) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z6945,(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4552,(R (R Z7843 u108 108) u116 116),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),Z5560,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6291 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3831,Z7135,(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4785 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2167 106),Z5780,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3073,(R Z6558 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z492 106),Z4074,(R (R Z7321 u30 30) u83 83),(R u106 Z492 106)⟩,⟨(R u92 Z1443 92),Z5015,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u102 Z2382 102),(R (R Z6010 u68 68) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3240 63),(R Z6707 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4329,(R Z7625 u108 108),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5336 u48 48) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6148,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R (R Z6833 u30 30) u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R Z7013 u116 116),(R u65 Z68 65)⟩,⟨Z889,Z4584,Z889,Z889⟩,⟨(R u102 Z1958 102),Z5585,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2921 49),Z6344,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R (R (R Z7183 u82 82) u83 83) u108 108),(R u79 Z328 79)⟩,⟨Z1283,(R Z4834 u48 48),Z1283,Z1283⟩,⟨Z2189,Z5830,Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z6608,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4127 u86 86),(R (R Z7388 u83 83) u108 108),(R u15 Z524 15)⟩,⟨Z1494,Z5055,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6730 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,Z4402,(R Z7699 u30 30),Z716⟩,⟨Z1785,(R Z5379 u86 86),Z1785,Z1785⟩,⟨(R Z2672 u20 20),(R Z6174 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,(R (R Z6853 u68 68) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3729,(R Z7052 u82 82),(R Z164 u20 20)⟩,⟨Z1065,(R Z4696 u48 48),Z1065,Z1065⟩,⟨Z1990,Z5671,Z1990,Z1990⟩,⟨Z2976,Z6444,Z2976,Z2976⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3955,(R (R Z7238 u30 30) u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1320,(R Z4894 u48 48),Z1320,Z1320⟩,⟨Z2241,(R Z5865 u48 48),Z2241,Z2241⟩,⟨Z3191,Z6659,Z3191,Z3191⟩⟩,⟨⟨Z583,Z4182,(R Z7443 u30 30),Z583⟩,⟨(R Z1548 u86 86),Z5107,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4454 u48 48),(R (R Z7727 u30 30) u116 116),(R u15 Z735 15)⟩,⟨Z1815,Z5429,Z1815,Z1815⟩,⟨Z2750,(R Z6220 u82 82),Z2750,Z2750⟩,⟨Z3528,(R Z6883 u68 68),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R Z6916 u82 82),(R u1 Z13 1)⟩,⟨Z758,Z4522,(R Z7787 u108 108),Z758⟩,⟨(R u40 Z1836 40),Z5530,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2808 63),(R Z6270 u83 83),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,Z7106,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4745,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),Z5762,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6532 u30 30),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4036 u48 48),(R (R Z7286 u82 82) u108 108),Z459⟩,⟨(R u92 (R u84 Z1425 84) 92),Z4969,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2348,(R Z5972 u68 68),Z2348,Z2348⟩,⟨Z3225,(R Z6688 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4298 u48 48) u86 86),Z7591,(R u79 Z657 79)⟩,⟨(R u88 Z1646 88),(R Z5188 u48 48),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2545 49),Z6110,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z6792 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z6966 u108 108),Z35⟩,⟨Z811,Z4570,(R (R Z7847 u108 108) u116 116),Z811⟩,⟨Z1897,Z5565,Z1897,Z1897⟩,⟨Z2859,(R Z6307 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z288 102),Z3848,(R Z7158 u108 108),(R u102 Z288 102)⟩,⟨Z1236,(R Z4796 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2171 106),(R Z5784 u48 48),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3094 u28 28),Z6563,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u106 Z500 106),Z4100,(R Z7330 u83 83),(R u106 Z500 106)⟩,⟨Z1467,Z5020,Z1467,Z1467⟩,⟨(R u106 Z2386 106),(R Z6016 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3247 63),(R Z6713 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,Z4350,(R Z7630 u116 116),Z703⟩,⟨(R Z1735 u38 38),(R Z5342 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2609 49),Z6156,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R (R Z6837 u30 30) u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R Z7029 u108 108),(R u1 Z89 1)⟩,⟨(R Z938 u20 20),(R Z4634 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1968 102),(R Z5604 u48 48),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),(R Z6407 u30 30),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R (R Z7191 u30 30) u82 82),(R u79 Z340 79)⟩,⟨Z1288,Z4860,Z1288,Z1288⟩,⟨Z2198,(R Z5834 u48 48),Z2198,Z2198⟩,⟨(R u127 Z3151 127),Z6615,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R Z7393 u83 83),(R u79 Z544 79)⟩,⟨Z1499,(R Z5077 u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6042,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z6735 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z720,Z4410,(R Z7703 u30 30),Z720⟩,⟨Z1796,(R Z5394 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R (R Z6190 u30 30) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R (R Z6860 u68 68) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R Z7058 u83 83),Z194⟩,⟨(R Z1074 u86 86),Z4708,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z5709,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6494 u30 30),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3974,(R (R (R Z7245 u30 30) u82 82) u116 116),(R u1 Z414 1)⟩,⟨(R u92 Z1327 92),(R Z4900 u48 48),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2262,(R Z5871 u48 48),Z2262,Z2262⟩,⟨(R Z3201 u30 30),(R Z6664 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4254 u86 86),(R Z7465 u116 116),(R Z591 u28 28)⟩,⟨(R Z1552 u86 86),Z5113,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2528 113),Z6086,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,(R (R Z6762 u68 68) u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z741 15),Z4468,(R (R Z7731 u30 30) u116 116),(R u15 Z741 15)⟩,⟨Z1820,Z5465,Z1820,Z1820⟩,⟨Z2771,(R Z6226 u82 82),Z2771,Z2771⟩,⟨Z3539,Z6888,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z6922 u83 83),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4536,(R Z7795 u116 116),(R u15 Z763 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5539,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2820 63),(R (R Z6276 u83 83) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3813,(R Z7122 u30 30),Z261⟩,⟨(R Z1181 u83 83),Z4749,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2109,Z5766,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4046,(R (R Z7291 u82 82) u116 116),(R Z481 u42 42)⟩,⟨(R u92 Z1430 92),Z4976,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R Z5988 u30 30) u68 68),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3229,Z6695,Z3229,Z3229⟩⟩,⟨⟨Z669,(R Z4307 u86 86),Z7599,Z669⟩,⟨Z1659,(R Z5315 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R Z6126 u30 30),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R Z6812 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R (R Z6987 u30 30) u108 108),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4574 u48 48),(R Z7852 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z5576,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u40 Z2876 40),Z6312,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7166 u108 108),(R u15 Z305 15)⟩,⟨Z1242,Z4816,Z1242,Z1242⟩,⟨(R u106 Z2181 106),Z5788,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u92 Z3101 92),Z6568,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4108 u48 48),(R (R (R Z7348 u30 30) u83 83) u108 108),(R u106 Z504 106)⟩,⟨Z1478,(R Z5043 u48 48),Z1478,Z1478⟩,⟨Z2390,(R Z6022 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R (R Z6720 u30 30) u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,Z4362,(R Z7689 u30 30),Z708⟩,⟨(R u102 Z1750 102),(R Z5361 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6162,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3454,(R (R Z6843 u68 68) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,Z7036,(R u1 Z104 1)⟩,⟨Z1023,Z4644,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5628 u48 48),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R Z7201 u82 82),(R u79 Z346 79)⟩,⟨Z1308,Z4865,Z1308,Z1308⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z6620 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4152,(R Z7412 u30 30),(R u79 Z555 79)⟩,⟨Z1532,(R Z5083 u86 86),Z1532,Z1532⟩,⟨(R Z2504 u104 104),(R Z6058 u30 30),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R (R Z7709 u30 30) u116 116),(R u15 Z726 15)⟩,⟨Z1800,(R Z5409 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2731 113),(R Z6196 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R (R Z6874 u68 68) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R Z7066 u83 83),(R u1 Z201 1)⟩,⟨Z1086,(R Z4716 u48 48),Z1086,Z1086⟩,⟨Z2029,Z5714,Z2029,Z2029⟩,⟨(R u106 Z3001 106),(R Z6512 u30 30),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3990,(R (R Z7254 u82 82) u116 116),(R u1 Z424 1)⟩,⟨Z1341,(R Z4905 u86 86),Z1341,Z1341⟩,⟨Z2295,(R Z5935 u108 108),Z2295,Z2295⟩,⟨Z3210,Z6672,Z3210,Z3210⟩⟩,⟨⟨Z618,(R Z4262 u86 86),(R Z7482 u108 108),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5149,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6091 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z6769 u68 68) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4476,(R Z7743 u108 108),(R u79 Z745 79)⟩,⟨(R u40 Z1824 40),Z5471,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2777 u38 38),(R Z6232 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R Z6898 u116 116),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z6904 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4498 u48 48),(R Z7761 u108 108),(R u79 Z750 79)⟩,⟨(R u40 Z1829 40),(R Z5503 u48 48),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u102 Z2787 102),(R (R Z6250 u30 30) u83 83),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7080,(R u65 Z221 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4730,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R Z5728 u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨(R u106 Z3010 106),(R Z6520 u30 30),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,(R (R Z7267 u82 82) u108 108),(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),(R Z4940 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,(R Z5958 u68 68),Z2319,Z2319⟩,⟨Z3218,(R (R Z6679 u108 108) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z634 15),(R Z4271 u86 86),(R Z7578 u30 30),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5156,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6783 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z6935 u30 30),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4544,(R Z7816 u116 116),(R u79 Z787 79)⟩,⟨Z1871,(R Z5547 u48 48),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6286 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R Z7127 u30 30),(R Z272 u38 38)⟩,⟨(R u88 Z1218 88),Z4758,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),Z5777,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z6552 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4062,(R (R Z7304 u83 83) u116 116),Z486⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4998 u48 48),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5998 u68 68),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3237 63),(R Z6703 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4322,(R Z7620 u116 116),Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R Z6829 u30 30) u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z6996 u108 108),(R u1 Z44 1)⟩,⟨(R Z886 u20 20),Z4579,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1955 102),(R Z5582 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,(R Z6338 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),Z3866,(R (R Z7173 u82 82) u83 83),(R u15 Z317 15)⟩,⟨Z1273,Z4824,Z1273,Z1273⟩,⟨(R (R u106 Z2186 106) u108 108),Z5827,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3126 63),(R Z6592 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4120,(R (R Z7357 u83 83) u108 108),(R u15 Z517 15)⟩,⟨Z1490,(R Z5052 u48 48),Z1490,Z1490⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z6727 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z713,Z4384,(R Z7695 u30 30),Z713⟩,⟨Z1765,(R Z5374 u86 86),Z1765,Z1765⟩,⟨(R Z2669 u20 20),Z6168,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,(R Z6848 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z152,Z3725,(R (R Z7048 u82 82) u108 108),Z152⟩,⟨Z1048,(R Z4680 u48 48),Z1048,Z1048⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨Z2961,Z6436,Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z3903,(R (R Z7222 u82 82) u108 108),(R Z374 u24 24)⟩,⟨(R u92 Z1315 92),Z4881,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2237 u108 108),(R Z5859 u48 48),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z6654 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z567,(R Z4174 u48 48),(R Z7440 u30 30),Z567⟩,⟨Z1542,(R Z5098 u48 48),Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6071,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4448,(R (R (R Z7724 u30 30) u108 108) u116 116),(R u15 Z731 15)⟩,⟨Z1812,(R Z5416 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2743 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z6879 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z6913 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4508,Z7768,(R u79 Z754 79)⟩,⟨Z1833,(R Z5517 u48 48),Z1833,Z1833⟩,⟨(R u102 Z2796 102),(R Z6260 u83 83),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7102 u108 108),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z4740,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,(R Z5747 u48 48),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R Z6528 u30 30),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R (R Z7283 u82 82) u108 108),(R u65 Z450 65)⟩,⟨(R u92 Z1377 92),(R Z4949 u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2344,(R (R Z5966 u68 68) u83 83),Z2344,Z2344⟩,⟨Z3222,(R Z6684 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z4282 u86 86),(R Z7586 u30 30),(R u79 Z647 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5179 u48 48),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2542 49),(R Z6104 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z6789 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z6960 u30 30),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z4559,(R Z7844 u108 108),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5561,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6292 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3832,Z7136,(R u102 Z282 102)⟩,⟨(R u88 Z1228 88),(R Z4789 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2168 106),Z5781,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3079,(R Z6559 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z495 106),Z4080,(R Z7322 u83 83),(R u106 Z495 106)⟩,⟨Z1447,Z5016,Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R (R Z6011 u68 68) u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),(R Z6708 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4331,(R Z7626 u108 108),(R Z696 u30 30)⟩,⟨Z1712,(R Z5337 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6150 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R (R Z6834 u30 30) u68 68) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R Z7024 u116 116),(R u65 Z70 65)⟩,⟨Z934,Z4586,Z934,Z934⟩,⟨(R u102 Z1959 102),Z5586,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),Z6346,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u79 Z331 79)⟩,⟨Z1285,Z4847,Z1285,Z1285⟩,⟨Z2191,Z5831,Z2191,Z2191⟩,⟨(R u63 Z3137 63),(R Z6610 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R (R (R Z7389 u83 83) u108 108) u116 116),(R u15 Z531 15)⟩,⟨Z1495,Z5056,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6038 u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,Z4404,(R (R Z7700 u30 30) u108 108),Z717⟩,⟨Z1786,(R Z5380 u86 86),Z1786,Z1786⟩,⟨(R Z2673 u20 20),(R Z6176 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z6854 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3733,(R Z7053 u83 83),(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),Z4698,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2003,(R Z5694 u48 48),Z2003,Z2003⟩,⟨Z2978,Z6446,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z3958 u48 48),(R (R Z7239 u30 30) u82 82),Z406⟩,⟨Z1321,Z4896,Z1321,Z1321⟩,⟨Z2250,Z5866,Z2250,Z2250⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨(R Z588 u28 28),Z4184,(R Z7448 u108 108),(R Z588 u28 28)⟩,⟨Z1549,Z5109,Z1549,Z1549⟩,⟨(R u113 Z2525 113),(R Z6082 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4456 u48 48),(R Z7728 u30 30),(R u15 Z737 15)⟩,⟨Z1817,(R Z5439 u48 48),Z1817,Z1817⟩,⟨Z2753,(R (R Z6222 u82 82) u116 116),Z2753,Z2753⟩,⟨Z3531,(R Z6884 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6917 u83 83),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4524,(R (R Z7788 u108 108) u116 116),(R u15 Z759 15)⟩,⟨(R u40 Z1837 40),Z5534,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2811 63),(R Z6272 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3800,(R Z7118 u30 30),Z244⟩,⟨(R u88 Z1159 88),Z4746,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),Z5763,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z462,Z4038,(R (R Z7287 u82 82) u116 116),Z462⟩,⟨(R u92 Z1427 92),Z4971,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2358,(R Z5978 u68 68),Z2358,Z2358⟩,⟨Z3226,(R Z6690 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4300 u48 48) u86 86),(R Z7592 u108 108),(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R Z5189 u48 48),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2546 49),Z6112,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z6807 u30 30) u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z6968 u116 116),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4571,(R Z7848 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z5572,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,(R Z6308 u30 30),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R Z7163 u108 108),(R u102 Z291 102)⟩,⟨Z1238,Z4803,Z1238,Z1238⟩,⟨(R u106 Z2172 106),(R Z5785 u48 48),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3095 u28 28),Z6564,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u106 Z501 106),Z4102,(R Z7331 u83 83),(R u106 Z501 106)⟩,⟨(R Z1469 u30 30),(R Z5032 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2387 106),(R (R Z6018 u68 68) u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3248 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z4354 u48 48),(R Z7631 u116 116),Z704⟩,⟨(R Z1736 u42 42),(R (R Z5348 u48 48) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),(R Z6158 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,(R (R Z6838 u30 30) u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7030 u108 108),(R u1 Z91 1)⟩,⟨(R Z939 u20 20),(R Z4636 u48 48),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1969 102),Z5611,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2943 113),(R Z6408 u30 30),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R (R Z7197 u82 82) u108 108),(R u79 Z341 79)⟩,⟨Z1296,Z4862,Z1296,Z1296⟩,⟨Z2203,Z5835,Z2203,Z2203⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4146,(R (R Z7395 u83 83) u116 116),(R u79 Z545 79)⟩,⟨Z1527,(R Z5078 u86 86),Z1527,Z1527⟩,⟨(R (R Z2501 u104 104) u108 108),Z6043,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z6737 u30 30) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,Z4418,(R Z7706 u30 30),Z721⟩,⟨Z1797,(R (R Z5404 u48 48) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R (R Z6192 u30 30) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,(R (R Z6869 u68 68) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3741,(R (R Z7063 u83 83) u108 108),(R u1 Z195 1)⟩,⟨Z1075,(R Z4710 u48 48),Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z5711,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R Z6495 u30 30),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R (R Z7246 u30 30) u82 82),(R u1 Z415 1)⟩,⟨(R u92 Z1330 92),Z4901,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5872,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3202 u30 30),Z6667,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4255 u86 86),(R Z7479 u108 108),(R u92 Z594 92)⟩,⟨Z1553,(R Z5123 u48 48),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6087,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z6763 u68 68) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4470,(R Z7732 u30 30),(R u79 Z742 79)⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨(R Z2774 u38 38),(R Z6228 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3540,(R Z6890 u30 30),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z6927 u83 83) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4538 u48 48),(R (R Z7809 u108 108) u116 116),(R u15 Z764 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5540,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2821 63),(R Z6278 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z268,Z3814,(R (R Z7123 u30 30) u108 108),Z268⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4750,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2110 106),Z5767,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z6546,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4052,(R Z7292 u82 82),(R Z482 u42 42)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z4977,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u106 Z2375 106),(R Z5990 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3232 63),Z6696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R Z4308 u86 86),(R Z7600 u108 108),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6128 u30 30),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R (R Z6813 u68 68) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z6988 u30 30),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4575 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),(R Z5577 u48 48),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),(R Z6330 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z7167 u116 116),(R u15 Z308 15)⟩,⟨Z1247,Z4820,Z1247,Z1247⟩,⟨(R u106 Z2182 106),Z5823,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u92 Z3110 92),Z6572,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u106 Z505 106),Z4110,(R (R Z7349 u30 30) u83 83),(R u106 Z505 106)⟩,⟨Z1479,(R Z5047 u48 48),Z1479,Z1479⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6024 u68 68),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3252 127),(R Z6721 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,Z4364,(R Z7691 u30 30),Z709⟩,⟨(R u102 Z1751 102),(R Z5363 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2652,Z6163,Z2652,Z2652⟩,⟨Z3455,(R Z6844 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R Z7038 u82 82),(R u65 Z127 65)⟩,⟨Z1025,Z4646,Z1025,Z1025⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5639 u48 48),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2953 113),Z6420,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3883,(R (R Z7216 u30 30) u82 82),Z349⟩,⟨(R (R Z1309 u28 28) u30 30),Z4866,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2214,Z5855,Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z6623,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,Z7422,(R u79 Z556 79)⟩,⟨Z1533,(R (R Z5084 u48 48) u86 86),Z1533,Z1533⟩,⟨(R (R Z2505 u104 104) u108 108),Z6062,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),(R Z6746 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4426,(R Z7710 u30 30),(R u15 Z727 15)⟩,⟨Z1808,(R (R Z5412 u48 48) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z6204 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3500,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3747,(R Z7067 u83 83),(R u1 Z206 1)⟩,⟨Z1095,(R Z4718 u48 48),Z1095,Z1095⟩,⟨(R u40 Z2036 40),Z5715,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z3003 106),(R (R Z6514 u30 30) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3994,(R Z7255 u82 82),(R u1 Z426 1)⟩,⟨Z1355,Z4907,Z1355,Z1355⟩,⟨Z2300,(R Z5942 u116 116),Z2300,Z2300⟩,⟨Z3212,(R Z6674 u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z621 15),(R Z4263 u86 86),(R Z7483 u116 116),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5152,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6092 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R (R Z6774 u68 68) u83 83) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R Z7745 u116 116),(R u79 Z746 79)⟩,⟨(R u40 Z1825 40),Z5472,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2778 u38 38),(R Z6234 u83 83),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3563,Z6899,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z6906 u30 30) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4500 u48 48),(R Z7762 u108 108),(R u79 Z751 79)⟩,⟨(R u40 Z1830 40),(R Z5504 u48 48),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2790,(R (R Z6252 u30 30) u83 83),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3773,Z7081,(R u65 Z225 65)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z5738,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u106 Z3011 106),(R (R Z6522 u30 30) u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4009,(R (R Z7269 u82 82) u116 116),(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),(R Z4941 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2340,(R Z5960 u68 68),Z2340,Z2340⟩,⟨Z3219,(R (R Z6680 u108 108) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z643,(R Z4272 u86 86),(R (R Z7583 u30 30) u108 108),Z643⟩,⟨Z1606,Z5166,Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6099,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z6784 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z6941 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4548,(R Z7835 u108 108),(R u79 Z788 79)⟩,⟨Z1885,Z5549,Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z6288 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3829,(R Z7132 u108 108),(R Z273 u38 38)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4764 u48 48),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z5778,Z2121,Z2121⟩,⟨Z3068,Z6555,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z489 106),Z4066,(R Z7305 u83 83),(R u106 Z489 106)⟩,⟨(R u92 Z1439 92),(R Z5008 u48 48),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u106 Z2380 106),(R Z6000 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3238 63),(R Z6704 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4326,Z7622,(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6139,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3413,(R (R Z6830 u30 30) u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R Z6998 u116 116),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4580,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1956 102),(R Z5583 u48 48),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2917 49),(R Z6340 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R (R (R Z7177 u30 30) u82 82) u83 83),(R u15 Z318 15)⟩,⟨Z1274,Z4825,Z1274,Z1274⟩,⟨(R u106 Z2187 106),(R Z5828 u48 48),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3127 63),Z6596,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4125 u86 86),(R Z7360 u83 83),(R u15 Z518 15)⟩,⟨Z1491,(R Z5053 u48 48),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,Z4390,(R Z7696 u30 30),Z714⟩,⟨Z1770,(R Z5377 u86 86),Z1770,Z1770⟩,⟨(R Z2670 u20 20),(R (R Z6170 u82 82) u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3463,(R (R Z6851 u68 68) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3726,(R (R Z7050 u82 82) u116 116),Z159⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨(R u40 Z1978 40),(R Z5668 u48 48),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2965,(R Z6440 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),(R Z3911 u86 86),(R (R Z7224 u82 82) u116 116),(R u88 Z382 88)⟩,⟨(R u92 Z1317 92),Z4882,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2238 u108 108),(R Z5863 u48 48),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z6655 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z574,(R Z4176 u48 48),(R (R Z7441 u30 30) u116 116),Z574⟩,⟨Z1545,Z5104,Z1545,Z1545⟩,⟨(R u49 Z2515 49),Z6072,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4450,(R (R Z7725 u30 30) u108 108),(R u15 Z732 15)⟩,⟨Z1813,Z5421,Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R Z6881 u68 68) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R (R Z6914 u82 82) u116 116),(R u1 Z11 1)⟩,⟨(R u79 Z755 79),Z4510,(R Z7771 u108 108),(R u79 Z755 79)⟩,⟨Z1834,Z5518,Z1834,Z1834⟩,⟨(R Z2801 u86 86),(R Z6262 u83 83),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R Z7104 u116 116),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4741,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,(R Z5748 u48 48),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R Z6530 u30 30),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4030,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u65 Z452 65)⟩,⟨(R Z1393 u83 83),(R Z4950 u86 86),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2345,(R (R Z5968 u68 68) u83 83),Z2345,Z2345⟩,⟨Z3223,(R Z6686 u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),(R Z4290 u86 86),(R Z7587 u30 30),(R u79 Z648 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5183 u48 48),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),(R Z6106 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R (R Z6790 u68 68) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z6961,(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4560,(R Z7845 u108 108),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R Z5562 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6298,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3837,(R Z7147 u108 108),Z284⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4791 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2169 106),Z5782,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3085,(R Z6560 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z496,Z4084,(R (R Z7327 u83 83) u108 108),Z496⟩,⟨Z1464,(R Z5017 u48 48),Z1464,Z1464⟩,⟨Z2384,(R (R Z6012 u68 68) u108 108),Z2384,Z2384⟩,⟨(R u63 Z3242 63),Z6710,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4332,(R Z7627 u116 116),(R Z697 u30 30)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5340 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z6151 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R (R Z6835 u30 30) u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3692,(R Z7027 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨(R u102 Z1960 102),(R Z5594 u48 48),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),Z6348,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R (R Z7186 u82 82) u83 83),(R u79 Z334 79)⟩,⟨Z1286,Z4849,Z1286,Z1286⟩,⟨Z2192,(R Z5832 u48 48),Z2192,Z2192⟩,⟨(R u63 Z3139 63),(R Z6611 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4134,(R (R Z7390 u83 83) u108 108),(R u79 Z539 79)⟩,⟨Z1496,(R Z5073 u86 86),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6039 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6732 u68 68) u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4406 u48 48),(R Z7701 u30 30),Z718⟩,⟨Z1788,(R Z5381 u86 86),Z1788,Z1788⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩,⟨Z3488,(R Z6855 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3735,(R Z7055 u83 83),(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),Z4704,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2015,(R Z5702 u48 48),Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z6447,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3959 u48 48),(R (R (R Z7243 u30 30) u82 82) u108 108),(R u1 Z408 1)⟩,⟨Z1324,(R Z4898 u48 48),Z1324,Z1324⟩,⟨Z2251,(R Z5869 u48 48),Z2251,Z2251⟩,⟨(R Z3199 u30 30),(R Z6662 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z589 u28 28),Z4186,(R Z7450 u116 116),(R Z589 u28 28)⟩,⟨(R Z1550 u86 86),(R Z5111 u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6083 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4458,(R Z7729 u30 30),(R u15 Z738 15)⟩,⟨Z1818,(R Z5450 u48 48),Z1818,Z1818⟩,⟨Z2762,(R (R Z6223 u82 82) u116 116),Z2762,Z2762⟩,⟨Z3536,(R Z6885 u83 83),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z6919 u83 83),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4532,(R Z7790 u108 108),(R u15 Z760 15)⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨(R u63 Z2814 63),(R (R Z6274 u83 83) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3810,(R Z7119 u30 30),Z247⟩,⟨(R u88 Z1165 88),(R Z4747 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2107 u42 42),(R Z5764 u48 48),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),Z6538,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4042,(R Z7288 u82 82),Z471⟩,⟨(R u92 (R u84 Z1428 84) 92),Z4974,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z5980 u68 68),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3227,(R Z6691 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u86 86),(R Z7594 u116 116),(R u79 Z659 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5313 u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2547 49),Z6118,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z6808 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z6970,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4572,(R Z7849 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5573 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2865 40),Z6310,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,(R (R Z7164 u108 108) u116 116),(R Z294 u86 86)⟩,⟨Z1239,(R Z4809 u48 48),Z1239,Z1239⟩,⟨(R u106 Z2179 106),Z5786,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3096 u28 28),Z6566,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z502,Z4104,(R (R Z7343 u30 30) u83 83),Z502⟩,⟨(R Z1470 u30 30),Z5033,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u102 Z2388 102),(R (R Z6019 u68 68) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3249 127),(R Z6716 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,(R Z4356 u48 48),Z7632,Z705⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5352 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),(R Z6159 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z6839 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,(R Z7034 u116 116),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),Z4638,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1970 102),(R Z5613 u48 48),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7198 u82 82),(R u79 Z343 79)⟩,⟨Z1297,Z4863,Z1297,Z1297⟩,⟨Z2204,Z5836,Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6618 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R (R Z7396 u83 83) u116 116),(R u79 Z550 79)⟩,⟨Z1529,(R Z5080 u86 86),Z1529,Z1529⟩,⟨(R (R Z2502 u104 104) u108 108),Z6044,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R Z6738 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,Z4420,(R (R Z7707 u30 30) u108 108),Z722⟩,⟨Z1798,(R Z5405 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2719 49),(R Z6194 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R (R Z6871 u68 68) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3742,(R Z7064 u83 83),(R u1 Z199 1)⟩,⟨Z1082,(R Z4712 u48 48),Z1082,Z1082⟩,⟨(R Z2027 u104 104),Z5712,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z2994 106),(R Z6496 u30 30),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3986 u86 86),(R (R Z7247 u30 30) u82 82),(R u1 Z420 1)⟩,⟨Z1333,Z4902,Z1333,Z1333⟩,⟨(R (R Z2264 u42 42) u48 48),Z5882,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3203 u30 30),Z6668,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4258 u86 86),(R (R Z7480 u108 108) u116 116),(R u92 Z603 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5138,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6088,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z6766 u68 68) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4472,(R Z7736 u108 108),(R u79 Z743 79)⟩,⟨Z1822,(R Z5469 u48 48),Z1822,Z1822⟩,⟨Z2775,(R Z6230 u82 82),Z2775,Z2775⟩,⟨Z3542,Z6891,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z6929 u83 83) u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4539 u48 48),(R Z7811 u108 108),(R u15 Z766 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5541,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6280 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3817,(R Z7124 u30 30),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4752 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2112 106),Z5774,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4058 u86 86),(R (R Z7296 u30 30) u83 83),(R Z483 u42 42)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z4978,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u102 Z2376 102),(R Z5991 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),Z6699,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z678,(R Z4310 u86 86),(R Z7602 u116 116),Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6130,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z6815 u68 68) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R Z6989 u30 30) u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4576 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5578,Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R Z6331 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R Z7170 u116 116),(R u15 Z309 15)⟩,⟨Z1259,Z4821,Z1259,Z1259⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5824 u48 48),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6580,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z506,Z4114,(R (R (R Z7350 u30 30) u83 83) u116 116),Z506⟩,⟨Z1480,Z5048,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6026 u68 68),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3253 127),(R Z6722 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4366,(R (R Z7692 u30 30) u108 108),Z710⟩,⟨(R u106 Z1753 106),(R (R Z5369 u48 48) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,Z6164,Z2658,Z2658⟩,⟨Z3456,(R (R Z6845 u68 68) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R Z7040 u82 82),(R u65 Z129 65)⟩,⟨Z1026,Z4674,Z1026,Z1026⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5643 u48 48),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z3884,(R Z7217 u82 82),Z353⟩,⟨(R (R Z1310 u28 28) u30 30),Z4867,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6624,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R Z7434 u30 30),(R u79 Z557 79)⟩,⟨Z1536,(R Z5085 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6063,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z6747 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4428,(R Z7719 u30 30),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z5413 u48 48) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2733 113),(R Z6210 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R Z6876 u68 68) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R Z7071 u30 30),(R u1 Z207 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4720 u48 48),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u40 Z2037 40),Z5716,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3005 106),(R (R Z6515 u30 30) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,(R Z7256 u82 82),(R u65 Z434 65)⟩,⟨Z1356,Z4910,Z1356,Z1356⟩,⟨Z2312,(R Z5943 u116 116),Z2312,Z2312⟩,⟨Z3213,(R Z6675 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z622 15),(R Z4266 u86 86),(R Z7486 u116 116),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5153 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6094,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R (R Z6777 u68 68) u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),Z4490,(R Z7754 u108 108),(R u79 Z747 79)⟩,⟨Z1826,(R Z5484 u48 48),Z1826,Z1826⟩,⟨(R Z2779 u38 38),(R Z6236 u83 83),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3564,Z6900,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R Z6907 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4502,(R Z7766 u116 116),(R u79 Z752 79)⟩,⟨(R u40 Z1831 40),(R Z5505 u48 48),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u102 Z2791 102),(R Z6254 u83 83),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7096 u30 30),(R u65 Z226 65)⟩,⟨Z1141,Z4733,Z1141,Z1141⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),(R Z5739 u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,⟨Z3013,(R (R Z6524 u30 30) u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),Z4011,(R (R Z7278 u82 82) u108 108),(R u65 Z447 65)⟩,⟨(R u92 Z1370 92),(R Z4942 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2342,(R (R Z5962 u68 68) u82 82),Z2342,Z2342⟩,⟨Z3220,(R Z6682 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),(R Z4274 u86 86),(R Z7584 u30 30),(R u79 Z645 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5167,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6787 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z6943 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),Z4550,(R Z7836 u108 108),(R u79 Z789 79)⟩,⟨Z1886,Z5550,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6290 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3830,(R Z7134 u116 116),Z275⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4784 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,(R Z5779 u48 48),Z2135,Z2135⟩,⟨Z3071,Z6556,Z3071,Z3071⟩⟩,⟨⟨Z491,Z4068,(R Z7306 u83 83),Z491⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5009,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u106 Z2381 106),(R Z6008 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3239 63),(R Z6706 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4328,(R (R Z7624 u108 108) u116 116),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5330 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6140,Z2594,Z2594⟩,⟨Z3417,(R (R Z6831 u30 30) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7000,(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4582,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1957 102),Z5584,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),Z6343,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z7178 u82 82) u83 83),(R u15 Z320 15)⟩,⟨Z1282,Z4828,Z1282,Z1282⟩,⟨(R (R u106 Z2188 106) u108 108),Z5829,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3128 63),Z6607,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4126 u86 86),(R Z7361 u83 83),(R u15 Z519 15)⟩,⟨Z1492,Z5054,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6729 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4400,(R Z7697 u30 30),Z715⟩,⟨Z1783,(R (R Z5378 u48 48) u86 86),Z1783,Z1783⟩,⟨(R Z2671 u20 20),(R (R Z6172 u82 82) u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,(R Z6852 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3727,(R Z7051 u82 82),(R Z162 u20 20)⟩,⟨Z1064,(R Z4694 u48 48),Z1064,Z1064⟩,⟨(R u40 Z1980 40),Z5670,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2966,Z6442,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z393 88),Z3934,(R Z7226 u82 82),(R u88 Z393 88)⟩,⟨(R u92 Z1318 92),(R Z4890 u48 48),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R Z2240 u108 108),(R Z5864 u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,(R Z6656 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z580,Z4178,(R Z7442 u30 30),Z580⟩,⟨(R Z1547 u86 86),Z5105,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2518 49),Z6078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4452,(R (R Z7726 u30 30) u108 108),(R u15 Z734 15)⟩,⟨Z1814,(R Z5427 u48 48),Z1814,Z1814⟩,⟨(R u113 Z2745 113),(R Z6218 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3527,(R (R Z6882 u68 68) u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z6915 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4514,(R Z7782 u108 108),(R u79 Z757 79)⟩,⟨(R u40 Z1835 40),(R Z5528 u48 48),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2806,(R Z6264 u83 83),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3797,Z7105,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4743,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,(R Z5749 u48 48),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6531 u30 30),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4034 u48 48),(R (R Z7285 u82 82) u108 108),Z455⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4962 u48 48),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2347,(R Z5970 u68 68),Z2347,Z2347⟩,⟨Z3224,(R Z6687 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4294 u86 86),Z7588,(R u79 Z656 79)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5187 u48 48),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2544 49),(R Z6108 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R Z6791 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z6962,(R u65 Z34 65)⟩,⟨Z810,Z4568,(R (R Z7846 u108 108) u116 116),Z810⟩,⟨(R Z1896 u38 38),Z5564,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R Z6306 u30 30),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z286 102),Z3847,(R Z7149 u116 116),(R u102 Z286 102)⟩,⟨Z1235,(R (R Z4795 u48 48) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2170 106),(R Z5783 u48 48),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3093 u28 28),Z6562,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u106 Z498 106),Z4098,(R (R Z7329 u83 83) u116 116),(R u106 Z498 106)⟩,⟨Z1465,Z5018,Z1465,Z1465⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6014 u68 68),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3244 63),Z6711,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,Z4338,Z7629,Z702⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5341 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2607 49),(R Z6152 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3434,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R (R Z7028 u108 108) u116 116),Z88⟩,⟨Z937,Z4630,Z937,Z937⟩,⟨(R u102 Z1967 102),Z5598,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2935,(R Z6406 u30 30),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R (R Z7187 u82 82) u83 83),(R u79 Z335 79)⟩,⟨Z1287,(R Z4855 u48 48),Z1287,Z1287⟩,⟨Z2193,(R Z5833 u48 48),Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R Z6612 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4140,(R (R Z7391 u83 83) u108 108),(R u79 Z543 79)⟩,⟨Z1497,(R Z5075 u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6040 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6733 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,(R Z4408 u48 48),(R (R Z7702 u30 30) u116 116),Z719⟩,⟨Z1789,(R (R Z5393 u48 48) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2701 49),(R Z6184 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,(R (R Z6858 u68 68) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3737,(R (R Z7057 u30 30) u83 83),(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),Z4706,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2016,(R Z5703 u48 48),Z2016,Z2016⟩,⟨(R Z2989 u42 42),Z6448,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3971,(R (R Z7244 u30 30) u82 82),(R u1 Z411 1)⟩,⟨(R u92 Z1326 92),(R Z4899 u48 48),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2252,(R Z5870 u48 48),Z2252,Z2252⟩,⟨(R Z3200 u30 30),(R Z6663 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z590 u28 28),Z4188,Z7452,(R Z590 u28 28)⟩,⟨(R Z1551 u86 86),Z5112,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6084 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4466,(R (R Z7730 u30 30) u116 116),(R u15 Z739 15)⟩,⟨(R u40 Z1819 40),(R Z5460 u48 48),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2768,(R (R Z6224 u82 82) u116 116),Z2768,Z2768⟩,⟨Z3538,Z6886,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z6921 u30 30) u83 83),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4534,(R Z7794 u116 116),(R u15 Z761 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5538 u48 48),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),(R (R Z6275 u83 83) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z255,Z3811,(R Z7120 u30 30),Z255⟩,⟨Z1171,Z4748,Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z5765,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6539,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z480,Z4044,(R (R Z7290 u82 82) u116 116),Z480⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z4975 u48 48),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z5986 u30 30) u68 68),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3228,(R Z6692 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),(R Z4306 u86 86),Z7596,(R u79 Z660 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5314 u86 86),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2548 49),Z6120,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z6809 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z6982 u30 30),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4573 u48 48),(R Z7850 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z5574,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u40 Z2871 40),Z6311,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z300,Z3859,(R Z7165 u108 108),Z300⟩,⟨Z1241,Z4815,Z1241,Z1241⟩,⟨(R u106 Z2180 106),Z5787,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3097 u28 28),Z6567,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4106 u48 48),(R (R Z7347 u30 30) u83 83),(R u106 Z503 106)⟩,⟨(R Z1471 u30 30),Z5042,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2389 102),(R (R Z6020 u68 68) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3250 127),(R Z6718 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z707,Z4358,(R Z7688 u30 30),Z707⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5353 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2634 113),(R Z6160 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z6840 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R Z7035 u116 116),(R u1 Z100 1)⟩,⟨(R Z941 u20 20),Z4642,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5616,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R (R Z7199 u82 82) u116 116),(R u79 Z344 79)⟩,⟨Z1298,(R Z4864 u48 48),Z1298,Z1298⟩,⟨Z2210,(R Z5853 u48 48),Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R Z6619 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4150,(R Z7397 u83 83),(R u79 Z551 79)⟩,⟨Z1530,(R Z5082 u86 86),Z1530,Z1530⟩,⟨(R Z2503 u108 108),Z6050,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z723,Z4422,(R Z7708 u30 30),Z723⟩,⟨Z1799,(R (R Z5408 u48 48) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2727 113),(R Z6195 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,(R Z6873 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R (R Z7065 u83 83) u116 116),(R u1 Z200 1)⟩,⟨Z1083,(R Z4714 u48 48),Z1083,Z1083⟩,⟨(R Z2028 u104 104),(R Z5713 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2997 106),(R Z6504 u30 30),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3987 u86 86),(R (R Z7252 u82 82) u108 108),(R u1 Z423 1)⟩,⟨(R Z1339 u82 82),Z4903,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5915,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3208,Z6671,Z3208,Z3208⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4259 u86 86),(R Z7481 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5144 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6090 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R (R (R Z6768 u30 30) u68 68) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4475,(R Z7738 u116 116),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),Z5470,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2776 u38 38),(R Z6231 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R Z6896 u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6930 u83 83),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4540 u48 48),(R Z7812 u116 116),(R u79 Z785 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5543,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R (R Z6282 u83 83) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R (R Z7125 u30 30) u116 116),(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4754,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2113 106),(R Z5775 u48 48),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4059 u86 86),(R Z7297 u83 83),(R Z484 u42 42)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z4981,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2377,(R Z5992 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6700,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z684,Z4314,Z7604,Z684⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5323 u48 48) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6131,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R Z6816 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z6990 u30 30),(R u1 Z42 1)⟩,⟨Z882,Z4577,Z882,Z882⟩,⟨Z1917,Z5579,Z1917,Z1917⟩,⟨(R u88 Z2900 88),(R Z6332 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R Z7171 u116 116),(R u15 Z314 15)⟩,⟨Z1260,(R Z4822 u48 48),Z1260,Z1260⟩,⟨(R (R u106 Z2184 106) u108 108),Z5825,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3124,(R Z6583 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4116,(R (R Z7351 u30 30) u83 83),Z512⟩,⟨Z1481,Z5049,Z1481,Z1481⟩,⟨(R u106 Z2393 106),(R Z6027 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z6725 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z711,Z4374,(R Z7693 u30 30),Z711⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5370 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2664,Z6166,Z2664,Z2664⟩,⟨Z3458,(R Z6846 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3722,(R (R Z7042 u30 30) u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨Z1038,Z4676,Z1038,Z1038⟩,⟨(R u102 Z1975 102),(R Z5647 u48 48),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2956 113),(R Z6430 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3885,(R Z7218 u82 82),(R u40 Z360 40)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4877,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2230,(R Z5857 u48 48),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,Z4170,(R Z7436 u30 30),Z562⟩,⟨Z1538,(R Z5086 u86 86),Z1538,Z1538⟩,⟨(R u49 Z2510 49),Z6064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4432,(R Z7722 u30 30),(R u15 Z729 15)⟩,⟨Z1810,(R (R Z5414 u48 48) u86 86),Z1810,Z1810⟩,⟨(R u113 Z2738 113),(R Z6212 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R (R Z6877 u68 68) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3763,(R Z7077 u108 108),(R u1 Z211 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4722,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u40 Z2040 40),Z5726,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3007 106),(R (R Z6516 u30 30) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R (R Z7260 u82 82) u108 108),(R u65 Z437 65)⟩,⟨Z1361,(R Z4917 u48 48),Z1361,Z1361⟩,⟨Z2314,(R Z5954 u68 68),Z2314,Z2314⟩,⟨Z3214,(R Z6676 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),(R Z4267 u86 86),(R Z7487 u116 116),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5154,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6095,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z6778 u68 68) u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R Z7759 u108 108),(R u79 Z748 79)⟩,⟨Z1827,(R Z5495 u48 48),Z1827,Z1827⟩,⟨Z2781,(R Z6242 u83 83),Z2781,Z2781⟩,⟨Z3566,(R (R Z6901 u82 82) u83 83),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37688 ok37688)
