import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 688172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116164759) (lf 1044942872669577284) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 120952453529650) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033517067) (lf 9150548910053085855760) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 9150503900445091135552) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555702301) (lf 8707610875103090622472) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 8560280149878373056580) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 8855446045267516456984) (lf 3422724115) (lf 3422724115)) (node (lf 12027736550504384708614) (lf 981902372551442516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 7453367388276404027404) (lf 15906709733) (lf 15906709733)) (lf 3391773)) (node (node (lf 18143888187405) (lf 837769590141796392) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714439) (lf 107758515421204) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091621) (lf 115456506216468) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))) (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1008923970718318636) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769369) (lf 1044946171204460618) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186392) (lf 1062968266563715122) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 42334217805837) (lf 10200875032) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581243) (lf 131955220676686) (lf 1581243) (lf 1581243)) (node (lf 139103053766813) (lf 1044909887320424456) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 1062964968565866578) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 8560262104693537964044) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 270363) (lf 1008911876090232872) (lf 270363) (lf 270363)) (node (lf 131955221430416) (lf 14966226964) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194319) (lf 882796790993535014) (lf 16175194319) (lf 16175194319)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 9150287701274697891856) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 9150512897748741242926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 1044957723861254236) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 972888576092618808) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 1116976278525018136) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 138553095848026) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 8707908112678497615880) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 48932092846101) (lf 8265060165114212745244) (lf 48932092846101) (lf 48932092846101)) (node (lf 51132458688525) (lf 1044957718224109576) (lf 51132458688525) (lf 51132458688525)) (node (lf 136355080093924) (lf 882798990016725012) (lf 136355080093924) (lf 136355080093924)) (lf 3277113)) (node (node (lf 1237135) (lf 1135019264605519912) (lf 1237135) (lf 1237135)) (node (lf 981902380672499858) (lf 882810541734133802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 945847188998209574) (lf 16175177961) (lf 16175177961)) (lf 3195235))) (node (node (node (lf 9739988966106397196292) (lf 112159850332176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16107700368) (lf 112162668904506) (lf 16107700368) (lf 16107700368)) (node (lf 9224371956382669815962) (lf 7969624018563054534664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 129750157590584) (lf 17249050845) (lf 17249050845))) (node (node (lf 1224996691971784716) (lf 117657945423896) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1728707) (lf 8265123241897275113548) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 8560036924712169029644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 3959660571) (lf 100059182366760) (lf 3959660571) (lf 3959660571)) (node (lf 13758931085) (lf 945832893937762316) (lf 13758931085) (lf 13758931085)) (node (lf 16846250187) (lf 127550328602644) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 10805813401) (lf 1008901980485435436) (lf 10805813401) (lf 10805813401)) (node (lf 64327672045637) (lf 122610042732600) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 990885382684344362) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 16107044908) (lf 126456052433063) (lf 126456052433063)) (node (lf 9076798002144061472918) (lf 1062972120760156228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 891820483057057842) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624254603) (lf 9150666003643397701648) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023577) (lf 113263388508236) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 7969759126551875895304) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 1044942873474957380) (lf 1958079) (lf 1958079))) (node (node (lf 14161240211) (lf 819740897712603164) (lf 14161240211) (lf 14161240211)) (node (lf 1035941177349128326) (lf 1008926169741606996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 8560172032700990390284) (lf 1941733) (lf 1941733)) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 1008906378532012072) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15101190349) (lf 122609103093780) (lf 15101190349) (lf 15101190349)) (node (lf 1135039063399416036) (lf 118755041148948) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539279))) (node (node (node (lf 4630618117) (lf 684626310882066448) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715851) (lf 1117024657037197356) (lf 129204361715851) (lf 129204361715851)) (node (lf 136904298930391) (lf 111058459811914) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 127551134302258) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 81000834017453136196747268) (lf 1080947480969150488) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2072763) (lf 14630469716) (lf 2072763) (lf 2072763)) (node (lf 1135030266232520908) (lf 7969876220142187741192) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249018081) (lf 1062968267100749912) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429659287) (lf 9298023790048298139676) (lf 14429659287) (lf 14429659287)) (node (lf 129207314800843) (lf 9298276029010826690656) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 990868891620835340) (lf 15503777959) (lf 15503777959)) (lf 3391789)) (node (node (lf 188431) (lf 13690830888) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 122606687027238) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 882796790993584166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 79170474672144) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 9150449851752004452406) (lf 16040452267) (lf 16040452267)) (node (lf 138003542139091) (lf 122610311397468) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 972892974139195448) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301985295) (lf 100065759117336) (lf 5301985295) (lf 5301985295)) (node (lf 1441222253865320504) (lf 136355548954736) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 106390194929471084095537184) (lf 76969572204556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 963856087936303132) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 59928551661581) (lf 122604941901836) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 93466273333268) (lf 7449976939) (lf 7449976939)) (lf 3440955)) (node (node (lf 1826959) (lf 123151745450024) (lf 1826959) (lf 1826959)) (node (lf 48933972369477) (lf 1044957720505810986) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105585) (lf 8560280133385698639910) (lf 2105585) (lf 2105585)) (lf 3178857))) (node (node (node (lf 9740061028098951421956) (lf 123154966773776) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 630578722407284744) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 8117477227315245695044) (lf 1007735) (lf 1007735))) (node (node (lf 1187983) (lf 138548666662936) (lf 1187983) (lf 1187983)) (node (lf 11953940561512599404548) (lf 9298167931624653324364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876163) (lf 882782497342373900) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 10537361555) (lf 112155286667304) (lf 10537361555) (lf 10537361555)) (node (lf 130306960629957) (lf 1044912086343999500) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 945863679390810132) (lf 68727060930667) (lf 68727060930667)) (lf 3293509)) (node (node (lf 12953329817) (lf 1008906378532012076) (lf 12953329817) (lf 12953329817)) (node (lf 1761367) (lf 7785406520) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 7453367404769078444074) (lf 8121147507) (lf 8121147507)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1008918473160097836) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526426882133) (lf 990900776048754758) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 990899676335603762) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624369291) (lf 85772107743256) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 882780298319118344) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067553) (lf 8560280153176907939914) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046451145187346) (lf 1080949679992406044) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 50033081294923) (lf 1117015860944044116) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986815079) (lf 8117477196528920117260) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 10478164982626875768844) (lf 12482723880) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15101190289) (lf 120952655151124) (lf 15101190289) (lf 15101190289)) (node (lf 1135039063399366860) (lf 127551134302228) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3277139))) (node (node (node (lf 13221568645) (lf 8855121781696298680336) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099466) (lf 112161863598126) (lf 128655344099466) (lf 128655344099466)) (node (lf 136354476007638) (lf 1044957723190165586) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 972885277557686328) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 864774695634173976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2072733) (lf 16912449620) (lf 2072733) (lf 2072733)) (node (lf 1826911) (lf 8707809033486695284744) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 14429642887) (lf 117658213859356) (lf 14429642887) (lf 14429642887)) (node (lf 8634004080183119200394) (lf 630578720997998600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044900) (lf 765703198936973332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440943)) (node (node (lf 1319063) (lf 15033172008) (lf 1319063) (lf 1319063)) (node (lf 63227757748243) (lf 1004411579695415334) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242088) (lf 1062940778772758566) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 9664036880) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 127558315049064) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619420) (lf 990910671452045368) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11745222791) (lf 102264782405656) (lf 11745222791) (lf 11745222791)) (node (lf 2105537) (lf 963882476215369804) (lf 2105537) (lf 2105537)) (node (lf 17248821469) (lf 990868890009632780) (lf 17248821469) (lf 17248821469)) (lf 3260681)) (node (node (lf 119307817394313) (lf 1134992876326518812) (lf 119307817394313) (lf 119307817394313)) (node (lf 14832738507) (lf 76972189696012) (lf 14832738507) (lf 14832738507)) (node (lf 8255266891) (lf 118753161789460) (lf 8255266891) (lf 8255266891)) (lf 3350935)) (node (node (lf 4362346525) (lf 1080987063388209192) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045651) (lf 122608700391474) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 93462246866986) (lf 8255332403) (lf 8255332403)) (lf 3178861))) (node (node (node (lf 83572548509830) (lf 918813494458548240) (lf 83572548509830) (lf 83572548509830)) (node (lf 104465886920854) (lf 113262583201856) (lf 104465886920854) (lf 104465886920854)) (node (lf 51133398294557) (lf 945830694041583624) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 8117513256112264724548) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 963853888913047576) (lf 10805715085) (lf 10805715085)) (node (lf 112163408068740) (lf 981897974504915022) (lf 112163408068740) (lf 112163408068740)) (node (lf 1089999768121016514) (lf 882782497342423052) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293461)) (node (node (lf 14698111123) (lf 131948911886376) (lf 14698111123) (lf 14698111123)) (node (lf 8707854107422429315212) (lf 76973599350796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1062957271447273492) (lf 62129722466349) (lf 62129722466349)) (lf 3227975)) (node (node (lf 15101075617) (lf 12885426220) (lf 15101075617) (lf 15101075617)) (node (lf 103367511432038939215052822) (lf 909834889686761540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 909820591002435626) (lf 7986667575) (lf 7986667575)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 548908) (lf 1204363) (lf 1204363)) (node (lf 1333096278779019272) (lf 123151745450028) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 66526426882073) (lf 122608835002438) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 111058459639858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 24740957888523) (lf 9297861658262689251352) (lf 24740957888523) (lf 24740957888523)) (node (lf 16845856939) (lf 13825114190) (lf 16845856939) (lf 16845856939)) (node (lf 139103322218715) (lf 882780298319167496) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 972892976018292818) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237015) (lf 981870486713892892) (lf 1237015) (lf 1237015)) (node (lf 99740291233317385855918146) (lf 1135043453861691476) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040927463) (lf 8560235083095773691916) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 121506840682637) (lf 12885426216) (lf 121506840682637) (lf 121506840682637)) (node (lf 16174915729) (lf 129757338238996) (lf 16174915729) (lf 16174915729)) (node (lf 7449927727) (lf 7969759143044550311974) (lf 7449927727) (lf 7449927727)) (lf 3490135))) (node (node (node (lf 1105927) (lf 7084252365015470014480) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 1117015867454570648) (lf 990910671653404760) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599027) (lf 107759924707384) (lf 16980599027) (lf 16980599027))) (node (node (lf 918820095555379332) (lf 83568521216024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 778319) (lf 8707836055084459556872) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 48929945346069) (lf 136349911810076) (lf 48929945346069) (lf 48929945346069)) (node (lf 51132458688581) (lf 882810539452432392) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803301) (lf 972868784883023892) (lf 136905372803301) (lf 136905372803301)) (lf 3277107)) (node (node (lf 1269911) (lf 112155823800360) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 105014501474342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723048) (lf 7969876236634862157862) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145))) (node (node (node (lf 1122313) (lf 95667175669776) (lf 1122313) (lf 1122313)) (node (lf 16174817425) (lf 9150503894947532996662) (lf 16174817425) (lf 16174817425)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599021) (lf 1062970465587003448) (lf 16980599021) (lf 16980599021))) (node (node (lf 9346855575561) (lf 9150449835259330035736) (lf 9346855575561) (lf 9346855575561)) (node (lf 680003) (lf 1135019264605585484) (lf 680003) (lf 680003)) (node (lf 9445746397716005191840) (lf 747674507313201164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244301)) (node (node (lf 118757524684936) (lf 9298167905236374257692) (lf 118757524684936) (lf 118757524684936)) (node (lf 112713566560397) (lf 882782499154460684) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 111055640920084) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 6509830169) (lf 1135043453861691432) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158293) (lf 14966226994) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 93466273398826) (lf 68727597867123) (lf 68727597867123)) (lf 3211631))) (node (node (node (lf 2885787659) (lf 1008885487811330064) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767885) (lf 6272640657369000624136) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 8117540277710028996676) (lf 2105535) (lf 2105535))) (node (node (lf 1319057) (lf 1134990677303263256) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1135020364117213262) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 990868890009927692) (lf 7047258181) (lf 7047258181)) (lf 3473689)) (node (node (lf 1286173) (lf 11677319208) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339913230) (lf 122606955347988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016382146554406048989228) (lf 111058459639828) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162443)) (node (node (lf 1867908) (lf 1080969471201902636) (lf 1867908) (lf 1867908)) (node (lf 119311441748119) (lf 972885278027612228) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 107756703383602) (lf 16712130743) (lf 16712130743)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 14362001452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116066455) (lf 1044957722250641476) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 127550328602674) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722763) (lf 8265123208911926280208) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136281) (lf 963875879145603136) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 747672312719130632) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 8707854102468317904964) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 9150593950447406153752) (lf 5570207763) (lf 5570207763)) (node (lf 98531217821735768159698950) (lf 1008923970718318676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 7748515293456293724172) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 51129505521677) (lf 864791188308672552) (lf 51129505521677) (lf 51129505521677)) (node (lf 13893165199) (lf 122608700391444) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 990910671452045332) (lf 139104396091597) (lf 139104396091597)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 117653516222531) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1080987063388209196) (lf 58827831877675) (lf 58827831877675)) (node (lf 12691900407449987498068) (lf 1044957722653294666) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140754200477928) (lf 118755041148978) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 80999653353768227677749252) (lf 918817891967893528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953542813) (lf 136353267253326) (lf 12953542813) (lf 12953542813)) (node (lf 139103322218701) (lf 1062924286098341896) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050865) (lf 8707854113463434182744) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893331) (lf 837755298235498524) (lf 10268893331) (lf 10268893331)) (node (lf 120410416455883) (lf 9298167939321234718810) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 8707836057283482812428) (lf 16040911015) (lf 16040911015)) (lf 3195179)) (node (node (lf 270351) (lf 1080969471201902632) (lf 270351) (lf 270351)) (node (lf 1080987069697327248) (lf 860280998456541222) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194287) (lf 972868784883122214) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 4764917767) (lf 79167790317584) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 105565330604086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 1062970465587028060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 990902974870536248) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 1134990677302935576) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1044909888126124040) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 48930482233353) (lf 9298077833243826683932) (lf 48930482233353) (lf 48930482233353)) (node (lf 59928551710733) (lf 1062924286098661384) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549880550) (lf 909820588183601172) (lf 136355549880550) (lf 136355549880550)) (lf 3326265)) (node (node (lf 1564823) (lf 113255335444520) (lf 1564823) (lf 1564823)) (node (lf 1089988771729391762) (lf 882798991828877354) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 8560262118987189125158) (lf 16175177961) (lf 16175177961)) (lf 3260771))) (node (node (node (lf 9740061023700435124228) (lf 113259361976336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920813158002606098) (lf 113262180548666) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 8117197971152999383048) (lf 1810525) (lf 1810525)) (node (lf 16980484317) (lf 7453376426261984362564) (lf 16980484317) (lf 16980484317))) (node (node (lf 1224996691971784712) (lf 123155503644696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 747674511742386188) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 6107144219) (lf 102258474057768) (lf 6107144219) (lf 6107144219)) (node (lf 15906611405) (lf 972854491702034444) (lf 15906611405) (lf 15906611405)) (node (lf 16846250155) (lf 129749620293652) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 10805813393) (lf 864791188308672556) (lf 10805813393) (lf 10805813393)) (node (lf 51132995510293) (lf 122610311200824) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1044928579018096682) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504774) (lf 16643981356) (lf 126455515504774) (lf 126455515504774)) (node (lf 9076798001593970114710) (lf 107759924928580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 909834881834975282) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11476787339) (lf 9298275985030361579536) (lf 11476787339) (lf 11476787339)) (node (lf 66524279021593) (lf 13690896460) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 8560054936911655288840) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445859000902036996286) (lf 1062957271984472132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 46731190542357) (lf 10469310492) (lf 46731190542357) (lf 46731190542357)) (node (lf 1035945575395639430) (lf 1117012562409111636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 8707745985290935238668) (lf 1876165) (lf 1876165)) (lf 3359007)) (node (node (lf 10478164982626875818004) (lf 1116992771199516712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16174932173) (lf 122609640030228) (lf 16174932173) (lf 16174932173)) (node (lf 1080994218402152652) (lf 1044956066809085972) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 7084234350616960499728) (lf 4630683653) (lf 4630683653)) (node (lf 102266259726474) (lf 1135043453861691436) (lf 102266259726474) (lf 102266259726474)) (node (lf 123709622509721) (lf 122609103437898) (lf 123709622509721) (lf 123709622509721)) (node (lf 140754200363224) (lf 129750157590578) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 112710479093899) (lf 1116976278524985368) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581213) (lf 15033172052) (lf 1581213) (lf 1581213)) (node (lf 1008927827197264028) (lf 8117450172732132589576) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018049) (lf 8707908158857985982556) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 112160655638556) (lf 12282159251) (lf 12282159251)) (node (lf 120410416439435) (lf 9298276037806919712880) (lf 120410416439435) (lf 120410416439435)) (node (lf 9076870068535266164902) (lf 8707908114877520871436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440941)) (node (node (lf 516119) (lf 13825065000) (lf 516119) (lf 516119)) (node (lf 50033618231379) (lf 882810541465698342) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 909818389160460326) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 1008885487810969616) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 112162400469046) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439131) (lf 1062977062656868447) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 990907372917112888) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745239183) (lf 7527091320773662916632) (lf 11745239183) (lf 11745239183)) (node (lf 11806492703664705568800) (lf 138554572243056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 882782497342128140) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 981870486714220572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 59929625468941) (lf 860278797688422412) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742795) (lf 3758506004) (lf 7315742795) (lf 7315742795)) (lf 3473723)) (node (node (lf 8191210140627507527822) (lf 136347495596072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327403610195) (lf 1062942977796333610) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 990883185271996454) (lf 1990771) (lf 1990771)) (lf 3211625))) (node (node (node (lf 684626317392527492) (lf 131951059927056) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 765686706262409224) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 8560199085085080240196) (lf 1007727) (lf 1007727))) (node (node (lf 88520417976457) (lf 7896125281440327368728) (lf 88520417976457) (lf 88520417976457)) (node (lf 11953940565910645915652) (lf 9150666036628746534988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1044912086343630860) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 10537361547) (lf 113254932512808) (lf 10537361547) (lf 10537361547)) (node (lf 121509793800333) (lf 1044957718492545036) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712109) (lf 972885277557686292) (lf 62129722712109) (lf 62129722712109)) (lf 3342661)) (node (node (lf 15100813465) (lf 1116992771199516716) (lf 15100813465) (lf 15100813465)) (node (lf 48934106587207) (lf 14966227000) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 8560172049193664806954) (lf 8121147479) (lf 8121147479)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 2953117731) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 1117004865827602476) (lf 57728185999399) (lf 57728185999399)) (node (lf 48934106603545) (lf 1044957722384859206) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528305946681) (lf 1044942872669356082) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624500363) (lf 8264843990133075312664) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957909018) (lf 131955086458956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121517887267174711324) (lf 972852292208705544) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067521) (lf 8707854105766852788298) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981044251920580612) (lf 1134992876326158364) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 43435877294091) (lf 1135030259721961556) (lf 43435877294091) (lf 43435877294091)) (node (lf 7047274567) (lf 8560199054298754662412) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 10537361549) (lf 102260219002920) (lf 10537361549) (lf 10537361549)) (node (lf 16174932113) (lf 122610311200788) (lf 16174932113) (lf 16174932113)) (node (lf 1957999) (lf 129750157590548) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 1155205) (lf 9150269686876188377104) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 113261375242286) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159866687640) (lf 1062964968028889170) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389615675) (lf 990899676335603768) (lf 8389615675) (lf 8389615675))) (node (node (lf 7526974222789667537028) (lf 10200907800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138551351525532) (lf 119861129461846) (lf 138551351525532) (lf 138551351525532)) (node (lf 794719) (lf 945830696323792904) (lf 794719) (lf 794719)) (lf 9482761497348356702400)) (node (node (lf 14429905047) (lf 119857237147676) (lf 14429905047) (lf 14429905047)) (node (lf 8634058123378647646346) (lf 122604673466376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282160193960349040680) (lf 91263223513108) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457327)) (node (node (lf 1319055) (lf 16107044904) (lf 1319055) (lf 1319055)) (node (lf 63228026183699) (lf 1004421475300212774) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 91267250192422) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 79170474704912) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 131953610063926) (lf 12953444497) (lf 12953444497)) (node (lf 120410684874907) (lf 129750157590623) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 1044953867785797688) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892968591) (lf 105563317338136) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 981896874993287244) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 1044912086343385100) (lf 15101304993) (lf 15101304993)) (lf 3293449)) (node (node (lf 87971199107208) (lf 8265123215508996046876) (lf 87971199107208) (lf 87971199107208)) (node (lf 15906480331) (lf 76970042261516) (lf 15906480331) (lf 15906480331)) (node (lf 7181262891) (lf 7785037844) (lf 7181262891) (lf 7181262891)) (lf 3375425)) (node (node (lf 6509830173) (lf 1117015860944044072) (lf 6509830173) (lf 6509830173)) (node (lf 51132995624981) (lf 122610311200818) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 882798990016790570) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 83572548509828) (lf 9150503874056812068880) (lf 83572548509828) (lf 83572548509828)) (node (lf 135252682399910) (lf 12885590080) (lf 135252682399910) (lf 135252682399910)) (node (lf 68725718605901) (lf 972852292208459784) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 8560235113882099269700) (lf 2105591) (lf 2105591))) (node (node (lf 1187981) (lf 1008889885857841176) (lf 1187981) (lf 1187981)) (node (lf 1026932878448541828) (lf 1008919572671791182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 891789696731381772) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 14698111115) (lf 136347495268392) (lf 14698111115) (lf 14698111115)) (node (lf 1695823) (lf 122604942688268) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 107759924707348) (lf 68726792233005) (lf 68726792233005)) (lf 3260743)) (node (node (lf 319523) (lf 927847081589604396) (lf 319523) (lf 319523)) (node (lf 103367511432038389123694614) (lf 909834883244310596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 945849388021465130) (lf 16712130803) (lf 16712130803)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 5637693484) (lf 1597579) (lf 1597579)) (node (lf 1333122667058085896) (lf 131948912214060) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 66526963769429) (lf 945866978798223434) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 1044950569250865202) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 24740957921293) (lf 83565836828696) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856923) (lf 117661569302606) (lf 16845856923) (lf 16845856923)) (node (lf 123709890977949) (lf 909801896486043656) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 8560280157574954451026) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910035) (lf 95667980976156) (lf 1677910035) (lf 1677910035)) (node (lf 99739700883462732043010058) (lf 8265123247394833252438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577798375) (lf 8707809035685718540300) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 14832378013) (lf 918839882200645672) (lf 14832378013) (lf 14832378013)) (node (lf 16175079569) (lf 7785144340) (lf 16175079569) (lf 16175079569)) (node (lf 7449731119) (lf 8560054953404329705510) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 1006706695) (lf 85771570872336) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 131953073193006) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354476007576) (lf 1044957723592818776) (lf 136354476007576) (lf 136354476007576)) (node (lf 16980599019) (lf 972886377069330488) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 963853888912719896) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 138552827412566) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 972852294088065032) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 18143619751945) (lf 138548935098396) (lf 18143619751945) (lf 18143619751945)) (node (lf 59928551710789) (lf 882780300131205128) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465828) (lf 1062940778772611092) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)) (node (node (lf 1269903) (lf 1008918473160097832) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 91267250511910) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 8117450189224807006246) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 102264245534736) (lf 22541666164741) (lf 22541666164741)) (node (lf 12886327440) (lf 1116992771199762486) (lf 12886327440) (lf 12886327440)) (node (lf 8191345281055680184474) (lf 630578717978099720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 120954064437304) (lf 16980599005) (lf 16980599005))) (node (node (lf 18143082815497) (lf 112160387203096) (lf 18143082815497) (lf 18143082815497)) (node (lf 1614019) (lf 8043744298613848326220) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 747674507715854348) (lf 942181) (lf 942181)) (lf 3260685)) (node (node (lf 972865490711134344) (lf 9150666010240467468316) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 121509793849485) (lf 1004410478438940684) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726059) (lf 115454224302100) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 4362346513) (lf 864786790262095916) (lf 4362346513) (lf 4362346513)) (node (lf 64327403610181) (lf 107764957872184) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 882798990016839722) (lf 68727597867093) (lf 68727597867093)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 1116971880478834704) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558553) (lf 136352327729216) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057749) (lf 747672308692598792) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 8560262135479863541828) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 8043744270026546003992) (lf 1204243) (lf 1204243)) (node (lf 12027736550504854511682) (lf 8265105228598277226574) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852630117) (lf 1044912086343680012) (lf 7852630117) (lf 7852630117)) (lf 3490073)) (node (node (lf 15944730714125) (lf 927837185984806952) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893198023) (lf 14965686292) (lf 13893198023) (lf 13893198023)) (node (lf 110016824868412175078228012) (lf 972892974139195412) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195211)) (node (node (lf 1368103) (lf 1116998268757737516) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 990899676537126980) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 111055640920114) (lf 16577880279) (lf 16577880279)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 14630469676) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191327264458147414166) (lf 1062957277017636932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 129749620293682) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403029131) (lf 8855446040869469945872) (lf 10403029131) (lf 10403029131)) (node (lf 35737953443865) (lf 1116998268757901376) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556749) (lf 765686707202113544) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023615) (lf 990899677946413124) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 9150666008041444212760) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865442498) (lf 1080981565829988436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908965) (lf 7969876222341210996748) (lf 1908965) (lf 1908965)) (lf 3473693)) (node (node (lf 51129237020685) (lf 12214255656) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714383) (lf 122608834625556) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590605) (lf 1044953867785797652) (lf 139104127590605) (lf 139104127590605)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 1008926169741606947) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1117015860944044076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691792317210438565912) (lf 1062960569982378058) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140754200477912) (lf 120954064437298) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 81000833945388945089052676) (lf 83568521183256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16980123835) (lf 138552290541646) (lf 16980123835) (lf 16980123835)) (node (lf 123709890863261) (lf 74774575775752) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050849) (lf 8707908156658962727000) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893319) (lf 105563585773596) (lf 10268893319) (lf 10268893319)) (node (lf 129207314784459) (lf 9298276025712291807322) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 8560280119092047478796) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 221207) (lf 1116998268757737512) (lf 221207) (lf 221207)) (node (lf 131956429406352) (lf 105014500933670) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943823) (lf 990883183661039654) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 9664004112) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 7527136373262611120182) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357895706) (lf 1062972122370768988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1044946171204288568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301723147) (lf 95667712540696) (lf 5301723147) (lf 5301723147)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 1062924286635638792) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3318163)) (node (node (lf 48932092846089) (lf 927827290783072284) (lf 48932092846089) (lf 48932092846089)) (node (lf 59929625468997) (lf 74774576095240) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355549880548) (lf 972870983906312212) (lf 136355549880548) (lf 136355549880548)) (lf 3359035)) (node (node (lf 1826967) (lf 1008919572671741992) (lf 1826967) (lf 1826967)) (node (lf 1089990970752647314) (lf 1004410480452206634) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974509) (lf 8707836071577133973542) (lf 1974509) (lf 1974509)) (lf 3309923))) (node (node (node (lf 9740061028098481635332) (lf 9664364560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11289920815357025861650) (lf 12482936890) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555817045) (lf 8559919828922833928200) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 7748524331441874059332) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1224996691971768328) (lf 131951596797976) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11953940565911115702338) (lf 8855446073854818779212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925349) (lf 765688906225369100) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 3959644179) (lf 105557411594280) (lf 3959644179) (lf 3959644179)) (node (lf 14832738445) (lf 990868890211549196) (lf 14832738445) (lf 14832738445)) (node (lf 15772246187) (lf 7785086996) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 15100813469) (lf 12214255660) (lf 15100813469) (lf 15100813469)) (node (lf 64327672045589) (lf 129749620351032) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 1062942977796014122) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 16912449580) (lf 126456052375686) (lf 126456052375686)) (node (lf 1777753) (lf 122608700784708) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 945863679390810162) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624270987) (lf 702645107438092312) (lf 13624270987) (lf 13624270987)) (node (lf 11511308769138242404392) (lf 117661435084876) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 105181121531399715726983244) (lf 765686711228645384) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067577) (lf 1062958371496099910) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182728842672787832836) (lf 918820090991149084) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8486466157489704943750) (lf 1135026961187029076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 882782500563746828) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 10478164982626875817996) (lf 1135007169977434152) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893214353) (lf 118753631862804) (lf 13893214353) (lf 13893214353)) (node (lf 1135039063399416012) (lf 120954064437268) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124075) (lf 102266258800686) (lf 128655344124075) (lf 128655344124075)) (node (lf 136903762043033) (lf 1004421478253002834) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 909834881834975288) (lf 2056315) (lf 2056315))) (node (node (lf 112710479126669) (lf 1134990677302902808) (lf 112710479126669) (lf 112710479126669)) (node (lf 2072769) (lf 16107044948) (lf 2072769) (lf 2072769)) (node (lf 1135030266232520860) (lf 8707745983091911983112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 1044956067614490716) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642899) (lf 113260167282716) (lf 14429642899) (lf 14429642899)) (node (lf 8634058124478226456770) (lf 14965792788) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 1044912087149379596) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 688168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834460741651) (lf 882796792805621798) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129856946281) (lf 972868784883171366) (lf 62129856946281) (lf 62129856946281)) (lf 3293533))) (node (node (node (lf 13355786375) (lf 819734300642869264) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 12214501430) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139083) (lf 1062977070374420584) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 1044950569250865208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892722831) (lf 8855256894083166552088) (lf 13892722831) (lf 13892722831)) (node (lf 1441222253865320480) (lf 138555109113976) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12987084341976450662432) (lf 945832893064839180) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 1008892084881096732) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12249052438445024641036) (lf 747674510333100044) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315742763) (lf 107756703334420) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 2214830105) (lf 138546787287080) (lf 2214830105) (lf 2214830105)) (node (lf 48933972369429) (lf 107756703440946) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 8707908129171172032550) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 684626317392527492) (lf 136349106503696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 74770548949000) (lf 51133398294605) (lf 51133398294605)) (node (lf 974959) (lf 8707773037675025088580) (lf 974959) (lf 974959))) (node (node (lf 9731940489) (lf 9150503878454858579992) (lf 9731940489) (lf 9731940489)) (node (lf 97926681115943859833552900) (lf 9298276018015710412876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1062926485121548300) (lf 1990887) (lf 1990887)) (lf 3227925)) (node (node (lf 12550643867) (lf 5637505064) (lf 12550643867) (lf 12550643867)) (node (lf 130305886822541) (lf 1062926485121916940) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 990899676335603732) (lf 68727060930637) (lf 68727060930637)) (lf 3162439)) (node (node (lf 12953329809) (lf 12482723884) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038939215151174) (lf 891820484734795844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 882798993238163498) (lf 8121147447) (lf 8121147447)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 4496654376) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1008919572671741996) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769431) (lf 1062958370959122502) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 107759924707378) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155085) (lf 8855139800492854706200) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 136353133035596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105181121531399715324264476) (lf 1062924286098292744) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8658034801) (lf 8707908148962381332554) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046450943836164) (lf 10469343260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 58829979639883) (lf 1117024657037197396) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 8707773006888699510796) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 14832345243) (lf 1080966172666970152) (lf 14832345243) (lf 14832345243)) (node (lf 16175079629) (lf 127558314950676) (lf 16175079629) (lf 16175079629)) (node (lf 7584211023) (lf 765703199876530214) (lf 7584211023) (lf 7584211023)) (lf 3342675))) (node (node (node (lf 13221601413) (lf 9297843639466133225488) (lf 13221601413) (lf 13221601413)) (node (lf 164933992292394) (lf 11677630510) (lf 164933992292394) (lf 164933992292394)) (node (lf 1117015867454570648) (lf 115456506323026) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255332443) (lf 1044942872669356088) (lf 8255332443) (lf 8255332443))) (node (node (lf 918813498284261508) (lf 918817891967926296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 532543) (lf 123159664394326) (lf 532543) (lf 532543)) (node (lf 778331) (lf 8117540244724680163336) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (node (lf 8634058124478159274122) (lf 860278797419986952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757368004648) (lf 882796790993436692) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506479)) (node (node (lf 1564833) (lf 16643981352) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 1044940128051331110) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657386792662171752) (lf 7453367402570055188518) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 1008885487811002384) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 136351656640566) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855771) (lf 129757338304620) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 1062968266563715128) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7600842263877932630150) (lf 7527136356769936703512) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 581699) (lf 1008918473160163404) (lf 581699) (lf 581699)) (node (lf 17248821465) (lf 1062926485121302540) (lf 17248821465) (lf 17248821465)) (lf 3326217)) (node (node (lf 972865490711134344) (lf 9298140883638609985564) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13758980237) (lf 76972189745164) (lf 13758980237) (lf 13758980237)) (node (lf 16040960235) (lf 107756703383572) (lf 16040960235) (lf 16040960235)) (lf 3408193)) (node (node (lf 2214797329) (lf 1135030259721961512) (lf 2214797329) (lf 2214797329)) (node (lf 64327135158341) (lf 127558314950706) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 909820588183666730) (lf 16577880275) (lf 16577880275)) (lf 3260781))) (node (node (node (lf 1138699) (lf 927820693713305616) (lf 1138699) (lf 1138699)) (node (lf 135252682399894) (lf 117660629778496) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398229021) (lf 1062924286098046984) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 8707809066472044118084) (lf 2105583) (lf 2105583))) (node (node (lf 10805715081) (lf 1080947480969510936) (lf 10805715081) (lf 10805715081)) (node (lf 125357547602052) (lf 1080977167783460942) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 909804095509299212) (lf 7315726437) (lf 7315726437)) (lf 3408153)) (node (node (lf 14698373275) (lf 138546786959400) (lf 14698373275) (lf 14698373275)) (node (lf 43435743043599) (lf 105014500835348) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630988) (lf 945864778902454292) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511)) (node (node (lf 352291) (lf 105558753935404) (lf 352291) (lf 352291)) (node (lf 119311441748167) (lf 1004413780731969604) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 8560262121186212380714) (lf 16712130791) (lf 16712130791)) (lf 3449251)))) (node (node (node (node (lf 873778601320824964) (lf 16107044899) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1333122668064743432) (lf 136347495596076) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 53332287332377) (lf 990902975072010314) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 115456506216498) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 42333143965709) (lf 819738698689347608) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001260044443) (lf 119860592590926) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766861) (lf 972852292208754696) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 990907374527807570) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 100066027552796) (lf 3691192343) (lf 3691192343)) (node (lf 99740291179273090748661770) (lf 9298140915524447191126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 945832895347048460) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 14832345229) (lf 927847081589604392) (lf 14832345229) (lf 14832345229)) (node (lf 131956429406412) (lf 12818743316) (lf 131956429406412) (lf 131956429406412)) (node (lf 110620845065368920025317422) (lf 765703203903062054) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 702640712344371216) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 136351119769646) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 1062968266563772504) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 990900775847247928) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973579) (lf 1008889885857513496) (lf 1140973579) (lf 1140973579)) (node (lf 1581247) (lf 123159932829786) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 8560280116893024223240) (lf 1827035) (lf 1827035)) (lf 3252619)) (node (node (lf 31337759285257) (lf 918820091528314908) (lf 31337759285257) (lf 31337759285257)) (node (lf 42336231399437) (lf 1004421473286946824) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 91267250044948) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326259)) (node (node (lf 1564827) (lf 1080976068271767592) (lf 1564827) (lf 1564827)) (node (lf 120410953375891) (lf 122606687518758) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 8707745999584586399782) (lf 132507192107241) (lf 132507192107241)) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 105562780467216) (lf 22541666230281) (lf 22541666230281)) (node (lf 16107700398) (lf 1135007169977679926) (lf 16107700398) (lf 16107700398)) (node (lf 9224371956933029675162) (lf 630578718380752904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 1062977062656868408) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10035172900632860393480) (lf 113259898847256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630403) (lf 8265105227498765598796) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 7231871351402665394188) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 118757994471560) (lf 9298275991627431346204) (lf 118757994471560) (lf 118757994471560)) (node (lf 14832738501) (lf 909804096918732812) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 118753161838612) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 6509830161) (lf 11677319212) (lf 6509830161) (lf 6509830161)) (node (lf 48933972254741) (lf 122608834625592) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389332) (lf 909820588183715882) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375473))) (node (node (node (lf 2885804043) (lf 1134986279256752144) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023607) (lf 138551351017536) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 7969741112153366380552) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 8707836088069808390212) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 12027664488512300269574) (lf 8265123242996786741326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315693637) (lf 1062926485121597452) (lf 7315693637) (lf 7315693637)) (lf 3522841)) (node (node (lf 51129237069845) (lf 95663149137960) (lf 51129237069845) (lf 51129237069845)) (node (lf 16040714443) (lf 4228317204) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091627) (lf 990907372917112852) (lf 139104396091627) (lf 139104396091627)) (lf 3244363)) (node (node (lf 30239724216359) (lf 13690830892) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311441649815) (lf 1004423676336767044) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 115454224302130) (lf 16577880247) (lf 16577880247)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 15033172012) (lf 100067236438150) (lf 100067236438150)) (node (lf 9076798002144061571222) (lf 1062957271447494724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7785087026) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 9150593946049359642640) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023593) (lf 9298239982621621616704) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995575837) (lf 7453250292487068925960) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 8707908145663846449220) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 85764860084252) (lf 14161207443) (lf 14161207443)) (node (lf 963883583311200390) (lf 1135024762163740756) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 8117450174931155845132) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 10477894764999764770828) (lf 918834384642424872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8781650092016033906830) (lf 111057050353684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 1062968266563715092) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 5756068777307456864272) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 1135030259721961516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103972048137830297584173080) (lf 1062972121162809418) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905708339416) (lf 1062977062656868402) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 81000834017446539126980612) (lf 1008889885857480728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532061) (lf 14362001492) (lf 1532061) (lf 1532061)) (node (lf 139103053652125) (lf 7748515291257270468616) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018097) (lf 1044953868591235160) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282175639) (lf 8265006121918684200988) (lf 12282175639) (lf 12282175639)) (node (lf 120410282221707) (lf 9298240000213807661152) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 8707854071681992327180) (lf 16577781927) (lf 16577781927)) (lf 3326251)) (node (node (lf 221199) (lf 1135012667535654952) (lf 221199) (lf 221199)) (node (lf 131956429389968) (lf 105014500982822) (lf 131956429389968) (lf 131956429389968)) (node (lf 16040714415) (lf 91267250143270) (lf 16040714415) (lf 16040714415)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 918813493921382416) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 864791189650931766) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439179) (lf 120954064461916) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1062960569982206008) (lf 2072701) (lf 2072701))) (node (node (lf 5301723143) (lf 7084369463003828371480) (lf 5301723143) (lf 5301723143)) (node (lf 1441187619047669792) (lf 138553498501216) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12986944728738600517664) (lf 747674506507747340) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326211)) (node (node (lf 84628054144109948558278664) (lf 7896134290838605381660) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 51132458639373) (lf 76972189450252) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 1044928579017981972) (lf 1925227) (lf 1925227)) (lf 3391803)) (node (node (lf 1564815) (lf 1080977167783411752) (lf 1564815) (lf 1564815)) (node (lf 8929206034056095482002) (lf 1004423674591936554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974505) (lf 972868786762481702) (lf 1974505) (lf 1974505)) (lf 3342691))) (node (node (node (lf 9740061028098951421958) (lf 117657408552976) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 8707493781512778776584) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 7969903274725300846660) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 136349643374616) (lf 9731956877) (lf 9731956877)) (node (lf 11953868503918561476612) (lf 9150593979034708475980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990885) (lf 76969572450316) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 6107389979) (lf 360488) (lf 6107389979) (lf 6107389979)) (node (lf 15906480269) (lf 1004423672578670604) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 891820483057057812) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 10805780625) (lf 100061195714604) (lf 10805780625) (lf 10805780625)) (node (lf 64327135043605) (lf 129749620613176) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 93466273447978) (lf 2023543) (lf 2023543)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 112155823800364) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53332287348821) (lf 1004421477447696454) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 972885277557686322) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476885643) (lf 7084252369413516525592) (lf 11476885643) (lf 11476885643)) (node (lf 11511308769138242289688) (lf 119860458373196) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 105180088500219139439820828) (lf 74770549194760) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067569) (lf 8707836091368343273546) (lf 8658067569) (lf 8658067569))) (node (node (lf 83418980732527781374738436) (lf 85767544438812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663051) (lf 1080987063388209236) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 7969903243938975268876) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 864793387331960872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16175079631) (lf 122610042732564) (lf 16175079631) (lf 16175079631)) (node (lf 1135037413930598604) (lf 1062977062656868372) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227987))) (node (node (node (lf 1122437) (lf 8264825971336519286800) (lf 1122437) (lf 1122437)) (node (lf 128654538793098) (lf 9150449847353957941294) (lf 128654538793098) (lf 128654538793098)) (node (lf 136904298930329) (lf 990907373118521426) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615731) (lf 945863679390810168) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479093893) (lf 819738698689380376) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980123805) (lf 16643981396) (lf 16980123805) (lf 16980123805)) (node (lf 1135030266232406172) (lf 882780301540491272) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17248952513) (lf 1062977063193772136) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159239) (lf 10469670940) (lf 12282159239) (lf 12282159239)) (node (lf 8043708269824413548682) (lf 127558314950719) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 1062926485658894348) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)) (node (node (lf 1319067) (lf 14630469672) (lf 1319067) (lf 1319067)) (node (lf 63228026200147) (lf 1004410480183771174) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926084186217) (lf 990883183661088806) (lf 70926084186217) (lf 70926084186217)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 864770297587662864) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 119858981978166) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 127551134302303) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619436) (lf 115456506216504) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222795) (lf 9150404799263056248856) (lf 11745222795) (lf 11745222795)) (node (lf 1581217) (lf 927853679062138956) (lf 1581217) (lf 1581217)) (node (lf 15101305049) (lf 972854491231715340) (lf 15101305049) (lf 15101305049)) (lf 3227913)) (node (node (lf 119307280507017) (lf 1116978477548601372) (lf 119307280507017) (lf 119307280507017)) (node (lf 13758980293) (lf 765688908842614796) (lf 13758980293) (lf 13758980293)) (node (lf 7449960523) (lf 115454224252948) (lf 7449960523) (lf 7449960523)) (lf 3522875)) (node (node (lf 2214830097) (lf 1008923970718318632) (lf 2214830097) (lf 2214830097)) (node (lf 51132995625029) (lf 107764957872178) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 1062940779310055462) (lf 7852679219) (lf 7852679219)) (lf 3342697))) (node (node (node (lf 79174032212100) (lf 138548129792016) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 882780298318872584) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 7969939303522319876164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940489) (lf 7896134288639582126104) (lf 9731940489) (lf 9731940489)) (node (lf 125358017388738) (lf 963883575726997582) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990891) (lf 76973598982156) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 14698127515) (lf 123151745122344) (lf 14698127515) (lf 14698127515)) (node (lf 130306960629901) (lf 1062972117002059788) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 1044942872669356052) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 15100813457) (lf 102260219002924) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215151126) (lf 1004411581708681284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 8707773023381373927466) (lf 7986798647) (lf 7986798647)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 360483) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 117653516222508) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332287348761) (lf 108859436556358) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 108859436351538) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944059559947) (lf 9150287705672744402968) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550758555) (lf 138552156323916) (lf 12550758555) (lf 12550758555)) (node (lf 123709890977997) (lf 74774575726600) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034785) (lf 8707836095766389784658) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046451145187332) (lf 85767544471580) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 50033081278475) (lf 1135039055815114836) (lf 50033081278475) (lf 50033081278475)) (node (lf 6912794663) (lf 8117513225325939146764) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 10805813389) (lf 1116994970222805032) (lf 10805813389) (lf 10805813389)) (node (lf 15101173905) (lf 129749620613140) (lf 15101173905) (lf 15101173905)) (node (lf 7584210991) (lf 7231889380094826070054) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 1613957) (lf 702640709391581200) (lf 1613957) (lf 1613957)) (node (lf 164933992292364) (lf 119858445107246) (lf 164933992292364) (lf 164933992292364)) (node (lf 136354006220952) (lf 122609640308818) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255135803) (lf 1062957271447273528) (lf 8255135803) (lf 8255135803))) (node (node (lf 918820095555379338) (lf 927825091356885016) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 516155) (lf 131955757547606) (lf 516155) (lf 516155)) (node (lf 778327) (lf 8560262102494514708488) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 13745439023113) (lf 131951865233436) (lf 13745439023113) (lf 13745439023113)) (node (lf 1679437) (lf 74771019005960) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 945847186716147732) (lf 136905372803303) (lf 136905372803303)) (lf 3162419)) (node (node (lf 1826977) (lf 16912449576) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 1062940778773078054) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723052) (lf 7748515307749944885286) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 1116971880478507024) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 138550679928886) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 630578715964833800) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 118755041148984) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1187857) (lf 8265006119719660945432) (lf 1187857) (lf 1187857)) (node (lf 614467) (lf 1080976068271833164) (lf 614467) (lf 614467)) (node (lf 15101272225) (lf 76973598736396) (lf 15101272225) (lf 15101272225)) (lf 3178765)) (node (node (lf 118757994471574) (lf 9150593952646429409308) (lf 118757994471574) (lf 118757994471574)) (node (lf 121509793849541) (lf 882810539720867852) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846266603) (lf 108856349229076) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 4362346521) (lf 1135039055815114792) (lf 4362346521) (lf 4362346521)) (node (lf 46734814781461) (lf 12818743346) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1044928579018047530) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 1006739467) (lf 963849490866536464) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220062870) (lf 123158187999296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 74774575480840) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 945863681672626244) (lf 2105567) (lf 2105567))) (node (node (lf 1187977) (lf 1116976278525345816) (lf 1187977) (lf 1187977)) (node (lf 1026932878448541828) (lf 1117005965339295822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 972854491232010252) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 819750793317302312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339945998) (lf 122606686879764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824881924623630630956) (lf 108859436351508) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342663)) (node (node (lf 417827) (lf 1008911876090232876) (lf 417827) (lf 417827)) (node (lf 135804250415315) (lf 945863680263340100) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 1044928579823796266) (lf 16712130775) (lf 16712130775)) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 138546787287084) (lf 1400875) (lf 1400875)) (node (lf 66526426865689) (lf 1004423676739420234) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185305) (lf 1044953867785797682) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 42334217707533) (lf 864774695634141208) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004372998013082) (lf 123159127523406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733389981) (lf 990866690986672136) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 1044950570056351826) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 819740899725983772) (lf 5838675991) (lf 5838675991)) (node (lf 99740291233316286277107722) (lf 8855446079352376918102) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257831) (lf 8117540246923703418892) (lf 15638257831) (lf 15638257831)) (lf 3424553)) (node (node (lf 990879889489084556) (lf 105558753935400) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 123159128408208) (lf 7785406484) (lf 123159128408208) (lf 123159128408208)) (node (lf 16175194343) (lf 91263223611430) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 8264843985735028801552) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 138550143057966) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 122610042962008) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1062958370958917688) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 1080947480969183256) (lf 1140973575) (lf 1140973575)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 8707854069482969071624) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 48929945329673) (lf 8043699236229295472668) (lf 48929945329673) (lf 48929945329673)) (node (lf 59929625469003) (lf 990866691188293640) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957033582820) (lf 93462246801428) (lf 131957033582820) (lf 131957033582820)) (lf 3424567)) (node (node (lf 1826971) (lf 1117004865827602472) (lf 1826971) (lf 1826971)) (node (lf 1089990970954113218) (lf 93462716678186) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974511) (lf 882796794214907942) (lf 1974511) (lf 1974511)) (lf 3162467))) (node (node (node (lf 79790579942186610048679940) (lf 8265006115321614434320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 9150449853951027707962) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029609626) (lf 7231754255613330292744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 127551134302264) (lf 17249050861) (lf 17249050861))) (node (node (lf 1224988445433233416) (lf 10201235480) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1663171) (lf 9150548943038434689100) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 7969741114352389636108) (lf 942187) (lf 942187)) (lf 3326221)) (node (node (lf 1269787) (lf 95660598984744) (lf 1269787) (lf 1269787)) (node (lf 15906480325) (lf 1004413776973873164) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 120952453529620) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 6510092321) (lf 95663149137964) (lf 6510092321) (lf 6510092321)) (node (lf 64327403610133) (lf 118760074313784) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681428) (lf 972870983906426922) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3408241))) (node (node (node (lf 2885902347) (lf 8265105194513416765456) (lf 2885902347) (lf 2885902347)) (node (lf 31339772715033) (lf 918839882737614912) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057741) (lf 8117315064743311228936) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 972885279436898372) (lf 2056415) (lf 2056415))) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 12027736546106338197510) (lf 9298167932724164952142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564549) (lf 76973599031308) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 51129237069837) (lf 1080959575597105192) (lf 51129237069837) (lf 51129237069837)) (node (lf 13893197967) (lf 14965735444) (lf 13893197967) (lf 13893197967)) (node (lf 139104127639757) (lf 1044950569250865172) (lf 139104127639757) (lf 139104127639757)) (lf 3260747)) (node (node (lf 56628540137479) (lf 13825065004) (lf 56628540137479) (lf 56628540137479)) (node (lf 135804116164807) (lf 1044942878508122180) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 118753161838642) (lf 16577781975) (lf 16577781975)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p26136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cde39b86ea9e6702e4350868a9e5f0b7426084bf0619289e09f83df02251cde3fd873682bb05742b7857115d10576508856d144d05660ac81b102b909ae15c826a9e5b1adc3b14eb1856a3ac2795c02505d123e6207841711f13c8e044832e9e4305bc0b5832e9e3b20343964f1b8f661c0640187009e3304a40ad476d8bda1db278bc69b096616541bc85b90c773bb43c240b98c7618e427840b7816e003c05c4f1381120cc2787c1a701c13c0e2cb81fd04853bf604483329c8312cc0ef8eb1099638ee3ad87b98f761ee23e5c5050ef300cc0fc476d857207f42cb8243035209b238bc4bd057e190c34546cd87ce040408a46c1850a09fc52246bb8a2e011418046b78ffa1b32315c0ef00dd006e00d85051ca5124e07980b48037006c64e86c10926390416b84f30a1614247188e5506760ba43b087630d6e1aec38b87bf0d9a1f2c315876d1b5a1de477e8e3b0a263ccc7964efd89d2138c02b830a8ef33cbc72b476d83e6145410a803d0402018c79585328c57006c64e850b1c621b042498e4105ae13cc2848e5506760ba43b086b70f7e395c2718bdf1bfe3c440fb85cf1e5a144c28a8e3b1d7636b2313c62b0ce6189a360c0251e45124e36084e909ca124c16982d51c6238ec1a7837b06611af6351866489273c8c360801b193a395c27484e50ef21d8435b876d09263c6c19a44939dfa395c78186c10ef21d9435e87a91e1e35741a98337087a394472b8e550c9a124c0c2835519ed3c3e72b86c1003632743bc87610d6e1db427484e51e393bf672b8f030d821de43b086b70f163c3c77e8d5c9e1f1b0427484e51e313c0e1f38d5c8ef313cc27484e505d20bac19b83e107aa3c5c19946c18036327472b84f30032022467b80210a1638c41698f0f1e060bac3bc86c11ca13c3e78787610d6e1efc3b6801b193a142c71882d30126377c72b854d1bfe3c6c7894f1f8c9a0d2c2bd401b9cae3cbc00d4f0b9dd21d823bcc34706723c7a360c4e909ce0f54785401b9e1e1b0472b84f30a1638c47908f030ec21adc3bc8e41012602246ef8cf7005208cc00d47798a961b042858e311e420b4c03a801509e61de43df831d06e63cdc71d85131e66138279bc4e909c60c22799c1f71bfd3cb616b854b09c11f4e32683e50bc51e460168f2c8d831b042848e550a1638c472b879119ee0d247998f030a1638c42848e55069213a4017801d01f6395c27984e50ec21d9435b86bd0e6e1f4c6ff81f70b9e099414882311bbe3cd62a682330af13cce36084e9005e16ac07b806b04c23afc798c1e902ad1e4636084e9005e03bc058806b1d7e1c860f081568d831b042858e3100563572360c4e517be2f843908ddf0d8233dc1188049008e0034075829703951b060258dad0a1638c42848e55009a38ec28982d5007213cc1a482e90ec21adc3b682ff06e613cc2848e5506920ba40f98e5709d2139479884df0a96390419a87670d82142472a84f30f213cc627982e90ec21adc3df84e11e5f173c6ff4f2d81de02d2793c7651e4b1fc43e94721809636b42858e310a1239542a6804d1c7607cc16a84f31e4e3c9467b834900f20ba43b087650d6e1af439086d90fa6089405385791e5708e406b8f298b56097a792c049008e00345ef8be11e4903ae0cb80eb01613c9e0248047001a2f7c5f0823319ee3c9607680b1032e064c0e54f238a1638c23c8c7911ab93c8619d83491e3f39040448cf69e3b0cc478dc37306f638ec289803f05fd3c661a883328f231e441f283d91e2f39442238e488f231e443f68efd0bc619347284f158d821fb42f14f1383ee13cc27484e317be173c27085130a2a38ec6d68057061a0834788c603026609d2787c5091ca93c3607b806e9e17392422383c49e131de43fd87608037142472a854d0a1638c41698e5703ea0ba43b2801b0d7a39043e9857b0c9a3944783c35113f9006e3b086b70ef201d42a9831f063a10f41b984e3002a006c1848e3b09ce1d8435b87bf003214147298e570a2613842e683c51c913c1600a800f00dd3c0e1698d5d1e0313fc01583e705d93bfe1ec810302293bf621e84471c920b642e6810307751bbe3ed86ee85e700d417947f78df61eec3fb4efb8c7a1172039c087016101c6039800d00e13be629d8ef78c3a187c3454ef585be159404983309dcf3b9c38b4ef38982169c1c3471d824e054a364c6c90e393bc638d87758f5e1dd2777c66f0b72202c776c80d0fb93bae3fd877885ef0b6c17b4ee98d6e1db2773c7fb0f913b963fd872085e30b6c1784ee38252072a3a1c6c90e853b8636087909dbf144c17f4edd86d20bda76dc5351db31aec3e547398d821ce23b7c6bb0edd3b5e28281f89dab15ec769c7790ff61f4238cc7fd0e313b46282850b0a123a1a767c2db06c20bca3c0c5c70a7d1b1636287809d9b0b6c17a4ecb8ff61c5a764c5150a693b1e282850b1a113b160728ec38f6e1b963f286e48b2304b4098801c8b1b1644272858c9d8304bc095801c9d7f0494091801c9d7b18f40b7845c9d77015c10647ff8e8a20343ff42cd856a0b32127c24f04553ae643d8879082a21da75bceb71c660cf47214eb786820d1c7164adf91da2b9c20b8ade9d6b05ac0b783329d673acc72383491c593ace1a1833d1c6d3a8e1f083cf1c9d347e68f8d23068e3a8a68fc349068a347a758c1df0595) (q (ReplayFast.packedGroup 6 0x72a790c6bf0e213c7e280853c9e1f3c3c0c64edf9d8a3c4a741c1ad0f8139fe07085b70dd31ba43f44e41802a01aa513c4ff1f11231e06180e291571a44408c483098d203e3a787bc901b194427d86528f8f07d43e3476d85021db2405cd7b1cfd200e0118a2690031a3c79e47d389f61f4a3fec4fb1e3d1fee15a8e408feb12d47b947f186863a0a3f6c3491e9d1f9646388aa8fc70ad479d47db85a63d323ddc2d31e551ebe0158f468f470b5476f40eb805a03aa366c02b0d991d7e016862a84830aec120422783ea089a112c1f504490c8616b8320899712cc26542fb85aa0bea180c2d5060109b615c826c840707cc101420183e60802121c2bb04850c7616b831c84cb07dc13242cb856a0b2a164c2b505910b1e15a82c685d30b4c17442e585a60b92176c2d305d90ee616c83b885fb0b5417e42ff85aa0bfa181c2d506050ed616c83b4876f0b641db4445896a11121bbc4b906ed1c2e3af870a8ebb1d7c3ae474f8ebe1d3a37ec75f0df91ba63af86e8835b1eec0d647078f761c1a3c3c7bb0f0d1d463dd87a28dcf1eec37346fb8f761bea005c75100151b7e3a886de8dab1d4436a473d8ea21cf235fc7af0d7d1eb63d787ac8dbb1ebc36e47938f5e1e4a3ecc7e50fc51cce3f287328f2f1fd43cb47c5900620023c1c8030f051d1e40187468e53200c39447bf901a1efa361c80d0d851e7e406879e8f0b20343c24745901a1d123e1c7db0fd91eae3ed87aa8f3b1f6c3ce47418fb61d023d4c7f10f511df63f8877c8db31fc436c459d8ffa16723cdc7fd0f351c4e3fd871289931fec264478b8ff61e2a337c80f0cdd1f06408866e8f7f202c337459d8fb21672270c7c309c11c563e084e08e271efc27047118f8a13820d6c71303591c3e38881ac8e171c540d646c78e1e06b2361c70b0359002e363800a8d7f1b0c00546b98d7e002a35ac6b90015132635a800a85270adc1494295856e0a52221c4b508850fb625b83ec87df12dc1f743f3896e0fca1f8c4b707e10de625c837886370b5c18d431f85ae0c7a18cc2d706310eee16c83ba898f12cc26444c589661312186c4b3098d0b6e16d830c9b6f077c6db42f585b60bd277dc4bd1df53c4e0ee8f389d631a7c75842df85be3c82780c2df1e453bf616f8efc9d7b0b4c78046bb85be3c4a250c2d50d750bce16d82f288b300d476743c789423af2128c2c304a10e1e2608386877f12f422c42ef85b60bba19ac2df06690cbe16f832e865b0b7c1964273858209ca13bc2c104ed0b8617083be853f0afc14f424f8116093a1e0c2e1078d0c2e17083c085bb0b74185440b897e102a204c4bf0811101e25f840684e30b041384275858209d2184c2dd06110c1616e8304860f0b74183433185be0cc2199c2df06650f1617083c4880b12fc20244d989761362230c4bd08c1117625e845c88b712f422d445f897a117a75ac2df1d69034616e80d09f2f14243bc4f6385c23d8a788c2c11e213e5608082631e6e04527c9c1491f231ed437bc7f50ded1c3638681ac9f1f00ac1754f8d9e8a0baa38fc7f50e3d1e663dd87988e7f1fd439f4f8b9f0a17827c4c5e11f0f0bac7c2c7690fdd36fe08088d89a6b34d46df4f83848e3d76045822e9dbb1bc43f745278a4e147c311430d8a0e3b72068c0570a520c32067c0d1019e0072175c2d305d5004e00984e903f139be16085f9024e09d26dbc4b30d3e13226bdcd7b07960f7c1ed8d689af735ec1ec83d51ad535ee6bd83e71cdd34de69b8db7114209ec4c24db7850a3d7269bc8d3148609fc4cc4d359a6a34dc1f38db69a6b0f641ea8d349f0311f44d24f7f805e3d9427181f89efb00341064f7b82c2062a738c3d91ce13de61f383d91ce53dde28085409eeb1a5c20d847d1306074c3de818b0e131d7c38449a583be26927b9c1670c6e0eac22144cd896613324e7c41b0822273a17ac03105e93dc6160812704e13dbe3da87f38fea1fca4c1c4b303a611f426448c7918e260c44f827d1139260e14482831305231e1458281050e231a7b6c51f0a793dae28481f89d3b142c01b4e7f9ae639fc1e68e769d0b363474283d71d393706339867b0cc92366169802b02263d1417548ab91b222aa6dfcd3d1b820f5c6df4a4991ce017443649a589661a7c2648e3b0599262e0d781b902a51f1e2a6807909c208943e387278ea21c9a46cc8d9050a09ec4c548d9934a09fc52448cf836e07140a948ab919e22ac13c88d89ed33d847b24f67897e12ec21a4f65809608327b1c4bd097e0efa7b0c5270a461a2a131c1f704c53d7e0f0815287870b841e14f5d919209e44694f5b8a2600fc7acc53500ca1f34369c7af0da53d5e16e851d06113bb628f82088e5b3bb43964f558aca024c1184f5389f214d2173c2d305cd3456430892b013627f24abc8870136255a44bc419082e2b12419c8971066026c4604d119a22051409f8cc89a2333dc09e8cce9a0334046888d070676349a688cd011a220ce46854d11867e340668a8d11068a34027a8cc851a7e04fc6ef4e8386820cf47414f4f80523d3627e82ec8ed31ebc3b44f4b835e06e40ad46f18f5e1bc27a4c28b0bc13d1e1698347030a3c043668f458ed61bce3a886f2806f00dc0fc4f43868a0d1c6334f4189ca139c3224ebb8a523aea79fc80110061f7a79ec5970ade16da79dc69305953ce6259869b0995) (ReplayFast.packedGroup 6 0xdec77a509981ee01b217dc51305f53bf62238efc97730fd45dac04d05b92eae0408553063d2e9e2678432974b170c2c64ba3899e12ba5bac34905d1297e1ae82ee8a07140c1774a2f80620bda1b6c36d05ed00de85080368de30afc1619098806f2e9c15f86790d0a0b0c15e8bb9214e00dc3788bb50c46184452f8a2f04422e8c5a5c22d04562cd6272800f03f11bc601b8b4b16ea009c5dc8ba5174e070c0da82bd214a3a7476b8bab005e13fc59a81531e9204f444f403796962dd40138bb9174a2e9c378803717691bc65a58b75004e2ee45d28ba709ee1bc41f390a2a14f2ee45d382c1214e42ac8548bb50c2227ac13c8972a153429c8558b4b16ea009c5dc8ba5174e00de28290a9006e1bc2855cba705820af44fd89e305022592853cb4b16ea009c5d28bb9174e0af485390a90de23d244b250a9977213fc85150a78cf21a1431190a58a0a2ee45ba803787ce00dc5d550a39d3a2eaa850c2c3057a03cc12d509f857e0b0c80146f18b9e040484f82630e761cdc37887eb02260a242f0509f84fa09ec84e4f498b9e040484f82630e761cdc37887eb1e92044a84fc27f050242760898edd0bc1426e03c80a8a133021c11550978a2600fc180509586ca02da849c5cf0bc142462e3825ca11f140c17a508d85820b0c845c04b040d41ae20c906aa1130adc31987be9fdb076c7f650878c66194a842c4cf073d420e04e81cf0319404e0649012a1030d246b5507f807a00940328f2d05cd41f60ba864308b93d3e3488f4ea0f71aa431250798d5241da7e6cfcd05950a4e0b08633052541de0f284d8a0eb1a7c838507383ba1ce2838c1dd099941be2f8812104d941b61109004a0d7047c2f583eea0d3122c404506786ce1632832cec104e92b962ca85b69447328c09f8d6282bb2b940ae8a229f8b3f142634b27850604742f6826c95cb0574593857315c9418e8318e5d0c263aba831c60f0c2a3982830c4191569417e4718897912e2ad282ad05511cd2466234848312313e9e2978fa6a0bb04cc2054ff783b23fda82dd05b15721084470505b882a105c4734e938bd61862734cd010fe239a41a48e92a0b3108456f41078212041c0e54e8f9d1e348c19e8e7c9cf315c42b68a2a9a3f347c73c5057883a2aba82ac41b11bd414e23f9051890211e44a8504f8d2e07642108ff6a09b0afc0b681caa08305bc192845e9f9704848204f9183be3f2a2a2c7bf1f21150e2a184e30a893c3e0e786e70e0e3c3a803c0c3039e1b0e8038ec301c104e60ee84b301c61b8437286c30f6e04e4266504b807a080a824c5630461411e0e99006a08b18c43295039a072062a821c13308113d3e2638f4f0ca13f863488fe0a08317c413546f58dea061a81fc68f039e15bc81ec09b1cfd1e2638587889f37038c7cd818aa0771c240c650398e0e1d32404c1610c6620240c650378dee1b1a7e9c56f1fa540d601e85151e414036806831ea0671b7c3b550319db21d8a817c03505b540b6024806aa0573d3c26342f180620bc2814c52505b9409e380818ca04b049c0ab502389ca08ba810c7970f69407e0858188a03b3b0c804501b9f9a3ac280cc1d500ba038a80bc2cd031a1c1c3ad47398186038235cc7390d713c0e2cb8f030e5a16da0b5c16902d600723c2c7851f231f742db414d899a3e440a647d78af61b7c3eb4ffd8d263ff280ac6931fd917ee2fd868aa027166c1bb42418b360902808c5cf0e25403e3ad87b9099940363628710a017073c2cc9006a0130304070500789061a44265500582c218cc14a50038ab608b2771c4bf1dc5400634982cd0ca63ffe3e287549ffb076c04f8fec9ff71e1c3e04ff988563c6279ec1df1e793ec67d885b69fef13347c8814a9feb00d41784feb8d3a3faa7f9cec309993fc678e86e08c6f07040a944458c6e0c4422246fb85961bec0a54fc781920de2374c6e901c1203624185ee8fa307442418f3c8bdf074c04d8f131f8e1edc0d386e501c116663198161056e120c34881d309661ec43d987450e021f1414a8293031606343298651101a01e42a685cf020202742bc87d11dca1cdc389822504c617bc2cc87be9fdf049c13a4fc38b2a3f0a7f6c2cd1f9a03827f5cfd51f6a16da386c7010e19202632987098e1220227f4c18d1fcf3e6c0704fe5824e09da7f1c04b04153f867b984ca9fbf141c1774fdd823e052a7edc69305993f660b7845e9faf14a416e4fc783a63f1a7e4cfc906ed3f4e3478fd31e253eb631988010b2e08843ee8f1d0e8a3eb41204667864616ee0ba864308bd16d62dd86670b693f560e88fd09fa71ecc3db87c50fb23f3a7e8c69d05993f3e329866b0b6d3f36373875a9f971a7c1664fc9861e0dc27e3cf131f8b3c6c0c64f3d8d3e3cf27e1c0c306ed3f0637280e29f7f1a6c2ca8fb10b713ef63ec85b89f7705840c64fb9831a3c6c2654fb78c7a117a7dac75d0fd11bd638086f49f6706a40a34fb19f46133237dc6fb0eb53ebe0a781ca9f5b069c14a4fab809201ba7d4c3ab08853e9e2ca85b89f4b132c7d1c7b90fcd3e8607b80709f3f166c1214f9d8a3e3d927cdc6e50e093e6677087669e7f3cfc3294f89898e3dce3298f4f8f8a1eca7a6cf131e8f3b0c07140ad815a067a79ec2cd0eb61ee42654f3b8ed21c42795c7bf0f613c8e02e809b01c93b160ee809f1d8a132a024c0470092))) (q (q (ReplayFast.packedGroup 6 0x8c2087c317180644c425d84bd15a212b40bc8317180623ac1b28b6b005244cc61182db067612fc3ed876b0de62e54896810f186203ec1854ad1862e300c475836516d600a48998c2305b60cec3238c5115061f6c3b387c3062e300c54182db09fa2b442f14a8387ce2e52475c4bd097612ac254846305b60c5c601913318460cec1578b9522522b5479e8a7e862f44cc61182db062e12ec25e8ecd18622c342318a8307560dac5b5834306ba12a42558ad5055e23ac53f840d13490dae25d84bd06d606742554a83961a3b346188c5105b6159c54183d917292a0e25e835d15062b4a586cecd1862314416d85672266308c33f8677097a310433283d1087e193458648eb9d9a30c44758317038a06dc61d815507d63c546094ecd897e12f41858f630022139c7664f15897e130488f44599e2a1d9a16dc2db16d6313425f84bd08b230c41858f6317aa2e5400880fb0b96139c628836f18820d9c1f282f718063b7627f88d886df12ec25e836f205e451c25484ab1806191c0bc84ff0bc63b74366445985b62dac626845918820dbc890445998a20b6c5b58c4d2266308c25e843f07a211642838c0306720d9c569445985b62dac6269133184612f41b3845915a60ce4601514186c612a216dcc4d22820b6c6205145867a0bb21b4c4bb097a2c2433b86831876188420a8b0a85b731448a28b95004e0b6c61891490dde1d9c75e8c0306d244828a4c103228e009c25d84bd021e05e433184ac85b7451c25f84bd0616004407d82db0226300c37787671d79451e25f84bd07ce0f646018c3105b600441855145a266308c19b833d1fbe300a8a1c3e1097a2aa28a0cc51172a2f543d78e9d18051ff611987fca27f13bc1e05133897e12f48998c31098244fc19a8019061543b6876876aa27f44cc61884ef1ec544ce25e84c122662dac89ec3551e0144ee25d84bd12a22c342358b12a26744cc5ca5139897a130489bc0930aca0cd2899d133189a448e1a99122a26744cc896913518050d5e1ab88faa26b0d3c47d512d804e040c16c83d7225a1fb2899c185188205e425d84bd095606141a88c40a25f191c256511b802a02c2475c8eb163b30ec577c4bb097e10ca475c40d11d62e52568c5cf17a92a0e25d84bd095631344788c0311f6308c1a1819d16d523ee25e84c1065e0cb400784e505ed23c6895833b1845031606280c7099123ae62883170cee12ec3418c3b0c420f7c47b841511e521de1a382ec90473b742f142418192090218bc317104631045ca83e518a1208e411835d180644c418b4823862e208c25f88eb1175208e47d913118050c5e25f88f110460c5c601887711f70bc4467487786ba208e25e84bf160212ec581867f0cee06dc0df8c4108ce44bc2358ad1163a25240cf83670cc90c5e18b8c2306a212fc8958ad0862f118c25e84bf160212ec58184c115de208c188831715a221dc582859506c60d946268b6b0fda00a43b586df11f61a6c05284cb83a623bc26548778b5612fc2608aef097a2c041888ad108c612ec581839906c60d9443b8c4d16d600a488d809b1e7a25241558a82a26344a45ca512f897e12f4234847b16012c7625f84bd160e119458e512d9e8a043a3cdc4250f361d8a895c4bd09823c048918b6b06923132894c3e718a13ef625d84c107393c4e34e859503b62f267de82ca91f71a6c78988ef9f4616e2475c4c1097e23bc25e88fb11d644ac894831116d6313461182331dea2f227decfbd0eb144a626084bf11de12f447d9123225144ae26084bf11de12f447d8f01225323ac1888c22912f181c25d84bf0842225a893c6231ecd44960178f6aa24712f426085590659448625d84bd0cc612a288fc04d060d44763488654929711a44a5511b8a96434627e90d08ba3174431982649faf015c7eb51198d4e18a288bd0310a65445627c8615042614d2865c04504011e4e03d834121951cee3c9873aa22718f41df51118ab6162a887c559066144362ee856d0a61442e2b28332a213133c1ce510780f60d0c0535105887643f4353868aa20712a40b784aea20312a425790ff82de118287ec43b0bee10ca87dc76f05fd43be03d854b21dd43e6289803f05fd43de28a904aa1eb144c29a50f381f2072a38cc7190d6943c685483b6a1df0d0c18e50ed8de6044a82ec60320b943ae27284e306f60c24874c01506613b5603d854b06863b5418e50e7803202d280bc1d1202d439607980b6a1c704142e983baa1c30cec2a5857a9dfb1d743fc435b86b63bf286fc6990c321fe43ae82caa1bb1a6416550db8ece0baa020c1f300fa01040054f37820200ac0898f3704c540560ed9014a1b31b243b550d7827a236286ac0150169434e0088019016543461768f270af1433e30885e0a19b0f9c17547fd8a9a1ff2865c43f063d432677482fea18f142c3bc50b1804a0bac7968062806f42c401b50c5842e00943b587630daa3b6403282831ea5430e36a8064a1630b0416190b105820b0c10390c1801a07e2107c22d041e08aa85fc73f0d8d161e2758586a17b14341044e93823e3a4c3fbc7f7029142ee2d58532a17309e452d50b78f8617826dfc3e71b7d42d601f813d00c942ce03c80a6a163138c10450af8a9a1c4a856c553063942ae2758330a1533b843b950a78ede1ad2107c4eb002a083a852c0150165428e2e3839ca143) (ReplayFast.packedGroup 6 0x1bb60218b488c13077476f44b183ea13d4857435797260d5c5cc8ba10c9a19fc33b8665006a1a0c258860908ca2dfc3118611163118265d080350cee1a0c25e8b7f0c46184459244b1974200d433b84bb0d062dfc311861116510d5e0218f971691010e0219123008600d45cc860922722de427a8357170600a41a484b08c13010c89c8b7917322e4c5d08609226a2e0a362c47709062c222b4c5690a6112c6174854d046601e41a48029096118d68188f528c1b40c4174460985a60f843fe8f270fd917a628582f48aa305e425540a985da40cc05444b1897612f4258454f839e3e6a258c76b0eca1b7c79280a90af605e489744ad82f212b2221c515007a085410044418ab608c21f6c0f7073d031e0ef869f059638ec6db404380862e2406383ed170600a401a84f9067a0ba43b08eeb08820d8c5cc90ef06ea01ec2a5831f0eca3c943b586d51dd21d3c5968463097612c425e854f02f2058c256864721c215d404d85ab088603dc599803f00c20c040e6811f0e1a062a2a7cb83005200d427c82e90ec63b643b586df0e9e12ec25f80a501ae110c2d585310c0e10c45c786150c1e3592221c4bb09820e92220c3ed170600a401a84f9067a0ba43b28f250ed61b7c03d84bb097a130425584a9224205e43238b99014a152c221857487db118c1ae83ed068644845cc43ed897613041ce839f152209641d7cf3d14dd031e02180c717060de62858a5e862b13241d98712818f010c5c48315098212fc5c280d116ee07cc16b80350e9e13e4014833d05d21da418e8b990a961c442e58f6317160ebc063431d897612f43319140818f010c5c48315098212fc5c280d116ee07cc01a874f067a00a427c82ed0ed20b5c3888635098212fc5c280d116ee07cc3a7833d005213e4176876905ae1c443b08eeb00f60c743b28f250ec63b6406385750a6217645d040c7898212fc5c280d116ee1d3c59684b10b5a16bc063821316fd031e3b18ed90ec23b2c29a85e90f821e1c1bc80c70192080218acb8507da2e0c01a83151e2a2cca18ac33d098212fc5c280d116ee1d3c59684b1062a2e821f6c4c1097e03445bb81f300f60b5c01a874f0ba20d745c5912117322e8427a854b06861734806431589ee00f410a802100f60ba43b087631d963bac76c820304020c7c18d85350a6617b406485970aa218347fd83788087025401a81b7037e2e4c5c4819f0d8a1bb45d08b93170602540db81bf033e10340218ba11726450c5c140438e9e0f8427b802910ee1d9c3e187611dd20b5c59684b1087e11045bd81f70b9e424c304860d0e26153c18a87c10f321e241f683ef00860bfa3c4c4bb097e130457d846b128d1d3e25f84c10a2a144c5bb80d117091bb65d08b9317060f8401a867709761a0c25e8b8f0c42183c3768b0a8d8b2e8436280348ddb2c44235894e8d8b13dc1a084bd1d9a2e2c21f85cd07a21bb45c285130d8a152c5cc835f151d1bb625f84c1060a0c1c271850d001a0bdc362835f0a962e62375c6eb0c22183c5f046eb987e18545f541838f120dda06dc3470052060c06d80a48d8f030c0ee8ff301c51b1621f82d70f261dfc3628ee10e2200241dd4507897e13045d980d1181d110e06b85ab07450dbe775876105d10db625d84bd08e211f4570436b805202a436f876b05d10da62ad8588862f3e8c2db42db89762aaa087c4190a6901ae25e84c1227900d625d84bd18a201ac19b8035180644ac27f88f11846313419c833d18822dac54184ab095205e43238b950056043c6188f6317aa172c1b7410f8b9a208c77f403580d60cdc25e84c1021e2dac7808c23006a313419f836b188100d6035810f006a2daa087c337021e04d416d8c23068631342838b95145e2d0409f8b1c85b70cdc47d406b80d60da201ac0350a0e0db20bec0f3073d01ae035817d1806043c33b8683081a188418b836105b50c5e3418677081a1884221810f09761b1a035c443021e19dc25d8683062e30ec310806b0d8f106420b8b1080d705f4601844316d61b1c18b8c3b0d0619dc310806b1846043c1a782db826a12ec25f82da80d7043c09a84bb097e01ac620835d112e2b7a035c07b1e2a304c16a8031021e04d45ea8b9503ee04040138185022a1bac37684c90db200e405280d700d51b1e5a0810f026a2bbc0878c3b027e2e522e8c4bf097a0c2c7b1801709da3cba221cc51021e04d425d84bf172a0f7c2198c3a82fb3144541817c86d330ec18bc10f026a19dc341912682fb05f40158b9482fb043c09a84bb097e05f43038f671876108483042dba0b22b720becc5102fa173427f8f8b05d905f60be8c5109fe0bb43b387c30ec21cdc3b5810f165e12c45ea8b950083173c37984ff05a61b3408085e30bc207340b185d104ca098c23b8443023a1e843d2873f0e9e1c2c5938041200905f662884ff05da1d9c3e1876b0de61d8439b82d3021e2cbc16d8bd503ee173c18b8c41172a1b3408085e1039a05f413183690906178a1b4c4bb097e12c425e84c116362bf4090906b018a1e5c363431798a21d9c3e1876b0de613fc18b8647097a2f5425d84ad172a05e4366431798a212fc25e8bd50b9e043c09a84bb0bba181c580843506d10b6e62884ff05da1d843c585cd0776040c5ca410f821e310416d913318460c5c601833b17aa2e5401583e3020243b43ed48eb89ca)) (q (ReplayFast.packedGroup 6 0x461c8c48aaf08262ae26b6cd7d07aa35b282ad055088a238a8ceca65044228d280fc69d0b6d3e8e7d185b49f731a6c7d84b0d82162c327c8c1cd203d224e0ef869f099a38ec7c845b38d3a16cc7da8fd08ca7462c0eb81d11125062e31981610316194a407d047101e4012736c55d06fa0cb2734c1dd1f7134062ed841b08f63d3a3f8cd011cd21fc41a583471cd93ee604e84811f712046346842110211ffe3ff90049fb3126c7ec519b805a02ca8ccc42b02ad465e0eb81cd107146561b28aeea327077c266513d89321992852c0452279111609a9055088a107c55547e9801a4292384c67d0d021c2237ec6fd0fd1464672e8cfb069238d28c7c69d0595463653c8ac9051223928c5c1df03a607644475189883e1064553518791be238420888e6a30b11ac23e8aa8a3072ea482d51818a420c1282fc1ef09b116a627185a8a0b7416c82f48d791ae0734493517f8d321a74564517d882a29d28b7c50122dd16a627285a8a2f715741985179810a020c0e55177801a003c06a455f8abe08ba8bac08f039511162228ac4a063042c2448691083a40c23ffc7ff210d453e20e847d229d45ce0b181aca2d7157c1164f75806601ca4c1c983034a042c7ba5081883a22ca77ec5190a7d1f8e0e887e31dfa45aa81bc4ed09de16a23fbc11d0bda1fda097c27504e604bc1054f939f26230481b8a249f2742047c98a18a2e315542c45031839a131c3da87b30dee1c04818814885270a4c0b09038a2df146429d516d8aaa162a8b5c68d0bb618628b4ca0b1166107c50051679caa38c41a48cf69f27420481b88b8930710740ec810b1f26260a840c41f083622f2667cd872102333a8b2c16f0789458e33a86810c45131634884c4a2c305bc0cf515f8bb61942262c47f098945760fe8d34928f251c186470988c206e4205418b8e12062a8adc2a1132145662858e8aa2af042c0c747f78fee186232ac5730916063c3848654a2ab1a5c2665153813a24528a8c019002e03528a7cf930619447623e830ca05707343468483084240ac88e4f1b82420fba425c1d903aa212a4a3cf1b128d432e2978ffa8ddb00fc84b86ed00c5128625090ca87570eac1f7514d9592107c55640cd83c603328a5c483018d3fee0ec8ffa8b631a542d8426b823a09aa35bc6b70d693eee0e98fbaa293117c1df81710785451e34d84cca28b1a6c26246f5839a1bd40a450458932117a7ffc7e31ffe4112582c4171609450e5298a7904fa2b228a0c5ed0506186a7fdc69b1ff6133281bc41d08422872759d037029128be7598cfd19e20cec67a47bf8c921efa274c4e9145d44f628b8302a26b0cec3ed4ff386aa3fca899c13304ed44c67728224a197145c8654fc98f721e1c26284cd08c6068c7e4512f9d4a34841a48e7a8343041c1e2419182c640ec822418f831e06840c85031834a062a7a9cf5320620b92896ca7914a609ec4724f3787ce09a42e78f36a257014c10650b5810a42d256bcad70ade2b62894c56f0ae22a5a893c49d0cc905d60ba829ea243015c105511b9e5a01a288bc56f0ae2270283bd06120ee02da88ac03d205d3b9e28a84431dce14ca87bc05507fa0b7282ac44520a943866b78b251b2143662f6811d1d05435e34b81d908421332867c00d223542d60c980b089431c6c3ba84a0a15f0d0c1bb500f83be403a720c00f1c81423614b8230a0c3067405b500f8d3e403c75850598c223aa282bc0190161410e08383c0a05f00948175041809a3d5a817c063201b3cb43dd4f6f9ede13322d8c5b10c361fcc3f04ffb8f6e3fe63ec85b08ed31da45ea4087810e02d23c4c025007a110c3c48062937b25c44de857313ad3fce1be86ba9fb7173c5134f9b809a0c22132c5cf020209927c5d11705d13da65ea90d908853d9e08088f09ecb00541174f6389f2435a749c4191d2505360ec814c9e47073c79147c784661f1a797c4f7219d3bfe0148b749dbf42347b44db787b62eca6c5c0292289360e27c8f8e98a3145488a4877805221da626c4fd21c131060f48152888b108482b416782ce111261dc1db20110896119822486db121c1b64c31842a43da611c49f2081304e0e88fda980707ac7fc47ed85a61fb25eec02f1dad0f1e25e83c697ab13e43dd422580f215341124bb389fe0baa5d8c44706652ea630190429733146428d868a84d717b4135419986ca006400880f1033202ca5cac16f08b92de602a830696d706e40d8819e9683127c1e24b338a420c22597c05103952cb65638b27956210744744b2587c20f9c6c540cd898203340e5482783a2076c0eb8826963b1ea43c74b0d883a11f46c147fb8d3e1fea580c56f0d1e16da577c1f10d62136256fc35115a3024422783329507021c1184a5f8d421882517cebf02a5251e0e9818c920707447dd48ff8a160bba478c5cf04c5225e55384171555208e07d83c08c5700b4025862a8f830fac55347a5804642d23d0c01906691e4e01781f88a0f00ac17587610e6e04041318b2711b103462968357038a06dc3c981570a26145428380d102821a0c29686770c52185425d8903097e23fc20788f68f33233c577479395de071434182750a26145428688cf1e2a3d945d840d1897e13045ee80d117511e2676586ca8e9f021c11746ed8daa1dda1d1c367097613042e280f307450d5e37683570e1b12ec260836502f9) (ReplayFast.packedGroup 6 0xf8461c520f830a1dfc906c7ab091d0dbe014836f23f1482e25c84b50102154c190520989d6162a8fad1fb23ea4802310c5f70c41481e25a84b3093e129455e52058472097a8fcc4b9096a47e2900c4b5096648027ccc3d505d63e641dac4b5096e17341da4b1d896a12dc2e683d1240a2c741da5205896a12cc32683d10919480e044801ca3ff12d425b83d50b9a47fc3ed52018c9a12328ffcf99076947f63ce8772a3f712e425a854b06310bee25c84b705f547e603d831aa3ef061424751f59dd61e9a0b2c03f05f901fe772807f044e059426451f38ba6098a8f8c54b063d43160108062a097145401e8761218a3b2c82550218b2a11f42654069885a01a21f8d14720420fc2088c0c9022147be017804b00dd47b616085f90d15442e049910a8a53015c29451eb8bee188a873c01121cd03760d480dca2a7027c8a945298a520c22204c5ff0811412614c9048a3d3242c02e8890a073058481c9004a3cf175c2ea868aa3cb0d1c5ea51e38a3e083281ec8db10c201744d4418d839e026c0c64f9f839e40f25f0c0c91f3d2f7e5f08bdf039547862fa85f309e13f360ed8fcc883317ac20c861aa3bf076c02e8fcd9f9a038a8eec69b20e1476e34a90710f6a1edc3f987d90c2e19b42dc40698bee1022033c0690002019a8ecc5250d15475e5cc853aa3ab1aa421784d89d3f0f3c1f08e9ea3a30e5c15591d0a3a73d5412851d1872a0982028c051060d0b360ed82cc8e5b165c2db872d0485045e11081168223166c80981110485473e7e680e0a39b3f5c1284f879f0e3a228e5c5951f6947261558260a373138c2758588a32f01340374191839e026c0c8516f8ac20cb229cc5570b1114de29c85370171045e120901302231e1c39a4003822e000c08844cb8d36132a8acc3e307ae345a899c10302023832890c69b0d222a1a77fc4fd1dfd41160ea91969fe718f482245bd8b7a45ba135c28304d53f1e28491589e07166c7e34db7804a36da611c60322652cce2949120957315747f94aa78c82308a18ac2d90629060e25c818295030aec7814a59954e46e4562840f157129162d385a104b926fe4df8a59148a2a0252cc279050e2962522c281148923be47791468dbb1b74521cb3305020a1c5214b3394aa09e453d438187022cca8e1d1c32396472454051cb850e0a2c46a51c9850a23b28dccaa7083646e2553caab155e105455351c59172286420b8a169177103c20e88baa347202c6bd83dd0792360247ac8f5161d32be0258caea34312348aec7a90ec93ec623a848116113e96048845302ed029e07b80a69a070f646814f879d3e0f5c6c84b0589fe00ac1f38f870bc9029e2df80a68b6314bc2d843178d360c5c8a245238a46082247acb0511ea23f620788fc960b10745824c798d363e942db46dd933226d413e89848b6726644da82891141029e07980d70d0216cc74e91a1055a14648b180a718f2457412e8fb104e608e426781590fca3f4436e8c5d1942329464c8c8f193a183c2e78029238931e605382b1072e0ab463c40a78b6614648b182ad01e6191c06b868122ba09747d882730b4e0e7419b87d7234641543f28cf71cae377c72a8e53193a008427b80a68a3314648e0c5050a7d46f65038f3d13e13fae20d8f80991727c43fd8a0698f3164c7f54c599916084c63c498798ca084c62c48a39146266c13d89868dbb46f401091c1044a08cc39286dd21660d248c882151b5147066ca82151bc546f666d821519f526fe4df899b04fa261a8a7c96511360a244b94c81a28633041098c80a287085c1088dcc9fa3328c6d88e370f1239727d8c24904b919d60e9810b229d16ce33a8fb10cc6417c34091bd14be16cc0ac90548b6719d47d8866320be0ac41568681237a297c2b3915d0b653ec67d883970a1245b27dacfb51fa1407e7da82c693a726844c4827d13a53ec68de9163234516ce2c986811f6247042d982732286407c8e3c1df238d47068e085930b66407c80791c783a6249280fc5931f7216ca7dacfb5203d42b604090aca38b289c1f383db18e5227609e826911393c860228f20a387228c4df82891335356e6aa8d6507aa356a8d8c2870502278a46cc10307ae2362659c0251fb532be291820a994f00945134789842a1e22638cc7107ce0f5c7274c719c720f647174c6f994e31bc63883d518ed329e65383e707ae32ca653ccaf07b2329a7f5d1b11fd5470656191bfa01e29e24a3c1d3128d3fae4cc89b31fd6242a8dec5192377140429f51b988222ad28dbc41d14e546d655a841311c546ce1438a6e939f26d44e789aca36326a44d9857112cd46be537828511b546b66d68e53042a32728d5c999201e26c22d9ca77158a2b0c2d989349f6326d44cc89b313621a640ef8fb08b67074429785b2a35326d44d884211141457612682ad04b9292e5258a8b22ba28c28d3c4f509fa39ea88dc6750d02189274bc7bb004a446a73ace971cfa3a2c1e58e749d2f3a5c1e483db1d413a5e75483d51d2d469601583e7144d468e21d87d783ce462a053c54d046601e43eb80a68d132a2c46d841f1529194e3298688a34319f433a866491df1a6c477446b88d62b4a8cfc161202d462e0a98159025210c23fbc2830fed461e34d918691af1a6c0ec8fb08e971d2c39982408d13462c46b46878d121a1c8c4c1070615461e2b88fb09afb)))) (q (q (ReplayFast.packedGroup 6 0x18470783b11b42085401e80210a2a13d470a860f0a6a1f343698065028a37e2004c0610cf20d2427a834b1c220d0c705833701ee1ad41978331210a111c2758e0f1c1a3e6c0048e088d6b0d2433c83431c160d2c7088061076236846f38dd300f214540f9833706e60dec70480450d6a0b542238bb109de353401387a30eee31c400547a386060fa417046b58cf20d241d88da10686382c1bd8e09008a0dcc1a58e1100c2379c6e9807903e60b546a6802722661ad43b787a29bcf0cdc27a86f117a2159477a90a115be2ec41b9837f1c120bfc70682391c2632446f38e0f0013002470a4de781ee379c0384e13a1f23bc42214de782a23eba6add05d040d0ec633c83490686382c0518e09066e0d2c70883b700c21bc45e883b109d63d8419884d10b920dcc1d380d701ee324401f90f90eee1b5486286d9842e37e21d8c0610cf20d241a18e0b014638240fd86d90e4a0ec46488ae581ee47ba559cadf03950ec63ba851305aa13d41a583490cf238441a18e0b066e008401f90f9212e0dcc0888ef5065e374c22381f500f21f1c70683b10d7d1b660fd8343069219e470586d7041608247f18039002e324436786d905fe374a36cc67906920d0c70580a31c12018487c876f0042144c16a84f5069638440fa80790a9a1ad438a85cb0db20f141d9ce0d20ba0ec41d98ab28db3111c70685cd1c291b3e1a183490cf2382c19b837302223bd436746d78cf20d2411c82450d9f08946e94061869219e470980611b42154628f83eb8b8e47021e6c343069219e470580150126082c6e9823904490ede2b0844d0665028e1bd852880c319e41a483431c160cdc030837f1bce03a41d040618cf20d246a68e13069638441a18e0b066e2b947048517008a01841b9837d0146374c2b2809322162ec421e844d226638342e383b7074e133c70783eb079a43c418143b79c1a353489986f117a203dc64885431dee383c40583b685ff024c2b2822e81470d2433c8e130b8e0cdc1a48679069638446a6802715ca3824030837300f20d0c70582ff0466028a17fc0450a2e0b540f990fb0d69028e1be9133088e44cc07d86f117a2028c1d384d101fb479c1e240a386e6011428b802701ae0e442a880a321921b5a030c67906922b9470480450a2e0b540f98d4d004e2f341a58e110686382c19b8ef51ba608cc03c854d1ab6133c7078de70742035c07b8c91027e018436586cf1dca3ba403f84c90db2089417f80fd014608ec11e81810305379e33c83490b8e384a6adc67906920cdc8518e1295cb19e41a48e130de22f441a58e110686382c19b837b1eae005402a832f089e072c2698ae4995f02341bf832e95cb0cdc851478189da139c29d45dd889a45ba2b4c5c70a850ee628f878080130fac28982d50c1e0f2c2e683b90012001418087731dd21dbc3e187c90e2a15a42ee42f7a1d60dec17b800d001e42ac18443b98b9a144c27d83eb0c1e0ee43c6878b1db21fac88643b7807e0fac85483b68cf30cdc47f461b888e0f1204bc0c303a20ad425c918f1e261d6c8b980968af717e47f243778822186a04bc7590fb21d6c3c386e70d3a076c5728595018613d41bb80e10a96026c04b857b1da647c2135c11d217e09aa0e3c1c3038e19e40da81bd05821a1415e8bdf02ae18943f24c7181f60f1243bc3e110ed07fe39b81f30b9e040438984c903fe23c22fdc4ef0789068e25f85fa81cb1734081909c81bf037c0d180e48e170ae408e870a989302842b98236900b20143ec8b00988b13e48584c1fa3d610cc3134c058412081c2758f6497ff08cc6f34bfd8b8a16320d0c0d323ce06825f8c22b011645d25f1c2871d612f6e6388d5a9497292c4d44bd39e2210da5e7c10523e52f1e3408caf04ed2f0681980a496cf13f427c84ff1d5d2cae7188e4907ae357258bc5710ae62c5a514ce79145215cc5954b5789d6139429d4b3997522ccc6114977899e1fc238cc71904011bc615e82c30cf22f3c01b8bdb04d225dc15f82c10d0a2ce412d825d212226044b082211782427c60283990c461bc44df4977806e0b041618bdb179e09a44bb8b39806e08441098b3917ba2ffa417c37b20811bc615f8f550de22fc41a18b568747075c0ed882e86af15342bd4203927a2b642418ad481a3145413482130a6a1f24765873704060014131406b97a63a745fe806b06ae00ac01a80d109f20b4c1758b670ec2312491083a3183e44e48918bc7096231121d1c33d06760e8a5e9ce9d244a2ff25b3ce9d17fa01ac01a84f906ae00ac17487670f862d9c01a4b9383ea01e42644b6798922f8c9108f2e80d73a745fe922717a6307c0358b67224631141a48b9297a73a745fe92270f962d9c19e8b93972648949118c4909fe488475e87610ed61d9c39b86f30f86044c2f08bd317c60a0c4785225a44a3122913c5051d3a2ff4014877916cd3c860f98f20a44b0f9c5c943a396ce0e8c622522382022f4a910c5cf17a50eee08183d90b9a0eea6a7d2211aa60f546a7522187ce0f5c70e521f84aa0e827a7c48303a63d3a901c46f0fe93f160e98fc482e305cc0b8503b805a480a0aac1e102a9194681d8650a43b14745da417182e2007290dc6a10c4948660e0840a88c306ec2305217896a12cc584463f8c7e190427850a9a1520bf27ccc4ff1f31485625c84b315e5484e01980b0a423) (q (ReplayFast.packedGroup 6 0x18927a6c0c11e990636380818c8e9708843a5906c893f31842678c62815b127c0b780aca1e314042c448bba38a22ec45e841314412cbe02a8b2e832311dc0c84f0f813a3c3a875c47f1e71436604d8feca1970e3c13040ad83c602b2864c38f07220982680c1dd1a013ffe34985731ffd3d360ee8f4ca17f00040028112a177103c449503b8a3e14fa290c52123b1004e009903a8c7f004c31f4171802605c20b5c01302d514de0098536a163004c8f0506580264192799c0131e6502e600980b89d83004c7604ebf80263afa2c8c0130b210076009801c89e3004c27850a988c62d026dac343069236d2706c02905cd06f60de8e0ca03b0a1c80e436f867a0dba825c2112095428e34f919290ef13fc43b43a383be0e8a095c12b04e1428634f9120819f004c0674041896a010284fc2b921b11956050865493071a5c4c14ffb8b2a3fea7d8c4871f6120460e68810a1234244198509b8052426a794c2391e5101a60948068859b1a4c166509d81863f32820c0c3208142660ed918ea07f030c81f5091892e0cd280ac0c3202942160e082509ffb030c7fe5075850a477a82cc59503be3ed2826c4811e79193e347856f0c9d3cc62168f30a0831a647e64f3182523cc2819c1d9083a133280ec52f1791405e1fa8fd6a01b00ac27f8f489793077c2ca8bc89fef091412e4d7b958e24d423b8abc9ab73f5c388c7111fc92f1e2d18bc68a5717d4295480b9af6202c6388d5a9fe3120c3fd4fe1842a34d2790c5171e412c8e238848908fa2c8a42fc1d303a2073c42f4faf8382055a7c6c43b17512f2634e8bc888f311e43fd4f658dca1d641634f598b8e188a7abc6ab0c453cee35086229e570e5c2194f278bf209da779c691098d379e0128de69de3084c69a4ed3a0ba10c230cc5ed04fa1862758ceb719f1353e6a78e148d6f165c79540658d6e019274cc1dd0766027c80e4d8389f2360c2898f3a9d1f07747a34b1f8d222c7a727c221101d0f2e2318f3c87930f2c1ed83c91c9d06e60dc81569cf314bc7774e678d263f32724c0c31f8138ee04d90169c23095c0374e0d837e1a2a705c5c504c1343e2fc82729a0b3a3c6878e6706863412687c33b0692343a704c373215915e627e82330af23c9c3dd4de7a01a01926e9c67b0ce218926d0c4af0fe110fe21f8baa9ab736241eb8e989923165c8c34c71881a468a5ffc1dd01c120163478595100a2ffa20bc11f082e3fda5ffc56f210d2f362ca90ca976316547dc4b4183d6475258fd0751c760b32559d0731fe209024e0c0d31de504be2fc82730a4e04ba2ebc5d705c11f367fa819e8f470784826477583c24582392c48912811c8e5a0819e8e2b04a421681568cbb1a2c22880fc8caf197432b868a8e2314943018bb48de3120c0e98fe08ddb1a8421986288db3024419a46d78a4a17dc5da42f7869e0bda369c47f08f227322aac5550aae1a2a367c47b13811afe20e8b1e8d6b416475243cb9c5e0f2c71c46358c6a361c1ed8d928c6b0f741f38ea8880f17dc20345d980560ba22bbc4ff09f2397a29ac029079b13e428a8f8a876707748aa43b1824e44aa068c5cf01a10eb67c68002847b259c428805d116508ee31a8bd4828707a438e40f59cc22ffc67f408d820e111c8c4861b07f213bc5594061807e144c16c802109ea07d403c854d0e2a1c443b786bf075a425a004c3490cf20d2c70883431c160cdc03084f50012024c6e981f50466153429a808d09a603d470482d501f20e7c1d383730b56050c64890f90ee23ba43b78f250f921c542bb85310bb238520a1c08d01f23c14004410fa2a6214207ac4d306f603e41cf408d8cf20d241a18e0b0012023404880150de22f441a58e11066e072c07a8e0906f60e041d88309080613ac196844d0d1613442e4839c81eb19e41a4810f1b421ad464883431c160024048808d0de22f440e5811901ea383c0498dd300c22f340a1860f1c29050e16a8215007a00842a6823303ea13d47ad90f502861f247728ee900fe089487c823b047a060a087c6790692018435a8c910db219e41a486b519220d0c70580a31c1200fc07a8e0f00c2008429a84f507661c9439187750da63b6484b810f00c90ece1a4867900c20d0c70580090126374c35a8c910146382401f82d503f60084048808d0de22f440e585350a9a07d400c801500ea13d436786d7079a43e44d5820709da1ddc3b7832b02660f0400583b30e291ad633c83490686382c00480910de22f4400780f71f550ec61bd8b7881eb0d2433c83431c16018429a8009011a024400a800f0de22f441d88c9101ea072c0a7909881eb03d40a88e408a6b14542898da1014638221d8c021069219e41a58e11099e0d0c7058009002a018427a83b1086610c409a86071bf2085c7ad8e0906f60c1a1d8c3490cf20d2c708806109ea0d0c70580090126374c0fa854d0042133c00c8015066e0fa41d88e0905aa425c37687770ede085439387151b42172c36b861b1ab50ec61a486790696384426783431c16002404680910de22f4419b837b07fa43cc1cf400980c213d41a486790de22f441a58e110686382c19b83b11b4214540048c91004200f410a8535099e1ad41f487a31c121bb684b86ed1dd2035c3e490bb074d1e8e1db837b07f645ec88485c90d151ad62678433086204d43038f588a6b19e41a480091922) (ReplayFast.packedGroup 6 0x81a68ec1e3033d333632d863d22de1fc2330c65b0cc1332e8a482e098ab06cc38e4c3f814e0aca077c0ef01d600b42e84c378bf23cea616c40d230530ae25d820c984f0c7425d85fd041930661f183ce8bff0f3c1f38e848347068c2ff84f0981f10ec8f58432981b00cc0434bbd846213ac5de4c09971231d40a08cb88d6b418c35a4bf59a22315c0a08c6097e334343088d0897df0f5c1f38d1c97d718845efc10707852f666658cd707aa3332330c66106392f466888c5c8c0333dc3078cfa8a43148430083e307ca38e2300ce3307ce396a290cd651aaa0f846af43098a420c222fec6010bfa13c25e2c56106392ef6277860497731a5434b8ac28e9f0a5c0e546398cb2197c18e44038e9e13943bc405580aa100a2c7c58f0c7213c25d7c0a1013e20ea5d0c09b12492e663078de281a3184427b80d0971f02140584b8b8a120da21f6c3ed0b112e260a2813d1b0d05ae106816b1d82072a338c67b0ce2188a5c2c1e11dc50fb685883ec97070ff41834b7f89f23e2a5bdc14f02a2072a5bbc16b039519460b186310ca12dce31f8b5e909b3afc39046b3909e213413e8856857f0afc15482990d6612fa211d1fd08452dae3ce84228a833f942bd851b0a812d7e2b0833488ab11540de4b5b853a08c25a4c6ab0c490c9e193845a967b38040808d5e965f282c5018415140d190624184691265100e20190288c6f06cc31b44618582049c0e5444b86521904230838687030ffc224844b063a00d41c044d98d4a128c26c4b2383d604a48cc4b11819e094217fc24505fd014e029804f03952c2e27b90cc8a17142c7674b0589ee3b223a0c28f0e821b4249fc4ff1f1d1b361f386cd1e8a2eca21fc339087d0f3e49f83cf1b020f846b443cf879e0f446b9493f9ada363247bc08f039523c62fc862291c318cc7a748cf8f4628244fe856d14191e8e8948a930ae62b2a01ac035165d1e6601a902c8a4300d42904555806a155232ec0350cb903f601a80fc8e1b00d43d14657806a195a35cc0351ded1a2e01a8bf0811b00d40464683806a462233fc03523ad19de01a91788c4300d48f345d1806a3eaa260c03523d912fe01a8b98897b00d48824107806a041a024c035009112ee01a8f60895b00d476f43ed806a3cca1d6c0351df10c7601a868a839700d40e542758d1a457a131c1610c6619420e2c1e116d6055a0dbc03523ce410a0bec66307d901ae35484290c41011628e8bb8806b00d425d84bf086206dc0e281570e19010e09a8fa0806b1c3409a8607008605f40358035008a236427e84ff063a3152022c04317420f542e685d10cfd00d601a870d0d0619dc31181350c0e130425f911f00860b4c0e284bd075a0c2c170827501f600642e584ef1f3a0cd41318ba116fe2e145bd8b77171217440fb8269008a2d2447880290959098e26084bf006a447c02182d30056469460c8beb17b22ef461585d103ee09a40228b7304c612b603d86b8875b010c0be806b097612f461b8b8b09fe2c1401583e70c8e12b41d6470d9f4200d233fcb490052289a1f6c3630b19010e021803502fa01ac25d84c106ba0fb2021c03501ee17445ad867f006a3c545f78b11181a2d7c0be806b097613041cf91ef06a20d8c5d78bf5181213ec2a58bdd0086009c5e881011e411bae27684e70a7d19fe03d8079127d17460be870d00d507268da840f083a23820adc4ff1b7d00d60e284bb097e06dc0ad879902a610d482d8b8f0cfe30fc59e8023039200d427b86eb042e3d6c47b8c0f07b2174461641c9897e12ec21a905b187e2e3c0e48c2d07b2237a3ccc6830cee1e6431241c9897e12f418581bf80223b5a0adc4bb097e056c467843282b707240e28677097612fc0db81bf0d0618940ad8b0a96230b4c16a8bee9617416c5ef4ae39d7a1d8439b81010b9e3d9c27f8ebd0d8a1d9c14190b68cff07240e281b7037e19fa4aac2af04c1252e89f8334927f2fd489c8bc48d8b3af401590ec8cff2f7c59e813d171d11ae14390b885b7412c5ea417d8cee19fc23182db02fa199216dc46b05b61b1489d42db897612f459182db08ca11bc4ac42db897a12ec591895508f6254a0bec2db02fa0f9449f417d82fa2e841f1835f18191b1623584bb097a1b144a5894c8d8b12ec25e86c485b70b6c25e918508d624ba3c2c5950d361e147e14941818616542b78e7e88d711ac0e28677097612fc0db8683086610c40a98bdd0c4524fe5d083d107c22e2c7668b8288d70ac423181bf036e067c0e28677097612fc34184bd02ae189482d8c3f171e0f943e580350dd62c44585846916310db62f586951cf105f60be836d09762a421b6c17d097a0db4158846b08f61194571446b95b211a4569436d82fa12f41b6893f08fa11aa49fc93f08ca24f2179c4ef09ce162a0becfbd098212f4179832d097617140be894085e717141794b6f801a43525afc5cf17a123ee51c847f147d0bce47d894105e62d7c613833918112d7e1a2833f17e90bce27282f2928325045b78341184d25061a5833f16bd23ee25e84c11e0223ec4a08c0906962d6a4a0c345068e2dba1b6c4bb097a0db44a6894108da254a1b6c4bb097a0db47d88ad48343169c26082c30341119e2338f388b0b17c478d457f8afe1614858512185560972886c47f0ff543ee015833905cd1b0e04d86c2a1eb18f489350f38bee))) (q (q (ReplayFast.packedGroup 6 0x240459690f1158615bc60484db165a2b0c2b7890121e2288a2efcca70b9e381226dd21b0bea4702173c5e509b6177a0c8c56f0d1e0642002c2e70ed600148614ff99ea208cc51148118ade076434b8483102240ac30687b70c2219ac7fc50659126227a2afc2490abd40864b68907204225aa45dc5f7117510263ac87d908110b0e15e82c304b5416e2fc9118881315bc2da41319672081c599820902621022829c5971f7140b645089b1083a26b27aec9010a02162429f851b0c7126f60658f5c862f445c4de425d88fe0c5a063c0c71555096e12d811304b93ffe2778ffe95832aac3fd8a72818f031c539446588ca11ec5604f738e6e3d9a47ccb1311f22c1a2ffc69b0d1e2c4a1e9c19b032a072a0c9c1970326072a1e7c5ff079e0f941e94eb19d6e3ac4816833919e923d64b38a0b0a5e282235fc6bf11e92f16203832c88ab115407e4b25880e0cca2aed0e1164a3dca203c55d17890ef61de8406912f225c46f5043898230aa2c3c4e30b0d40b675b8cf09b6b36d466e4b25a1c22c941f18eaca05319ac800500da162486a7cdc9011c812b8e1bd90ab1f35296e145827f14b5278e1f38ae2915f17e4832427b915e09ea480c4eb09ca14fa47ed1af135122be45789e304fe22c235fc6bf11fa240235fc4130d7d228e23e847b12751b0636088a291af165c46b4fff89ce16227d3c9a9152a14bc54945b385be16ca7b9ce8907ca3a020c5c1cd021612240c54ee789c64822754c693213911ce2398ffe836706cc7d74579869215e273bc4811ee52c2e0158b0a8d9b00ac36646198d321862710c3e321f523561f3900c9157159446a444b83a622aa193c5a5089505ce0b983268e7b049c7af44f18b0215f4278403783f600da020c73d00811c660f987188af315342bc40e587b20392135c2b904d501fe0fa807e9b0f1a547d34bcf842a3b9a4acc48512b12a164a18f7312992306460914e85cf00ac87682e6948f3aa4710815b1b0d1f1e2e787c688d711ac52382811509235604990908d831b0446a473ba1c61cec5e74c198992272e3b082ea87a70f4c60c8e76933f13ac452c01504150a264e5899f05122292811c33b1c85235646a827911953f6e3538622932f32641a48ca2931f263c4c0827d132d3dce243848b16253a1653d841b14e5131623f84c49ce328f40fe8a5486ef17ac1bb45ff9d0a17fc73883ce9287130c829894281fb041c07e4943840611ec23e8942898b1a447b984c49f87282c4f8827d13c9068e0d1831c9f7b24545068a07229627c27b0c2091ec2081a7d8c091065d3c6622484a8915f0a1413c88ae983f28048408a0693d70be478149619402281c20d8a0a9187403c512439b918611fc45a42c993e20a1445942598d320b22089c11312ce27ac2e380f901ee0e6c12c8113183e3c6438e89611e353c662068f19165d307e313842d1f3927ae2e385c9073609640898967183e23047c98f1a92c346c44fd827913d523064b089fb050a23024b0c287051622c213dc965113609ec4b04fab93e2224c5034f9d93e2281c50190bb140112ee0fd8209006f00dc25d4f89881a3c6e503900f13e1246650c8919143d0b7e16f88d3050e239a6d0cda9042a32626bdc9b71362120c485417182e2116a5e0c02917823832682c483125d18363488f888a6313e4306853085370a6c159816f1e81044e2e28112999f2a3454a8415152132ce6bd8641230a24ea658c00d002a408c0fc4b83995a33141ea8cb087330f6c659439387b63f6a16fc28b050a29ea14fce3719e208cc6ed4257952a46cc4d441138b8e044c12b86a70b7e19c4260425781e6171c07b81130d4e0e6c1cc839304b2095c07c862705be103433891eb0c4617cc2fa820921fa3a740a9898b053e048c1e18ef717062fd65ed8f3297072e0c8a182170422366c1198ce0970731bc8ce8c5885bf3a7477a8b4b05520a9c6d083ae8583275444989a6853b00d45c181ca82270e6c1cc839304ae171c12c85bf0b920b0407c80e901ee03cc06b829d1d3a1c74788843920b63c545fa8d05199e44bc59a81751e360acc7c782df033e15cc2238cb9171239f431a821702253c6e6668665088e202c46f89ad050a29ca14ece9d1dea2d2c14e8f1a97eb470c5fa4f1b85520a9c1d7871d0872416c682429d853a2d2a160c39b1e360b027c7cac71f17224c53e4f6189c64302799ca7311262aaa78dc0f901ee462a160c2c104b203cc1cd843b1e353c860078330966b0cb459a832e9e371f9482a8f159bbe39541198cf6858303e407b839b23160e641c98ef51d3a0964079839b0fca28bc82a8bf4853b0b04099860303960a7418e4ef9881a3bde4cc8893136127664c689a704fa27621d7ca91152e24ac24183af15213b7e539900f155529fe56a87fb14fd2fd6537900f15212f465fa8bd09ccb0a7c15946c587b23992047c08f2119070e1f386c4836b06d40e181529d9f023c1184ecd8a021552720c5010b152c3640588de8e9f02241c3467f8a023c7c8dc865f0cb219fa345c8a11362242c58689ac8c871d3c345456396f639022aac5550b110a662b1829882eb190c0ba4ec9801a02d2760cf111fad39fe66891591a0d0a6614c822c9cf318841e14e1b8ade2ab26dfc6ab11e1311635585268da300d416e41138046019c36886ef217e044c08081032266311470d4d6d80a6) (ReplayFast.packedGroup 6 0x42e46d08997069214d610a8db087371a848219080851f0a3c2e1867e851f3a742e389010a86071c127866301e60a3c88d838d0a6a3b5c282800f0a7e42c4806851f1692420411882a7095e1d0c1cd4535838e259a147c24f0cc603cc2e389010a86071c296828f0a6a3b5c2828519001e14fc858900d0a3e2d248408231054e1d0e4f882851f79198e2e389010a86071c11e826104be0e9c1d28ca9055616e44e08351064632d42828c73201a0f8c48c45b98a3a470229ac96f12e214d44b5439b917a22d41cd8d1e8a6b07647df445592de40844b8428f917a22fc45b869b0b2a16e43f387b91f924514851839b055a22c2146c4550395093e0e38c1e841f3e4c0e3ce9d0cc6189c10785350cc60a340e3824e851b198c313828d0a6a40b2146c6630c4e198c3038535041e1da476b801f1a1e291c408828d195231cc65d8c93101a278a146c28d1b7235ac44e8e0e851b13f440687bb0ed61d0c14682c51a6d0a36147828d027a34e41348d50902322341088ca918e632ec4088c92911b36e469c8dc71b46204627e83e71e91203619b8571068a0c5c4e889a5055a268a3b4cc9d1caa38c427e87cb22ce1eec6ae87670f86395c6ff83e72125198e40686630d7f0d7c7ef4663841e14d46e1880d0ed222a4446899f01ae198c2d98535101a20443b4466399ee38c46ef86bf00f2198c72b8e51068e0f846ae8185178122a63b4853504c22034408cdc3041e0ab4155858d066e1afc4088cdf042e32a46398cbb11aa324a35fc58d066e32747298e3117aa1afc3b08e571aba37fc1338f7284ef308c1828b790a4a09da3b4c20f0a6a370c406888d0ed216cc10785351b862034446876918fa393a41bd11122da09423c4c0a1013e20da3b4cc7d193a394c67b8dad1c6200f427c871b0472097c12d80d7055a40bc19b858c8e37110c3c4871b013e1da2446c0f30a6a2034414c26120ce0abc85b480d841e2414406899f111a3c52406c20f1b863a744828c09101a035c414888d901a223412985b2911b083c6e18905181214d412d9121055a2042414cc9d1caa459c7188dad007a469c817480d841e370c4828c090a6a097c13082391a42267c6308f1505560ab45c488a9114e20a4446880d115934861078e9d1d8232da66fce7b1b0a3a9c4f18e1e99733a9465c8e7d1a46371427c8cdf013e1e2266fd04b0f7532de64e8e5322ce38c47b48dac981331f44cf8c611e2a085c6908c0898fb31f48d6490581e614d46fa853504c2097c10787790036138c01980951b86071c63e8c09216a0aac15682cf120a3c4490986d101122704848828b1bc531f665b8cdf18f93b0629a8e4f855a0aac408c9b3114226c44da89b71022242a6fac26105560ab44d98845136235ec7e989b69b8714d42a149858b4e261229ac5350d17171c31345df85ba00542ef4535841e171c3458535133e17146a2cc611e2a2e246a24d999d823aea6a2cf151142239c10b86b51a4334841198df48a6b171429a4cb78426084465b4cdf842e08446e145358d16171c74e85ab041e14d46a28cdf18c208445c488a09a8b16ac74e8d110a6909c6139805504e1344686685b285070a0c4504c8984fe0a2c52a4b899a222e2409e82331a8914d68b38c9d1b5a394c67b8e31042a14d2604cea5042e32e2345c20f0ef2006c04a81130b660aac15680b7212a0e2c3458de30516430a523ce7d1812291a630ccb918c208cc6444cdf9b3237141198cde9bc72a8c5668ac510da401c49c4b99936225e44c889b71c9e242a4c2c0d304a1177e089830505ba0e2c7644399921621144d889b7200e26aa141c985050626d2107c20f20a90e4e14f80f50a7a0e646f185df072608cc5cc50d590d2026c49a50b9a172261e4c382170422338252dca5b11bd433612a8b4b85422d2a861c82d1122238c46e900711d1267e122825b054208b44cf822aa183433c10350ab9016296c586502b9b4238d2602c35501692416106912b0412092c0c990ce841f189c2e3820e91f3091460248cd91920a044734635a28618d465646bfa3723df47b5420f841e40aa15fc90505022332107c5431d3a3b5c00886bf11f20afc161820f1a1e34da47cce9d1dae004488d86bf205a420235fc67f0d560ab431285f30bee1afc1e18c71161a23e42b785e4a05b141481d4e1b89f213f472e453d804a00ac63642bf9c3640b415f8e9d0c4e3d7429e43dd87b60f746b24f5d91ca14bc473453d9ac238d472f815b1c05136e0799094857f386c33f8e9d1dae1f2c282800f2182136c5ab82bf0a79136e2828f5d0cfe3a7476b801f0c0e430c26d8e1b21562c9a861ce611c0a0e4c71b50c1853e03d46f1815b217f358c69f82331991378e7028dd10466339a6cacde3190a08546ca439999f633fc62e8cf119ce183c1cc50b999f6317410a8cdaa16f0d9c87250ab8ade2392848c8e50ade23a270dce1b2057189c82a4e1b9dae1f2c282800f0cfe386c5ab902b0a79386e33f85e50a0a136c20e8f5d1c362cb27aec901201919fe161867f049f446c7ae420f9fee091415082d1059e0a64107916b049e0c741378642a1030984840825a8bbf418c6518e370bbe3982846c56f158d4206074825096d71d9c3078b6a89b7136c82a502b97a217941198f51057f08c415082be994f03cc8304a23858619fa2f2cc091445136e31388e309b6)) (q (ReplayFast.packedGroup 6 0x22a44bb830f1dea045c69b825b210a3c9a08bc11304aa0aac150810f130e259c4bc89ab022e2642454c9a91152345485c4305860a0c1c27590e8857f171c10785e50df2044c44e838f057e16cc15582a1055a22ac44389a9135621144508991121626dc3c480c303aa05842458fe89157344437c45e5841e0e5408990e7016e16fc15585e504b522a64d482ab235d1be62e2820f0df222a413984cf01f922a610788a9066e044c05b90e7071e1ab407e82c30852133c16486bb1e022ae42b08e7917291be644e820f1152044c81e88ab10c2236c1c786f903aa392454448ab8226218446d81d501fa40f420684291fba2a32087cbaf021d22a607e820f113a133c1c785c7115609cc08989a913fa22a486686129157227408980b701fa083c267838f055622a41648089006602d2454c861207a2a54544904114dd22761ca820e912f0fdc32e488d97b631bc1088d34910f320485c82330cc522061bf81ca908f0f0c5ed444992fa264c1108448906719fc80790d48cff2e8442e44df8c2a0b8481590b909f61fb43b387c30bc2424c26f8c8f1c06367c38d8832841f083c33f85c70d4e303a3c4c789121a026c423487f9986084c6414871869232aa3a7c0830e9d212e1a48832907f265c62e483990ca2aac58f8a728c6b18d467d483380524342409c53f05c240ac6ca80290a9a4342408d0f5226d1a26110885a8cff10ec107466398b2085c1088d9a8c6b3174678802519b6145467d8b7f19e109ce1398635068e0d2472c463599fa0d1467c4631813e028441f88931071186e7228dab042a326a30ace5f1b660854652461385c23654300c23321710b2630082c9068a408a300ce371cb20ce472345e5981a00cc58844d992ca224c4b7444992fa27244248ab313850ffe2b9863309890e4e20680fc8703022405a432d802a0eda170cca31b62085472e42c99c660cfc71640b38cee02ca139ce371c660d2c67841c98c420b820a2ceb9028a21fc2088886838f072444b41458836103c44040fd838e09cc07e83930c4d03f60ac81c704e6051407e88c1065a150c164432d8b8a09ce74e815904e50b268b4866284e709cc3138273059203f48b482bf0cc50b260ac80fd0226071c139823d10220e5426c862701fa0afe33f896684e709cc2818273038e0afc1ae8aee84e7071c2b486a901fa09cc1c085c71202098488d839120be03cc19683ff02b20b244b343ff945e27f2196c6a9058622ac198832d21020054226904287030e04139c15904e509fe4b885e512e909ce1ff81c70b8e15a422482730dd60b3c07e82c320f617dc2fc8bdf04fe0ab44678e748bcb15b44b443ff838e15a42e3844904e61bac48082cf01fa0b0c83d85f721622f7c1ff8a0089b331744cb89fc8893071c2e38aef059e03f429684d90712125c83d85e70bf228345028a0913fe279425a86310d1e165415c8eee87ff0f2400d427f917225b413f89e6872714042e1814504c20e5c480858a81fb03f431381c701fa171c480907b0a0a42c21c0c1c7057f171c144c39704c109ce074825f01a6487a122c2450142027c41e4245927a026c43840fd82b2071c07e81450b8a05f4130839720be1a942c641a1908a026c485414595de04ae2e2817c81fb204c09580fd028a16cc78a414581fa096c11c812b1d3a15a44098d7d028a3c443f2414581ea0a7c1ee853d17662abc46f876120c618048988f5081fb04ac2b488131a8a22346be88131d3a04ac14480fd0ad20e4c0d0825302622ce485c8a5b028a0afc12285710c6906866be88131d3a04ac14480fd038e2bbc35882cf0ad20b0c12f83a104e6034c2d38bd1161a18840d081070c360e044e043939d3a0a24089825504e604c44c34273855609ca144c29f07ba237c7fc8bd081fb071c57786b1059e04ac74e856910260b0c1cb8395111a129424b825f051209cc5e88987161a092c12680fc85133a7414f83dd072509ce0a288330c261ad430a82331bed05162f28141028a08cc635424591da0a04465412b9d3a15a440982c307fe112412d8239048a092465b8c7d0fca0a240958c23101609cc3398e7888930ffc74e856910260ab48668b4b0472091465b8c7d11390ffe74e8813038e22a445683ff04c23fdc1c88ef50d110ffe44681c70ad23a744548813115a0b3c3588aef055a2d2c12982470492091411c82c3074235f4611844907fe42ac4e0844703411126467884a87ff308c85580fd07fe112418e48ad9d3a071c1c78ef5219a096c12286899afa308c3f2868891533a7416181c7072e0e54130825f059e1ac457782ad0492091c24b80fd161a202c8a685e50ade2ac244eccb9113726cc2b789b6911b26b4450841f1369212e67e8e371cba36c438d8ca2902b10045ef4813838e204640880f304c21ab41ca9076902346546538aee84ef14a413b4689945e1a220e3c159038d20362d391cd13811da602a83868533273c77b428f85a20a6418e424f91262b120e3c1c7051e189a0e3c1c7049e259a3a1c5a71382034c8e9424f849e083c14781c70cfe198e47a8e52841f0a3c313820e8b33204c4b788151086241c4ba89630b32112a107c20f0226071c33188c1047a3272331c20f0226071c12a823d193a198c33fc8b30516282a331c23d12de226c421884b12e6257c86b80c11e8d083e14781c7041e22ec88c453fa322) (ReplayFast.packedGroup 6 0x2bea30ac61b0c29194619b86508fd31a3c4a043bd84262042009c7e9002504b609683bc808300ac020436d896e0db2443c1cf1fd1194632c8ccc88ef11dc328488185aa360a42cc3b102a50b9e3e182e6908f2f6c778820e907331bc10b820e8abf157c18e48339d4638e240dc09d10a5204e04e89689023184458241a38ce6068a367c3b30a5e3e8a135c0c104d5013e75d89c1009d0a361fc83f705191aee27c8f528d132ab42978aae8027434c009460d8cd618321f8c5f107e1148e0e984cc88eb1a542db446d88da24ac5458471151d11b62368aa908ea24ba236c46d090e24ca234c4691561013e59982070a46013c1c346858b2e16544bd466395a2220232bcc6f041e30c469a451b8a36195a25fc4bf1e3d175e31e85d68c6b2ac449784771551186e74f8e7307a23a2230acead1d020f5474d446988d22aa2309c8df135a017443245fd8a5e16d22f2c99d0b3307645d84203950a080a2c0c1091f49158604e80de834719ec3408685034514fe4c28ebb138113a619e83491d2911262b086ba87333d0c656834b18bd083e7c38f791afe0f546b741178892083c08b80fd085e10341cc8ef68893171c10781130d4e045c07e842f085a10341cc85ab057a07a412a82ab055a0a842cc86230c6e17cc5ef8449135a068423544498226136c05b83cf0716112226fc213042e31fa1ccc5c5022e083c2e380fd085e10b420682c30d4e188c2f9839904b622f412384df03c22f7c29f44df841e045c2e380fd085a0b0c8b186a7073222f426f84e91cf210bc206853f911a3cca274c011003223ac0fc44df8226045c2e3820f073222f426f90b901fa10bc20682a9022613a431a88a3158e122449a44e9822620e455844df981a22b47ba4399841e171c35386230be6044c1cc811701fa10bc21682c30b5607a412a82ab055a0a8486686630c6e07d45ef888d09be20cc48b8a1910a6287c4f7881b2015137e0898095016e0e2c558868915562a64803892e8733171408b820f01fa10bc216840d0732171c27486a70586262c31b86230be6137c0f0819f17be118c063cbdb018d137e107811701fa10bc1cc840d04b608e48d585c7041e045c217839909d2181c08985ab217240ac29f861509be0f8430d43998b8e13a410786a7022e07a407e842d02a6188c09185f30732211c30943998be60e62274c7cb0066045c08984e9117a01cc4568c0c89d3045c1078159085e10b431b8033012a044c0f4877902a6138c273916309d20aac156812321ee02244238387156224bc4328aab200e2a621ccc8471359083e1cc82b1041d0e661cc8117041e078438e82ab0db90e660898117041e3d7c0f083991316067c2f282ab23160e3c290857d940229cc545886515623ff454c457593761b3c4dc43998b8a0e62235cbd917de340c6864399873215d42be858101fa133c2068399022e083c0f082c30b9216fc4c586371ebe1c7477181231f8626fc1538e7908d627644e983ff131d160607e840d0b8e045c08983951026232a2bec57501fa10341cc8463022e083c0f085c70afa133c0ca8637036a3d7c77181230b9216fc2c0853f2355160608b81b514fe39e45ed457d822e083c0f088b68aeb067410743998556083e44385750732045c2be85c71176044c107810f2172221c07e89a9120a3be22bec5810afa17f436e420f910e15d41ca820e8c6b22e48de420f81fa083c36e461b9172322a2bac575110e22ec2e380fd081a18d442c85c504e6133c77b45758b8e22ec1cc88870aea42e4089810e8aeb42e481580290d46191c2d583370b060b8470d825b05d208e41c587610eca3b9479282250aea36542a588110c35221e156839890b3044c2d588f6873317141cc468990b21a2442847179a260cec68443998e2e22ec2e381171026259c08b85c711761c5c4438813073222fc4d48905822e03f412d89770b4622748648ef4917f045c2e388bb0e2e204c0898399021e21144da89b7121626a434685730916073c404915a910f221c38b88bb0b8e045c07e840d10263bda443c3990e2e22ec2e381170226095407e840d102621144d889b51352259c74c8978906743344434399872a20cc1c5811307311b0e0ee86c2917319fc79e90d4873306841cc48338b8e1c5c45d81171027204c7b88a4290274334443814314160a044f2472592861c945744717902622ec2e381130b561c5c41988b904e623da45ccba301f920ce07e840d072a3bda38bc8bb0b8e044c29f90b91a2a204c12d85a301fa22ec08b839510660dc42e4838b117a3d5489b907d0e2e0fdc2184833872a118c2e388bb2172204c07e840d022620cc6454635822616ac19b8635034306844b348139176171c08985ab102609cc45c88bf11ef25a43c48634917f171c2908612902703f445c8ba28c2716ac85c90cd0c26204a45dc8bb117d23b612d85bf04a1232e4cc89b713622c7c42248bf8226045c7ba88bd84b616fc44e48bb822602dc45cc11703d222de1ca918a916b044c84a46178d2e3dbc34b861684fb27dc512827d13d122c60f5871c8bfb17f47f248ad8bca3d7a455cebf1ebd22a604588f6913b18dc12846f98022415a235c88d08d5179605780ab1d7d112648784490136212215fc23319c5083e6118430822f171408b410f821e345208bc2bf0b8e083c2f286f9022603f444e838f0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40448e19016e0cdc7ba8dd90df2354c1b28e15005638941f187db0ec23bac5d5843f087a0f1470e40059aa6001486786f91c0e1de474e84e309e6139c70a80ef192e045c09e820d11b23c441e18e1c81df2f5c4ce400583260cdc01990b51aa6270c7158e0717ae05e40ce81971c4a001470c83591c2a00ac1f187db0ed61bcc0018135027a1e6464b4005832600cc85a8d53033a389405580331c0e2f5c74e8ed71c2a38a40778c97027a085c00241938066270c7158e0717ae418405a80b716de303471280890106064c1558e19067e1de476b84e304b6168c128820d076209bc7ed91c29387270c7cb8cee800b0ce41f18023000a38824e1cd530b8a3a7470a89c3224a325c703813d030a0d1c1f180030dde1d9c70649c382fa38924ddcf61022d26e62ec8d52933b00b485a8f0501d617424cbc6330de1264e1aa80b6931f00ac0148cd6930f165c477497d87460b2a4bdc4b7096a2b6a4bad10b071244da36cc3890db125ce8ae82ec92e309dc82e476983821da240dc81b141d05de150817692df16542cb8a4092d70ab42c6496981ee03f2365cac108d22aaa0ddc597100211d4594416d837605b4365494b81ee245e017919691f3007c21783a69187058c7d4439f8b8239021cec11300e106ae1cf839c829b1edc0d48fc08273413c0a681a9034a06ac09c48bba03e1d6c3738787215e03822afd0490abd18ee31d901290733b0c06f422f80e203f2067cebf046208bc067870c904f21b404d89388fd3133c884839f82260e7a037c011002e01ba06ac04701a91f5e0e787e88f9f07343f44189839e02740c44741925a032448d4317953e032451c427f862e09fa38ecf5506e1194627283308ab72c5c56b44ed918627ea1f6ca2915da15bc575435d879e133c40541e787f22f7a056c07b00f237ba00fc2c301ee03f408980ad0a86007c0f3861d0c3e262c07481cb024a11848f182ab04b614641f68250818f0abc12d40ad81ee03cc0ac8741085e10b4206801f1316347406380ad06ba079c31b8683003e0aac5fa8ef710723cca063c01f05563a740f38741085a18dc0a9801f131634740899109148a13b40be84630e3a10bc2068135018e0ac477b88cf0ca22e0c10b855a89db02345ef838709da43da3a0c159003e079c4c5918b099e3472362c3e70d890f261e48b2a8d973b3c128401f81ee007c07e43f182420fc235bc37d0caf024432b81bc8ca3194476f468994ee09e45284651949a09e453945a9921624e429789368ab7389c6c78eaf02b63a1a0dac6891359007e07b80f3003d019e5398aab155e2ab480e8a98803f044c033801f085e150a00fc067003e079c08981b52316187430f83ec889716a477e43ed8a323b5c18e800f2091019e00f811300ce0e5c225801f0ca2079c0a98123036a007c03383970722133c26a8c0304b6092473c8ef51d3a25dc35b406780ce007c1f682530542400a1f6c01f00ce044c225801f04b609240f3815302521c7447c80670226156c161838d16f2462c295850907d9019e206801f0fae10b4033865184a62d2a033c25b0472079c38e88f902a6048c74e82c3026a044c06b80671dee19447ce83bd0ade3e3a328cc811fa1019e8b186a11cf2019a2ebcb4b04b5112e2849110877b29e44498ac280cf019c79940d199ba0344674401f8226007c2178543003e133c1cb84d501d2079c08983bd0b1a3b9c7b5871d1efa112a1dec42f0722300c2eb8e9d0586194408988cf077919460f381530246262c38e8e9d058604d408983b11ada093445d82531cf21fc44a543bd83ce054c091871d0226035c1de823904a61b747e843bd877a292c1e78273190226b22ebce9d0cca175c32886b7879e2a2a32bc457066517fe611857b0861137e5458a010ae22ab2225c113055a029c84043bd97be40dc73c4067904e019a1cdc6571401017e26f8cbd0422372200fc1e72316181c0a98129024a048c38e82c301d2103409a811301ae0e6c37591e307863a7428c850503f21ae41289081003e18b416282ad0542017c1de8a191436245c50b89ef13ce287c4ef84b30bfe112c15b85f10d6d0ef6089865680bf2f6c69a8c6f007a08443a0805e8737079c8c58153024a262c08991630ce20e6c1de83b1188a39921dec11303ce054c092918b22c619c41cd812902460b0c074813501ae094484086ab054239e474e86cb077a209c50046cb9732209c32bca3514ca2ab47d68ab087370b0c156839a877b26b4033cd3517b631bc10780670d961b5476587cf0cae0ef41348d4e92cb286444989f48817102c49a49639f863c6a205c8931249068e0d1840a92bf2d9c4af8e8909f63a1a4afc4f509ee3a2a4aec89b12cd252e2a18fa7137e2462465c8cb136125066cb82331b7924f67638ed1046637aa48cce351cbe39346b08103038524162278fb08e2f241438b84e989d20d0c735490f9fae09444c29180921b34246698d2d02b633aa22cc4ff08b1241e4838d091a560d146924907920e3a1c1a38eaa920f0d2c1a48e80920b3b442748d2a91ef04240488453129523ae32f8ffe91972b142978ac2892b061424a47bf8b5a1efa45fc691099922f6229832e9177138c2758f2103f122de69d8349198d22b62e788808aab0b0c2aa488f81362572413cc6f1fc2083a16ac2d305aa398a408c827111d186e25984b70972) (q (ReplayFast.packedGroup 6 0x3a0232fc37909d20cec1a18d090c5f067426d44e98ace18bc689867909d119662df83a68c5f18bc73583451d2203cc84a862f1cd60d140ce8e908c7b12bc87e86608c5f0cdc7fa447188e2230a2e5c0d3101912c60d884b088831a9422043c588f60f122c7c6810ed1024604888bc85ab0b5c16a419982260662020c3e7008115ae44b8e78897f0d44331428f857a0a3a258c1c11029110631e913c878b076420e8ef2829b0534827435b8f122454409884285e71a543478acc842307340e781d1105506660cc8441001e3daa0ccc2a91715064e20686fa82ef0aac0bb418383061a5c34c8a7683072b1434f8a7a819f1c94101407f86b6111c2778caf078a0664083400b819e03f474e8d730326364c005833706920d1466b8ca71b19015e01980f31065002e0058057133e34f202bc0cf18ee10340c98d931d3a35cc03f8d910a0a084474e8d730326364c20680cf18ee01fc6c8803d09fa40bc06b80570f96098466b82ab0341002e0678c77081a3a746b981931b2635240058d3d00fe364428287cb0422335c119896680ff00f401284fd17aa085428a8761079a40bc6f3823b1d9616bc0ea87f71861002e0678c771d3a35cc02b902d1b222f543b08ee91dd601fc0c18d77007e144c87c800b212d060e05185291c1235e203fc0cf18ee015c81689c31b21002e0c98d931d3a35cc27e87bb0eca3c943b586d50ec200941698b9f17362dfc11d80631bce16bc2d685eb01ae030c0ea811f1d260b6c69e800b0306152c626807f133e352203fc4b100fe18bc74141838326364c74e8d7305a62e6c6bc818305fe35242a6807e8017064c6c98e9d1ae613f4169856b133e352411984b119ae172c019800b104502e605c83ac8327064c3e042dd8f320ab432f865905620aa41308c3f0d7212fa0c9c0cf01fa033c63b8509032608444e78d908423015c81d8d3d042235920c9c40d12ba033c63b85671d3a35cc16e82f301ae007c1c683970b1e13e45ea8f2d0325163e02b89b3114226ac7fd89b085e70b7402b8b9d05e636443cc895503410bce1a98d7906c636344ae8e9d1ae6033c63b8057173a13e45ea8761121e3bac69e899f04be35241268553087e002c6c088eb0c410b764ae80cf18ee142474e8d7300ae2e7477382f322da162c2c785470ab20eb46bc8d9109f2002a0c9ce9d1ae640bc0c9803d05ba35da4aec5091d3a35cc02b8337067a162c2ac8d7888071634158810e85bb14a469e40578806352416e805719ad0b762e28d93019e31dc74e8d730b5615e202bc5c51b263a746b980cf18ee00944ae81130b561f2c3bc80331b22138c4c78b7f079a144c69e8d7700ae3aec78882dc88073a746b980cf18ee171c6c885c51b2613f4012895d0b56267c69e8bcf079a08e41a4840319ad0d3e1a788fe92bb25744e7c0cf18ee270e10b8d6492bb171c6c843818d7203f2067c0cf070236440178f6b1b2603dc13091ef1a7a0ab46b2821312b9263e1a4833b19ae208e4198d78819f033c74e8d72819f00bc1c08d910b56044c8cb8d77019e0cdc28991ef1a7a2e746b2899d0426263c5bf40cf805e044c782806f00e23dac6c988ff1ae61e4c3c884e519ae0d2408789fd019e08cc6a447c19f2e335a1c0c381211e35ca1c0c5c701ee1f041c0825e8f83171c2a186eb01ee01c40378d8912960b8c6bb80690786360463887c0870308e42e389010a861bac07b8f0500e201bc1718b9d11f210b421783c3243a0e944e0837f0b4e0d4c1aa835116f61ae46c98cd7079e1fb43b08ee5044a2d6c6a4431586a22702180c02d0701002e6b282d3004a2f5416d87610ed634f47748eeb133e35240fa8bab010242b421e83730a5235dc289803f06020c5400583e910463602487c7611d96009428a803d042a0f342d592050401124e01984928e1300fc85390968b7b168425e45878e1243fc1c3867b243114ee29d848b08fe24d229dd051158d146e28085bd0a76146c2c340519fae2614028890e834716440d1483381123012105c4e304150f461e888331cb50f461e88e4b07aa38ca1e8cea307a238ba4dcc6a70c4923b64768260815300a405449a3805604547a282ec8f3314048dc87990a7524fe5668ac90ade282a44fc01f0226424445947db92ce26a44d98571136e16342458d268f4b0e3c2be47998c3e187476645b9803e044c2dc889e8bcb13fc2f145b9934617944d0458f8aae163a279cebd05ce1d9a1dcce9d022d0ec61dc83b087c70f9c49f43b99a863a746f48ddd1be204f40ad8dd4806300c478643b181ee321a1acc0f7232d064e01f90c481df170c8dd4009805e3c32002c19301de325c4e18e2b000a33bc0048e0706b238a427a82171d3a38546f3813d1aa50d661ac85050762385c0028cef01de325c4e18e2b0012381c27e87bb0ed61b546a987a504220ee46d343b181de325c4e18e2b000a33bc0048e071b32369c74e8e15022e0b6c2dc8e2886b33a7470a419381de325c01f803d1c2e36646d340ef81de2f7471440ef81de270c71584f5005e001467780091c0e3a740fc8e1509c626e43b08ee50326369c7f1899f047208946ec41938426259a077c9c31c5613d4017800519de00247038bd704663a740fc8dd91c2a13944cf8f83011e26e46d387631db231447118b7b1f41001607980ef000a4722077c9c31c5600cc74e877909ce) (ReplayFast.packedGroup 6 0x4041a4818b0fda070c4d1864b0c921d843b381cd02f61cdc3e18f6704ca424c08e90050bda1d243a687470e7e06b4337826d00ee15240ff423f80560f9c12e40c5888e442a03ec6cd02b6073439b826502c23d9c2e7810103ee0f9c01582d31006031414a854d0e2600ec152850f213d00ee01d807d099103162f682b9023a04040fb802b05a61d243a687470e7e1fcc0d6866f0a0e4504062850f0b5a152411f859c84d7058484388090ffe201c5c9803b0359018e39b8264807b2f543b586d50ec23b2c28a8215007a110c61886bb20fe09ac03142bd842a0f3215dc52f136d0a9638587f9228105a60b484530bf63ad212ec4591765090e8f4883a848314240f6c5590b8a0d4c2c541bb8a5e21aa0d2c35101ee3c14571418b89f6178c7c287ec823713ec1f0864d0bc5044663a8c95198a1b3465640c9834a1ecc3808f9080b7094c00f825d05560ab4150805b022222ca02dc05b01ee03f415080c902360e5c74e82ad0226163426782ab04ba094c1cd88cf031606ec5188a3b146628fc48d8a2d090e20120c5c915141a28244f6868f031506ee15082ab0d5606ec2908dbf0ce212ec64041bb936e26444d5874b1215046e064805b01ee03f400f90fd1ead044646288dd11d222443a588d08193016c15081130dd60ab415e825301ee03f407481ed01920e5c214850317be0d741cd40c9857a044c0f680e904ba016c07b80fd0542094c22582ad0d56007c219828d1d3a032423183cf0735032615e811304ba016c07b80fd0542094c22586b9055a18b429682ab0192115408889c712fe24444eb874b1329044634281111226132c4ea4111960215bc3478f3e8193044c02d80f701fa0a8415e81ed0d5603a412e82530896007c1568433051a25c474e8eed111a0e6a02dc1130222016c47a80f303760e5c7d385710192028408d896b19f9046e0648113022223d407980f703760e5c7d380a100b615c407e82ad099e16343ed821718cd0446064805b037603cc07b83970ad209741298113022203f415684cf0b1a3aac69581851b1d04460888a8913fa26a45188a951b0e10843ee411189d215c41878a0b13fe259c4ee863b1b0d03260dd839701920aac49540c980b60974129801f022603241588915127216a448d889112161d042b886950bfa0a2c540872d0fc224740fd87f30832308c49840c983760e5c2b4801f0226163446782ab127216a4448890b0516397202dc0f303760e5c2b4801f02262a4c4d988e515920a2c02d80c9126e0ac42c688cf1cb903260898a09014233ea02dc25301ee03cc0dd83970482044c12e8aa10192166c25c8ac9003e2394504881f1366207454982bb054a016c10a824302221cc439a872f0e660c3c18983110f2e1e1c3948abf1e060aac49b81cd18922b2c24c8ff32226057c1d4870f20d6046c38442a5959226cc1458a0915260a9449b82b10b1a233c65142a5814206d48a68487093d09060898a3a83770974129801f062e090415281bb147a2a8c56288e712de032434d81d90b6e2a0482987e70cf22952152c9ab114246a42cc89b08377044c5dc8241062e094c12e801f0bfa1f843f387dd0e7e1fcc3c38f1d037614bc54f88e314720a2c20c876d1e062ad452882f91f1906ee18b82410bfa1f9c3dc81131772094c0dd825d003e198486b8523055e2242120c25307fe06ec12e801f022623945508ac314762b2486b87b11e3a090411082a514d10c5e12983ff0ad2097407980f7003e044c18b89b311ca2a845618a3b1592435c3d884219e3a18321ffc01f1f260ffa18bc1bb04ba06ac2b480f301ee094c00f83170d36108451e8aa3136a239c4b780c90c02090c39a87b920662aba300c8e703b228f40fd8e710c02090439a87b90f0e198c8a34421884226ac4bc88a121ae1ec478e824104420a944c844218a5e1bec51988dd0b2e076421088ee8df71a6c2b385951b0e1f843f387dd0e7e1ee43c38f1d21ae23143b68f0311920be46168e9d1f910c5e12e8253003e044c54f88cb13622b144718a391b0e0a2c5dc87e10fba1cfc3f98f1d0eda10645f08a51156a07ec61141bb822606ec18b8a07211a2b0a18bc113037624fc44f856904ba03cc07b825321ae10843d887b707fe3c743ec889b062e2a8451d860d97c209040fd8600862f15bc6c38aa483770974129801f022606ec5648a3d158a239c5668a0b12de3eb40ec8a6b18f2120c151893883770974129801f02262ee430691a91f26198454f8ac314720c5c0dd8a810fce294433cc7870cc727ac616466182262ee400f8421118a23744728f5d01923c5c54082f9185a2322306c25d003e044c30689b7154a2b2c5638bcd11d11836129866304ba007c08986610c1a23945508a3b21ae1ec478e824104421a92306c60d0fce1ee48a290d708f6237a330c2530cc6044c5618679147118362fe880112f10ffe00f8113140e22cc50489dd11ea07644c3425d8cc20e341c880f701fa10341568253003e044c467866307fe238c46288e511d2165c12e43ff8c1a2b2c56183ff0d4b0a84534460d8c1a28e456386799f5a0a84533460d83b232447dc88fb0c1a28fa331c01f0226281c4598a0911ae2772330c25307220e344fe80f701fa1034156801f02262a4446d8a9314621e8c46b4303860613743e9465f84ce3d9a274c4e906760cfc19b865f11fe))) (q (q (ReplayFast.packedGroup 6 0x1ec25a84b318020b9c19b836323f2483c5fd4321830a4832173c5c1097212d45d2839f0c8e151c5ab83210c0e0b9c3bf433d87ce0c1219dc4b5096621dc1a383e123410c1619e91f91e12362a17ec4ff1766289c3b184dd1db50bde1da85cd0f161fac79742eb87ea0c12174cbb31e160bea100cb6b176503be21486a921e501fe25a84b306721232018c3e107ce2e42000c00118a600c47cb8b70806300c461480010482314a018c0ef0002314c0188fdf181500c60188b450002314c19e807e81df00c45a2800118a60cdc1b3835f06a62dc46058c2900ff47e43bd8eeb0ede1d840b28bd5182e313c28e80ee806300048928c52800300040188c2905ee302c02b8b7106920dec2b384b9096a12cc54e8a9f151211041ca8aa5154215bc4ff40319d3a302c27e833b08921df43b285d90015000660b849f168a0ba477487610002423c605807f006100061758bbb189e00041098be88003127c5a282e91dd21f241758bbb0a2e313c27a80010eee1b241008533047216ac0c742eb893e2b945a240319dfe2dc2000c49f168a0ba47748761000200e40188c0b00fe116c5b842e9805e12e425b82fd00723c3203fc49f168a12e425b800b00fe1d8477482fd00721d7a03fc02b09fa0ba4175833706760d141eb8c29188e01fc61a449f897212dc01f82fd0ee21df424f8b7109be112402b8c2889bf127c5b880330a16302a24fc4b9096e00fc17e8ee90ec21dc43be802121de30a422d834f1815116e27e8b7482cb12e425b816488930cec8fd42df81ee0b7c00f805b1a6d0b7e02d82de888b37ac1198e86876301e403d83b085bf111407e844909aa044c81688f1003e0b7a224c01f1e2210ca222c01f1846111479580fc888b044c12d80e9088a142441b4445803e044c2228d0f231a470c2b888c0888b32046878568870b23a41428a7c852716bc1498f7b0b9e1bfc38985110f7d0bbe0b781e10252127c25f83830b0d0a6e155829b003e432a14dc1e123a20ac4222842f0856133c26a801f0742132c12a85a309be0a6c224838508b50a6e17787cd09c6139c14d860089bf474426f82f10e79137e00f84cb23a211141d081e104aa112421584d5070a0ac422d44cb8556096a22dc35d0af90e1626581c9070a0e842d184de8893111426787750bee47440b784d50856007c87385e308ba116c224838f239117de33e8ab91fb1137e3439151061511de0ed91ce88cf2ef42af444582b211140044457951229bc54b901510c111160068015109910260f08fae859b073c23b412d88120b32033c9ad02262ab400f845709be04b431c8066838f1034449412d83be075c4794067803e237c0898457231e1d643ec84df14020b1400f8a35155604b40338a99201e16545e4840d038e2c0429685f714be2ac2096caab231e1d6c3dc801f0b4e18ec558838d15163ce4233900f08c61204554840d088a071c497816f025a3edc77d85f70d42140a31dd0eb071a2a2a26fc457003e137c31cc28511bd137e00f83910c72137c0eb88de89bf2a642ca8113072e137c80f463982262ab2316c68f20d11886029850e8ac715bc63c445780b629ca144c395055a0a22229c5fb20910a968928337005e158c17882a504e628bc7d0829515be13940fc42a58c420cdc1788563005e03dc7d08009052a465c78280470f2613943168213116e0a943f883331d6a0cc422984571a6a18e4217838f036918e61d386bd0406369446a8dca854b133c3f48ad1054918b62728337120e2b4438b4621866e0bc42b1802f1f420a540a7815103f20cdc27286210426241c38b84bf0fd118866de8cdd1b6a0d2c56f8dba8ac703b4042c791010602142b1460d99c20d246e646018c0a0c72161c2c30c7901fe161807e819b0b0c06645bd858616f22b1c2c30ac50b7616182dc8bfb0b0c3cc40b9858602e228dc2c30a3517ee16188a88bdb0b0c4ce455f8586157a0f3c2c303cd0a36161828c81670b0c059456b858615aa25fc2c3097d072616181c889630b0c25845e3858639e22e8c2c316490f4e16183d28b6f0b0c5ef44078586101a2d6c2c31789167616190428b370b0c31c45998586190a2c5c2c30da115261618b7a86130b0c184450f858630aa283c2c31709014e161805282d70b0c0b541b7858606da01ac2c30069140e161865c89d30b0c35c408d85860232265c2c30d0513261618676897b0b0c2e8449f85863b8a24cc2c30979041e161810680930b0c02443ad85860eb218ec2c30639072e16181ca88b3091c8bb445585862faa225c2c3184d10864328a010833026c49743ff864627021fdc2c3206e18821c0c38114110e6e541871c8703026c49b431783b6165406188bb21310c4e161838086230b0c0f08b76853b049c39041bd85862ae41bd83050356112414e83fb09aa06f2182c37b06090a9632c8386852b0b0c00f81510ba109b602c80fc84bb043c00f889111b60284459418f84b6016c12f40dd839e063c38187050dee1b9406e8146837723d42d4809b034206ec4134245848a206c48a421184224114408410d820204320c5c13d1db905ee169803f183104ee10a8b0480770f9c16985cf004604040fb86cd02b60f8c8d2825d027604fc3b0868d0e6e00ec7b3826502c20a9203ec4fb0b9e008c12e83e3234a192c32487610ed61d8c379807c80ef0f9c01582d30b9e) (ReplayFast.packedGroup 6 0x70c18381bc83fb05045cb416580ea05945cb41bd867230920b2c00109fe0d1418287ab0ece0b92078c001018a02445b283e1036e00ac5a340e781ce03cc04882e681cf031404882ef0122000417d80e707c203cc5b240e783fa009400081b7033603c40738141183a0d540de8c1102ca3c2c5d9414189fe05020fec02500020a440fe4305868a480217dc09100ea03cc5b642ef81e62d6216cc1651e160f8a161c00109fe0bb43b387ab033648046178c1d18220c1c61c41fd81e606de00084ff012201d45b68b6502830d144b99200818b03140ce84db018903361ac8c14818b0334048807500022db45ac8b4700560f9c0cd8b5d036e2d8c0a08b690586111c0628e6d195e04fc0fe8b30827f0f9c25b84b31b6e04fc3cd41fd8a0a024425a80f723de3e842a08b4d04a2293c4d781fd146d0b0e048800116b22d1c01582c2836f024403a8b6d005600041f3819b16ba133c0db82c39f322d820dbc4b50966111c584419b88923c2489a40cd812201d4000833706ca0d445b68b5916ba112477587611d7a2d1a048c0cd01220c141a484b909662a2c55583891531024674e819b019a000418284fb096a12dc2598bf301222fdc16c85cd076a1e543c68ee10e4e1dbc0db82ef03560dec5f683ad175a0b0c885882516362f0c82e854d044a138411c90bc8587066c5f982ef00020c140488bf7036e06ac1bd8bed06fa0dfc06683b50f1e1ea419d8bfb0f1a1dbc25b84b3089e0cac17d83c715aa2c0c4a6905d013a0c6c43c81b1003e0b0c202431b875a2eb425b80530396478c2c88c01005e425c59d42fb89662b54589857314310bbe0008305019a02445fb83b50f1e1ea419d8bfb03362fcc0db807505f6110417742fb819a12d455442ef8972126c54582ef15f225142b6809d15ea044c43a41b7866e0d4458e8bfa8123066c5f980cd060a01d400084b901222fec326834b24021eac3ea87fd178606dc4ba844115b20c8c57c41b78966485c90a832315a902460cd8bf3019a12d425984471612066c5f98351088e39b465780cd0002134426784d317f206dc048837b071e2fb417d8c0121e6150a048c0910b5a10040e5419b819a00041828343097243bc3bf87ab24023a745fd84b50966066c18d8ad315aa0bbe24d83910489066e0668001060a0d0c25c90ef0efe1eac9008e9d17f612e425a819b092e0e24578419b897212d42598af316120e2c24e8b0f162615bc50c40cd819a00040cd82ef07be0cf2177ce9d17f1066e1ed83e717190336000830509f63a7406682ef099e0da41a0819b17ee0f645c0419b899e0c8419b8383088e0dfc255819b01190c8626784b907a60c841fa8bf317da43bc76a877b04661dbc5e183ad133e2eb21a0c0cd05de000418284fb00520d248ff83e706820c841b78b8686830d2426783690682108c25383fc884712cc54843fd897212d42598351071a127460d888312a6026c76a4341899e0d021e9c4b5096e12cc56e8b21093a2c6a1d6c4b9096e42921b4c4b9096a12cc0d58aff093a2bf21a0c4b3158d0bbe74e834105de0002066ce9d0682000406682ef80622fea066c4b90966133c54f8305019a0e341c59207099e12cc49a8a070ade026c44240cd899e0c1432384b709661fa425480cd088e0df4226832905de2b742b98a2085df191c26784af09521fa425982ef09320572066c647099e12bc88184a90fd200042ed8e9d060a12dc259836907062b745738587085a3c641fc85bd019a0e9a1c1c34306922fca1b4c647099e440c3f4838306d20e7e2a48fa086d31fa41c18647099e12bc74e839f06d2147487b83d2873f133c80b83f5174e10c408b88f886d31fa41c18647099e12bc880836907fa0f4a1b4c4cf0ce210c21a0c00107c20f9419ece9d17010c1603a83051d3a301a17dc4b70966183c21182fa860b01d400084ff00520cf461e83db060a30941af834118290d7e03a800107b612dc2598bb30ec21d9c774879d02ca10940218b42868312e41bd8a98860f0fd41bd83070c3623dc26b8034867b01d4014800109fe12d4259836f1f323094619833d188621dc1a383e10ece1eac2478185172d0cf625a84b3099e111c55e433b86964802190c4b50966111c267835115c10c6e25c8ace84030f6c0a040758d7e080403a8b808403080400084ff06de3e5c03a8b4685cf03dc598429187b64842100c07504822e1a05cc5010b8201fe5d28ee722da02e203ac6bf04823e5c00084b5096601d403f8bf307ce04ac60e8877068e0c820a0c4b70966080203fc0011f2e090435f8075028213dc19e807f07ca0a4203fc14109ee01d419e807f0efe47e41a0829080ff01d40a084f7067a1eac03f829182562fea03fc4b509660d048fb4075828212e425a8b5916ba01fc19b8ebd0ec21cdc775920b06360c645a780750a8e08c4148826516a101fe1f3802b09ee436c2e287ab07ce1634323807f02fa2d920a0c4b709660d7c1738b5916ba2da428085c106760e7c773911122da155c5ab8b4f075a181c9058b6316aa1dfc0a0879d084d0cee19b83631d7a2d943b087671dd61eac905807f169e191c1b442e786be12d425982e717e6308419d833706c63af460e832186421d9a19dc5c1174a191c19d817d18390d7e1f383e507be30045fd8bf90a0217041b1851b0bfa18748b6859a85cf0b9c27f830485cf)) (q (ReplayFast.packedGroup 6 0xec03e8c5d129603d46798ce700020f9c456407da17e03d40148cfd07ce01f4673403b8052339467d8bdd0002317407a803b19cd00a607a80291d3a0a7a014c029217e018e27f82ea8053018c7028be5194642fc2e7802905a61ebc080823f07c61b34173815b0ec2060434681370e6e03ec132406397ba252c2f4895f053e00041f382eb1bca381471f81f50b9e397458588810ec2088c03142eb84662efc03b8dd085bb27e4089884e857b28345038ff113e106b602681ac84db09b400f8159035e12f2136c02f02b1089e28e90f683db184417e419ba38e217c493417f986e163200dc26d193a006c3c941639f4203f20a4c3a507fe0e9a09dc61f0c3a066a08ec10922c9046e2ba86d313aa12144e440e7855a096a05cc42d07850006073800106f2355203cc0b901f900060008d6301ce05f400085c51ac5000607380010c5e3322000c11d1ac20d24014809509fa159c17182d301ce118c5be813b17aa1d843b5876500163b9476586df1e4a046c4cf8d3f217e07d42a680790af2089c84d90b306ae073c000411b80b2046a09dc11d012a159c63680f7027642fc3c985d709ca0bac123808f00e215246ae413b8692039c09d8f071ab104ee63680e708c604ec4a58d56827701ec1a4802909fa116c1b587610ed63bac36f91f121de441c0b183750a9d04762e38bdd01fa13f416985430016141428c91c103f213a4286818f001e412411c8d4b0f8e34fa08dcd33022e0ba422140e781ce358c0bf8cc91d3a3554014845b0ece1f0c6af800b05de046a073c5c501ce358416e821c81cf002c0bf8cc90a1207b46ac807b1d3a35546af912518da47943b586df01b61d8c76c87611d9613e42b3834716fa0f8415e8d33042a4454618813b20fe052406c811d0c1e039c1b542bd82fe33248928c6d1d3a35546af91e50ec23bac27c850903da35641a382d3133e34fc0fa8553215a0dcc2948d571a96144c808414980520af438d8c31027641fc2cb811d0c1e11d437e814885cb3cd4794822482ff3e5c6b18d5f0016193486385211aaa0d1427e82e50ece1f0c17785e481cf05fc07342ef8b9e352a175cd6109f23bfc3b387c300160f7430790931a950ba611c818e85cf173c8d242d9863a11347a042c3823e0eaa14ac53709d10a4e2b790008373027423b41af835e06e210ecbdd01f904b60f49024819b181c2d58a2301ae08bc2b3852f0b56035c20686cf00e20a4c414812d18ca033447183890805033606b852f025a16ac130882900e231942b385b50fbe1f143f0871f0fba0a4c156852f0d2a22cc46e88e90136165444882a311a218cc066864f0c160872096c52f0ace16d43ef87c501ae0a4c20686cf0d2a08f447184cf052a237406185951f3e224415888e9025a234c15188d10c66193c2ed88de852b14bc2d58829071240f4201858d1a4a0ac4448848711bd0a4e06b80710a5e01741458ca085230e9c18a83a484d7044c28c420190720eca0e1c5c7218e458c08981c316de1a9c3138075010a045a0fec1ab00e23c1414d919a8387044c2f68361022e171c2df85c9072a044c31186270ce201d460785f9095a003400a88ab016106f631186710bf212ea0dbc4f10cc906b6023838683370c7431f85d082e309bc0e54169940e24544f6900b141905960d58327095505063a1825e827f17fc812400180020a4a01dc001007500f6000803c80fb000403e40fb800209aa03bc00100ed03c6000854481cf000475940cd80024222062c00103590246029820c80eb19c42ce406d90be22e479e8a7d10ba411c36187b3034e409a022c38b125900fe5638869126a29dc5038693006b43640d38e3a80630094563893509122aaa012c8a31a0a2ac200ec9050bba134c26880350611004e24d816f03ca067a000c09100260074000837916c90006048801d168e01d45b6801300020f94066834f16b90076863801380020314009801d008a2fea00ec013018a00c40004013818a00740098025036e039c03a8001096a12cc01f80f1027e0b64775878b00da0ed407d833706aa0b0c75e8c2518861d9c90587ab1796123c0bc8f7481f706dc03a8001097212d407d8141187a30cc17583f5184a0ce4905831912f62f2c2a385bb150503ee03a8c43187230bc0cd82eb183903c600e8013004a000427f89ca80db01d40008c110282305201fc075000207f45c8401d81ce03140488075000212d42598b59180e2fec32680cd17e600743d3803e803b02445ac800100ea301c0628bfb019a2fcc32680e7096a12cc00e803f892205e44c9401d8f5a1fbc0008ee900ea301c0628bfb019a2fcc3268013097212d42598b81003a2fb41bd8af315e2110457c401d897212dc01f83028027039c062809100ea00040098b59180e2fec59d806d019a00745f940cd867e47d2036c013018a2fec000804587ca2e02009c0c5000200c407880c500262cfc5c88075018a310c073802b0336307400ec3550601004e0788075000205940158141168600b40098c3d06be0332009c075000200ac0a080e7003a312c3158bb7005a12d40228c15075a1dcc7748ee10ec20eec75e8c33066e0ce46128fa1052a05a4009404581ce031425a84b3105e0114026921d02e201b42158b08803b00b4000802b028201d410082e9187a3054026806d026a053c0a884c917ce007417b80fb1866) (ReplayFast.packedGroup 6 0x39bc48f82b9122a25442b78fd308c6250c65982ed12461c5431989490be203c42c98595128a034c19184550a7e05cc82483be85db16ec333830f0f0a2512111c25f055a05e413182ed143e21f45568b130bde32cc0e98e6f14ba0bbc07e8bdd04450bbe5898aad081a10b40a48b0705f20fc201ed11b0c4a374c01e8dc085db098c5558aad01ae2802175c42f0c4e446c6e98bdd06250b9e06d900a85b711fc76242d7851626ca164c28513650b0e4ee8a071166214450680c103b23d1c45f40938ad611443d0408b8116024c1c342b3806200fc645806d0ff6249214fc175056504365da8f4b0b15000e01586f3000604341f3800480ff140403f428d86aa0e1a132c4890136455a06dc48301b5098e21780b484bb10ac5d4423f88362ac2114c287136d06962448262825b02ac35881e902ae056400f812d034a0e842c78228834b02ac0c7815903d206bc57781a50d6204b400f83a11e0a0edc31082a10e8508a60c78f050abe14fa111ce6f04be1aac31386710c4612b436b83a50e86034c4c28297073d082e35591ea816b07a4136404d9f4200bc786804d1d1a011c5ee8eaf15ca373c05a8135003e05440058e610426088c2f4879304be3a2c4af84e70472236410584a0844716ac5728dcf17ba3abc73082130016007c3c98fc700a600ac1e68d2f108a027c4b340b597ba2b9405a8dce84170fa42db8ea0816b3abc05a86271cc2084c4da40cf89163c3a03ec94300fa033a0ddc5090aa905ee0bd8611198204f46c7417b801604f466240fb945203ea097c92f10ca2804556842115321f3c5584123822a02ac0f886b1026a007c14d842b085e3a74267820b066e0ab41c48543024600bc57287931e0a01bc00482a104be3dc42738467008e2c442db8593079e06d44d68919025e0a04526412f943a21ec58a8af7163240fc4a741238d6202ac08a801f085610bc10582ad02860a8409784cf1d3a097c091839b0452119a091c115085e082c15680ab02863a742678123079e07c400f829b0c6e262c19b8135036a26b448c817b04a202442718779044505ee1e7867d049a117431a805e82471ac40f880ab022a007c14d842b085e082c31b83891316054c0918337099e3a740be817b061619f41fd878108be09344c9823f0aba14840dd80d180e602c416d80d0847f007c09a81b504471084486420b8156007c08a83a1041618dc14d80b71d3a10bc215813503e21ac412f85430b4e11541ae8245036a34b468c8d0919a613fc46c420b95ca252c1508140825f46e47ff85090c0a155208ac1f104da016c11740ab83e2044c05580fd04da01c2055c25505563a74029812f04161e4c27284e7224a0e5408a80aa84173a74105412f84aa3a7408986b100e2045c7b0812f17a5082e08b88b11ec1080e0ff82b1136e12144d641ff9216121c4d641f588e219a40fa4197800e328c4cf853482d70e646318871197d01862e98060816b418c35a801a816333746718cc713c63362055c25b059e044c1c78b231e0a09b406a85b7072a11ac198808792ee2a2a041c5a3162101ce62f8c6918b6315c30882e680a701cc1588f97004e23fc029811300e6009c5b7877909c600cc05a80830556021c476820d0b7e022404a819d05923c442ef874f08ad014e0898033004e02d404180730556021c476862b16de1de4271820d0e7a070c2d9402780e6065c0198113216a02ac155877904b6138c02983b9004e3c32029c24b00a605aa039c0330226433c058807304aa1de474e820b1e0a045a039c7cb0066044c5c7807303fe3994338867b0162020c86780b70ef223b42718395041a18ac7888fef087203f20ffc033022602c40418073219e02dc3e586a30b060e543bc825b11da138c2d1820d0c5601d484a8f1101fa37047f7843881a334340688d0883eb104c16141e7880e195a0e0c5051ed905ee0e0817a83631754258418d87ce13ca0c0c4070d6d05f6146845481db03b42f6417b8362079a0adc3cf00cd04de4e688490d223b1208ac13504b903fe8a988570142210207dc3ed142503ae8148fb481b71b0c82381a7031a1eca064c47d0cea032418640d783a6120c2b785630cd61bc2052c43b03d2462a00ec37b003a06aa04cc56d0c590206055884c80fb39dc4ac82028083122481c403d8d4215fc18e403b8b46167c2d088a522f500a62e185fc804f005400680eb01da42d4024400780523a74020803b04823adc89280010a42009c0038185013238cc6f08c9f1c86396c0fa85531d7a1d8477590ad06e613fc1698001167a38040bd81ff1c7a14a46d740078052171474e8241008200ec0038001004e3adc156807d04c2035c1d880a4800f00ec01485090002009c2e28e9d008214841208eb7224a3ffc8dc85890a8e07e407e85fd001a004403e803d0aee268c00382ed0206040410687611ba237ec6fe8f111dd60f0421e8baa807b009c64c8e351c7238b46ed8df909ee0b5c03d81f50b9e04047ca903504ce08346d440078002009c2bb89a3000e03fc0808b3d191e367c70180db007901f600080270a421b6c36f86ef0ed604540808b3d000a21dc6fc4041825600a201dc0290b8a05f401486bf048200046788cf919ea339467f8eb11d7a1d84775843f0102154c18f87670f861dac5a98ce70082056a014c02900763a74678403b805233f4672854d03ea)))) (q (q (q (ReplayFast.packedGroup 6 0x80c0c0867b0be60f3c0db89c9026e25b2059c39d026a00b435381c3022619640d585c50c0e189c206814f02a200241bf8549011a05f40c0867b0bea17cc4af83cf036e2594059863100fa33446838d291a2e00ac07240b39cde1a9c08982a71eaa12b4476408d83560dfc1bd808d097e05941589102801306b4004402d831606641ce81d1099e2d0405580b3005a0612059c18b073a0e540cc81d1029e133c5a0829b09ae02ac08980b3030b03840c241d183160e7421586ad03320e540898a8b06ba16fc03785e283730f445454199872a0bc20c5c11300e207ac136418993ee215484e8a1481d32b0c0c4893705622b2c0748f3c83132b0c79e847d155905b60b6904d158505b68bf801f10d602747f680c3154226cc00f886b22fe2b240e8828721ba1d6c3838189034e05b20c4c01f10d62ab4243908282eb027439c416d871206e4549415f82c218cc2448691081e131c7e28f4f0f6a1ecc04d87970e023dec1ec8e6f0b0a279206cc2f301b21a3453d80ab1591036653e80ab1595031604a80d9033e057c062416981c246320aec0e10b66007c1304157927224c449a84152145038636e8f1102ae038452c824f02ae05a4070415781c21b742d9829b072a095c0ae81571161057648582871271055e089815d00b215843718701013a0e54178838f03fa049c5e3806f1e0a1ab414d85c50bc6055c3f489771dea0cbc0ba816d03fe121c1438aae82db345c66889031a0e0f5c532415783d64092070c6dd0b66049c089885d01c20a6c1c783950d5a249413b8257013a0974458806f178e07f4178829b124a07ac0ab8a730bc61fa42438e7e81c329ec2d986dd030629dc0b6838b033203847eb8d5b020723fc08b40e18226217453b81dd030629ec0cc917d099a1edc37287b30f061c043da879714ea1b742d9899902da0e2c12b85a101c2249439e80590402027c4f840e18bd6077404e84810ac2038410b80bb034e06a430b838703120fbc187810307b2062c1a641999e221b720b6c27714e205b42068ba922f905b6089885d0186077409384cd0d8e1edc02c86e51ebe038433f89f082d30a1c14c415d908a0a1c436411d839e076c492411b94b210c400d40f78b56206440b816910a103ce0c785c70b920f3c02d909508d60d7440580f3108e0682079cb33037a3b4c7b040eb8ce60fdc2f140cb80e201bc05c40a7855a09fa03cd055201d019e15e891480b701e400f805b01ee03f4053843a80b7044c02d80cb00f22b0a02dc0cb00ce016c03c80f301d60e3403c801f0ca6046c7da8595153d046e03c8a7681d701e400f86530226057453b8fb50cd60472065c05b022605b408d80670196035c2418f3d14f1032e492801f00f2194c0898f3d08fe24ac1c680cb0ade03aa08dc067003e016c0cc811b03c622644948285201e10744a8411b8226046c54341e380ce016c00f80790ca6078c08990a1099a1ef43ae8fd514f9078e00f8b26833301e44d3817f9af63cf20b6ca0d00ce245482387bd0eba304c02d89f082b7265c82387b30e02120c7dd8233101d04765488a07158e14ec14940eb823a03ac82c892c823b416455240eb890603aa08dc11301962b2a079d08d140d032e79e8483126d019e06580f300b60ac40338079022605fa079c0f70725032e07982b1023a019c02d807901ee044c07e89b3134227540eb80eb023610341c680ca823b03cc158806703b2016c03c80f7022603f420689b301963ee444982c1071a19ac262899a81e7019c08e806701e5047602d80f7003e03f4206906481e701e400f88a681d311ec556406780b603cc07b80fd03c63a7403c801f022610cc0ad80e9031e3fdc11c824900ce211c1fc81cb023a13bc0b6415b81ee03f403c801f087603cc16f81e31d3a044c480826b0c3e26f40be818f04722f6c03340f385be03cc02d80f701fa103403c80f9800e3c6a053c6a1014e3a7408980e901f2063c0be8239033213a432d815a83331a8403c801f181d05fe26c89b30ade0b02065c079003e044c4d985b91126229c4e281d7239501e602d825b03de03dc0658079057208e402d8391072e007c03380fd099e13540be843712e21f9447f83d080f303dc07e839711fe01e4079805b072e007c089827303323e6c0bf82ed9a6e001a139c23900ce1aa40f780cb057210a422a84cf01e6016c1cb801f04e625dc17683d1133e343c36042ed80f203cc02d8397003e23f400342738d5201e415c80f300b60e441cb801f02263bd48408007205a23c469b4079872e23fc07b80f300b6007c07e84cf00f2230411189fc80f303cc07b80fd099e0e5c47f805b003e044c4fe8273044601e40bf827a84e7007c1cb839100b603cc07b80fd13fa135426788ff0572044c3f882731dea09ec84085f9205a188a15cc39711fe25a4267826b0472016c00f916300ce16cc29042979afa006a131c007052e3d5212fc2590eae1fcc30c408786ba021a120c5c71201088e758824104e506168928272825f0ac485b403d8d4200f2078c1850001037e04c8aab01e2037c206816281bf03c43098aad025e47743db86e50556280420c80de825f214c155883d013221e4156887d01ae2ab204cc2ab055a2ac41508a65155a0ab449780f111be073404c8389025d02665458245013103c613182ab155a088c0f486ab107a097c156894d0d36) (ReplayFast.packedGroup 6 0x8fc807407f936e0a6c1c788e920ea030c5524041952e24ec0208487156101060ed8a97058a0384165875b1e1e24ea01ec1dd03aa047453b829b11a500d643088510ae621ba00fc1130f49006e06588e50036007c49b82ab027d007e504803d1596032c4728aad02f2042c0e68489003e29e41508a690082088451d825310d626cc117838100ba103406e401b81962394556801b026e24da00fc03d15962ab449b848914121a4c02d803510d5006e504803d1596032c472801f055629e40eb801b094a126c072401b8196239400d82ab14f2075c01e8acb0d260b2c3ad87510eae1bdc15a801f03ca2ab483c82a7081a10a4534805b156e480c435811f1fba2afc062801301763fd4290403d9412007c158807f072e21ac1c084a3055a29e406588e5126e2ab4085801b055203bc01e8a69156e10340b0811f05921bd203fc2ad003e0ac453c80cb11ca24dc0e6801b155a2a4c24380a122ae1c0c37f87010f2e1e7c3aa82c7225a17e490d8f3b085201fc55b844103ea2afa065c01f05d6006a00fc0cb158603a400f886b03ba006c5568f3105562adc06c893681d3053c07980e9158623940a782ab126e40c4556414f81d22ab456188e5083a46fa074c0e911ca04fc56180e901e62394556814f126e042c23e81d9078a1ecc3808f7b0d49053e15588e5027f0b2453c40e981d20aac06540e99586007c43581dd00362ab449b80cb1e622adc06cc2ad05422b2c0af8a68819703a453c401b955a2b2400d8937019629e409f80d91fd62b0a09fc0cb003624dc55688e502d204de085800081b3032c0ae801b126e032c53c816d15262b245568b23156e17ac20887e305122b2a065c01b126e04dc06588e5003e21ac1c081cf058a2b2455682ad05422b2c06c8a690bb60692065c1370036032c0794137955a2b2400d89371586106c1568acb0bb6238435240f3855a2b2a00dcaad1592006c14d8ac3083603cc56582af077903ce5568ac900360a6c561841b003e21ac23d8d01134a18cc53c82a314d1006e56488e505ae23948a6801b087610dc1588acb159203cc1558a7881e7079455685db11ca09640eb90df04be1d4c3aa866914a63c743e282750266308c242846f03f62a4c55f816f0712072c5508be1049628ea072ca9308e62afa06ac05b074d032e5648aad126e28240e6868d0bb6042c32a8a93072e0e244358aa101860e047f3826481771a4c7f680c307122a82059c59506d902361418c8911990216232846880973d744504049936205fc4cc401d8012012402582ab005a02341ce81e1003a04fc13e401d805a0124155804b001202341ce8961144a27dc34c811310aa171402c8e9d003606247e6814f071602ec060808514221c344f08a2f044600743a1408d873a044c0048049011a16ac15582dd009600b40f080b3027e1aca059c009009200b44b0900e811b002402482ab011a3f0c024802d073a07840258c2308624092046c02d00920e74004896103ba012c155805909da403c4b1869707661c4415386c70f6e27cc372874301c603044ed408383ba406c4634049873a078413685c70091012e155804b04b6092c1ce8083029e00bc1884083873a0a747bf4047873a0544572802f001200b408987931e1a12f427280470226023c47682a1055a0aac08980f68093044c0048a011d3a2b947ed85f30196211c4b34009873a04d402485c715ca03b40048083011a189a041c00901da2b942e38049073a04d4041808d82a21714089802f0f263a7425e84e5011e24f405880b3011a33ac05ace270466375a059cdf71a5a08cc02640b19a8e334c1198d8e811b3cdc30689e2810702341ce4009873a020c004808d809202d4070408381da2b94024839d005a17140898083011a01340178f0d1ee2001402388ed05560ab415080b1042609a44848989131a056c4c040b1857e3672046c5c500922b9407680091d3a020c2e38611016602344da82a5042602c469882331a7502ce4da82a504262504058408d8092002430885c515ca3a742e3895f0b5600ac1f3808d1d7a1d9c3e185e109ba14c2046c2a51369020e1ce8151022602cc01784bc80133a742e386271fb617cc004833701da2b940248113011a01bc065802f0106096c15580d50426211c21080b081ab03cc4d6408d873a171c3138151029e00241c58113011a091c2a480b3811e13943c9408d8bf603542cc408b84aa0382024c0ed000e00bc0898f0503f2139411882a91e1a32c412a8049005a044c15940498092022c08989168093001c02484e505ea0232024c39d03c2023c02482a7045a08c40078e10811b1714003839d03c2044c2778565154e0dc41c58195094e12f41ce81e1005a044c00884590e4615241e482ab0d95022e1ce81e1005a06ac04680b30036053c00385a10116039406982a7045503960e58263070d02ce2068409035e141c52c408d8b8e0026178802d03560e740468627029e054405984ab00120ca425f4009805a044c32c8009035502ce01681ab073a189c04682b12206152406984ca811b189c046839d151610b401686a70226196403785e3079d02361ce802d022619640d580b303d20394004837f026e053c0468548826f02cc05a839c81cb02cc12a839d1cde00b4089908b00de3cc432c81ab016a070c2e287f106f614ac1bf86a70226016415285490bc6)) (q (ReplayFast.packedGroup 6 0x101c19a83890ba100be7d08035008e00b4091802d006a054402d802f097a01bc7828f0d15ca0e941d380410b4a00f2020c1ad064605da01ec18f011e261201ac03517ba189a01ac02f15ca016c0d9826d1e0a07e416781e103d63dc413084e511da00241188fc30552019a016c05b04c1009e01688b5004d00b60ce8027804e044c15880b6804f044c0e1839506c203b408b80fd003e009c12a80e1081a148476f4027818e430200fc0270156016c00f885d004e0e3c53880c3007a266401688d300ba038c3718701072a29bc0388035056229f44f88573013e17146518c670386038201ac85d14de2494539809d090e455a013c05b004e00d40418e6f01c2010415682a101ed010601a80271cde01fc0704035803e016c117840d006a266442e8a77008227c446982b100ba29f434886c705b6012201ac2ab0b56016c01a804510a224545038819102e0b9c15089ec808b00d402d822f081a01a449a883b04861a4416d86c7008a24aa034c03500b601a4434815b0542216a034c03500d2036c4718f230dc20a8412a874514ce41b451c406980b6211448589b101b6259a01ac035055a26da01ac035055a23a201ac2a1004e0a2c0348a6d006a29aa034c027051601a45068035141501a602d822f081a0ab449d8ac710de058404d8031128d009e013801f00b601a44cc885d14ee27c403c88d300ba0ac453e869105b629bc1c58a71236e1b1a03cc083004d01a61558027804e39bc013806900b602144288079122902160e180070bf2021203cc069004e17e40e1805b00f208f4003808584aa16fc147407980d2009c02d822f081a01c42fc81c318ba09542e3809b05863c44376402780f2016c034808511c626c4434805d126a01c4503809b18ba009c05b408580fe281a03cc06900f224e4042807f1229021602d883b03ba090c448814d21ad01e602d8079010a20b443690d70d2e1ed438f80a11306184a050c05b108a105c4338c2303f60862042c07920aa01e4042809b03a601a405080bb11ce0ecc3db86e52012095446240bb80ba26d486b87b70dca402412a89788143026c0e9820111ce0324557408580b621447c988b3141608f434b813880f3074c034805b04aa01e43db86e500fe21444ee80c101c601640a1407f8012050a03cc25500f2074c186852308fa1a5c5574079881a03f459c8009165d01a600f805b14ee24940cd80690dca1edc03f818300f101fe00f85f91372103488e8a7280d3016c00f892514ee21740348a7120e6026c4f840799d0a148a034c01f124a016c0208a7710ba0e2c537809d17fe069c73781831cd1010602d801f0336249442e899911a601740208561118e0126537838b14e1010600f88d3124a29dc37287b7208e435c53e8a7b006b171c61b401f80820b142e2805b00d2181c34c80e1009200740418079072a0ac400f8845105a075c86e87550e52171c42880351cba065c04a8236803f016c34c8395058a181c070801f1f9a40f434c82c50c0e03847e6805b08ee027c11e401f858a181c07081db21ba1d5c37b82b1071e0e540d480c311ba26ac02e814b083e007a03cc05b136221a41d188e312fa017483a875703521bdc0a5840d045d01260248fef058a01a430380e10082016c10890dd0eb61b9c03c89b110d2238c49a8f23140d01e603482c50c0e038402d821121ba1d6c3738395071e058c2678079207a21844638a8880f3016c05b88ff044501a6024804100b601a4436807f10d101a6024804103b601a4041807913622b1447182b1050a01742e38ac71cce446434981a9032501e6034808300920e3c158807900ff1ab47ac4079858a038403c406983b60104162807f01c22b141ca838f1eca01a203fc0490b8e3f6a024c2c50bf203843018049071e046a024c2c50bf20384024860300fe0e5408d407f835600b601688b080f3016c4da886d159a29247548aa280930b142fc80e10c0610dc2fc8603052d0106024812700f2077c34f808505961d6c3dc900f081a010432384c300b602847f78603028a055c03f904d0716333a050c5c720b5021616280bb01c1010602080490107049c03cc01d1ebd012626182c50176038403c404180b61a7c02087d109860b14024883b010a020c1218891050a443484e8045075d021626182c501c200c43fd408380b61a7c02080830c823cf2041c0830386016c34f80410fa2130c0508085017717e40e389b881430f2c3ba4085858a012413c891c8107070c26187fb08c6020c04287fa8083010443740838eea00c203fc04100fe0b14070811a80ff076c16280e105961d6c3738395053601fc54c892f02ea2a2a03fc1db058a0384165875b0dce01fc54d8a8d02ea24c203fc1db05961d6c3a885c508820aa4236807f14c21fd4547407f8ea21b9c03f892d1266059c490407f83b605d404e919f14c501a649c8a9502ea2a8a020c9b703b60b1402088e9070a017483a82cb213a06a43ab8aa50dee0e3c596814a808301044db806904f239bc52b406980d22a5c0ed82cb0eb61b9c03f8ac708f22ac203fc38f05362a940ba893a80d326dc1c58aa5018641d44748395158e01040348abb21762ac2034caa500d204a42168ab10a5215ec52b827901061fec02c8155114501060ed82c501c22b34165875b0f7201041ca8ac7047e41c2020c041159a0b14070807f158e) (ReplayFast.packedGroup 6 0x29f4506802501be0386155893a804b0aac01240df80f217bc00d4015802a0492028c01500a1037600a81408037005400d405b802a016a06cc01501bd035600a89b28197005407d40ab802a2822051c01501e5027e00a80ec81270054074408f802a0702045c0150ab5021e00a81b48107005447a407b802a3e9a029c0150dd5013e00a88ce8097005428c4047802a027a022c015011d010600a8894807f0054020403b802a256a01bc015031d00b600a802c803f28ac4478044803b035400ac02f003e3a7408b801508c600740258f6104aa00dc7e18c8a806f007c08b8f6104aa267c00e8082802b3a7400e804b005e03f42188037003e022c00a4037806e012c00e811b003e00ec02985c501fa103474e8371022e005417f825501f100562df85c900760e2c02985c506e2045c0518209040e04c425d84e309d6003400a8093034500de02c8046803b171c00e8255005e1a9c74e81bd022d00762e386a70b7e3a7401f801d0096014c7ed8671022e17e42fa8037133e01ec176403f8d16012c004840d08163eac018803e80970e5401dc03b005e040c027804b0355013e017804f11fe02ac02b84cf010e1484545408791fa10bc45889be80af00bc07e404f80a600ec2e288ff0fe200bc08b80fd0fd2012e00f804e8077171c0178393005e23fc08b808700761abc12a802b00ad00ee025838f00763eaa043c02f11fe032c043803b13f9032e01d8966810f014c2e2814b120d012e59a8ef50b8a06ac055804b08820a7a025c053002500de08b8037055601ec043804b098209ea043cf8901f901ee0f080fe80ef004400c865103f100ee0178e9d010e03f408b803b015201dc00a80d880ef01ec04380fd1d3a045c02980770d4e001c06581f9115e149c272912b06660cc41c78d371ebe002414f40cb810e03f474e8117007602a400680d88153147c76b8505001e04ea053cdf704663aba043c07b00ee020e02980e1000d01ee12a8e9d005e00ac4dd4077805e0bfc1dc405789760cb4103404b9182020c7e14047805e00f601e8e9d193100f601e8ca30256327c652803d1946011c5fe836718ba0d4c64d807b066e0f8427f8145000e03c40544047994a327c1f0803d194600a426182e30c8e011c62e822310ee1d9c3d584950001011e01e812f194500f61718ca50002326459b804718ba00f410f8077191d011e64c8047066e0d146538c9e808f012c3e58046809700cc0008c99194a3af43b087370142014c0fc802d09c60b3c048865f191d011e64c804700020f9c652404798f6328428a81f3193213f416980570a7a326c652854b226a1d8438985cf191d00f6652800118ba32142a682330ace20fc64c83e71d7a212c3b085ab1dca0ba4112402b8056007c06a402b854200ac055804701d200f2023c2710057021c15682ab010a092c126802b024e3a7406582ab21ca02ac0f886b1008e016c22a846a808f3e848728bfd0a86233c66a8cfd1a56319c09e804a8057021412582ab21ca0ab45fe82a1010e267c05581f104ce072c0a785f90a8600f42e585811d3a011c4d989b5014e037434a8cd519fa342c68d8d2b19da00ac1eb85a9136e07b439d82cd00e1011e055854321ca2ff4065801b119e33546858d1b1a5633b41eb88f50b5214bc39d8acd0322011a0a7c085049607c40e5824d010e3f5c05586b103ce270401e4087815607c4358860302662c8c15682ab010a16340b190e5049609340be81cb11fe079c043414b82d6085c111410d83960dfc22f40e78c2a241c54540c5821a147429286288173188462a8460804f088c0dc4009801210341568faa8013053c00490fd0296039c2d182951fb50026156802d1cde0ab4158840d004e039c00485a3052a3f6c74e85f3022e267c06c80f9002e3bdc20580b90d123e04062846a829f0ab42068f3280c335a46b88d671a9a01846a040af8b8a06ea040c0af010103ae34080ea829b17148b8404d809a33120a2c5c5171504fe2e291b881ff216408b40d98d4e01d203bc4fb00ed025e18b8096810b02ac0c74029810a04a40a68028810b171407f813f0252449405280d880db074c0e78084807f01b401f40ff829a171428491b91ffe45c45c5912501b2051407f80fd1d3a3dac092801106c60f041e780df086904960f4863702a6050c092820d04a2063a0a6c5c502970ab401641458b8a00b4156814480e7085c03941498b8a3ffc29c81490b1105162e291b91ffe051407f9125237603f4218867106a645220a4c559229105161b180fe8283037c4fa413f841600b2028c051031d04e61a9910e80cf165403341379a1233ac67d89e31a5904a689280fc823b3a3c8ee40ff8b8a0352024c0ff1256284c04d804881b7036c505411391d202664db805d00f1016e02d809881bf016c06f410f80b6108207fc05b01fd03de02d82e481e7016c14840ed80b60522074c05b028101b602d806c807f016c01f40e580b6184a071c05b0489037602d835a81b7016c41340d980b6382a065c05b021d032602d86f8818f016c0d040c580b619fa060c05b12ad02ee02d9212816f016c11e40a180b642d204fc05b0749023e02d8830810b016c42a407f80b620d203cc05b10dd01c602d884480df016c416406980b62142033c05b10c5012602d8872808f016c436404580b6222a020c05b111100f602d83a0806b))) (q (q (ReplayFast.packedGroup 6 0x26d2001c02d055a00b4001800107d6147415080058126011a000c02f0046001c011802f0036000c01b80fd081a01c400089b123ba07743d98bb10e5226ac4c2821f04690006038802d0036000401182ab000a242c02783891351001e003800319020b82003c567005200ec5fe813f0016006c01686b102521034892800d028a14240578389029a179c00a8007019a019c2d8400d805a00a401d82ab17fa0e24002400b8052010401f803b027e3ddc0019125136a3e5c06d90b8800b031c02c4003800a00ec01680370d6207c4125800317fa3dac28480af027e00340078011041a3c4413781cb02ee125c0a44007851603340374003800a00b40f886b10032023c01b824b049a3a744cf803b002e004c02b8977000e03d426782ab00060dc402480cb1a5d001e74e8013000a005c02b8977005a0064047895f133e001c0588035026e002c0318e5c80173af43b28f250ec23b944f18e2701ee375a003ce9d0026001400b805712ee00b400c84cf06e201ea002c017002600a400e8337133e00b416882cf055a0aac0178e9d00ae00dc126824b000e15444af8003003e36fc03a8c4501b205f475d8039002a31bc107846b05aa085c01080050016018411d83d50a2635d2005c217027a3d6c36240058042002c002813d03ee040401280ad00c9007e01489b50056009c10b801f18d100ae014802b042e007c62d8c5f11aa315a00fc029018200c400f80d70ade0442015c0b1006a04dc4f1818d006215bc7134003800618440588035026e278c05a400392be00bc00580050202009c015800318d22fc47b1817d17dd000e4af823302f60134745821700062f52015cded191a04f446c817d1be5009e0538d2c802f00b41678033014200b4317802b005e03f4206803704960934150877909ce1394271899f012a072c1558091023204cc13780bb00a2016c16882ad063a19140b983a90046000400d82370e561ca43cb87df160219b42ca83ef1535004e2a8802f01fa00b4168802706a200dc1268e9d002601d400b806b01b1004e01780fd005a004c0524035888a04da009c02d004e0d5400981f90022003c00686b1003200dc125824d05fe0e240038035064a112c5b98123040a023201ac1f10d622d7c01a817702e2143a009c4e5005a07c4013805f0026129436c819e80bf138c01686b103e2006404780370496093474e802f0542017c03983cf02460394043810f18c901ce1a8802680d715ac1e7402b85564392013c037049a009c10e80a9011d009e0358037049609340168e9d005e00fc01581f909c6139416782d1055a0a8402f802715a2072c048826f05b1017e08385810a06072c1378090804f017c1e780e30116039c545802700e6349a015c011001e0034035803f006e09340168e9d005e017c16880fd0ad601d401581430246143c15683b700fa0f3c071808b1a4d00ae01682d1005601da039c073040501de01780fd006e0934008856b001e00340358e9d0a1e0edc046802680d70224249405f80762ff202cc0591215016e2d380d30519016606a89ab136e1f5c038404f8d1e011624580cf0fce201c7e74041803200b201fc2ab005900660778019022a10bc5d3401980b603bc00c80531d3a0f3c0df83c2803302141558aef16823e840f8805b0d6203bc01d86230ce2458c2f98e9d0a420f3c2ae80eb039206c42db8ccb00320424064810d049604e403b83370086034406382171902017c326887e80770ab401640318076026c01f40038ed6000c74b4025804a026c01840038136000a018c8990ade0102012c07f0ade0112011c0010ade006a000c03111d2010c53e8001004639bc06f8a568047010c53e800104522b32000c04314fa01e400d8025158e00047898aa5071200040218a7d00f2006c84c875b0dce1d5c3f9869d004a2b1c01888e9053624ec54b8b230ac22aec02c8159156210bc1bb8acc8003010c53e8079003642643ad86e70eae1cfc3cb869d004a2b1c01888e9053624ec410806b152e2c8c0008317013a158455d8023187611dc02c81a9017a02fc458804f14ad01ae296804314fa0094563803111d20a6c49d8079003602045668e6f00d60e2452b8abb154a048404b40818576006a027d06f0be23f2c28a82151c261c6408283f2808726dc0128ac7006223a414d893b00f20a845068a6d013605840218389154a013c0618acd2152221a027c079004a2b1c01888e9053624ec0e7801b154a030c3748d8680870094563803111d20a6c49d8079141a026c4db802b17fa013c8728a5719fa04b4140842f159900c601882a1008500c60188135136e058c1458acd004a2b1c0778abb023e2834040893b081a02640858ab0813329b4040893b02c201e40ea81350136061c38186f70226051a040c2ab008700c409a808080630264021803c804b00940898031004a23a400d807903ba028c8a3811d0f6a06a437b81471562042c07040a3804a2c9a018c025006202061c289b68063009453e8b27201d00962618025006224ec03c801b0bde2832012c2ab004a10347c54025804a01e400d84c302b2016404086091e9a025451f80e901463cf453e40a383c23cc435580c501460712074c07902b2016400d80810c1224ec04d8a0c8103130c018846309860714040801c81bf09e44db4025959a08fc03c8acd07661ef43ae89b717c6) (ReplayFast.packedGroup 3 0x7429185930f6a13a438f8645043607ec0238017002a089c229400580ae00b415680050015000e00880b71416000c459400580d200b4355802f140e00340f482a11882262c338862300aa02e4002400d805a1034155891500da22cc00d802d015647743db86e50f6a1bdc15589150022003408580dc80171034016800b0085007601680ab0a5a0aac48a806d11dd006e162802c802f027c01b4015930a00da009c89d006d00460008966801b01747d990188017006c0008a0b010601a45008a070bb6476a003c68f0ada0112001c28b0079000601682ad0006181c2b48000800700bc001802d003200ec0118569000e)) (q (ReplayFast.packedGroup 2 0xa8448a802d015600ec008804300d227b400382b70c6627f408a802d003200247d08002801300b400c8a0b015610ac1c48a03016627fa002c001000a087400280090ad2187430f802f1dae012c2a8800f0abe004a004c0050ad200b40028011081a014c29680ab0556002412080b7059e0a8448a8a070d36) (ReplayFast.packedGroup 0 0x401680050556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26136 : (runProg 6 (evenMask 217) (s26136,get4 s26136 0) p26136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h82 h84 h88 h90 h94 h100 h104 h106
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z940,Z940⟩,⟨Z2231,Z6559,Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R (R Z7574 u89 89) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4892,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,Z5723,Z1403,Z1403⟩,⟨Z2363,Z6777,Z2363,Z2363⟩,⟨(R u127 Z3257 127),Z7763,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5051,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1789 u36 36),(R Z5838 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2568 113),Z6993,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3452⟩,⟨⟨Z682,(R Z5235 u84 84),Z682,Z682⟩,⟨(R u104 Z2009 104),(R Z6131 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2790,(R (R Z7162 u74 74) u122 122),Z2790,Z2790⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4587 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5404 u86 86),Z1025,Z1025⟩,⟨Z2261,Z6619,Z2261,Z2261⟩,⟨(R Z3118 u122 122),(R Z7625 u89 89),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z267,(R (R (R Z4927 u36 36) u84 84) u100 100),Z267,Z267⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5765 u36 36) u100 100),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2384,(R Z6826 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7842 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5128 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z7028,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R u15 Z726 15),(R Z5264 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z6168 u74 74) u122 122),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z2840 127),(R Z7322 u89 89),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4766,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),Z5486,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,Z6692,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z7662 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4950 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6881,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨Z581,Z5161,Z581,Z581⟩,⟨Z1933,Z6020,Z1933,Z1933⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7072 u74 74),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),(R Z5284 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2131 u106 106),Z6310,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2897 104),(R Z7387 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3767⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4859 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5663 u36 36) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2347,Z6726,Z2347,Z2347⟩,⟨(R u94 Z3219 94),(R (R Z7687 u92 92) u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5015 u36 36) u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6929,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨(R u15 Z621 15),(R (R Z5195 u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1963 104),Z6079,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2743 113),(R (R Z7115 u74 74) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R u79 Z785 79),(R Z5323 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2153,(R Z6476 u92 92),Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R Z7430 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2240,Z6564,Z2240,Z2240⟩,⟨Z3073,(R Z7588 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z227 65),Z4901,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R (R Z5753 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2367,Z6788,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7767 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5060 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1814 u100 100),(R Z5843 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6998,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3458⟩,⟨⟨Z693,(R Z5243 u84 84),Z693,Z693⟩,⟨(R u104 Z2058 104),(R Z6140 u74 74),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2801 u86 86),(R (R Z7166 u74 74) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4734 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,(R Z5415 u86 86),Z1065,Z1065⟩,⟨Z2274,(R Z6627 u122 122),Z2274,Z2274⟩,⟨(R Z3122 u92 92),(R (R Z7631 u89 89) u122 122),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z272,(R Z4934 u84 84),Z272,Z272⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2395 u106 106),Z6843,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3296 127),(R Z7848 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5147,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1911,Z5871,Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R Z7033 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3528⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,(R Z6248 u92 92),Z2083,Z2083⟩,⟨Z2855,(R Z7333 u92 92),Z2855,Z2855⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4777 u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z5606,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2327,(R Z6700 u122 122),Z2327,Z2327⟩,⟨Z3182,(R Z7673 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4981 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5786 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2477,(R (R Z6889 u74 74) u92 92),Z2477,Z2477⟩,Z3328⟩,⟨⟨Z588,(R Z5172 u106 106),Z588,Z588⟩,⟨Z1943,(R Z6032 u74 74),Z1943,Z1943⟩,⟨(R u49 Z2701 49),(R (R Z7081 u74 74) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3593⟩,⟨⟨(R u79 Z755 79),(R (R Z5294 u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2138,Z6340,Z2138,Z2138⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7392,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3793⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4864 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1343,(R (R Z5669 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2351,(R Z6730 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7744,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5020 u36 36) u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1735 u36 36),Z5813,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2528 113),(R Z6961 u89 89),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨(R u79 Z645 79),(R (R Z5199 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1967,Z6091,Z1967,Z1967⟩,⟨Z2755,(R Z7131 u74 74),Z2755,Z2755⟩,Z3639⟩,⟨⟨(R u79 Z790 79),(R Z5348 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2189,(R (R Z6491 u92 92) u122 122),Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z7445,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5386 u86 86),Z978,Z978⟩,⟨Z2245,Z6587,Z2245,Z2245⟩,⟨Z3086,(R Z7593 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4911 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,(R (R Z5757 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2371,(R Z6808 u89 89),Z2371,Z2371⟩,⟨(R u63 Z3267 63),Z7812,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z5070 u84 84),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1873,(R Z5848 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2596 49),Z7012,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2065 104),(R Z6155 u74 74),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2805 u86 86),(R (R Z7171 u74 74) u122 122),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4748,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5464 u36 36) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6664,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3127 63),(R Z7647 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4941 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5151 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1920,Z5955,Z1920,Z1920⟩,⟨(R Z2668 u36 36),(R Z7053 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3539⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2099,Z6260,Z2099,Z2099⟩,⟨(R Z2880 u40 40),(R Z7341 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z5613 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2338,(R Z6708 u122 122),Z2338,Z2338⟩,⟨(R Z3200 u30 30),(R Z7678 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4992 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5796 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u104 Z2494 104),(R Z6897 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3355⟩,⟨⟨Z609,(R Z5177 u106 106),Z609,Z609⟩,⟨(R u104 Z1952 104),(R Z6051 u89 89),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u49 Z2717 49),(R (R Z7102 u74 74) u89 89),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3613⟩,⟨⟨(R u15 Z761 15),(R Z5307 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2142,(R Z6412 u89 89),Z2142,Z2142⟩,⟨(R u49 Z2930 49),(R (R Z7411 u89 89) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4869 u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5709 u36 36) u100 100),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2355,(R Z6742 u74 74),Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z7755,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z5036 u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5818 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6972 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3418⟩,⟨⟨(R u79 Z657 79),(R (R Z5205 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1975,(R Z6099 u122 122),Z1975,Z1975⟩,⟨Z2769,(R Z7135 u74 74),Z2769,Z2769⟩,Z3645⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2214,Z6538,Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R Z7467 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5399 u86 86) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2252,(R Z6600 u122 122),Z2252,Z2252⟩,⟨Z3094,(R (R Z7611 u89 89) u122 122),Z3094,Z3094⟩⟩,⟨⟨Z255,Z4920,Z255,Z255⟩,⟨(R u94 Z1482 94),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2377,(R Z6819 u92 92),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R Z7836 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z512,(R Z5083 u86 86),Z512,Z512⟩,⟨Z1892,(R Z5852 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2621 113),Z7024,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨Z712,(R (R (R Z5258 u36 36) u84 84) u100 100),Z712,Z712⟩,⟨(R u104 Z2072 104),(R Z6164 u74 74),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z2824 63),Z7302,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4757,Z88,Z88⟩,⟨Z1129,(R (R Z5469 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2293 u100 100),Z6675,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3151 127),(R (R Z7651 u92 92) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4945 u86 86) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6876,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨Z569,(R (R Z5155 u36 36) u100 100),Z569,Z569⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨Z2684,(R Z7063 u74 74),Z2684,Z2684⟩,Z3559⟩,⟨⟨(R u79 Z747 79),(R (R Z5278 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R Z6290 u122 122),Z2107,Z2107⟩,⟨(R (R Z2884 u24 24) u40 40),Z7357,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u36 36) u100 100),Z141,Z141⟩,⟨(R u88 Z1228 88),Z5623,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,⟨(R u94 Z3212 94),(R Z7683 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z354,Z5010,Z354,Z354⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2503,(R Z6919 u89 89),Z2503,Z2503⟩,Z3375⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z5189,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1957,Z6063,Z1957,Z1957⟩,⟨(R u113 Z2732 113),(R (R Z7110 u74 74) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩,⟨⟨(R u15 Z765 15),(R Z5312 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2146,(R (R Z6448 u89 89) u122 122),Z2146,Z2146⟩,⟨Z2966,(R (R Z7422 u89 89) u122 122),Z2966,Z2966⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4885 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R (R Z5714 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2359,Z6764,Z2359,Z2359⟩,⟨(R u127 Z3252 127),Z7759,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5041 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1765,(R Z5822 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R Z6978 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3436⟩,⟨⟨Z671,(R (R (R Z5212 u36 36) u84 84) u100 100),Z671,Z671⟩,⟨(R Z2002 u40 40),(R Z6112 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2776,(R (R Z7151 u74 74) u122 122),Z2776,Z2776⟩,Z3661⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5370 u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z2219,Z6551,Z2219,Z2219⟩,⟨(R u127 Z3051 127),(R (R Z7568 u89 89) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R (R Z5376 u36 36) u86 86) u100 100),Z941,Z941⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R (R Z7575 u89 89) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4894,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,(R Z5732 u106 106),Z1404,Z1404⟩,⟨Z2364,(R Z6778 u122 122),Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7764,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5052,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1791,(R Z5839 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2570 113),Z6995,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3454⟩,⟨⟨Z686,(R Z5236 u84 84),Z686,Z686⟩,⟨(R u104 Z2010 104),(R Z6132 u74 74),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2793,(R Z7163 u74 74),Z2793,Z2793⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4651 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5412 u86 86),Z1032,Z1032⟩,⟨(R Z2263 u36 36),Z6620,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7626 u89 89) u122 122),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z268,(R Z4928 u84 84),Z268,Z268⟩,⟨(R u94 Z1529 94),(R (R Z5766 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2388,(R Z6827 u92 92),Z2388,Z2388⟩,⟨(R u127 Z3292 127),Z7844,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5131 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1899,Z5865,Z1899,Z1899⟩,⟨(R u113 Z2633 113),Z7029,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3519⟩,⟨⟨(R u15 Z728 15),(R Z5265 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2080 104),Z6234,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u127 Z2841 127),(R Z7327 u89 89),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4768 u84 84) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R (R Z5598 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,Z6695,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7663 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4951 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,(R Z6882 u122 122),Z2454,Z2454⟩,Z3325⟩,⟨⟨Z583,Z5164,Z583,Z583⟩,⟨Z1934,Z6023,Z1934,Z1934⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7074 u74 74),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3587⟩,⟨⟨(R u79 Z752 79),(R (R Z5285 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2133 u106 106),Z6311,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2898 88),Z7389,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3771⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4860 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1259 u26 26),(R (R Z5664 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,⟨(R u94 Z3223 94),Z7733,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5017 u36 36) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1712,Z5810,Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6931 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨(R u15 Z622 15),(R (R Z5196 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1964 104),Z6083,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2744 113),(R (R Z7116 u74 74) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R u79 Z786 79),(R Z5341 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2154,(R Z6480 u92 92),Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R Z7431 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2241,(R Z6567 u122 122),Z2241,Z2241⟩,⟨Z3075,(R Z7589 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z232 65),Z4903,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1414,Z1414⟩,⟨Z2368,Z6790,Z2368,Z2368⟩,⟨(R u127 Z3263 127),(R Z7768 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z472,(R (R (R Z5063 u36 36) u84 84) u100 100),Z472,Z472⟩,⟨(R Z1815 u100 100),(R Z5845 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6999,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3460⟩,⟨⟨(R Z694 u30 30),(R Z5245 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2059 104),(R Z6148 u74 74),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2802 u86 86),(R Z7167 u74 74),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4740,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5417 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2275,(R Z6628 u122 122),Z2275,Z2275⟩,⟨(R (R Z3123 u92 92) u122 122),(R (R Z7632 u89 89) u122 122),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨Z282,(R Z4935 u84 84),Z282,Z282⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2396 u106 106),Z6844,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3297 127),Z7849,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5148 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1912,Z5872,Z1912,Z1912⟩,⟨Z2645,Z7034,Z2645,Z2645⟩,Z3530⟩,⟨⟨(R u15 Z736 15),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2084,Z6254,Z2084,Z2084⟩,⟨Z2859,(R Z7335 u92 92),Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4780 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R (R Z5608 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2328,Z6703,Z2328,Z2328⟩,⟨Z3188,(R Z7674 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z334 79),Z4982,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1629 u30 30),(R (R Z5787 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2478 u40 40),(R Z6891 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3351⟩,⟨⟨Z590,(R Z5173 u106 106),Z590,Z590⟩,⟨Z1944,Z6038,Z1944,Z1944⟩,⟨(R u49 Z2706 49),(R (R (R Z7095 u74 74) u89 89) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3594⟩,⟨⟨(R u79 Z757 79),(R (R Z5296 u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2139,Z6343,Z2139,Z2139⟩,⟨Z2912,(R Z7394 u122 122),Z2912,Z2912⟩,Z3794⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4865 u36 36) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1364,(R (R Z5670 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2352,(R Z6733 u74 74),Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z7745,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z390,Z5023,Z390,Z390⟩,⟨(R Z1736 u36 36),Z5814,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),(R Z6968 u89 89),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨(R u79 Z646 79),(R (R Z5200 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨Z2757,(R Z7132 u74 74),Z2757,Z2757⟩,Z3641⟩,⟨⟨(R u79 Z791 79),(R Z5350 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2191,(R (R Z6492 u92 92) u122 122),Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z7450,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4189 u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R Z5388 u86 86),Z979,Z979⟩,⟨Z2246,Z6592,Z2246,Z2246⟩,⟨Z3087,(R Z7594 u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z239 65),Z4917,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1470 u30 30),(R (R Z5758 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2373,(R Z6813 u89 89),Z2373,Z2373⟩,⟨(R u63 Z3268 63),Z7813,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5072 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1875,(R Z5849 u106 106),Z1875,Z1875⟩,⟨(R u49 Z2597 49),Z7013,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R u94 Z705 94),(R (R Z5251 u84 84) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z2066 104),(R Z6156 u74 74),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2806,(R (R Z7172 u74 74) u122 122),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4749,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1086,(R (R Z5465 u36 36) u100 100),Z1086,Z1086⟩,⟨(R (R Z2290 u100 100) u106 106),Z6667,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u63 Z3128 63),(R Z7648 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z295,(R (R (R Z4942 u36 36) u86 86) u100 100),Z295,Z295⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5774 u36 36) u100 100),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6873 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3316⟩,⟨⟨(R u79 Z557 79),(R (R Z5152 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1922,(R Z5960 u74 74),Z1922,Z1922⟩,⟨(R Z2670 u36 36),(R (R Z7056 u74 74) u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3540⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2102,Z6276,Z2102,Z2102⟩,⟨(R Z2881 u24 24),(R (R Z7342 u92 92) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4792 u86 86) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1216 88),(R (R Z5614 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2339,(R Z6711 u122 122),Z2339,Z2339⟩,⟨(R Z3201 u30 30),(R Z7679 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5002 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2495 104),(R Z6898 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3357⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z5183,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u104 Z1953 104),(R Z6053 u92 92),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2719 49),(R (R (R Z7106 u74 74) u89 89) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩,⟨⟨(R u15 Z762 15),(R Z5308 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2143,(R Z6436 u89 89),Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R Z7413 u89 89),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4874,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2356,(R Z6743 u74 74),Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z7756,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5038 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1761 u100 100),(R Z5819 u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2541,(R Z6973 u92 92),Z2541,Z2541⟩,Z3420⟩,⟨⟨(R u79 Z659 79),(R (R Z5206 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1977,(R Z6100 u122 122),Z1977,Z1977⟩,⟨Z2773,(R (R Z7136 u74 74) u122 122),Z2773,Z2773⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2215,Z6539,Z2215,Z2215⟩,⟨(R u127 Z3045 127),(R Z7478 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4287 u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5400 u86 86) u106 106),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2254,Z6607,Z2254,Z2254⟩,⟨Z3096,(R Z7620 u89 89),Z3096,Z3096⟩⟩,⟨⟨Z261,(R (R Z4921 u84 84) u86 86),Z261,Z261⟩,⟨(R u94 Z1483 94),(R (R Z5762 u36 36) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2378,(R Z6821 u92 92),Z2378,Z2378⟩,⟨(R u63 Z3272 63),Z7837,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5092 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1893,Z5853,Z1893,Z1893⟩,⟨(R u113 Z2622 113),Z7025,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u94 Z713 94),(R Z5259 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z2076 104),(R (R Z6165 u74 74) u122 122),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2826 63),Z7304,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4758 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z5470 u36 36) u100 100),Z1141,Z1141⟩,⟨(R (R Z2294 u100 100) u106 106),Z6680,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),(R Z7655 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4946 u86 86),Z300,Z300⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6877 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨Z576,(R (R Z5156 u36 36) u100 100),Z576,Z576⟩,⟨Z1930,Z5991,Z1930,Z1930⟩,⟨(R Z2694 u100 100),(R Z7066 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),(R Z5281 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R Z6291 u122 122),Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),Z7358,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨Z155,(R (R Z4839 u36 36) u100 100),Z155,Z155⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5636 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2343,(R Z6718 u89 89),Z2343,Z2343⟩,⟨(R u94 Z3213 94),(R (R Z7684 u92 92) u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z364,(R (R Z5012 u36 36) u100 100),Z364,Z364⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6920 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3376⟩,⟨⟨(R Z616 u92 92),Z5190,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1959,Z6064,Z1959,Z1959⟩,⟨(R u113 Z2733 113),(R (R Z7112 u74 74) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩,⟨⟨(R u15 Z766 15),(R Z5316 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2150,(R Z6454 u92 92),Z2150,Z2150⟩,⟨Z2977,(R Z7424 u92 92),Z2977,Z2977⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4887 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1400,(R (R Z5715 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2360,(R Z6767 u92 92),Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z7760,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,Z5042,Z406,Z406⟩,⟨(R Z1786 u36 36),Z5824,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2546 49),(R Z6979 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3437⟩,⟨⟨Z676,(R Z5214 u84 84),Z676,Z676⟩,⟨(R u104 Z2004 104),(R (R Z6120 u74 74) u89 89),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2778,(R Z7158 u74 74),Z2778,Z2778⟩,Z3663⟩,⟨⟨Z917,(R Z5371 u86 86),Z917,Z917⟩,⟨Z2223,Z6555,Z2223,Z2223⟩,⟨(R u127 Z3056 127),(R (R Z7570 u89 89) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R (R (R Z5377 u36 36) u86 86) u100 100),Z961,Z961⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,⟨Z3068,(R (R Z7576 u89 89) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z225 65),Z4898,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1411,(R Z5736 u106 106),Z1411,Z1411⟩,⟨Z2365,(R Z6781 u92 92),Z2365,Z2365⟩,⟨(R u127 Z3259 127),(R Z7765 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5054,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1812 u100 100),(R Z5840 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6996,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3455⟩,⟨⟨Z689,(R (R (R Z5237 u36 36) u84 84) u100 100),Z689,Z689⟩,⟨(R u104 Z2013 104),(R Z6136 u74 74),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2796,(R Z7164 u74 74),Z2796,Z2796⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4693,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5413 u86 86),Z1046,Z1046⟩,⟨(R Z2264 u36 36),Z6623,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7629 u89 89) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z269,(R (R Z4930 u84 84) u106 106),Z269,Z269⟩,⟨(R u94 Z1530 94),(R (R Z5767 u36 36) u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2389,(R (R Z6828 u92 92) u122 122),Z2389,Z2389⟩,⟨(R u127 Z3293 127),Z7846,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5138 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1905,Z5868,Z1905,Z1905⟩,⟨(R u113 Z2634 113),Z7031,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R u15 Z731 15),(R Z5266 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6242 u89 89),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2846 127),(R Z7328 u89 89),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z5599,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2319,Z6696,Z2319,Z2319⟩,⟨Z3175,(R Z7664 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4956 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1606,(R (R Z5784 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2475 u40 40),(R Z6883 u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3326⟩,⟨⟨Z585,(R Z5165 u106 106),Z585,Z585⟩,⟨Z1941,(R Z6027 u122 122),Z1941,Z1941⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7077 u74 74),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3589⟩,⟨⟨(R u79 Z753 79),(R Z5288 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2134 u106 106),Z6312,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7390,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3773⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1260 u26 26),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2349,Z6728,Z2349,Z2349⟩,⟨(R Z3224 u122 122),Z7735,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5018 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1733 u36 36),Z5811,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2526 113),(R Z6934 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨(R u15 Z630 15),(R (R Z5197 u84 84) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 Z1965 104),Z6087,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2745 113),(R (R (R Z7117 u74 74) u92 92) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2155,(R Z6485 u92 92),Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R Z7432 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2242,(R Z6568 u122 122),Z2242,Z2242⟩,⟨Z3082,(R Z7591 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z233 65),(R Z4904 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1416 u26 26),(R (R Z5755 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2369,(R Z6792 u122 122),Z2369,Z2369⟩,⟨(R u63 Z3265 63),(R Z7796 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z5064 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1817,(R Z5846 u106 106),Z1817,Z1817⟩,⟨Z2594,(R Z7000 u122 122),Z2594,Z2594⟩,Z3462⟩,⟨⟨(R Z695 u30 30),(R Z5246 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2060 104),(R Z6151 u74 74),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2803 u86 86),(R (R Z7169 u74 74) u122 122),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5444 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2278,Z6656,Z2278,Z2278⟩,⟨Z3124,(R Z7644 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z288,(R Z4936 u84 84),Z288,Z288⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z2397 u106 106),Z6846,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3298 127),(R Z7850 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5149 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1918,(R Z5882 u74 74),Z1918,Z1918⟩,⟨Z2647,(R Z7035 u122 122),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2087,Z6255,Z2087,Z2087⟩,⟨Z2860,(R Z7338 u92 92),Z2860,Z2860⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4786 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3194,(R Z7675 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z335 79),Z4988,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5788 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2479 u40 40),(R Z6895 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3352⟩,⟨⟨Z591,(R Z5174 u106 106),Z591,Z591⟩,⟨(R Z1946 u40 40),Z6039,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2707 49),(R (R Z7097 u74 74) u89 89),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3595⟩,⟨⟨(R u15 Z759 15),(R (R Z5297 u84 84) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2140,(R Z6409 u89 89),Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z7395,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4866 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1366,(R (R Z5671 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2353,(R (R Z6736 u74 74) u92 92),Z2353,Z2353⟩,⟨(R u63 Z3241 63),Z7746,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z391 88),Z5027,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1737,Z5816,Z1737,Z1737⟩,⟨(R u113 Z2531 113),(R Z6969 u89 89),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3415⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1969,Z6095,Z1969,Z1969⟩,⟨Z2767,(R Z7133 u74 74),Z2767,Z2767⟩,Z3642⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2210,Z6535,Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R Z7452 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4191 u84 84) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z5393 u86 86),Z980,Z980⟩,⟨Z2248,Z6595,Z2248,Z2248⟩,⟨Z3091,(R (R Z7596 u89 89) u122 122),Z3091,Z3091⟩⟩,⟨⟨Z247,Z4918,Z247,Z247⟩,⟨(R Z1471 u30 30),(R (R Z5759 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2374,(R Z6816 u89 89),Z2374,Z2374⟩,⟨(R u63 Z3269 63),Z7815,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1885,(R Z5850 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z7014,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨(R u94 Z707 94),(R Z5255 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2070 104),(R Z6160 u74 74),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u63 Z2814 63),(R Z7295 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z5466 u36 36) u100 100) u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨(R Z2291 u106 106),(R Z6671 u122 122),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3136 63),(R Z7649 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4943 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5775 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6874,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨Z565,(R (R Z5153 u36 36) u100 100),Z565,Z565⟩,⟨Z1923,Z5966,Z1923,Z1923⟩,⟨(R Z2671 u36 36),(R Z7058 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,Z6282,Z2104,Z2104⟩,⟨(R (R Z2882 u24 24) u40 40),Z7354,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4795 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1217 88),(R (R Z5615 u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2340,(R Z6712 u122 122),Z2340,Z2340⟩,⟨(R Z3203 u30 30),(R Z7680 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z349,Z5003,Z349,Z349⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2497 104),(R Z6899 u74 74),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3359⟩,⟨⟨(R Z613 u74 74),Z5186,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u104 Z1954 104),(R Z6055 u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2727 113),(R (R Z7108 u74 74) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩,⟨⟨(R u15 Z763 15),(R Z5309 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2144,(R Z6440 u89 89),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z7415 u89 89),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩⟩,⟨⟨⟨Z194,(R Z4876 u106 106),Z194,Z194⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5711 u36 36) u100 100),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2357,(R Z6746 u74 74),Z2357,Z2357⟩,⟨(R u127 Z3250 127),Z7757,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z5039 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5820 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2542 49),(R Z6974 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3433⟩,⟨⟨(R u79 Z660 79),(R (R Z5207 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1990,(R Z6106 u74 74),Z1990,Z1990⟩,⟨Z2774,(R Z7139 u74 74),Z2774,Z2774⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5366 u86 86) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2217,Z6540,Z2217,Z2217⟩,⟨(R u127 Z3049 127),Z7480,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4577 u36 36) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5401 u86 86) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2255,Z6615,Z2255,Z2255⟩,⟨Z3105,(R (R Z7622 u89 89) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z262,(R Z4924 u84 84),Z262,Z262⟩,⟨Z1493,(R (R Z5763 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2382,(R Z6824 u92 92),Z2382,Z2382⟩,⟨(R u63 Z3273 63),(R Z7839 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5117 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1894,Z5856,Z1894,Z1894⟩,⟨(R u113 Z2623 113),(R Z7026 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3506⟩,⟨⟨(R u94 Z717 94),(R Z5260 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z6166 u74 74) u122 122),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2829,(R Z7306 u122 122),Z2829,Z2829⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4761 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z5471 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2295,Z6683,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z7656 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4948 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6878,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3322⟩,⟨⟨Z579,(R Z5158 u106 106),Z579,Z579⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨(R Z2695 u84 84),(R (R Z7067 u74 74) u122 122),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3561⟩,⟨⟨(R u79 Z749 79),(R Z5282 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2122,(R Z6292 u122 122),Z2122,Z2122⟩,⟨Z2886,Z7360,Z2886,Z2886⟩,Z3764⟩⟩,⟨⟨⟨Z158,(R (R Z4849 u36 36) u100 100),Z158,Z158⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5637 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2344,(R Z6719 u92 92),Z2344,Z2344⟩,⟨Z3217,(R Z7685 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5013 u36 36) u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5803,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6922,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3378⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z5192,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨(R u104 Z1961 104),Z6071,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2738 113),(R (R Z7113 u74 74) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2151,(R Z6460 u92 92),Z2151,Z2151⟩,⟨Z2986,(R Z7426 u92 92),Z2986,Z2986⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4888 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1401,(R (R Z5716 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2361,Z6774,Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z7761,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z408 1),Z5044,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6980 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3439⟩,⟨⟨Z678,(R (R Z5215 u84 84) u106 106),Z678,Z678⟩,⟨(R u104 Z2006 104),(R (R Z6121 u74 74) u92 92),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2781,(R Z7159 u74 74),Z2781,Z2781⟩,Z3665⟩,⟨⟨Z922,(R (R (R Z5373 u36 36) u86 86) u100 100),Z922,Z922⟩,⟨Z2224,Z6556,Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R (R Z7572 u89 89) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2238,Z6563,Z2238,Z2238⟩,⟨Z3071,(R (R (R Z7577 u89 89) u92 92) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z226 65),Z4899,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1412,Z5751,Z1412,Z1412⟩,⟨Z2366,Z6785,Z2366,Z2366⟩,⟨(R u127 Z3260 127),Z7766,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5057 u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1813 u100 100),(R Z5842 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6997,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩,⟨⟨(R Z692 u30 30),(R Z5238 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2029,(R Z6139 u74 74),Z2029,Z2029⟩,⟨Z2800,(R Z7165 u74 74),Z2800,Z2800⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R Z5414 u86 86),Z1048,Z1048⟩,⟨Z2265,Z6624,Z2265,Z2265⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7630 u89 89),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z270,(R Z4933 u84 84),Z270,Z270⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2394,Z6842,Z2394,Z2394⟩,⟨(R u127 Z3295 127),(R Z7847 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5144,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1906,Z5870,Z1906,Z1906⟩,⟨(R u113 Z2635 113),Z7032,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩,⟨⟨(R u15 Z732 15),(R Z5267 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z6246 u92 92),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u127 Z2852 127),(R (R Z7331 u89 89) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4775 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z5601 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2326,(R Z6699 u122 122),Z2326,Z2326⟩,⟨Z3177,(R Z7665 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z318 15),Z4980,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5785 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2476 u40 40),(R Z6885 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3327⟩,⟨⟨Z587,Z5166,Z587,Z587⟩,⟨Z1942,(R Z6031 u74 74),Z1942,Z1942⟩,⟨Z2700,(R Z7079 u74 74),Z2700,Z2700⟩,Z3591⟩,⟨⟨(R u79 Z754 79),(R Z5289 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2135,Z6336,Z2135,Z2135⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7391 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3774⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4862 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1341,(R (R Z5668 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2350,Z6729,Z2350,Z2350⟩,⟨(R u63 Z3234 63),Z7743,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5019 u36 36) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1734 u36 36),Z5812,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2527 113),(R (R Z6959 u89 89) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1966 104),Z6088,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2753,(R Z7128 u74 74),Z2753,Z2753⟩,Z3637⟩,⟨⟨(R u79 Z789 79),(R (R Z5345 u86 86) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2156,(R Z6487 u92 92),Z2156,Z2156⟩,⟨Z3018,(R (R Z7433 u92 92) u122 122),Z3018,Z3018⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u81 81),(R (R Z5383 u86 86) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2243,Z6584,Z2243,Z2243⟩,⟨Z3085,(R Z7592 u89 89),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z237 65),Z4910,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1420 u26 26),(R (R Z5756 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2370,(R (R Z6806 u89 89) u92 92),Z2370,Z2370⟩,⟨(R u63 Z3266 63),Z7810,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z481,(R (R Z5066 u84 84) u106 106),Z481,Z481⟩,⟨Z1871,(R Z5847 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2595 49),Z7011,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z5247 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2064 104),(R Z6152 u74 74),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2804 u86 86),(R Z7170 u74 74),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4747,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5462,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2287,Z6659,Z2287,Z2287⟩,⟨(R u63 Z3125 63),(R Z7646 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z291,(R Z4939 u86 86),Z291,Z291⟩,⟨(R u94 Z1542 94),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2400 u106 106),(R Z6847 u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3299 127),(R Z7852 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1919,Z5942,Z1919,Z1919⟩,⟨Z2665,(R Z7036 u122 122),Z2665,Z2665⟩,Z3538⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2089,Z6256,Z2089,Z2089⟩,⟨Z2870,(R Z7339 u92 92),Z2870,Z2870⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4788 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5612 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2330,(R Z6707 u122 122),Z2330,Z2330⟩,⟨(R Z3199 u30 30),(R (R Z7677 u92 92) u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),Z4989,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5789 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u104 Z2491 104),(R Z6896 u74 74),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3353⟩,⟨⟨Z600,(R Z5176 u106 106),Z600,Z600⟩,⟨(R u104 Z1951 104),Z6043,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2712 49),(R (R Z7101 u74 74) u89 89),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3596⟩,⟨⟨(R u15 Z760 15),(R Z5299 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2141,(R Z6410 u89 89),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R Z7397 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4867 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1387,(R (R Z5708 u36 36) u100 100),Z1387,Z1387⟩,⟨Z2354,(R Z6738 u74 74),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7754,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z392 104),Z5030,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5817 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2534 113),(R (R Z6970 u89 89) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),(R (R Z5204 u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1970,Z6096,Z1970,Z1970⟩,⟨Z2768,(R Z7134 u74 74),Z2768,Z2768⟩,Z3644⟩,⟨⟨(R u79 Z793 79),(R (R Z5356 u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2212,Z6536,Z2212,Z2212⟩,⟨(R u63 Z3036 63),Z7466,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5397 u86 86) u106 106),Z990,Z990⟩,⟨Z2249,(R Z6599 u122 122),Z2249,Z2249⟩,⟨Z3092,(R (R Z7604 u89 89) u122 122),Z3092,Z3092⟩⟩,⟨⟨Z249,Z4919,Z249,Z249⟩,⟨(R u94 Z1481 94),(R (R Z5760 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2376,(R (R Z6817 u89 89) u122 122),Z2376,Z2376⟩,⟨(R u63 Z3270 63),Z7835,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5081 u86 86) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1886,(R Z5851 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2610 49),Z7023,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R u94 Z711 94),(R Z5256 u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 Z2071 104),(R Z6163 u74 74),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 Z2815 63),Z7297,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4751 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z5468 u36 36) u100 100),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6672 u122 122),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3140 63),(R Z7650 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4944 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6875,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨Z567,(R (R Z5154 u36 36) u100 100),Z567,Z567⟩,⟨Z1924,(R Z5981 u92 92),Z1924,Z1924⟩,⟨Z2678,(R Z7062 u74 74),Z2678,Z2678⟩,Z3553⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,Z6287,Z2105,Z2105⟩,⟨(R (R Z2883 u24 24) u40 40),Z7356,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4797 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R (R Z5616 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,(R Z6713 u74 74),Z2341,Z2341⟩,⟨Z3211,(R (R Z7681 u92 92) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z353,Z5008,Z353,Z353⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5799 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2498 104),(R (R Z6900 u74 74) u122 122),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3372⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z5188,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1955,Z6062,Z1955,Z1955⟩,⟨(R u113 Z2731 113),(R (R Z7109 u74 74) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩,⟨⟨(R u15 Z764 15),(R Z5311 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2145,(R (R Z6446 u89 89) u122 122),Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z7420 u89 89),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4883 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1392 u92 92),(R (R Z5713 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,(R (R Z6747 u74 74) u122 122),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7758 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5040 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1763 u106 106),(R Z5821 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),(R Z6977 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨Z669,(R Z5209 u84 84),Z669,Z669⟩,⟨(R Z2001 u40 40),(R Z6108 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2775,(R (R Z7144 u74 74) u122 122),Z2775,Z2775⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2218,Z6547,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R Z7487 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4579 u36 36) u100 100),Z35,Z35⟩,⟨Z1023,(R (R Z5402 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2258,Z6616,Z2258,Z2258⟩,⟨Z3114,(R Z7624 u89 89),Z3114,Z3114⟩⟩,⟨⟨Z263,(R Z4926 u84 84),Z263,Z263⟩,⟨(R Z1499 u89 89),(R (R Z5764 u36 36) u100 100),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2383,(R Z6825 u92 92),Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R Z7841 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5120 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1896,Z5857,Z1896,Z1896⟩,⟨(R u113 Z2624 113),Z7027,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3510⟩,⟨⟨(R Z719 u74 74),(R (R Z5261 u84 84) u106 106),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z6167 u74 74) u122 122),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u127 Z2837 127),(R (R Z7320 u89 89) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5472 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2300,(R Z6688 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z7658 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4949 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5780 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6879,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3323⟩,⟨⟨Z580,Z5160,Z580,Z580⟩,⟨Z1932,Z6015,Z1932,Z1932⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7070 u74 74) u92 92),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3575⟩,⟨⟨(R u79 Z750 79),(R Z5283 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2130 u106 106),(R Z6301 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7361 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3765⟩⟩,⟨⟨⟨Z162,Z4855,Z162,Z162⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5661,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2345,Z6721,Z2345,Z2345⟩,⟨(R u94 Z3218 94),(R (R Z7686 u92 92) u122 122),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z5014 u36 36) u100 100) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5805,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6927,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3380⟩,⟨⟨Z618,(R (R Z5193 u84 84) u86 86),Z618,Z618⟩,⟨(R u104 Z1962 104),Z6072,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2739 113),(R (R Z7114 u74 74) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R u15 Z768 15),(R (R Z5320 u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2152,(R Z6474 u92 92),Z2152,Z2152⟩,⟨(R Z2988 u26 26),(R Z7429 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4890,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1402,(R Z5718 u106 106),Z1402,Z1402⟩,⟨Z2362,Z6775,Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R Z7762 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z411 1),Z5045,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1788 u36 36),Z5834,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6981 u92 92) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩,⟨⟨Z680,(R Z5219 u84 84),Z680,Z680⟩,⟨(R u104 Z2007 104),(R (R Z6124 u74 74) u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2787,(R Z7160 u74 74),Z2787,Z2787⟩,Z3666⟩,⟨⟨Z937,(R (R (R Z5374 u36 36) u86 86) u100 100),Z937,Z937⟩,⟨Z2229,Z6558,Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R (R Z7573 u89 89) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26136 ok26136)
