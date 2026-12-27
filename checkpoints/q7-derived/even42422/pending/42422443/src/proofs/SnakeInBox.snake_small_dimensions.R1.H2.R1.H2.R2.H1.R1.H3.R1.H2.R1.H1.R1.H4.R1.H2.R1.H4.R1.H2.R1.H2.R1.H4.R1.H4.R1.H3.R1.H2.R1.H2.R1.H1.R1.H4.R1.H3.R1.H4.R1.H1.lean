import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s31661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 9002812839971183280166) (lf 57349)) (node (lf 12953329821) (lf 1135039058432458864) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800420) (lf 909834883244310596) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731907719) (lf 3211609) (lf 7453376421863937851452) (lf 9731907719)) (node (lf 4094009387) (lf 8265105194513416765456) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595473) (lf 1004411577682149384) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 7969624018563054534664) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233928) (lf 864780748316999696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524332597) (lf 95669054717996) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769431) (lf 1004411578487455764) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 8117414146134136815628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320413320) (lf 131952334995508) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723570860061) (lf 864793387331960884) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537232) (lf 1098983323579875366) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067577) (lf 846770199440359466) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204359) (lf 3522871) (lf 7674692304856976687146) (lf 1204359)) (node (lf 15369347237) (lf 94567664025616) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 2056427) (lf 909835989198389318) (lf 2056427) (lf 2056427))) (node (node (lf 13624500363) (lf 3514795) (lf 8560262131081817030716) (lf 13624500363)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 90169349496844) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867061) (lf 7231970428395444469768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 122607493218354) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 945846091634065428) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 13087752250) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 981902372551442484) (lf 139100906021037) (lf 139100906021037)) (node (lf 876579) (lf 1044940128319766570) (lf 876579) (lf 876579)) (node (lf 17249018049) (lf 1098976176620077106) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8117414167024857743410) (lf 9463472261)) (node (lf 12416508041) (lf 9664102416) (lf 12416508041) (lf 12416508041)) (node (lf 14832771213) (lf 9298167939321234718810) (lf 14832771213) (lf 14832771213)) (node (lf 16980517037) (lf 1004423676739420234) (lf 16980517037) (lf 16980517037))) (node (node (lf 11611119757) (lf 3178869) (lf 8117540278809540624454) (lf 11611119757)) (node (lf 7583686701) (lf 8043618171436002656284) (lf 7583686701) (lf 7583686701)) (node (lf 16443482329) (lf 1004410478438940684) (lf 16443482329) (lf 16443482329)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 1135014318951071772) (lf 5838659603) (lf 5838659603)) (node (lf 1581241) (lf 9150566939844758159404) (lf 1581241) (lf 1581241)) (node (lf 1567305453124927516) (lf 122609506484304) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599005) (lf 7453313349478921994260) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414157133615939732) (lf 1116998271643877440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 882810542673657912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1098981674178215996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 8117414170323392626744) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 8855301925681393827856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644899552838074382) (lf 860268901815189512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3441021) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 9150512887853136592924) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 1044912086343999500) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 7969741114352389636108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139159) (lf 107214061076526) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109979) (lf 102266258800686) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 860288695038050342) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 7748542319452104507412) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 131954281152576) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 891816085010505788) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 1098989370759610442) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3178801) (lf 7674692302657953431590) (lf 548869)) (node (lf 1843361) (lf 702640710196887568) (lf 1843361) (lf 1843361)) (node (lf 963883583311200390) (lf 123159664394326) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 1004417079266902084) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187977) (lf 3391835) (lf 7674755365147364638780) (lf 1187977)) (node (lf 1351112876580225036) (lf 9150566924451595370512) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 132506252353681) (lf 1004417075240370184) (lf 132506252353681) (lf 132506252353681)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 963859940119330832) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 189124053770326) (lf 1004417076045676564) (lf 189124053770326) (lf 189124053770326)) (node (lf 9187586568371679461560) (lf 7969885229540465754124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 963875879145439284) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709622460577) (lf 860290894329774122) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658034801) (lf 936842191987933226) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3506491) (lf 9002857878166480322602) (lf 1335435)) (node (lf 10847144912193109418018) (lf 783705503489703952) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027415749) (lf 9150593980134220103758) (lf 14027415749) (lf 14027415749)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 3228003) (lf 7674755369545411149892) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 9297942725255005323292) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1004393985764278284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 8560136001704948105224) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1243022086335799314) (lf 837759151358033948) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 122608164307004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 6789149498030877360148) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1008913531397734458) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 1135039055815114804) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 1004406082942500914) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 936849888569327672) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 9002893911361545863218) (lf 11074117765)) (node (lf 15637880997) (lf 1080943082922737680) (lf 15637880997) (lf 15637880997)) (node (lf 1613965) (lf 9298240000213807661152) (lf 1613965) (lf 1613965)) (node (lf 1876141) (lf 1099000918181838922) (lf 1876141) (lf 1876141))) (node (node (lf 3154239499) (lf 3252619) (lf 8560262142076933308496) (lf 3154239499)) (node (lf 4362444817) (lf 8855301932278463594524) (lf 4362444817) (lf 4362444817)) (node (lf 16443449493) (lf 909804096918732812) (lf 16443449493) (lf 16443449493)) (node (lf 16712130743) (lf 828752500785348620) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 837764099630121004) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 9150666019036560490540) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 122610043355224) (lf 1810651) (lf 1810651)) (node (lf 17249050813) (lf 9002839851673342902292) (lf 17249050813) (lf 17249050813))) (node (node (lf 270359) (lf 14362894422) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1004413779926663224) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 972885282658123844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 7969876246530466807864) (lf 13355835527)) (node (lf 96218878664843) (lf 117657408552976) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 860278797419986952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3383707) (lf 18143082815497) (lf 18143082815497)) (node (lf 837769598262853778) (lf 9298122869240100470812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 1099000914021089292) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943288) (lf 7969759128750899150860) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416360585) (lf 963877534318641198) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 8855301942174068244526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 882810541465698342) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 9002947938064399990804) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 8043744292016778559552) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 936853738470637628) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1044949473765949520) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 9002857875967457067046) (lf 286739)) (node (lf 319523) (lf 8264843985735028801552) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081641) (lf 990899676537126980) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3277149) (lf 7748569363040101335100) (lf 5033517067)) (node (lf 103915460059277) (lf 9150666003643397701648) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470512453668972421186) (lf 1044940126038065160) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 936838891574001672) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 981879282806980652) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 1044957719029415956) (lf 15101272279) (lf 15101272279)) (node (lf 8389615707) (lf 765702106538917908) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 14362001460) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397716005126304) (lf 891817740988891178) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657969217) (lf 1098971778573565994) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002983978956046925866) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 7895990169053459496976) (lf 11745419399) (lf 11745419399)) (node (lf 13624713357) (lf 8265123247394833252438) (lf 13624713357) (lf 13624713357)) (node (lf 16980517099) (lf 1044957722384859206) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731940491) (lf 3178857) (lf 8560226106682844512324) (lf 9731940491)) (node (lf 131403384938639) (lf 963856087936040988) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 1004400582834143244) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 738671712144621580) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 108862657577023) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727731888189) (lf 6789167512429386874900) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 8855301946572114755638) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 1004413779524010034) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098979475154960440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 9002947954557074407474) (lf 7231862348606289805445)) (node (lf 127555698213028) (lf 7896026197850478526480) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535523139655) (lf 122606687084582) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1004421478118785104) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369129474180087824) (lf 119857237147676) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16443285653) (lf 1004417075508805644) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 936838891842437132) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 981891932693938220) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 864786790262145070) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843421) (lf 127558315442280) (lf 1843421) (lf 1843421)) (node (lf 139104664395965) (lf 7674692292762348781588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 138550948364346) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1004421476508172344) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 945864784405479494) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 9002947957855609290808) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 136349106503696) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 1004400582565707784) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 1044957723861254236) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 8929061901273685835922) (lf 8855446047466539712540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 1004393986301149204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554745) (lf 6936804511016068513804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14563942537) (lf 102265520603188) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026797) (lf 131953073193006) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 909832139229970470) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 765703207124287526) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 8855419045659984740416) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 1044940129527726140) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 1098993768806121554) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 6936804527508742930474) (lf 1204357)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 1044957722250641476) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3408225) (lf 9002947960054632546364) (lf 13624254603)) (node (lf 12684992677) (lf 774704901304713244) (lf 12684992677) (lf 12684992677)) (node (lf 14698602707) (lf 860268902083624972) (lf 14698602707) (lf 14698602707)) (node (lf 16846315699) (lf 6936741458422261956616) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 1080943082922860560) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2040025) (lf 122606687911974) (lf 2040025) (lf 2040025)) (node (lf 8255135803) (lf 882795696850763796) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187757) (lf 16643981364) (lf 106115557187757) (lf 106115557187757)) (node (lf 942181) (lf 936853737262678058) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 891810593760657458) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 7674674294856513683506) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9297942718657935556624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 9150593984532266614870) (lf 14832771269) (lf 14832771269)) (node (lf 1925293) (lf 1004417079669555274) (lf 1925293) (lf 1925293))) (node (node (lf 95118293082253) (lf 3506539) (lf 8560262135479863541828) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 1134992876326256668) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400389) (lf 846753702135431180) (lf 16443400389) (lf 16443400389)) (node (lf 1135043461982863588) (lf 7453151215494289850380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1286293) (lf 1080953531236483100) (lf 1286293) (lf 1286293)) (node (lf 136902151184567) (lf 8043708252224643252268) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 111061681037386) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 9002812830075578630164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 981890282822516800) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 136351656640566) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1044940128856637490) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 936852087592583228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 7305757431078695960632) (lf 2617319431)) (node (lf 127555698196616) (lf 7896044212248988041232) (lf 127555698196616) (lf 127555698196616)) (node (lf 61028197556295) (lf 127558314950719) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1044949475577888848) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 1098997070428668052) (lf 1004421473555382284) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66528440393833) (lf 1044925282899525644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376981) (lf 1116987276527599660) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 7084369475098456277038) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 860280998456541222) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 113262583201856) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1099000916973879352) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 936859784173977674) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3424599) (lf 7674728343549600366652) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 8855364976076177129488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078771728) (lf 882810539452432392) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17248952553) (lf 1099005867393450088) (lf 17248952553) (lf 17248952553))) (node (node (lf 720655664502898824) (lf 89619861766160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834773) (lf 9298275991627431346204) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 1004406080929234964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 7305757406889440149516) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972865490509791368) (lf 113262784528436) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33539064504349) (lf 9150666020136072118318) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313305) (lf 1004421475300212774) (lf 70925010313305) (lf 70925010313305)) (node (lf 1958111) (lf 909818395200405542) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 9298239982621621616704) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 891820491177246788) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1099005863434027112) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7969822193439333613606) (lf 90117)) (node (lf 15100813469) (lf 1135039060579942512) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 136353267253326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311524) (lf 1004413780731969604) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1122439) (lf 3277145) (lf 7748524327043827548220) (lf 1122439)) (node (lf 3020251149) (lf 8855401004873196158992) (lf 3020251149) (lf 3020251149)) (node (lf 16175079633) (lf 909832137216704520) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 738671711876186120) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 10939924496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325255864341) (lf 8264925065921484406828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297302) (lf 909808494965243924) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360920) (lf 8560136003903971360780) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 131954482479156) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 12482723892) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 1099000915765919782) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 882798996459388970) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335431) (lf 3359035) (lf 7969840210036866383914) (lf 1335431)) (node (lf 1026915284114751620) (lf 8264916043329066860560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 138555109113976) (lf 13893197963) (lf 13893197963)) (node (lf 1925323) (lf 1004413780866187334) (lf 1925323) (lf 1925323))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 9002983988851651575868) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 783712100559470620) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 122606553497612) (lf 16309182611) (lf 16309182611)) (node (lf 68727329300533) (lf 7674692286165279014920) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 89620667072540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978123) (lf 105015709827128) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 972867689398337556) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069837) (lf 927848738104918074) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 1008923970718318644) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1044957720505810986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 846777896021753912) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 9002857882564526833714) (lf 11074084997)) (node (lf 15637880999) (lf 927820693310439440) (lf 15637880999) (lf 15637880999)) (node (lf 1712269) (lf 9298239996915272777818) (lf 1712269) (lf 1712269)) (node (lf 1974445) (lf 1044946177043005514) (lf 1974445) (lf 1974445))) (node (node (lf 6346382602072256233604) (lf 3195253) (lf 7969939306820854759498) (lf 6346382602072256233604)) (node (lf 4362461201) (lf 9297996768450533867548) (lf 4362461201) (lf 4362461201)) (node (lf 14832836757) (lf 891817738975625228) (lf 14832836757) (lf 14832836757)) (node (lf 16712130803) (lf 747687707492532236) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 94568939159596) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 9298140892434703007788) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846287716380) (lf 115461540053074) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980598973) (lf 7674674278363839266836) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615939724) (lf 1135012670153392192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 7896071256936496496698) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 882806688410271800) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 891820489365307460) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 8560136028093227171896) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9150449830861283524624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 1004384089891045384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 1004423677276291154) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 8043744272225569259548) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254355) (lf 1044957718492545036) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305946681) (lf 6789167508031340363788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805747849) (lf 11678277678) (lf 10805747849) (lf 10805747849)) (node (lf 7010609527555859234970) (lf 105564793733166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1004403883113906214) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 7969903248337021779988) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 136352327729216) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1004411581171810364) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 945870281963618384) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 7969840207837843128358) (lf 90119)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 131955757547606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 945863680263340100) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3490139) (lf 7748542341442337062972) (lf 1138699)) (node (lf 103915460059301) (lf 8855446040869469945872) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670224) (lf 1004418174752014344) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 765702105733611528) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 963877532305375248) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 837764092583641132) (lf 1499191) (lf 1499191)) (node (lf 189124053827673) (lf 1004418175557320724) (lf 189124053827673) (lf 189124053827673)) (node (lf 9445854497302006923448) (lf 8117504218126684389388) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 1080969471201902644) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397716005191888) (lf 1004406082405629994) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8658034785) (lf 945849391242690602) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3522875) (lf 7674728333653995716650) (lf 1597579)) (node (lf 10847144907794593103878) (lf 6715398548333900709904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712331) (lf 9298167932724164952142) (lf 1712331) (lf 1712331)) (node (lf 16846250187) (lf 1004421477447696454) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 7969903274725300846660) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 837755296490618908) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 860280996711710732) (lf 14832836819) (lf 14832836819)) (node (lf 13724936103172250566708) (lf 7674728314962298044424) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1243022085866012676) (lf 878304192388087836) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 107764958658628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 6936723450620822208532) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 102266795671606) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 945857087824085048) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 9002902918560800620594) (lf 11074183301)) (node (lf 15637717129) (lf 1134986279256490000) (lf 15637717129) (lf 15637717129)) (node (lf 1810573) (lf 9298276029010826690656) (lf 1810573) (lf 1810573)) (node (lf 2072749) (lf 945870283775557712) (lf 2072749) (lf 2072749))) (node (node (lf 5301723147) (lf 3375481) (lf 9002983999846767853648) (lf 5301723147)) (node (lf 7583834157) (lf 9298023790048298139676) (lf 7583834157) (lf 7583834157)) (node (lf 16443482309) (lf 1004413776973873164) (lf 16443482309) (lf 16443482309)) (node (lf 16577880279) (lf 846766899294863372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 864785697394393132) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 9298276000423524368428) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 120959098191964) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 7231970434992514236436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 4362575929) (lf 123157785346106) (lf 4362575929) (lf 4362575929)) (node (lf 1908965) (lf 1004417078461595704) (lf 1908965) (lf 1908965)) (node (lf 3260685) (lf 1098986072224727108) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 7969903268128231079992) (lf 11208417415)) (node (lf 129204361732267) (lf 119856431841296) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1004423677678944344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 8265123215508996046876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 47834326425623) (lf 105014367518740) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 8560054939110678544396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563844233) (lf 1008913530592428078) (lf 14563844233) (lf 14563844233)) (node (lf 9224227823600260169882) (lf 9150449847353957941294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 882796792805621798) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8117540251321749930004) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 1117010368419266646) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 936852082962071612) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1098992669294493776) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 7674728331454972461094) (lf 77978150488493595035746308)) (node (lf 352291) (lf 8855139796094808195088) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465828) (lf 1004423676336767044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3342685) (lf 7969930291925018607676) (lf 9597722763)) (node (lf 12684992683) (lf 9298239956233342550032) (lf 12684992683) (lf 12684992683)) (node (lf 12470404365078690807826) (lf 1044957718224109576) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 972867688593031176) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 1008913528579162128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 1008900880973856812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 1098983322371915796) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 801730903557947412) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 14630469684) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397715736690848) (lf 1004411579963850794) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8657838145) (lf 828760198977355826) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3375425) (lf 6936804531906789441586) (lf 1089541)) (node (lf 15503581351) (lf 8264925050528321617936) (lf 15503581351) (lf 15503581351)) (node (lf 1810635) (lf 8855419057754612645974) (lf 1810635) (lf 1810635)) (node (lf 1974507) (lf 1099000917913403462) (lf 1974507) (lf 1974507))) (node (node (lf 10537246859) (lf 3211625) (lf 9002947964452679057476) (lf 10537246859)) (node (lf 855780147877691534) (lf 981870486713958428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832787653) (lf 860288693293219852) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028069) (lf 6272559594774731063308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220755) (lf 963877533110681628) (lf 1220755) (lf 1220755)) (node (lf 66524816023605) (lf 131952938975276) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 108864470286406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558109) (lf 6936741465019331723284) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386186381) (lf 1135014320964337722) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 113261912113206) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 1004417078058942514) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 882808892064038972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3260743) (lf 9002956961756329164850) (lf 1105927)) (node (lf 127554490237064) (lf 8855256889685120040976) (lf 127554490237064) (lf 127554490237064)) (node (lf 61028331806795) (lf 122608700391487) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210991) (lf 990906280049344592) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3506553) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862459154448) (lf 123155772080156) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1098999269854691524) (lf 945832893937762316) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577650871) (lf 945846091097194508) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1008900885470511148) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 11677368366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 134153237725300) (lf 16980386013) (lf 16980386013)) (node (lf 16980353213) (lf 7748479269057321205780) (lf 16980353213) (lf 16980353213))) (node (node (lf 1319063) (lf 16644595832) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 8265105217603160948794) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007269) (lf 1004423675531460664) (lf 2007269) (lf 2007269)) (node (lf 3391763) (lf 972886382169751622) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1122313) (lf 3227987) (lf 8117540271112959230008) (lf 1122313)) (node (lf 129205167055019) (lf 138548129792016) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 860288693024784392) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 1098999263142862940) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 88520417976457) (lf 734172510832263184) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286643) (lf 9150593952646429409308) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 1004396185324437524) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 7969822179145682452492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139169) (lf 107214866432052) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026781) (lf 138550143057966) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1004413778718703654) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 828753601907589158) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 8855446067257749012544) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1044957721713770556) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 990910676283916376) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 7969822195638356869162) (lf 1335429)) (node (lf 1400995) (lf 774698304234946576) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 136354475212896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3440993) (lf 7969939299124273365052) (lf 11476787339)) (node (lf 11611185293) (lf 94568469331996) (lf 11611185293) (lf 11611185293)) (node (lf 16309215443) (lf 666609717040283660) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 9002812823478508863496) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 105014770303018) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 891802896105521172) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187741) (lf 16912449588) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 936842187357421610) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 936846590034444338) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 7748461271151486107698) (lf 1409392645)) (node (lf 12416508069) (lf 819734300642934800) (lf 12416508069) (lf 12416508069)) (node (lf 1712325) (lf 9298167937122211463254) (lf 1712325) (lf 1712325)) (node (lf 16980517093) (lf 1004418179181199434) (lf 16980517093) (lf 16980517093))) (node (node (lf 10537279629) (lf 3285391) (lf 9002983993249698086980) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 1004406080392364044) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 1220741) (lf 1080971123422527516) (lf 1220741) (lf 1220741)) (node (lf 1515703) (lf 8265105209906579554348) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 122609103831114) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227422780) (lf 6936804515414115024916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730829) (lf 1008911880586788928) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 138550679928886) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1044957721042681906) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 972880884611612732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 7674692312553558081592) (lf 4764803079)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 860264503768612872) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1044957723055947856) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3375485) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269451923604) (lf 990868890211549196) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 70926621122665) (lf 1098968478428069900) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563860629) (lf 1116999921515298860) (lf 14563860629) (lf 14563860629)) (node (lf 103916399648923) (lf 8855256906177794457646) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 1004396186532397094) (lf 2072797) (lf 2072797)) (node (lf 1007679) (lf 9002857866071852417044) (lf 1007679) (lf 1007679))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 117660629778496) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 882810542942093372) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 945866983428735050) (lf 3293461) (lf 3293461)))) (node (node (node (lf 145136138895364) (lf 3490135) (lf 7748515319844572790844) (lf 145136138895364)) (node (lf 8633913990596238000266) (lf 9150512881256066826256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206735) (lf 882780300131205128) (lf 15101206735) (lf 15101206735)) (node (lf 16175145169) (lf 738667313829609480) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674566190327676371080) (lf 107212047810576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524299827) (lf 783720896652492844) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 882810540257738772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238713) (lf 7674692288364302270476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320429716) (lf 117660831105076) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570860085) (lf 9298239972726016966702) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800609) (lf 990896932522786854) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958079) (lf 936839992964677670) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 117661569302606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 891820484734795844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 6936741474914936373286) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 7231970444888118886438) (lf 155653)) (node (lf 1319057) (lf 1135043458626453624) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098150) (lf 936856487451033668) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9731907717) (lf 3342681) (lf 7969885255928744820796) (lf 9731907717)) (node (lf 33538124898317) (lf 9150548910053085855760) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206673) (lf 1004413776705437704) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 6789068426640514777096) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 13087408144) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 8855220876281263800364) (lf 64325524299797) (lf 64325524299797)) (node (lf 189122443157590) (lf 1004413777510744084) (lf 189122443157590) (lf 189122443157590)) (node (lf 9445854497302812360888) (lf 9002857861673805905932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 138549404860468) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 1135009369000722484) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095471648) (lf 1004400584847409194) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 891806195714146346) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597575) (lf 3391803) (lf 8117414162626811232298) (lf 1597575)) (node (lf 1368103) (lf 8855211853688846254096) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 8043744299713359953998) (lf 14698504331) (lf 14698504331)) (node (lf 1925291) (lf 936857586962661446) (lf 1925291) (lf 1925291))) (node (node (lf 1155085) (lf 3162467) (lf 9003056046445689634876) (lf 1155085)) (node (lf 7449468971) (lf 7084333436405832597532) (lf 7449468971) (lf 7449468971)) (node (lf 133605092909203) (lf 860278797688422412) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 7969840191345168711688) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 107212853116956) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 122607895871544) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 990882087907852308) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 963877535123947578) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 1008926169741606964) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 1099000916034355242) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 891813892295540792) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7674728338052042227762) (lf 13221568645)) (node (lf 15637733513) (lf 963849490866274320) (lf 15637733513) (lf 15637733513)) (node (lf 1810629) (lf 9298276025712291807322) (lf 1810629) (lf 1810629)) (node (lf 2072805) (lf 1044957722653294666) (lf 2072805) (lf 2072805))) (node (node (lf 1171471) (lf 3277173) (lf 8560262138778398425162) (lf 1171471)) (node (lf 7583834159) (lf 105563585773596) (lf 7583834159) (lf 7583834159)) (node (lf 16443449541) (lf 1004411577950584844) (lf 16443449541) (lf 16443449541)) (node (lf 16712130791) (lf 765702106002046988) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 107213926858796) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 122609640702034) (lf 15101305051) (lf 15101305051)) (node (lf 17249050869) (lf 8117396136133673811988) (lf 17249050869) (lf 17249050869))) (node (node (lf 8117414155484147122316) (lf 13826023502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 8043645209526441345082) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004410481391730744) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 936856485639094340) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 9002857885863061717048) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 9298023783451228373008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 105014367420424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1044957723190165586) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 8265105201110486532124) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587159) (lf 1098983321835044876) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621024345) (lf 7231889365801174908940) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12416458901) (lf 13087653934) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029098) (lf 7896071250339426730030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 860290894061338662) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 8117477200926966628372) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 909830485197799484) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 972891879727890512) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8117414160427787976742) (lf 155655)) (node (lf 15100813457) (lf 85771570872336) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 1004418178778546244) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 3178845) (lf 7969903270327254335548) (lf 2885787659)) (node (lf 95119232770189) (lf 9150593946049359642640) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1004421473286946824) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 801730902752641032) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 981874338628845584) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 864785690750517292) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1004421474092253204) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 8117540246923703418892) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 1135012667535654964) (lf 68723839311901) (lf 68723839311901)) (node (lf 8302034753247350751392) (lf 882810541734133802) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8658034753) (lf 972870989006962730) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3277117) (lf 7969885246033140170794) (lf 1335443)) (node (lf 10847144912192639614982) (lf 7084333429808762830864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832722117) (lf 9150666037728258162766) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 1004423676470984774) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 7748569367438147846212) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 864776894657495068) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564352197) (lf 765688908842614796) (lf 14564352197) (lf 14564352197)) (node (lf 139104933028083) (lf 7969885227341442498568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 864780749122306076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 117659287601196) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 107763146154052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 7969741118750436147220) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 51131384569869) (lf 51131384569869)) (node (lf 864795044787617948) (lf 105565330604086) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 972878685588357176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9002920932959310135346) (lf 13221666949)) (node (lf 15637880969) (lf 7084369458605781860368) (lf 15637880969) (lf 15637880969)) (node (lf 990906280788394124) (lf 122605479125012) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1135039063198040236) (lf 945870277333106768) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 5301723143) (lf 3408249) (lf 9003056057440805912656) (lf 5301723143)) (node (lf 7583670289) (lf 113260167282716) (lf 7583670289) (lf 7583670289)) (node (lf 14832672917) (lf 936853735249412108) (lf 14832672917) (lf 14832672917)) (node (lf 16577880247) (lf 882795696313892876) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 11544059948) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 819750793317351470) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 122610311790684) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 7305757411287486660628) (lf 16980549853) (lf 16980549853))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 131953878499386) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 1004418177973239864) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 909835987386449990) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 7969930289725995352120) (lf 13355901063)) (node (lf 102815948431499) (lf 123154966773776) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 860280996443275272) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1044957723592818776) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 8855419025868775440412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038939215151174) (lf 122606553563156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 6789203536828359393292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14564139157) (lf 1116999921649516590) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 9298023799943902789678) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1004410480183771174) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 9003001981259928535060) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 178127595151426) (lf 8855401031261475225664) (lf 178127595151426) (lf 178127595151426)) (node (lf 15638257863) (lf 1004417078730031164) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 972892979239518290) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 6936777505910978658346) (lf 1106053)) (node (lf 417827) (lf 9150287701274697891856) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 136354072559706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3318163) (lf 8117504244514963456060) (lf 10403029131)) (node (lf 11611234445) (lf 9298275985030361579536) (lf 11611234445) (lf 11611234445)) (node (lf 12470512451469747699730) (lf 1098983321566609416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 1098968478159634440) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1080943082922598416) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1080958476085526572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 1099000914557960212) (lf 16711950553) (lf 16711950553)) (node (lf 8255332443) (lf 828752501322219540) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 15033172020) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 909832139498405930) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 846774597486870578) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7231952437086679138354) (lf 872488965)) (node (lf 12282290311) (lf 8855220860888101011472) (lf 12282290311) (lf 12282290311)) (node (lf 14832722061) (lf 9298140915524447191126) (lf 14832722061) (lf 14832722061)) (node (lf 2072811) (lf 936859785985917002) (lf 2072811) (lf 2072811))) (node (node (lf 11610988683) (lf 3260777) (lf 7969939303522319876164) (lf 11610988683)) (node (lf 1071961176664260774) (lf 1008892084880834588) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482323) (lf 1004403881369075724) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 6789068428839538032652) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 136350985551916) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 122608835395654) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 7969759133148945661972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 12886237248) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 123157516910646) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 1004418177570586674) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 891816091318796348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 9003056040948131495986) (lf 1006706695)) (node (lf 1044936279761125512) (lf 9150404794865009737744) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535523139599) (lf 122609103093823) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449960527) (lf 990906273606893648) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 3539321) (lf 9731956871) (lf 9731956871)) (node (lf 1369155863667130384) (lf 131951865233436) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 990910679371776148) (lf 1004418175020449804) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9150697582724241866934) (lf 972867688861466636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 1008913530458210348) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1080959575597154350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 134151425392735) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 7969840197942238478356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319055) (lf 16913031292) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 9298140900131284402234) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 1044940129259290680) (lf 1876165) (lf 1876165)) (node (lf 3178773) (lf 990900780679266374) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188959098322862084) (lf 3277139) (lf 8560262128882793775160) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 7896134284241535614992) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 1004403881100640264) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 114908697043081) (lf 878287698908119056) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 9150666010240467468316) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 1004400583371014164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 8117396131735627300876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139145) (lf 105564055535668) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311931) (lf 8855401021365870575662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1004417077253636134) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 846768000417103910) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 1080987066810892384) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 9298167925027583557696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1098981670956818492) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 1098997067341004888) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7231970447087142141994) (lf 1597573)) (node (lf 1466531) (lf 6715389541134645952528) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575352874) (lf 1098986069003329604) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11476885643) (lf 3473761) (lf 9002956967253887303740) (lf 11476885643)) (node (lf 12684992653) (lf 8043555121041219354652) (lf 12684992653) (lf 12684992653)) (node (lf 14430134419) (lf 1004384090159480844) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 6936804508817045258248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 102266124582956) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 122606956347434) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 909817294615035924) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 1008919572671742004) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1004418177033715754) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 945853789289201714) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 9002839868166017318962) (lf 4630618117)) (node (lf 11208532105) (lf 837748699420852240) (lf 11208532105) (lf 11208532105)) (node (lf 14027366541) (lf 8855446081551400173658) (lf 14027366541) (lf 14027366541)) (node (lf 1974501) (lf 1004421477716131914) (lf 1974501) (lf 1974501))) (node (node (lf 11611021453) (lf 3457393) (lf 7969903275824812474438) (lf 11611021453)) (node (lf 4362461229) (lf 7084387479601361141788) (lf 4362461229) (lf 4362461229)) (node (lf 16443400341) (lf 882810539720867852) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1116999920441557020) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 114362028425296) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824769596) (lf 7231952420594004721684) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6936696433977169445004) (lf 1008913531800387648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 8265105215404137693238) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1099000916571226162) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 990895283121127484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3260747) (lf 7748479288848530505784) (lf 4764917767)) (node (lf 32438747504683) (lf 7896071233846752313360) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 630578720997998600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 1098992666073096272) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 8043708243428550230044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854576788) (lf 1004423672578670604) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 70926621122649) (lf 6272640659568023879692) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12416376969) (lf 1135001675037114412) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393267) (lf 9150404811357684154414) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810589) (lf 860285396503117862) (lf 1810589) (lf 1810589)) (node (lf 909375) (lf 7674728321559367811092) (lf 909375) (lf 909375))) (node (node (lf 1269903) (lf 1080977171206242382) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 119859653066816) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 882808887433527356) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 972888581193007178) (lf 3326229) (lf 3326229)))) (node (node (node (lf 145136608681990) (lf 3539287) (lf 7969876248729490063420) (lf 145136608681990)) (node (lf 8633913991695749628042) (lf 9298086833846011674640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948559) (lf 1004410478170505224) (lf 16174948559) (lf 16174948559)) (node (lf 17248952529) (lf 6272523563778688778248) (lf 17248952529) (lf 17248952529))) (node (node (lf 936828446616682632) (lf 819744752043212816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 6862972516317008347180) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 7748479264659274694668) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878684649324680) (lf 119859854393396) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 33539064438813) (lf 837769590141796404) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555735073) (lf 1004423674323501094) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445859000902036996286) (lf 972868789983707174) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319069) (lf 1117024659922944112) (lf 1319069) (lf 1319069)) (node (lf 12027664488512300269574) (lf 119860592590926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1004411581708681284) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 6936777503711955402790) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7453331373773036159014) (lf 286725)) (node (lf 1581217) (lf 6346382602065745772560) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 119861129461846) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621361844068098148) (lf 936856481008582724) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1122437) (lf 3359067) (lf 9002902924058358759484) (lf 1122437)) (node (lf 4094009357) (lf 8855419019271705673744) (lf 4094009357) (lf 4094009357)) (node (lf 16174948497) (lf 936853734980976648) (lf 16174948497) (lf 16174948497)) (node (lf 7986896979) (lf 6936642379230459625480) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 927831143100301328) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172608782356) (lf 9150368781461153497132) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1549304248956297302) (lf 936830092729516052) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812229816) (lf 7674728317161321299980) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 138551552344116) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 12885426228) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471083827036192) (lf 1004403883382341674) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067521) (lf 909820594223661098) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3440955) (lf 8560136020396645777450) (lf 1204363)) (node (lf 10846928735012479320070) (lf 9150359758868735950864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1004417079401119814) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3195235) (lf 7674737355146901635140) (lf 24740957921293)) (node (lf 3154436111) (lf 95667980976156) (lf 3154436111) (lf 3154436111)) (node (lf 133605361344659) (lf 747674510333100044) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316468) (lf 8117414143935113560072) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1243008891726479364) (lf 878301993364799516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 105015978262588) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1098968478964940820) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 981891933633462330) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 1080987063388209204) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 1004403883919212594) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 909828290805055544) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 7969876243231931924530) (lf 10000375941)) (node (lf 12416491657) (lf 1008885487811067920) (lf 12416491657) (lf 12416491657)) (node (lf 14832672909) (lf 9150666047623862812768) (lf 14832672909) (lf 14832672909)) (node (lf 16980418733) (lf 1098989367538212938) (lf 16980418733) (lf 16980418733))) (node (node (lf 5301739535) (lf 3309941) (lf 9002983996548232970314) (lf 5301739535)) (node (lf 7583686673) (lf 8043645193033766928412) (lf 7583686673) (lf 7583686673)) (node (lf 14564237461) (lf 909832137485139980) (lf 14564237461) (lf 14564237461)) (node (lf 16712130775) (lf 801730903021076492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 819749701120606252) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 9298167914032467279916) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 118760074936408) (lf 15101305051) (lf 15101305051)) (node (lf 17249050845) (lf 8560117993903508357140) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414157133615890572) (lf 14362001443) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 8855301948771138011194) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 1004411580903374904) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 945863684893851716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 7674728341350577111096) (lf 11208351879)) (node (lf 102816082665643) (lf 113259361976336) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 122606553464840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 1098993765584617535) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213598867) (lf 8855401011470265925660) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254343) (lf 1098955282677751820) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 7674611223571009454092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942549) (lf 927848737299611694) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029082) (lf 8265006131814288850990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1004406082137194534) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 8117504222524730900500) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 7896134310629814681664) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 990906278237405264) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8560136018197622521894) (lf 155659)) (node (lf 15101075617) (lf 8043483056850111528976) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 1004421477313478724) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033271307) (lf 3244381) (lf 9002920938456868274236) (lf 5033271307)) (node (lf 11611234469) (lf 9298167898639304491024) (lf 11611234469) (lf 11611234469)) (node (lf 50033618214931) (lf 1004423672310235144) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 846766899026427912) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 981891930814890000) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 11543150636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 1004423673115541524) (lf 1777879) (lf 1777879)) (node (lf 2056315) (lf 747687708029403156) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 13825065012) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397716005191840) (lf 1004410480452206634) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969249) (lf 1044928583045021738) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3326269) (lf 8560262121186212380714) (lf 1597587)) (node (lf 12282355879) (lf 95667175669776) (lf 12282355879) (lf 12282355879)) (node (lf 1663173) (lf 9298239990318203011150) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 1044943978019749958) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 8117504248913009967172) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 10469408796) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449555) (lf 801717705861644300) (lf 16443449555) (lf 16443449555)) (node (lf 16712114419) (lf 7969903241739952013320) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243022086335799300) (lf 13087506460) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524279136309) (lf 119858310889516) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 122608701177924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084829) (lf 9002758786880050085908) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730668) (lf 7896071254737473241142) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925351) (lf 1004411580500721714) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 990893084097871928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 8560226096787239862322) (lf 13221798021)) (node (lf 101166211170440) (lf 100065222246416) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 14966620223) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1004418179583852624) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3424633) (lf 9003056061838852423768) (lf 5301985295)) (node (lf 7583834129) (lf 117658213859356) (lf 7583834129) (lf 7583834129)) (node (lf 16443482261) (lf 936825694683004940) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 891802895568650252) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 13087637548) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 837765192095268910) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 127556167958632) (lf 14832853149) (lf 14832853149)) (node (lf 16980549821) (lf 7453331363877431509012) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 136351925076026) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 972882535221231672) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 936857585150722118) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 8560226100085774745656) (lf 13356032135)) (node (lf 129205167038635) (lf 131951059927056) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 860285394489851912) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211025) (lf 1099000919121363032) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376418857106) (lf 9150566931048665137180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215151126) (lf 860278798225293332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 9002812825677532119052) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416458889) (lf 107214597963828) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026805) (lf 123156980039726) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 9003056024455457079316) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 178125514752004) (lf 9150548936441364922432) (lf 178125514752004) (lf 178125514752004)) (node (lf 15638257831) (lf 1004418178241675324) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 990907377749033042) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 9002812842170206535722) (lf 1138821)) (node (lf 1351843) (lf 9297861653864642740240) (lf 1351843) (lf 1351843)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 1044942872669577284) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3375457) (lf 8560226102284798001212) (lf 11476770955)) (node (lf 103915460010125) (lf 6420241642551826022428) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512453668770955282) (lf 1099000913752653832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 6936723444023752441864) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1135001672419278892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843417) (lf 105014501867558) (lf 1843417) (lf 1843417)) (node (lf 8255266907) (lf 846766899831734292) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 95509714830349899516968988) (lf 16107044916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 876645) (lf 1004413778987139114) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 882803394505900082) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7305739413381651562546) (lf 1409359877)) (node (lf 15503646887) (lf 9150368766067990708240) (lf 15503646887) (lf 15503646887)) (node (lf 1663117) (lf 8855446079352376918102) (lf 1663117) (lf 1663117)) (node (lf 16980467885) (lf 936859779543466058) (lf 16980467885) (lf 16980467885))) (node (node (lf 9731940485) (lf 3309929) (lf 8117540277710028996676) (lf 9731940485)) (node (lf 1071961176664260750) (lf 1080949679992504348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832787605) (lf 860290892316508172) (lf 14832787605) (lf 14832787605)) (node (lf 16712114405) (lf 6936642381429482881036) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 138550008840236) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 111063493541962) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619388) (lf 9002776801278559600660) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898615964) (lf 131953610063926) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990891) (lf 1004423675128807474) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 909830489828311100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 7231970454783723536440) (lf 1543577607)) (node (lf 127555698213000) (lf 102264245534736) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028331806791) (lf 122609640030271) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 1004423677142073424) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 1369155863667114000) (lf 136349911810076) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1098999269854691476) (lf 972854491702034444) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2039929) (lf 990882087370981388) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1080958479508570156) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 1135002771930906670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 134155385208948) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 8117414150532183326740) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 963883583041880142) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 9298167921729048674362) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876133) (lf 1044957721445335096) (lf 1876133) (lf 1876133)) (node (lf 3195157) (lf 1098987171736354886) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 7305793462074738245692) (lf 1188959098322862084)) (node (lf 8633913991695816810658) (lf 8043708236831480463376) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1513271052884099088) (lf 1004406080123928584) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194321) (lf 1099005865245966440) (lf 16175194321) (lf 16175194321))) (node (node (lf 114909770817673) (lf 774708755769425936) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 9298239962830412316700) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 1004403881905946644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 7231970430594467725324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302433935496) (lf 1597492) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504365) (lf 8855446057362144362542) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800657) (lf 1004418176765280294) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 891803996690890790) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 1080987068958376032) (lf 4362346513) (lf 4362346513)) (node (lf 1613957) (lf 9150666030031676768320) (lf 1613957) (lf 1613957)) (node (lf 16577781927) (lf 1099000917242314812) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 1098999266364260444) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 7305757423382114566186) (lf 1138823)) (node (lf 11611185285) (lf 7084324422609508073488) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 136355548954736) (lf 14698537163) (lf 14698537163)) (node (lf 1958123) (lf 1099000917779185732) (lf 1958123) (lf 1958123))) (node (node (lf 13624369291) (lf 3490145) (lf 8117540273311982485564) (lf 13624369291)) (node (lf 846771849111306380) (lf 8264916049926136627228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309248211) (lf 105014367453196) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 7969822176946659196936) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 774708756574732316) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 9297996777246626889772) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 105015307173938) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 936838892379308052) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 1080977167783411764) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 1004423674591936554) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 972875387053473842) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7674692309255023198258) (lf 4630683653)) (node (lf 15637733541) (lf 864770297587728400) (lf 15637733541) (lf 15637733541)) (node (lf 1810641) (lf 9150593986731289870426) (lf 1810641) (lf 1810641)) (node (lf 2072817) (lf 990902975072010314) (lf 2072817) (lf 2072817))) (node (node (lf 10537246853) (lf 3482023) (lf 7969939304621831503942) (lf 10537246853)) (node (lf 3154485265) (lf 102265050841116) (lf 3154485265) (lf 3154485265)) (node (lf 14832836805) (lf 882782499154460684) (lf 14832836805) (lf 14832836805)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8265123224305089069100) (lf 16711622839) (lf 16711622839)) (node (lf 1567320846489067610) (lf 114360215920720) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599029) (lf 7305739396888977145876) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117288054694580748428) (lf 1080969474624847936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 9150566945342316298294) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1004406083345154104) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 1044938478649671740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 7969840217733447778360) (lf 4765048839)) (node (lf 58827026554891) (lf 8265006115321614434320) (lf 58827026554891) (lf 58827026554891)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 1099000918584492112) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 8855364982673246896156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 6936723446222775697420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563860617) (lf 1135014320024813612) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 7084387489496965791790) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 1004400584578973734) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 9002893894868871446548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 123158187999296) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1004410481660166204) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 990902979702521930) (lf 3375389) (lf 3375389)))) (node (node (node (lf 145136608681988) (lf 3178841) (lf 8560172059089269456956) (lf 145136608681988)) (node (lf 1417261) (lf 8043744265628499492880) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 891817738707189768) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 6936606350433440595976) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 837759150552727568) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538930286613) (lf 7084333445201925619756) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1004410478975811604) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 7969840193544191967244) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320429704) (lf 123158389325876) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723570860077) (lf 12214255668) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 1044957720237375526) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105473) (lf 828755800930844714) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 1117024662070427760) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 123159127523406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 909834889686761540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195179) (lf 7674647266661679644710) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p31661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106a20ac3df0829125e1f084968b0715942c145818aca16028e7c1fb239d47161e191c4a3570f048d543d7841e0f5a8c2c571230946b61e191aca2e7085c8b9516183f245828bec61b22f9456e34d915aa23f0f6c88f5135840644d20c4c3bb031144c61ee9130a27f15bc89f5111878e444215ac3c705690aee1e382ba88d715cc2354275843609d213cc21b04f109de10d82768a5715bc295442787ce109a878c21d21e111962b9846488c715cc23144698ae611a2191c3c506450c9e1e2832686530f14194436b87860daa1b2c3c306c90d8e1e183628473086411c427b843609ea876c09b21d90ba610e82e885db087417644a987d212a2206c3e5081913f62b884fc89f715c427d44f98ae213e2190c3c506410c961e28324a1df036c87742f1843a0bc2175c21d05d50bbe10e82ee84fb086c13e440f87ca103a205c3e50815101e1f2840688130f9420444f58ae213d227bc57109ed0f461e083d087a70f041e943cf87820f3a2c7c56d0b1d14ce2b785328a5f15bc297452d8ade14b2298c56f0a6116362b6858c8b1715b42c545918ada16428eac3e523a9474619f91d0a337086c8cd51678402459a88cc5712231071e10e81c6a3d7197c33f47e98fd2073a8f4c03f07e9479e08483f2a3cb16c435c487b914221ea40ec8d11039478e03381eca3c3081408051df8d4e0fd48eec849118d476e08383f2a3b3081c1ea463b8c6218ec2e051d78efa0ac40f651d580de17e420751d381be036c01851d1878a1b240a48324a39f15943c98582a1c3065c87051cd83e60dcc8e5c185035d47260fa88a3035e1f9641f87e4a38f08140bb51c58e420d922c3c5650b0d3cb6796900b034e3b828e1c65b0cb217028e0c3c502920c828dfc89b119f2344467516d820621021f9c3db007e04ac8b683f2a37b0fa41f184d886cf0f0c1b351bb83a2076c0bb4805906220128dcc1d903ce05da8dbd1b1236b07f40ed81c08bef17dc2f9877ca367099c1b242dd842a0b728d8c1fd02ed46be1638b6aa35b1c841b351378f2e44da8d5c79b07a546a6301807b234f22dc3e0c8950f814696102817ea347052419351a187ca17b4205436987860da28cfc3c30e420da28cec18f0385466e31780a104f546663c086a10e71465e0ff80b901fd0ae61e382b8a32b0f0410083ce8447085c2ec8222a327171c3014261842602341305191856a463e33386630b811426270850887af1e9c1eb518d8b8e0fca8c5c21704760c9411c51898ffa1f128c3c76b0ec21c2a8c2c14b09f1460e1e1868d0d220daa87fc3df0c3643fc8be518183a2076c0bc517f87861a343488364a2fb084c0488264a2f7085c14b9172a2f31a3c26a4849912a21228bbc1d103b605fa8bac5d90d711f6e44a87daa2e7012411151718ba61d3c35c516f87b606a488f913322db212c3eec8310fb945ae2e585ef0e3545a63d3820f07a9459e1d491658f360f528b1c787079945862b2878f08ea16128afc20b07a9457638d87950ef945161f285730ae2103a408c20d2289060604882628207235c40840fd8206075407e417d82fa074c0c0515b824212a218ac3bd06290fc601c83f100ee45663de8842a2af00e401a8f06a2ab00e41f85153806243dc1728324a2a300c40c581eca29f075c0f480faa29b22648a5c8df0fc145260a5817e8e371c7438d85c0a28f082c8a2c0d70201450e1e087a106720f5a8a0c3c107ad119e2b980e308cd44fe391849f0a5d44f641d889f9142227a08ac047022a00c289dc149040e0cdc0bf41898e3206241aa513987861ca489bc6590ef944d62b685550b1d071e34d812105d907160e281d1038d44ce17e8107025944c62f3805f08011ef646c87bca25f016c03d47af9086016c3d787bd00f544b610885e500b208ac03c82c70c011c36390877c8e131c343b18708a257014c03d51298bae3eb21fac3db07e9449e103817a8fb307f40bd47b1908e1ec43ec8126836b06d407980c2a24b0a8c80d485790ae235c420512381d63a7a890c16302ae07b288fc5c9007e0fd288ec6790cea1df288dc10902594466369815509f1445e45d87d8a22b1bbc37a877ca22707540e982b90ee60c9a888c65f0571164e2b685928dff184c379c6f30dfe1df2887c165221705640f64117800e00148854115822e04540f651078bca442430187f1a20e1fc2233c66908cd0ade1e382b6a21b15cc334846aa1d70874875510b8d0a0b723fdc57308cd1ee63dc87fa90ab225442a484d91ae215a3d6c7ad1099442600380010bca08aa883c8d711611ff646b87fc90eb1ec443a5105801200042f183fe91671ebc459484f8f5e213a881c5db21f5440642d88c910e543fe20c885f8f6a200a3f9c8d90fe50ace1e382b28f6b1ed442f50fd91ae1fc2400c8c9100143ee10b8222a1f3179430150f782a2053401850f5828e051401843d587820f52879c82311d2236a878c11905d943be3b4876504d20ada876c219055609d2875c1190d220bb2874c1d303b6070a873c5c50dc21a92872c1d503ba070a86fc2190b620b8c11c50dda1b2437c86e50e39f523ee41798f9aa1bf437c7e050e18ed21d841368368a1b3436418082f31f41437e17b8f94a1bb43647d150db823200c42de82eea1b33ec417d8f92a1af1da43b390d580ce01ac0f650d3858a0b3c51b43ef87b60fba868c1fb0799) (ReplayFast.packedGroup 6 0x952972d2c121b94b8e4128834a5c3025c96f527da4fa0fd296fc62504f1496e1d1925aa5bb29c42388c02a5b7063c8d64a55865a2952930c18f24c14b660a186c1039e207c18a52d7826604ec01852d58082030a969c49909f14b4614a8368a59f174c35c52ad8cd24ab2966c2b32597078c1945297a52e06ba0c5c0c1073e467209ac55d031604d496481c101820eba964c18b026a06fa963c0c103794b1616d8188a5870b6c1aa52c182320ba295fc15509f54af60a584faa577160c95cd1550e7144d628b9134a56f20843af52018f0a480295ad1d305714ace1f483e70a594ac606092af82720712956c0e305712c1e1638b06a1a315740ed8147028a47dc09e90d0a5571b0418a52a988ce466c8d152a7912e1612899d13302fe05f409d90f4a267020c04390f5226600c2950c41f2541219e3e98866a54b050c36090fea5471e9c2c852a18ec21d94298929f83ba1fea94ec33522824a6e3b1876525154a6690381b0a52f1f8c41451918a8e464294ac55123214a4e2e383f4a523011c06147e18a7a1f82947c269056d1fbe45987eea51b0cec944c22f056a0acc3b99288a51708bc15c928983c60c9a943c5f900de103291ec39924794a1613391a381c6468a941c03d07ea4a06056927f8f9e212a93ec60324f722cc4215273a4e6093a394c72904de0da292bc3c324ad49e68aa8582a4ef077408048319062061c38881cf09ca14a293ac14902f549ce080825901aa182411c85c10d9a23a2932c26d24c949c62e89172a4df010c936c5d721f549ae4448898a3b31e948ec52698eda482a933c1d507a949961708030a4c71e948af526184ce467a1abc18506ad497e0c5818d006149760c981ec86af0e041ab51658416459292dc18f233d4966365877ca4af1c941b392558d2a1df2929c20124a31e941ea524f84024672926c04b0445492e02590faa49320ec44f8586a473063c91c5247807a02ba922c72906d1490e133920b03ba467a8b1c38122c5490629e87850b0948fe3cd91d8a47b476491dc2670ec21d941b481dd241548e6133920b246f1db41b443578e260d5a91ac62504ed48a632f80d70cfe48a408051538f46454a919c7a50cfd48c639d922f917220d2916c24502ed48ae09b8131006148a6122911089e322a443c84f0a3f706448fd413d817e04f40df51d78f32155c8eb522785660ae4331827aa44b022410292152447078c0bb52218412163a90fc48323fd487687b8326a4371e9490452198e5614ca904c2072411458e389853d0f0a458a90bc0d7242b0224909c20501f148460a48324a41f1e9c1079208a41b1c940c982e706d5482e13382b6a4130d048a052078fca23928cbc0d7232d48160ea81e302f1480e10280fea403458c2c251ff841216428a9c20322a547f62f68462a3f7107c29851f98e9e13728b0c1f522c147de0fe8139037d47d621180a2a3e7066c39585309073035c15b4807900e20e28b0d161229b45340d851f181ae46ca8f7d13d0b0947b602f91df8f5621028ebc20d090a16428d9c65f056d468e33482b6a323145c2c7518d8e261cea8b7c39905dd45ae06387b6a2c71cec8aac8b911310f5e1e083d6a2a715642c85137900a1faa899c13302f5444e3db8896a1ff073c45550db8b92477a868c0b3006123c632f82b491df20ac45148ed82421a6c17748eb878e475a474c3c522a5239e1e291a291bf0f1c8c843f187b60fc246ec21d21b5236601c918c8e3b1c7489b48d7812243fa468c3c72365232610c916a918b0ee48b148bf87b6455245ec03f22dd060630d81809143075c88941b5808206d244ac03f22650996109826484c7084c131441d87be10722c2c5650b090fee1ee83fa88030f742004317877a0c5a116c211045908a610882288457084411542278422089a20cc3df08310c661de831886270ef4189435387760d4a16fc21505bd222e1dc90d0879b0ee41e6483f807e0fba1f6c3db07d912561f0849487fb0f741fe43ff87ba0ffa201c3dd080512461f0849089270f84249445d8ad611723e9c83f0fa520f641f883c905720fc4154821907e20820e7c8a1039d1f8e45087e290cb228443248319142222a009c831002520be418882e8f9f20c43e747c390621f0a40ac83110291ece44a87b28f9b22543e648bb917e22f2403c8bf100d205e468881690f3234443c411391be044a45cc8df11b9222646f8888904b237c41248a791d2229a3dbc8e90f6d221e474888690c723a4431482391d2208a40cc8e9103122be45d88c4912322ec44848839176220a416c8bb1059223e464888e90d72324435485b9192216a406c8c910191f2646487c881a32364068488191b22202434c8d910d1202e46c880a8fdb235c3f647ab91ae1eaa437c8d710dd1d7e478875e915b23ac3af48ab91de1d7a454c8ed0ebd229e473875e8c3b22e430e45a39156168a452c8a90b451fbe45385a28fdb22942d147eb915e168a3f3c8ad0b45073e3f681ce8fa71fbc0e747d18fd6073a3dbc7e7039d044e3e9811281a31f4406840138f6e004a3d9c7b300251eae3d580128fc307d42b285851132237c3f08185035e23743898739112e23a441182fd06a90d461dd835086ab0eec1aa435787760d5a294c5670a5113b62b484ec89df15a427744f18ad213c2230c56b08c1117e2b5845e882f0f7c20b441b87be)) (q (ReplayFast.packedGroup 6 0x14c1218245047e07940eb93331aca34aa999cc650b92386c64ac3f510961f0c03c8c9501e2110c69e4dc184c208fc6e08d52a2b3456403c4e7790960fba6e0c261048609146e04e1b807231926e0c1e503ae33ee264817e992b03ac64f4c738c3644dc8be4c6f8f8644ba630d3591bf2178c11d8dc11b56180c3708e1b0bb233ea178c23d18e60bc42ec90fb047a36e463681e903ae0f1c1e0804b0092318462d80f926de0a0c63782f515f7286c57d82c316190bc611e8c730ed21ddc3828c9527060bc49b3927c85e308f4019803f18c243ec2d482f117320bdc6374df18dc24d026dcc3c3078a0f1c13b935504e936ae6d5823b1b7236846eac28f18d136e66d58e150b9239dc1e183c11baa4dbc6dc937f1be20a649994ddb8f8244ba6d5c5c30b8e171467dc23d047637049c38ddb18d236340f481d726a243ec6d58cbd01f2012c1418a1b05ea33ea6edc299051e376c6c68dab26ff0bcc9bf5387847a31e40759385a6a232f29bacd4f0b8e34aa178c3c3078a04641785373a6e62e646958d4f26de347c8ed8ceb26ea348c37384c91a8d4e0e64a86e118e54ce699c8b86a7031b845cc537f87860d2c5c1537d89921c2a9bdc5b70d714dce695936f26b234cc68f93731a460904632937980724dc29bbc0eb0f561f14054537582da351c9ac8d330482319402d80391a9e178c1fa8841097a1eb46a184e108014dce1e183c105ee0bd41798d5319d6349c3a783b1075e067c0db827f0526327c68d803d07ea49fc6bd537180b64d8c1fa536f87860f141e3936d85d60ba42d88021047136ae1e183c51c364d3c6d5536b812e09f29b4c08d01594d9e9ac83c5078e17742f1823900c631fa9b2c3c3078e18bc050827ca6c7212c3e1807a8fdf1fbc30153618c3610626b0c5c505fa35829afc401092a4d7643a8852819f15ac06781ce9ac31a146b04cc78ef61da4236867f03d211a466f8cc3198e4d6e228867114f14d661e283c726af17e40378238a6ab16bc00f8238a6a7178c1fd534380ca103299bc0910c36106a91ac08f015d35a634084969ac31b7c3534d5d87860f1468bc1210d360bc2677c4430cfd329653182bf16d531a61e183c724692aae24380fe84c30f0c1e28d1704c22aac99b8ca5006a00f401d8c691ad233bc12392c11ac2357417b9342a66f4d4468b4d65898e05fa555caab04c200cc68b85d726a243ec6528299006a359463483cb048e3582555c3c3078a0f045c08aab266e4b046ae533784c200cc68b85d721f60a3c14c933684c309845554d8197160b0c5aa4aab9a2e0f0c1e08aab1b020a641d74d819556345c9a88ca519de0f0c0eb81df078235940de81a715720f0c1e28d80955733bc68b83c3078a4d246b28aab1b030c1417c8d811aba4d3e34882ea9557345c9a88ca519de4d246b281a703ae077c0de83c115562ab29a4d3510786075c0ef83c105321d4c9a44aab9a2e4d4467783c303ae077c1e38d65269e06f45518aab06e22a6432082c5156d4d462eb829b22e54d3e68b83c3034e0dcc1c48ca505362c2a6acc3731709098668b804b24da09846c083c507864b046ae8d1703d2075c1e383c1269e356414c829b1aca0bec1a58b81169e0f2c1618d61147a091c07c534f851e345a6bdc08d015d35c607580ac84c3345c02585d921f60a6c652828f1ab2023414c8d6504c209fc05781ad099e35ea130cd170096176487d827f078a0f0c9608d5d03ae077c1e087c50ffa4d3c6b2828f05363564652834b22fa09846b884331af6070c0d68aab157a0b141c386430c962bda9a7cd1700964d362ec934b853243ea9a4c1bf07592ae65568aab06ea2ae29a3c6df17314d162f1805b08014d0e2688d80a683178c8c9533f90920fd299ec7070dc62e6299dc6890222125299ccb53058a2e5a99bcd650696356299ac4ff02f14cce3a783aea6631c140b68702a65f0e1c46252c783aa0774963532da65a2e1c1ba8b82a65b0dec1c38bc0a6570dd40a186c105b60cb418a88c5265320644195327a64e4ca45ff847314d94ca623a846f14cd4c9e5378c0108e23062252c5b108161292992c21b04320ad2252c4a509f9495634c9254a6471afc16d832f06254a3e01891d3251d12263d1820d09121642990c2b7057209ac11985c0a63f1d8c27d531d841a12243d18592a57314dc388878503ea49041c992b8a63702ec0ff81c2a633081c1e7531780b200e403d9159a2b20fba98ac19b0e5614ba989c7950d6a1c1a95dc78525754c463cf8706a61f034c06a8030a61b0614985c71306a94c261d0919ea547083c95153078f0a14dc2c253058f3e15442c75303874a0f52980c76521ae0ae297fc20b25f30d0c97c52fd8a7a06c2413c81d104d4bee41288aca2ab455439e52f98f42450208ac0970436045297bc46f15a945360fa81870a7245342c14ebd835606b475e52f58d7a4bac469889f10f6161c0e484ee95434bcc5a1853915414bce29b853d1539303e6078501182a14dc6114c0f959e14f460752f187761c4c32888a6a5df055427e52ed8e224802975c6bd0dd546760e1919d031a09ea964c3c3031e07b2623c18f06d130b62ae813d259200c253dca7b188e2a442388c2c94f729ec23a8473185129ee546846f14f54ba633480e308d14b9e53892e7183d47d60c680dd23e94aae0a192aaa5cf11d460d42558c26) (ReplayFast.packedGroup 6 0x38be03d8cc500b238968ea8ca89c4300fc6518c9d1c370a6470ac5d72495381603284089bff171c2b88573268233148ea90f9195137e63c2873c9bb71cac0cd83689bab120c8a94db9840e0d148a04dab8432085c1284da1a37e1baa6cad2f7159936463ce870a8e1b1e5c3864d8d86760c9a6aec5c7091619b41f68d53a4f6180256fc5c715bd353e02f822a9a9703bc0564d479d1a0bf47414d438b3e125a69bc1090352147c6bd849710de1f12699c2fd05bd34ae24a800d0801348e18281a722351c7e38f852a9a3f1b7c2ff4ceb811e02b2672c17302c207b266fc5e300b60ffa659c5e30c05327e36992ee993320343fa4c7f82f231b6126817a97af0e043544bd582221a2424b4bc5854606025abc2c704552d3e1ba8b0c837720f446a41178376347c64f8b57022e33ac69382f903ca0f0c1e38c7f1a360d2c5a74117837634ac64f811716ae349c6918d1f19322f141a58c7f1a352f1669382fb1aa605b43b883c30ed2075c0ef83c1097a133c6a1852f1a96163c09c8bd717aa31b45e2838515812f5e1e183c1070e0e4c55e4bd597aa2f5c29c8ac2995722dc42483ec99330f0c5ab8d270376347c64f8c7f1a360d2c0f283c7169f0a8c5a74c6d8e9a10dc6a5851f1a6d2d5e0dd8d1f1a56327c1e183c116ae33ac62dc1b7053a0eb25abcc9f07860f045be8b571aa52df617e8aa38b92476a409c7dd0255045e68f81e5061a327c08b85c91aa6204c5514b5d8a3e125a409c2f5102633aa551cc7f1a360f0c1e08aa30696349c5abc74f16ad2a8e1e183c516f9045e68f8aa3193e33ac08b881383ca0c341e183c5078e0f0417982f71a4e354c0db83b1075a0a4468d82a316b20ccc35a8b5c822f33ac19587690eee045c0888d43097a354c258933d1a8d045e67581e5061a045c4098c5b1aa5204e0f2830d0d0a204a08bc1e5061a386c62d8d530d0a045c08188c10d4e1b8c6364c5b897a350c34482dd22da0fb2551caa3193d2d363dc884a9547347c17a81e5061a0f141e38c7f1a360a8c5a6481385ba4cfc40941bb98b6327c6ae83c3078a0ba496082eb004e1a440dd8aa296af0a741d741bb87860f0414e83ad0376136a551c3c30b6e0f1c13e8d1b1aa633ac0f28d27060a0a8c1e183c707822d3c5a884db06ea0dcc5ab855f1545316e6998ce5270a0f6c66181e51baa4d446558c991966091c1248c5b19be016446c85e50546210487e822a99330f0c1e08c9905324d241d74c9999320c0c6ea8cab03ca0f1c1e08cb705460f2c5a84ce59aa64d446724d3387860f149a74cc780b201d2661c3c3078a4b0265ec2a307960b42648c6e10d4d31fe1e183c70c4a4daa63cc08f0a3e106a632c5e305e1318603c91a70c012b7e373860285e319c43004261811e10620f2cadf03ca09849ac82f11a9e34cc2f18c61198e10dc22185c71a6e34f422891050ce21eb4458860098c32b7c178826126b234cc0f28d4f0ef607a43b481d7193e00f47108d2a85e3098411e82f118c2319401c80351979319663c803d18b53186130823d03ca4d643bd8769087610bc8a7867f18c2324463f8c5a98c307941309359006a330a178c44904c208f40f28dab18c200e4648829b04760bc2630c26103ca4d643bd81e90ed237e470a8437088611ac6ff8e0508a219fc3388c0095bf0794130935918ca2b7c663823d089231e46fc8e1518c2376c45b4cc7889234aa643c2bf05922da2641c5e30c0131b60b58d4695bf31940f2826126b21dec0f481d703be320c6368d4f1a66346c6958c9f26ca36e4222843b08d634dc14986431a9634f42288d27038619c40d68ade98db079413093590ef607a43b481d7047a375407c8d8d1b4231b46c88cab01d610ec21784691b3219fc9ad8d94990731940f2826126b244ac11e8c831c2a38bc6488cdf087610bc0758283011a3964721936908a2186c3e2884d0831320e663842f0876098411e8c83190d331e130823d03ca31e46308cbd01d60a0c45b87cd26d1321e0f481d701f207941309359190e316c661cccd01e2331a643c77b03ca1da433f826126b231fc07580790f7e1f2414193689907098411e81e903ae03e49ac8c87085e330c21d8c829987316c02d8cc2990f31e402d8df899071dec0f2876904c219fc11e935918fe016c6fc826126b238940f4877b08d21da40eb84450b224c9a63fc1e90ef611a463f8c87190619c4077845114f144ae63281e504c24d643bd81e90ed2075c6a78d331a56327c710c43b085e11a469e8d3708a2325633f80ff0ce203bc53c4c6587d60794130935918ca090411e8d2326ea353c69983f5108622cc9a086d70dc24dcc6a94c6587d607941308c651b563254648936707ea210442588430ffa1f3c45986010ce2321c6ea842b088631b46418c5b0c36024414180ad058e098a64acc65192a09841f581e51b5622fc42188b310961f3c3e19359266637546c88261078a0f1c71086010bba44ac11c4e2184c24d643388e250856110c7108cc3012203ac14180aca667319464a826107d607946d588bf108622cc42587c3078e0f0402d85e300f218046e0c2c7059e2d8a64ac26107d607946d588bf10961f0c9ac8e2f00b601e407580f119be110c72c4c6587d60794130935926ea34cc632805b19293596084812a83cb098412281e503ae090c0bb8dc104c20f141e385ef0472))) (q (q (ReplayFast.packedGroup 6 0x5ec0bc810909c238c403283ef228a210442585b10ffa1f7435c8127068a067c0d38df3076e0ec413f8293069245f46d14ab182122f0c0954813964639c44098e790132391404780810ece1dd42b784cd096e130c70c8e651cda1c0c01e85c907ea2104558848f167630542b6856f0d4214042ad8c40967715b42b78b990a022e92558c5730ae202042708e3123aa35fc10880991c8a0f7c5d148139cf215c42b78d1100762ac41f4915b09662ebc6dd8e19020e204c88f4ab19cf23444558827f0076111470c84d9223e2cec425819f034e1f746f9855b17d646e45f4c341076d2ac6688803b1cf20264722808f0ae215bc5f4884b088a10fc3ee87cf1c32396c05685c901da324c5f584d9237a456c5d78ab107e52fae25581751cca375c084830302552fa688f8be7888a3862591ce79013239140478c3b17d22c8c68881a9015e1f2c3e7911710962f9a591cc3b17d202647228e79011e2fac70c85c907ea212c3e780af035a2c8a61dc03b007a34445f58e1897d309fc73c85710ade2fa45f58c3b1cca046c25485a92496354261dce791c3217241fa884b0f86210443780991c8a14d424686830a3e125c5ea81051b76134c0b6816b192630ec8978e309877079c2b887750ae647542038327187316c41764beb8132391425d8e650a3e15b42b784c71cda30442bb843b1cb52bae2b6856f15d614045774be984fe34445f58e190baa2fa46a84beb835222f488f8dbb10962b943ee8e650212049a5f4c04f21f52f9e01d81a9223e04bc70c83051aa217546f9804f269502662b685710ade15cc6198da317ce39945f58d110976046c25884b7097a38642548e6d1ce239e42db85c9084e0264671803d07ea212c3e7842b17d2396c9b4857701ca2cc461ac643264d2fae21b8ce30ae215bc1f38be71cca456c6dd85730c4610bc21984271c3239c401388bd09521a3c73c48139026212a5f3cbe7086e338a5f3cbe717d63442619c56f0ae630c6050862f084d2fbe34882ee97d715bc2b9842b0c4610bc72d84271c32022c050803d1b460fbc42587cf1a962fa61428b23964637ca5f3c109007610bc2198e191ce22f4e0d481271787445c5dec84707dd2ebe2b8856f22b612dc6dd82fd1a212e8e3d58b8980a6102259dc4c3097e12ac2608d111c32399473c803f223e04243d840cd819603343d54ae98bb245ca572c5710ade3962571c5710ade15cc20384090b5e007c2134a8586b20eb252cd3511aa11c660f381d9099a12fc0bd40818e32296421f84331cb6391453a8e5b03d615c40ec857301f602042048e3108a22fea52cc44b0e331c642b685710ade39c45718d11150a30c452c8ae5035214ec0d58ce3187637cc322917b1aa129660f08a589563041c6dd4a8583c22a1452cd1f7017629d452c4a858e322b8c8dc8d111ce22a146eb81e70eea2ac417f830305ea37cc73c8d511b761ac40218223047a0e8419382ea95c739c42b8856f02722ba45678539180d2ac62b8856f174214e45584a85950a15c42b78ae295d304e47388dd70ede1d9c2b685710ade30c45728ba30a7630ec57484c90eaa2c8e70d8d5095d31d9c2b6857103b21dd43858c3906662b9e8a08bea94b3110c72d4a5181f2122a38cca510e3215c40f0856f14b2110c21f863f23ee39c45428ae3986a14e45744a858ae215bc29b853d15c5296638c8a5114b215b42b88a810ada15c40f08643088610fc59d8ce323ee029c5724a7f9102210a528ca510e3129d62b685730ae229a4604847117f5296638c87790ece121c33f4a518ef21d9c33f4a458f921efa38cc57115ce302c1a08c5916461e3c3bc81eb0ae2158c2b78573068e0cec59e8a45058e0b3c5b28be717d22fbc5c48baf0572482c32886bf044a1c645e14a458ae229141628a5c948b1de40f585710ac615bc2b98a75148a29fc5188a51150a194415c920b0d7e089452c8719a6461c6495b4b2383d615b42b88b2317d60b3c5408b3d817a4852591c5730ada15c461386510ade30c43b381d90ac60cdc1a283d507322e8c5de8c3906da2f4c35f87890e324bec9624ae78ada15c45738b3b186e0b2c1a08bea95cf15c45918b3d1bfe396c22185710ade30cc0ec81e119c60a1c6a88df31c3610fc0df8e710a722b9a6ffc46d1bfd2c8e71085711646396c72182cb068207ac2b88a5d1d1b110c90a4e438ae22cb2591c2cd059e0d045914dff9cb615c42b98dff0ae2302a717c05907e138862b885731bff11bc5fd4cd983f61e4c3888537070e4cbc91787388f5f15c42b98ce30b8e388466c8e431bfe1b9c65a8e8d07ea212c3e1816918be1ebc7175105854608aa746c0391946091c62f4dff99c6171c6558dfe9d07046c2544e4399c6388464e803f0b8e0fd442188b31bfe327401f85c707ea210c459884b0f86210487e8cd90dce3a32710cce30b8e388465d8e43193a00fc1fa884b0fba3a0c8828ce9098233740d58126a20b3a0c65d830502553a0e2b8856f020a04240838cd519621a6c2544e4399c6171c721803902d6317a72cc3e922b5388671085c707ea2104425884321fa1f743e188b31bfe396464e8e831d1b32d465182470476317c8968ca896af18045ab80789d071b5c3708ce922e21a3c3488cd51962042417a812a9cb338842e38e4387ea212c3e18e429c4b38946624e438ae215cc0b58c5f225e) (ReplayFast.packedGroup 6 0x1782065c1cb019616742c3457d90ca073c2be845c8fdf05ac273461d8caa1134236861c8bc3167c2cd8d2a8bbf123c1fc87aa8b3b00f429c8471015515ee5f385ff09ce13c401e80810b8e0fd4420886f0b3e147c24b800d0af616740b58c968b3b212c3e1803d00f515ee2cf85ff17ce139c278803d0102171c1fa884110de147c24b800d02d615ec3b387750ade05b43828c148af7171c1fa884b0f861b840b6807b18e913c60408e031c3e13c4370816d1b89004628f83df18f221743da88750fce004424b45798ae215cc2f285e30a4b35b48ea8dfc89e3387c2588e0d010213fc69785c50a3e1a0c1ef8c530ac614942488497002205042bc8c7910ba1ed445787e70d4a177c2f085e30e5e1ccc27845798c3630ec6c7452590de230435287351c36377a273cbe70bfe02043b387750e0616747018e1f1c1e1b7c27385251ada15e46b681e70ae21dd42b789f109a6456c6d6832902d22efc1868dc48af3179410886df0b8a0f7c28f8e0d19c62b8434087ee8a4b387c70786df18a615c42b991d51bfa11662b685710ac615bc2b9845889cf020470f8e0f0dbe314c3ba87670e0615b42b885630ade15cc63e80351a2235b48ea8dfd08b3300c60d8c15181a116c22c857b0af2149429184e909ce43fa688ce0f1c3e1b7c2e285e51a9516762ff8be7010215b42b985c7007a0fd442087ad1a22167437086df1ba236142f28169191a01641f880e501da35747284d858102354471e8169191a337c2288e5100b6178c2e3856d0ae6357407283f08b3b00f42e383f5108622cc2ce91929aa315c42b98d7923aa38aa688c0811a2217942f18c289a230204737803d0b8e0fd442188b310961f0c8c986e71bb2134c67185b11a2205a48978c969a2315c42b984071c6516762e3859d0bca178c614803d0ae215cc1fa8847115e1a9439a8d1123aa378c70d8d349a23359c70d8d18985315c42b98d8323aa38ca570c56d0ae61044614853902722b82671c5710ade3a0a5f3c5ff010239d42e28be719c6344470983f5108622cc6a88e63096239ac36f91929aa317fc0408e7519c6344424684d31c2617141fa884311663544370816d1ba535460408be70b8a180a688c0811cea17143b387750976131c73187031cd61b7c5f385710ae634442708e2d23aa02646be8c8f1a9701648d44d118ae23032671cbe70002001401e80351c26323c25d84c70132398c7358e2d0d0613849af4c3b8bae0a3c9254be78ae215cc2f285e317ab35f48ea8e2c9687014c2b8857308112b1e01e80af0f9e212c1fa4ac182d6322a54ec6250c99187622e88650c3917fe052808103b207845f38d0f1a0a06fc04785ff153a12e467f85c7007a0fd4420884b0f9e02bc0d68cf918760a646764a9d9a1e02940ec81e1037e342c28f8a9d158233b254ec56d0ade2a7459f81ad25e633e43a78b4295831dbc3b381d903c215bc14c828f19f20da41ea81ad15822b1c1b78ab28bff2f9c682808119c6210468780a503b207840df80811a221d3c13f85d3076a17fc6858bd519ea0d641418cf297ab147c13f8bd510e6216c63c859719da43ec019804f07ea33fa671cce31a230a1c67c4ce384fe02940ec81e1037e341461d8d0e9883147c5ea4c3b8e9e21bc42683b50bfe342c28f8c7917aa186c67a835919e517fe3a785d30ede15c40f0856f07d2456c25c868f06d633fc8b8821b0c4a171c01e83f50dae170432688430bba19b445985fe97cf020426884bd09922f9c61d808d042631047358e631c82384c1f0861b0b8e00f41fa8841109621bc6718c931b6e0444344849500261fb427080530bba45147164ce38ede07841b48e1b1a99310604084d1097a13245f38c3b011a084c0f0876f188238ec71e8e030b8e00f41fa8841109621bc688859f1a9636c46718c929a9712f471d83e1099238f42b885730222125400984e100a610247114d1190de0f8404682131a22324c6d881110d12125400987ed09c2014c2ee91451c4534463b781e119c70da470d8d3a98831dbc0f0861b1882383428f8c7910ba21d45ea8dad19260da470d8d2e9883186c2e3803d07ea21043fe884d18f231046498db51a8a493470d827f1bde0d2c8be4c938d22316608c82ee98831dbc0f083691c36351261dc76f03c2363c6cb8d9d1b3e171c01e851f07ea2104421884d10de22cc63c8bd50b363614348811905de0da48b88beb8dae464a5f3c4bd09a2029404081d903c215bc5e98d2f1a9a351469d85c7007a0fd428f808f1082212c423886f0f9e22445ea8d210d2204641778359038634a40d680af0a860e445594bd3851e49325e1c04321f52ebe2b68571181211bc6054ba38b3e106a59dc05f0bce0ffa591c46f18412b762b7857308a2147c56e4aeba37e1bb252cc29715d1204e0329144813315c42b98e048103020452c8ce28103204c59d8e19007a2c8c73885710ade020473283e922b612f46dd8d11020e2f4a040cb23014a07848fb8b3b1c3200f404c8e451ce202040f385710eea15cc28f8ba3099239b42708e3123aa0fbc420886f17aa36ec8758691064e0cfc8b88aeb035a37ca5d1ce710132391428f80a503c247dc2b78d1103522b4259dc08103ce15c40ec8573097213142688e651cda05e42708e051c612c8e5f384cf1a2200ec3a685d30132391404081e703b212d42608e651cda)) (q (ReplayFast.packedGroup 6 0x189414a8097251609e22f0c7670eea4df48b845df8992167202ac51f00a9168e3d78cc08b3b13b4676457b86360baa276c57b089613b22bfc451180115ee27680070f5e111466045218bca0a8c18682288027004c57b44ed800e13b49a887af09e3330421d8cd089db001c2769351193913b670d846d01021de43b384ed09e214849a8867f0ce2134465d876f0ece15b42b9875519d21cd46248b23185d14862248cdc89e34d4466044eda6a21eba003c0810ade15cc0038c330866188c215842f084e022c278857b09da34746cf8d8f1c364a4c6c5884b035a1f3c29080ae8af70294040877903d61d9c2b681d903c215bc01e8d2f1c26382407f867f1c3603bc3388a871516070c29c8a1289db15bc2b98623084e022c217842b086602042768d411cae382470d92931bda212c3e7857889db10bc2158433010215ec27692928af702940ec81e11a5e384c70d8ddf03860a140d680ef014a02040f581d90af603fc503457b83d6076432180ff0ce2284a2bcc2850a4706b405744f199e6342467f85c7007a0fd4276c84b0f9e13ae14180ef26d111763f2875e87bf49ec8c940cb82d63202009cc430a723122004c63f076d001e00980cb096e02041ef8007001200f422284eb1c06383469785791c36377c26784c31c3e383c2e286830dbe38541478d8f0c3631cc2d188af0d4a0dec35343df89da1a7c00980cb014a02043bc87670eea0f7c291845d09861c0c27881eb0ada07642b9843f01fe29ec6a0452384fe3852290c2870506362a275cd2f1c360a1c6ef43df8026032c222808109da171425b80a50ede07ac0f0852109d6380c7068d2f0af20f7c341804b1c36377c70a828f01460da46c782130c3631cc452834b100236b40c0811911ba0ba415182351ad913ae27585231c2913ae04085c51a76023c21f83f509d63502291c0810b8a1de43b781eb0ece07640f08e1b051e0f5415b83690af60fd4291884b0f9e10fc05680ef1bd915f62288b3a8a4702042e284b707ea212c42387cf115e02b429180ef0d0610fc727457b811e02346cb4523815a02bc291857b071a2f1c1638b5e8af7148c35483850c962f22291c37917ad148600987670ef213c621f867e89db004c06584f109da133c72444f1850e133c6ab8e1b1bed13b62768445099e387a276c08f0102171c267843f1cbe0fd4275c0ef2501139e04c8d34891f179402c822a88c3211c441850888bb1b7c3708d49082305b469241cb8c4a09ea0a0c5e50bc6039e68c91d51a69032e0098d05019610fc68484511a120294040877903d61d9c0ec85731929032e00980cb0026340404085c70ae615c48ea8cf1087e02646848c6301da38ba065c44519fd004e05280810ae207640f085730bfe004c6878d05037e34542e280cb19fe00f41fa884b0f8613740738d0123aa02646788c63021b016403d40e79a2a343c67f85c5007a0fd4420884d011e02940ec81e1037e13fc073841b0c32185c2d0841707be15c42b7845b0282301c2e2803d07ea21041fc810d0f55050624684da821b05040e585c5007a0fd442188b3108e224462685710ac615bc68583e922b633d408684110d7a464a208c4ef10fa21e43e988a9034a15fc2a040e78396171401e83f5108e22bc42587cf10821eb404783df189a15c42b1856f0a3e148c68583e922b633d410a868501ce1b6436d87ed0c2e1044455887b08ba13b4277805d07fd11762b685710ae6309c29c8ada839715c42b985e50bc633c48ea8d0081cf1a142b681d90d4a1cb439a85370a7633e457980af04fe4be41db40cb9a2a02043b3856d0eea032c68687030dbe039c074cad70a72306a073c56f1829032e2568d0b0a3e10ec05281eb03b215bc68480551a0202640e58c6280ab15bc2b9845117f9004e2ff8be70026032c26387670eea1c0c02a40cb97ce17fc00980cb0976020426380e70dbe398428f80a503d607642b7857317fa03a47158099191a10ec72881cb81f603b453540e988a210ec72840e78ada15bc7378e690a3e30442b8856f0a02301a065c0811c92032c02a86e10dbe37240b68e3c81971d9c3ba933080ab15b42b78c15183614e409c8ad680272f9c2ff808109ce12c427883db0b8e00f400980551c76392434183f51082032c3f682131a7630ec6cb40cb8ae215cc2f285e31ae647547114055807a02042e383db096215c42b980cb00aa236442587c3225e38a48ea93171aed032e01e8c7900af215c1fa405589622b02009cbe70bfe139c27880810962166c0098e3b1cd2023c30b8619158212c40758055007a171c1fa884b0f9e03a442188b318ae158c05581a323260fc436c86db00ae43fa02ac5c700aa039a009c59f17ce17fc27384f1007a02042e3856307ea2104425886f0f9e15ec62a8e490fde32140098497001e0034085810f019619540e580e908ba039e07383f088bb219c22e40e9807a069407480aa83970294236844c819715bc2b98bfc802700f42e383f510821eb42b885730026337c71191d5262e35ca009c71718aa00f42e383f51082212c2d083db09fe158c0658461091e004c066808d039511862b685711811004e2b88573091e177c0098e2300b247546b941cb814a1872065c6550a421c5c01e85c707ea211c457884b0f9e210443787ad0b3e14dc35286d90db6229c455889710ca032c230857d09d6) (ReplayFast.packedGroup 6 0x1a0c2198d7310961f7442681030ef207ac225843f195235d4691808f08a2359c20c86150c36356c1498457057209da22bc85706920d646998d5e8803015406681250a6a136c14b80551ada17f43d785c707ea212c3e7884110de21340668d7710ae100422b8d730a3e125c2cf841508a2110c6ba4457819a35dc02a85fd1ada1ebc2e383f510822134437884b0f9e10dc200c8570ade15cc65481a90ba603a46b98c330c46356c2138d7b002e09fc87d8d1881d3147c6a18c7880ab10ec0668d7700ba35e425f8d7d052e35d402a842f1ae5033602e8d79095a35b42e384ad1ada15c42b783e922b6357c42b84af178a360a02ec2970bfa01746b680e90ae215cc003859d195212ec2188d771ae613845fd8451087a35d202ec5fd096617f43d785c7052e31441ee81410ada15c42b1857307ea210442588470f5a21bc3ee88af11061f946be885708b235dc27084950926271c5fd8c0908021a1c38a80cd00ba049c28486e5030e07d40e787b71156225c22b858488b315c42b783e922b612d422c48578ae215bc08481071aee39646af47e58bfa1ebc14b85c707ea212c3ee88410f5a05042b685710ade1f946038c09080214e400681268fcb14d42fe87af052e171c1fa884b0fba04941f584ff0ae215bc2708d7707d2456c6af84dd020e1f9442b81ab1ace296468c4857820e049a3f2cca90faf06a409347af807e12ce2768d1888b3357c6b08d8281d313fc09287670ada15c40ec81e10eea15bc2fe84b31afa11646b98431195206fc0d48acf15a62b44280853701d22b6435a870289670a5c27f87670ae21dd42fe84cb0e061ebc60684b309c235da22cc29718a204942b881d903c235f422c8d830fae12e465481bf1aee06a42708ace88b313fc3b387750bfa1a7c36f870308b11f5e2188d730ae215bc2238d7d09721a6c6bb47af9b061b7c6bc46db84ce4c2234dc4e10a3e301a2e1cc8f0a4b00dc89742978d36171461485c70a4a170c2fe80e709da215c3f285710ae6132c5ea804f006e0a5c3eb93510f7a1b6c075807e8d371ebc43e8d51095a219425f83e310ce30a450988570fca17f407384ed006e049459d804f0bb61a6c6b78d7d052e2b8c3ea8d7310de2d7243ec5fd01ce13b442b812510f7079c0ec933490cf039c3d7804f0bb6215c3f285fd09da00dc0a085710ae613142658d5110ce475471682970fae22cc11d86030dce1c5a433c8570fca17f407384ed0f5e132c02785db006e35f414b87d70f7a35bc42b87e50bfa039c27680370ae215cc5c4807a852f1a6c09381ab035243ec43d82970db51ebe42b87e50bfa039c27680370ae215cc29283db11b2212c3ee887d23aa1ebc43288670bb212d45df48678f5e21942b9857110fa475429283db10ae1f9446c8847115e17f407384ed18522f1c5eb8d7c8f5f14942fe80e709da1a6c3d7886716462f146144b2390fa14941ed88570fca236442587dd0bfa039c276869b006e049c5918be6977f2efc6be47af8a4a0f6c42b87e511b2212c3ee85fd01ce13b434d80370f5e1a440938be790ae1f9407385fd09da14941ed88d910961f742b9857110fa47542ec8843116600dc5df8d7d17ce21ec0d3844b0db52f9e07381410ea22fac8ba47af891a17f407384ed024a30a426d887d0a4a0f6c42b87e511b2212c3ee85fd01ce13b434d803707e6049c1818305033e1c5c43d85d705321d4c1db90fb066a006461c87ae90fb14942fe80e709da1a6c6b7887d18520fcc181823b0e2d2f5e2fe80e709da15c42b783e922b612ac4338d611aa12f1e61485250d3604942b8856f0a6a136c1f4915b10ce2f1617e83f290fb14941ed88570fca236442587dd0bfa039c27680370bb221f42608e2d177f1a6c09381ab035221ec8bd86da90fb215c2fe887d01cd2d7e0928b3b847646e2591c5b10f5d039e2b8857301cd2b860928adb83ce07640bc4ac187461d52292c5710ae6149234dc109020e2b04432869b10cd21ee2b8857310f5215e04c88571a692b062b8856f020a04242548864836f06dc9484a138ae215bc341868510ca456c43348a586064e0243ec1e703b213b4092817890cf15c42b988668fdf05b42ce41418fde178c2f285dd028208ec3d78d6e90f7378c8ea8d668fdf17f43f784ed0281219e6d791d51abd1fbe0f381d90fde04940bd48658ae215cc6bb91d51c51215e04c823d1add1fbe3f785e30bca46e404c8d6f047a05023f7c5fd024a13b43f5c16b04b11f962b885731902475463547af8ae215cc20347178ae215cc6e391d51ac51b6e2b885731c491b6687e87ba8d4f1cb4677864c8bff167457285e109da001c040877903d6328c6ab8d450b8a1a0c2ff81410d4e4b8415c8097008e046410e831b21e216f41188030828315c42b981408d4f10dc69d8d1d0c36084c2e28ae51a8a1a0c1f087ed108205a463388d9089234ba32ac21305022f122ffc4371a762b946a283e10ede078414e829506d2347496082130c360c2c18d8d190bca0a8c3f587b9045117862ce84ed000e02043b781e1097a351465184370892112c69d8d2f1a9a171c1f6884110de31046908c930d2243ac2f085ff0caa0a7496846558ede07640f092e106d21d3c0db917122860eda30ec09704f117fe875831b0ef207ac15c45e18b3a43ac3488c93000e13b465187790ede07843ba85e106d2)))) (q (q (q (ReplayFast.packedGroup 6 0xbf47cd4df9917237e2968cec905063dfa95fc06508c94ade16082cd146d446e88d86d8a517151c2c54b05960a4a2c0448a60a5430a1c76a528ba5162cca949c53d071a39aa947c5510b154a2e947928b14c14a3e465928b81122c128f7c1db06512c963c991ef11152c165928b0514c12f5e3c78586960b2c142eb85cb04a60ac47464b2596662c945eb82cf14412f5e5928bd7143d44f628b85530b1d2c965928485164a11b43b68b21166244f454d81fb0c8a110c215843f166e3884298838d1aea2cba93ec3851cc92c9658285d70b96094c15891e0960b49f457fca2d15fe28945828b24a4fb16942d3866b01b23a3674691e0a4f7110c8f0526180b6396c64152498f1e19cc2c35241823e07b291cc3851cd547ee2f38402a3ab0a8c0c04d4f81e2288236cc5e71a9d123e36c848ea37f07cc8d4c38d118946862ae91f6a2db083424280fe88bb159422e8d728e6f236c39b47e18f0a1f825d3c40b01be0aca5cfcb9f149211c45d3515b949a0cbc51f515385960b345314c9981ae480a51acb79057e2a42516ca3505960b341608a2c85ab2f1c64c82d49e230a8c788514f9fae3c6c17e8f9894c3298416582cd14b506ce04a81b2a28b451416582c116c545165b882bd17c144260cd836a9cf3036c73c47f18bca123c3f886009d2b1d949044d479a8e3a52376c3cd03761bb26d0c6a11b42161a5aac1dd22120aca279ca49057e2d52036c06d09e61032643c2c91491298653782c917c128d66438a61057a28d28a1c2db195144f60ff80bb1c5544b63c086a10dd544ae0778ed4836706cc061511b8ff221548984e6583f63992465cbd714410c5e5eb80891441072646588d5103220f418b81c9079944261af809d244d43461af827a9d0715443d34e79812e0aca738c39d05dd38ae7158e6f83c603e2736c0d723c139ae8e7913d111539963c992491115396e8d380789c8b2c841628b009c87016c1f84e31859e289a57fcaff058e0b1450f4aff95fe0b3c50c4aeb95d6161a717c22f1ab938ae2d385a50ef6388407c8b8901ae19aa712c065234122ee8df8586913b035c1594673913a22ec3394b0585862c12594c6a10666419258fc2ad0cd52c6e58d838706de2c7a58dcb1b06f62ca2711c2a31c3138860e881dd01f1386601c8059091e1b6403c4e0f9a1e383601c884b0f8601fa6ffc065081537ce2f28ded8c0222c445b90fd109244241fa42df8d0a041c16f4dd79aa60fd26ddc169038936e60fa8d7496af343c02c88411096210c87e87c311662d5a6d8c01f04f1368e15682769b3b171c93e45158a2a4c126c6d325251d36168c793209aff15a496c4d798a024bd2474c5bd11d132462e28c908af302342bc4d758a6e4bb26b9c1f525f935be0e990d08fc30dec3f04c398bd230e25e2c11f17892d7e0fa8b5e91b314e446c4d6d8b8e47a2386c3c30e192b7e2f28ade9ad300f41fa40cf877e033a6b0c0df2601357e1cf9238827b157409e4be78f4a45020a8c15117cd35760a48d8c9ab70e049864d51874249826a5c1f52481350e2a791fa8303084c0c0488b8f26222a591c47b164534ce14a92e09a5704942764d2380aa35fa688c1d103ba03fa4d8cd111a4626c41b9893e9a470dd41c689289a23267c4e183811259343e2e388be9a1b17241fa4d05884603742324cf98da64afa679c5e90bd61df2678c201260531ce2a68c7299531afc18a4c95849e174412b4c8d812e024c15b4c738932314a62bc44901f931566088a6b08e22ff2629c1910a5d31462d985ab0c2531360ed81d3037d1296010814f0949310e31384269873187c2e585c0980717c42054be7846a0c9a5ebc2cd059e2c825e3c5e504552f160f081df177f49541774b898ae603640f6471b84320f942fc871a96bf14e42c147e58a021f925aec67f04a6196c11c4b3b874e4592330c6610b812c8e2a3841f254216440e881d50a621db43fd445f818e11cc328845e8f4f083c3d3858e95c7025c13d4acf8f2a1c0a509c7a11b71271e10083d291b3061c432487d83ea06ba433c1f908e24c1a432c1f50361215e0f581d915551f963c592ea8faf39246198da48f5f15b42b78c1115a214f460b475b85fa348222bc5fd08ae17822efc4e12675115e2ef8457024a01540f381d9048205ea38ac5290eb61eda372c33702f512a62b8856f0d1e12a22efc12508ae2b6a22cc5711721115e262845708b234ba2e1c6910d7111662fe84ed00aa08f45af44578bfa170c3728c670e2a170c22c84570b8e00fc08483f510961f742ef471582d61672372c039052e1a1e2e393708b87116422b82970b8e01542fe84ed047a00fc08483f510961f743e1912f18be13043eb85c28bbf049c2608543994606a46a6445988ae0a5c2e384af00aa17f466a800700760fd442587c31a8a08f48978c8a88af0a5c257845708b200fc2e383f5108622cc63284b38886393a22cc5fd0bbd115e2fe85e126a200fc2e383f5108622cc423889110961f74420886f0282180c30086d70cda10dc2e9845708b2033434886b90e5a1d3469d8d4d0802147c2a144598ba645c43a7829d0b6e193222bc437021204b469d844b1a9a100428f8d6922e110066a681ab1a51033669082f91a5101562fe80550965017600b90fa80ab0a5c02a8d6d0bfa1ebc2e383f5108210046be80cd1aee01746bc84c11b06) (ReplayFast.packedGroup 6 0x22a25b6c51102f52d9e52982c316f52d6683786df20e12a2e83690cb0dc2432251cc1fb0b0d17a62f48643010917a62f4876524122fca517ca3914c917a62f48765241228ba323c6470b81295652a82cf15152bae12c8251010608e2564c77b0ef24e2c8f1823894c71e2c35e850115d529565ac8bb0947728ec8ad8a629477295419983311475295652a8b98954b2b241638aa494a72fe41638b6c8ddb1afc19886ec949b017c8fd4a2b949a28ac5294b59858e2d625b2cb65070e0e345044b65942e0e145254b5b92ca0b0c4db4b51922e0b144804a8b85862d6a515c2c5145529265248a289507360416782c716a1292652482c5147d28e651c82c51525297633a8e2a94632a0c52e8a3094672a2c5194a8395060b1c1618bec95172ddc1678b6695072d941678b74946728cc5454a5d94ba0b145414dc1945e2fce6e0939e96ef2fcc1618b76945f29bc52d82c5145d2de677490d317ee0b0c5bc50d3a1a646ba774cee915212d9e1638b66946728cc1628a5e9dd3434c5314ee19dc20a8c774539f96e20b0c5f0539d8386130c0de4bf58f022fd22f4c0890bd14e6e1bc8bc0a4f314f493c52418ef61de408e9240a73309b405147918f220f329cbc247047a0c9a9cac78d07994e4e34882eca723036423246ed8f1a1bb29c7c0d500e14e2e0359302893b127427c4b9397362e5429b8b92a6bf18a413e4e6f8b9e4cfa2f8c5f1080d2d760e98e6e91d305444744ac386de0e141c38ac295ef074c9af45e9810a02f40428b5d0c3e17a4102921503c6035406980d902f22bdc33585b525ad2d7633b8b5d053603f29c4c9d3270f273428089c897730ccc5dc53818f1a1e4460f5341817a03f294ec50117b538ae2e5933e8bd3021405e85e896bb08143bd876d0ef21d943b9911d0cee096419d8b5c96530e1c59448dd8ffa19522f4c205010a1dcc90a81e301aa034c06c93591c564cfc9c58217043e2bdc01885e90676484417088dd02ed2bde2d9934095532aa457b45e9a42a035407e9359040a38ac99f938b27123884981825702da06f41958085042e11b427f87652412145c9c3864b0bd22e649c08c1f17c62aa61628aa88bd31d9490485e9271e4a741628b5315530e141c38aa8a71f2f845cb8af7870a0e1c57b538b8ef61db43bc876527154c0e3bd876d0ef21d94981538d86d60ec29c5c25904a60cec9815389853202129c3cb6f17be0b1460c45e981fa11b490a80d901a6035471082050eca48242f4866b0b724b5c6169387244917a62d985e9185a4e1e1958e6525394e164db892f070a25da9c1c69122e94e067328be2812b025404981eca6ff047c1ad82e8a6eb01a42055371889612229adc48501f93a3616d92aa894f129c2974085810a008c3b292091d1a2982981c5f704714a765628b870b062f92746c089253a035c746529d8eca48240429145004517a62f485f304ad2c1631f83ae810b4a74582877b0eda1de43b982050112021488e9374810b121c3b28b050cbe0814044877b0eda1de43b98085223a2d72966c239002a43ea94ec7652412008c94e865f26054a763b2920900460afc15e8a5aa4ef074493b520787d20f8c269402d805e00b490691c2a39f3ee41408f88810b43ec8b9808501f943ce1c78395171939160e9935a97af43cc8c64b6b8b8e0fc251bcbd7146e0b245b54bd7857e0af45314827904e0d42454c7110a76061c9034731803e037c913465983ea06145eb88ef06a113be10d8219043a4b32011c0231c8a18443b98765068e14643854023966a1d94011831784124a52011cb051c8a008c3b986590cb64dc474a83170cea0224102937516622cb459083b90d7a1e2c2b2864f129e253458c91c3066213bc41b889b115218fc44591cf0e622cda011c65b0cba1dcc990814b0a1e4a7427d91c30046102a9bac149067605dc9258258a6e32cc44a7894d0a0217049908b2c862f0c5c9b89306a6e707cc1c283cca60f4c1c5905371a43639167228b32a6df086410b824ea6d707e42388586a4730ccc91c53678b6216dc3355207835e46669039198a6cb065c13c535f83c604029adc1e301fd4d6624380fc8937126c27c535583a20f522c1c7810b05391618b8e951c894d2658286ea8b0707d42c153418b7219aa375c61f0c990c8e10c821d0645160e1c9853d0d421bac2c152979ab60e040c29296a67f17a430946618cca1982990c50f26410c5e18b865f16654cf694e85c0a66b083c97c5151a1ea4542277c8cf09de1a7c975527d846201c2465c32d24f90c5e74a88cb01ae0c5c746415389f213d40a9840aa53b0fa41f284f491430cd494e822f11414cce598846f165525564ac895b0b8121e64a989550b8113be36081430eda1dcc43c881d09dd4cc610d8219113913be27792ab091a0b6434e532189364612986cb63057a4c0a5b1cb63057e296a983cb0105862882982c191037d4bf6350878b25f94c0e5b182c9145d4c060a5850f25a54bf62c086eb9136226446788b90dd61d5c8cc52fb813609e297bc711030e1ce497ad207035d4bce3898352a4f349e48c64b5d820203545ae52ef86b209da976c78b0b0d05560aa8328960b18f458251558f161a848aa4b059d2a2c128aac53d1a960e4c8aa51c99cf2489a58ad1c90b0913ce2798b14a5c308bc128433986721c127c8cf9105063b6a96ccfeb1e3e)) (q (ReplayFast.packedGroup 6 0x3904224940d1c5a2ba422881d903d62ba423680ff19ba15cc5a1c0ef14cd2ba672b843b1c26504c04085c71a9a13b401f83f5108e22bc4209415191e10ac7208b4319ba2ba46cf80911cc52ba66a684ed01020a3457482471ba52d0e21d8e13282602042e38d4d09da00fc1fa8841085639040478b43047a35f25a1c43b1c263534a0984ed007e36dc1ed82110f562d0c02f8e2c9cc710ec7098d4d282613b401f8db7010205042e383db0426186c3d587ed1686398c7168e7500be4e7aa0ace570876384ca0980810b8e3534276803f07ea504c6a684ed17aa212c3e1843b1c2600fc03d4dd39cea374c73193e0a82710ec7098d4d0496323ca08c03907de212c3e18d4d0496323c5ea807aa81f092c647540d8ae215cc203540b88a213845fd5281a50222faa04c42f1c252f562b8857300b2016c5ea4db78212041c6db4e638d0a1a0c6dbcdb715ca398aa03c7790ece10ec33f54058d06125a39bc59b0ffa098a0e6c32f05b61c4c3c086a1039a1cda893c341224d073640c882303994aee29e81f52575500e35b86af0b8150068e1867e880f17b420353fb83324fea94cd2990e714ffe10583ce841b08342c6522f8e7248bc9ca53f9853234b29f9c1e908d14a7e1a283d0a51706ec374454588da4fcc9fc929f251611b49f993f9253e4ffc3b1854525a6074c2c653ff8ad615a45fd929f16464fe29fdc19500614a7e2b5856517fe4fe494f849927f54ff63b2865d267e093438353fb8ad21594604529fa7f2107c23693f90a924a7a918d23107994fe69f693f308da15449e553f7840a432294fc52b0a5a1db494f5219833648629fac54b0e3d4fce28785690aca145c60447238e461c9c2e053f18cba1fea9f7c5c91ad14fb62b3856518214fae99f86130bda11a29f4c5eb0d9617029f3c1a910ba4f964488540a7c71884311852a80af00f402b93da883b15ac2b380910c3610729f0c303192122d644188b48a9f159c2b2854f0ab230429edc56b0ace4f6a9efc5670ad21a0c24853dd90de21fa429c88310a521b603c87c310d94d4e2b5856926a54f6e0478416a7b306a42a044938ace15a40848492a7af213444653d58f46162a9e9c05b07f90b7634482dca7a31e6c1e85103851e4b7a289c04f220501fe289807ea79f1e3c2c24b9d88ea11cc5ce5137842644da592c1fb16494f361e286c90ef94f2632f936480df01bc9e453cb8412163286ad0d504714f262fc840a9f2f2cdc58786a1166913ee36784fa9e333c6417e8f9690d7197c888886b05694f1e92a82eaa78b1a5c349877c90d7036c13d484590d621129e1c4830cfd1a2e346868b0ef94b8e390836a86a74b8c1a94dd18a324c4a6e7cdd11b9e07b2362c5cb0c251b0e36286c30b81191e31b8646a7831e7431d86c30d5a1c129dfc33f11cd4ef61a38250a7771b2471753b98f1e07e423a858687530ea493153af837e029408b407f8d8e13ea03ec07f000201f28b6ccf30c25375631184268f4f483c3d34bf7a5b229223d3cbf70f4e45b46ea5135a65a4eba541d181037d1e9e2ac8bf703ba080c0df8a830f4e375689a8dd51b812a0e5fb8559040612142c6816b01f929265418a488f4f1e9c0b683d68be34a1c15c86690be14ede3cf851b0b1d4ed609b8131078e474c0f6818d245531466288258a26b2fdc2ac9135241e04e48fb87650f3207140ee818f056e0a4c1d753b3a64a00c48e9806305714ec610c82baa4fb020c93e53af97ca0dbc5e853ad829205da12ac2190b6a16b410b825497ef483c06080bb1baa4ea2548ca9105922d22593cb2722a62fda9d5cc87161e2c841c38b36990f321c5c3838b1735321e1c1839117c928fe6438b8b059a28fa643c2cb190d4ea69d48a6116414ea69d48a6114414ea61678a61166525364a6894f00614dd62d89374a74f16942d7864c954b08740a28149154901a620680690ff52d3e58d8b0b169e2c5a61ecae3187a09ea9d2c6210c994e8e1d3923ea74303040e2539f88ae02029c5c2090a361e7c2c953658c2204be3ce867e825304bc0028128987b02740e14af1987a312429d8af0a6c3171c6b44b1f806e331a314c629163d2dde3c58b7689371b2c24d513d841244f26d1c6291b45129636584a49a1b00e468653218d964c8296dc3a325b520c62b38830a67b14fc4478844a66721a43e351378c3644dc0c046738f1e19cc2c24b1f8be62c7a97ad333166546965ae91a4a3f72d740bc51e381224d828d7d0f5238d456e08485c907e53fe62e48ff8a1a71a0c35450c995ee49dc0808b8926e9383670688bea0df00fc86d4e2b9c562b14590837d17813ba660f8331176d38ae715838906e62c72715ca9b06e22afa376c1f30dd936860c3853910f932a65ef8ca917c10c4e35f83129b030f2c4db4ca988de2f625fcd1c526ca46b25fac267031e0e7c1b4469da5ea1cea08dc11b0d3923be6a588ef06ad2fce0ba858e96cf174c2e14aa9a642143c99e48bb8f1636823f2c78b0a0222ec3f24aa585da16f487a482b83b6078c05190f49043294c554839315491d7e1dd86bf065e0b6c3af88211056073665481cd06a9294e5b382cf14a52fb62388bd897af06ec8964bb18436085c14f4a6594ca0e4c51f4825904a356a5bdc05f045929565eb8356945729545154acb86f20dec56549bd922625ac16189bc96ef1e345fa4b758726) (ReplayFast.packedGroup 6 0x6c4487897d247a2414a1881cd018e278c4d18a13094225e41bd89e0839b50c44be923d120a14d40e684a18a6a16f40178a1305de0c944c7899b133a25bc4c487810d421c4c1c0873911c6227c2a485511326219c4ca4325840e0cdc0a4942706490736a1884a1247a0f9c1f481cd0306061c0c289a70a661d8490444a187ca0fa42b285690ad6276c4eb85112869073691e81f128621f4c45188d51426128409f8143103e327c509897b070220a40e689791b6e25fa414c9f91b6e278240fc3e507d226cc4b989af134a0cbc35f912d09fe13da250c5bd0b561ae446a83bd0f6e073c3ef881f105212844d98973135e0e4c19786bf225a06bc27f8125237912862508987140a0cbc8a144a191ca356c16d8b990f0212823e9c3bd247a07c4a1887d3027e050c4d6497b9426050c09f916906da277c4bd89a5039a27aa4efc3e507d2144427b49ad993e277c1f283e9241e48244d689e6993f0f941f489ed135a48224efc3e507d2486c90489df0ec613f44bd87e1134926b63b184fc93530f9c1f489a12432272a487d43b136d23d64ca8c9f13cd06c60d889048e3f23d4886890e836326dc38f81b0933326644fc878f13fd26663c4878b13ed260e10083cf04022f9c2d585b9074a193238fc71f22ce25f62d585b92436193238fc3a51ce906c64db898300560074061943d241e48f40529431287e06c438f897d274626ca4becd4b1132452c4d48d7311b226b238fd431287e22840c291630e3e0de44be853911b245843ef8823258a190c4cc497d87ce0fa49d189f3241221963b0852a8e3f219429c89870e3e25f2432c86513530db473a4865830a07c4432914b113216143bf9208836322840f8923d014a26a44ca93a313f650dc0d887df1046356c16d897ea87f190c4ef89f708e6276a4efc47108ea277aa1ec02b003a260c061923d1142249c495943d142624f2a1ed3a312820dec492533587ce0fa4959852b03ba1db415b4a558ec20f52501c38114a91c7e1f383e90e3d26b64d381832565260e4c1921b0b5616e4a1e4983a87e22841f183e7247a192c226864308da266449d89ad1406260c1bd87e113fe4cd44fb5163a2c6352aa1fd4310cda0f8c1f3844d241e122aa1ec64d28771e6c90453558f360e749aa91aca86f48f4a1b5439a87214ec29e89eea87324dc29b8934a86f2284a1b8937124a24ac493853706f624d449e92b303a24be2a1bc53b0a7a27bc4d4899512fe4acc1bd81d125f227e2a1ac14b09ed14561048514a8671ad490353f587ce0fa49fa54318cd20f941f380e308d54bae1f283e70cba11aa964c65d08c5487e3d1921ea21b06449594f5381c644325afcf4f1eae147c7a948cf830a07d43c5850116be226c44b8899119e208c8a58189035e0bd417e92eaa4eb0cfc93a52a1a5423eea6acc1fd25912ae61c68ab895872ae45618d58a85f0cdc8a0530583fa4c12a16d287255a38121a9c71306a51d1e3a38f2705f63c4a3a3c2f9060a3e823a0c7470e821df29ccc5d32849211642284768da70ccc73545f58bea1b4c9a15201866e47028d4c19727311c2e28791848a37146c3cf82470e153f2e29e81f524013c6678c8fca9bf314f48d4838d1bf220d2a15c61f0c421df2a0bd41707a9504e32f9412a853192431c85c0a4bb0aac92e81caa25744ac7f254278ec64502a12d18f0b82189415b53138d924c4aa11c61f0c4a20e252ac7850a7a29529bdc5a726f51b1e0ea8765056d1276363849ca8431dcc3b2870a8d671ab435985c0a83f0e948ca515383aa0ada718c4750fc1108621087fa964f07f49da817a95232c9c54891531c6150763b682b4a3ab4754815541b8f3a50029e7c625279d506614992dea19f16dc867541783aa0ae2892d125200537ce2e38df2a82b171c2f28dd6a8271e5c33f5411851a1872a07c28714f150263b187730cfd4f3e0e5827701360ae29dfc44b03814ec607792ed807a023405687c50f9e1ff44258263253f165c1fa527f81ae0ae2935c0d90cba12043fd525983ea14e42c2518d8c4a0a54571517983f24bb2874c51727950556369815487bf0f7c68750e5840e4eb2867c26b11bd154e2a987990b1d044e08987e882531f6c0945093845e0ae27fcc6c9277d39d61a093188e7b0e4c350873c836306141c081b09cc71e8494f4e5783ea14e49e7926b0a5139068bc86b895970a642894abd83562ae655c8ac315962af2291c08f0a45316e1e183c118b538b61d383d49c2715c492c4aab83fe02ec5554c3d8fc22e62250c38123190d460c28350832b0654250852c8eaf43a487281fd259230f21aac75706a9374e3d283d09b6f11c46a54d9fa6a203f21bdc37b03990b7608882dc9afb182c30785c09a9b49fc0554cdd9baa11322dac5b50b5a184a647c5c71ff12f562e385c9219d2dc6842909308a24232574c21b27610c2619983870d420c22543c6c911cd29e601d81a7015d0ca60a483c50efa0ca41b08bc4922b2ba466e80810ce21de43b3846d0cfe353448a8c8f03d608f46be82b914f234cc6cf82a316e129e65748cdd0ef21d9c236867f03d615b40ec8573123303fc99349159a9a3374276803717aa01cc6db808115d211b43bc81eb0ece07642b785730cfe040433880f114f2245448c8079150e1eec3e187ab1096104c68794091c8133766a6940f19ba50447094cdd885e))) (q (q (ReplayFast.packedGroup 6 0x40dc81d86a308c235a2487c90f237a1d444f6869f23a2264449981f5142626dc1968df892630f941f48f9d09c23e62487c55113cd221e2a889368e2b221c2b484e109d21c5232ac3e507d250d2048c34307c6024432a824b048e42e4834890f21761c24370895b17320c0414c907c921f024400e934d07c619540488343048e41a42de907d12fa0f2c49d46558caa0f9c487908d01220d0c2de85ab0b7216cc00e824b048e43148358299269a431c38486e112a9243e32a8091068616f41f3836d121e431c123906b1262260c49dc9b727a245d2487c93b007a17241fa865507d20f9c861868301220d0c42388af048e41ac1808c910496431232ac655134e02441a1893b0b5600741f290fb0496091c11e8299051e243c6b4884110861ff445989a90302262489249a9a05a40bc80d8df12061243e1ec83e507d2428c84d90852142402c81186830bc60a8c89b4655934e02441a1893b007a16ac00e83e5269a43ec11e828f0caa421480590230546243c1fa46558caa0d0c048801d048e4d344d3893b007a35a442587cf0a464c6426789b7079641ca32ac0910b56007487d828f068608f49a689a7127600f44d48d69011e0294420884b0ffa1f3c0578a791e5a195479a49a9811e00f41ec83e507d2426c8428f55201647a4084821123d9269e04883430b7a00742e3824b048e2f5483a934d2142260c1e589b727a24b3a4d1c18f06c525f61f1897c927702444d385ab003a43ec1a1823d048e25dc4d193ff017a26dc49d8ef2934f02441a1823d048e253c482897713464c644f089a6934725dc1a1823d048e16ac8bd828b1de63b8449d89a2934f417c98c893b136d26261b6898892fb260c83e495f86e625ca4a8c7a122bd1ed655c8ac28b07284c4db43a5827213520b1c33f05d9024601585b907ce0fa47ee8fed01223e342c18fbb02c6251413c827b036248641c3838512a2257c490851f0ac23fca0b1c58302c63eec1f28fd307d23fb41f38fdd07c63f243da8ed5074a25f47d6898987964c644db43a58f8a1f3c426884b07ea165c047841918f20e924bec3e71fba023c1a18a7902d23c8a3dac091052a3e320b1cfbb07c63f241a1803f1e4605a40b18fad079e36022c1c0911f1a0a4c4a7409187ce3f742de802f0122186c2c1880304c645f41a482ef05420d0c01285b305463df411c832501122d6c482458387ce3f7430d809107ca3f4c1f48fed0f6a106c20c851f074b11447f9843f1fc90d0e1f483e3074a42d41f390ab06864fd44e5851f0ab642da1a1c9770686274c1d285bd0b560f8c4ea86b90d4242ea1a1c3e907c60e9485a83e7215616f401789770b0641a41a1833d136e0bb44c6904705b626a428f90b70ab615742a889d5125e4a4c4e6458387c60e942c1801d0656260c12c8709269a41f22c1c3e3074a3f241f183a50b560074124906913064d2c83e43a592fa06c44b289b7005e0094015801d074a253415f82c1120a274431f92ff04164c7424389d513a62f9c4e680fd065625dc2c180bb125d0e964be81b112ca26dc4c48399074a0e9c4bb89a1125e27544d38905058e486c4e849a7817a03f423684850fc227324c4c9a712fb26241e4897d13be253c7dd89e113120f944be89df1fa6253c48280bd1359277e1f283e705920b2c15e890513a22594935848701ae27145b88aab071224ba4bec9df135226247498b7b12fa3fca4efc9df125e26245a68535221a272c5bdc3e707d23f7428f8fec969b277c49789890aba3fca4efc19f069226241f38b4d120a314413f8b7b1fba023c4ef4c51879200bc012802b003a25341d982cb0c7e27425bdc0bd1da92d3616482cf129e190c4e849a3836225924c4c5ab003a43ec4c789a3131239d44f0c977136e2d6c9c2838706de27546a889a09313268c4c785ab003a43ec4bb8905131202e49c2892f22ca0e4c4ea4989931e16ac00e90fb04fe26244d6c3e507d224145ae84f7139203f41f3847f138a0fe44d68e8113be023c75749df807a02b43e78e76935b241407e848713a211fc4e28651090a273423683f10b8e49240fd89a79cea26da4d1c98f0b56007487d827f13120f9c752908d0072016c4d1890500f21efc3e489a719d63bfa4d3c5ab003a02f487d49a3931e3a9407593511dfd263e2d5801d269526261f28ead00720fa485f83e7217a16ac00e90fb04fe0a3c9a8902d1e12186c0759369120a1f1407e843f109a31e4860498386da0f2c4db87a107a125f61f28fd307ce3f7421f844b1fca3b5422880ed12f727149c889048f3f1e7c910493b865a0ccc4c68ff913a524c683583cb211924ae2f38b7a921f2d3436c48d586620cb45cc48a39052271238fc5350a7a14dc38f486788fa20a2294c4e30a5120a61f283e72591207e23f9390852302f414f41b183620a444db47d3925625041bd892685231f4c06b92091cea48543b2829110711f4e10585ab003a43ec97c921b068202246284533866e0c941ac83ce839b021441c41b1936e06c40e685330aba0d04482921b127650c44988473124a14d43e989410ea64f423e9c3d7126e0fa4103914125f20f3c3b1893d06da0cbc97e84ff0a0246144994533839a26dc48285330fa60d044c147d38b7a00bc4938207066e2f9c3e9923d05de0c923e9c93b059a2482299c79b22ce249c103942e8943080497c41cd936e) (ReplayFast.packedGroup 6 0x1cec47191eb019e259220dc5511399058e2a889d102c627321ecc36d06130e3418441638aa2044c06482d908361e3c2b484df271247442ad855d0a9226344ea892f13960ef43608d4b03ea1c4444b816307b2229a20dc3e507ce11b4237847512f50fe68b5889687b3194c327875d0eb215a429a84ff07ca0f9c0c38e5709ca1edc062846b0ab6278c4b385270361068616782c7036226dc509896c82c71e3c23786511156227c92c40c98372272406481630aba156c4a041638192058c1ec83f90aba24dc0d0850112790fe61a2869d007a0994047855d126e140449e83ef1cc6212c4db87cf015e0b2405543d98ab224ba0d0ce63136e0e1c49240c98aa2032408981630a021b5c1f283e90ab627ec0d081af099e25fc350909d09c2421a0d7c4ff0b7a16ac35c91bc834314041c9897e822706e44e440c98aa206e429a84ff07ce0fa4064811313ce27940fa92190a9626944f687131ab61e141c092971046049446d91bd0d3e1ce2089c0c902c6118408983e90342138476941a187ca3b3a089c1af02260f9c1f481a109c23f6a0d0c3e507ce3f32089c1a707ca044c27081a1099e3c6a0d0c4e107c60f947e1808f07ca00f41f78841108e2134457841b0b2e167c7eb90db07261a92089c3e507d2125c2678fd1011e069c0d081f507d213a4089839307b200f41f78ff11082436c4268ba287b30f8c1f48fc682270f8c1f48fc7011e15a41ec83e9007a0fbc4208847109a22bc20d84170b2e167c2d083f908b61a943d58e670225125e0d383e91e4106be1f283e904ca023c1a2803d07de2104423884d10de22bc20d84170b2e167c30b8619035e420c228843f212106be0fa85690a6a138427184971bc2042408781af1e9a1f7c26788a7210e1e14352434587c60f941f4834488c315244f74345a0f6138483b40c982c60d1406489f913b650c44b58e63136e219c16289f681930d140dc816308c203244eb943112d20f9c294890b24d60b144f44529a8620b0c4b440c982c606e41a28461271203244e2943112c903260fa853509fe0b0c06483850d4625e429480d911f514a635a83e507ce1194975846b08da1dcc3278acf0bfa19cc4e840c98a520314064869d0f2607d40c3853507ca0f9c15e8657162a11b423289c48caf0f8c32b469d87ca0fa477c84e11df9195e01d80ad0f9e212c1f78fb28a5314a41328793077207d40c38567057a0b143f487b72296225c46c8da124b2023c01d80ad266611da294c3e507d21394274908288c326dc7319388868b06e40b185350ab614a41a281b1136e118473189ea88c3476438a874b0d3a031c73181f5030e25b44ff8999140a0efc32b871108c2139472b474b92a24e2238ac46f08e21a749318e6313fd1a76731891a868b0d144e44527871a1e4c0fa8187162a16140928899237a22e434f8802868b1e4c1dc81f5030e159c1f283e90d46099434e87152106139429387b7068a4a9a38ac71508a24a9a351c38d070a261a34ec3e50d3a0992294c3e513f2279c4fd871106120ee40f9838d04ca14a4418869d88b63ed2294c38d0f0e238c39d44618ace073c3f488ab111214a21a2c26507ca0fa4228845308aa420c0e784e311550c2673189b684cb0f941f383e92102138484541b989fe19520b1c4ff0caa13fc2de85ab02c61b5c0dc91bd0ea21ae20dcc163037209944998501110d09964bb84cf02c60c2413283410b7a00bc17683450dc63e4a1a2c5bd005e0bb481e86a3065e2642132c02f024a0db427f85bd07ce0fa489d832505de39c413289ed2432279445481f10112242a184c1b9024a0db429a89b706661e340f983cd106e20ec40b87e30612155440c85010e961a744f9416392ee0db429a83e707d211841958163024a06e41a089b7068a0cfc49e881b10761f8c8e68555135e48644f8481b911646fc9b989f9140a1dfc89e43458b7a43c41a3834490330f9c1f491cd0aaa269490c89e48e970db429a874b227a152c49b89ef0aab07cc0c381ae868b24c44f5416388c20cac27f85bd0b5646f43a886b902c6474440d834506da26dc34e89e513e6264c95588191066222c8df89ef0aaa24d240dc97708c213fc8de869f0ea216f42d586b902c64744195836d068a26dc487883d13da206c955483d8a6a336440188e111ca207441e92ab237e279c2aa8932921f14d44ce8cd9100626544728555107a46fc493481b8a6a206c40c88b91066222c401855113f5200e38887870e711a761f383e9243215341d8416389fe46f42de85ab0ea21ae4017816288c30db427f85bd005e0f9c1f4855d08c20bb4177921904ca27ac98986c90d3a49d41028207121626dc1db82cf0c8627a234ec9e513da1c4449981870a6a0494267870726221dfc4f381f50d3909962de802f05de0d641a4893b099e243c1f183e507ce3c6c7e18fcd1f0a3b3c01f808f0c360a0c132880310920fba487c3e307ce0fa42708fc71e423f6c7c5890f107d24ee2de802f05de0d641a483e91276256c2708ff092b70f947eb493b92760f8c1f283e71f863f347c28ecf0b9235a442087fd050645f249dc3e307ce0fa42708fc71fb63b4c7c585c91ad2243e420884d23c6114421f8fe288c324c423046a387ca0fa482984e1209511862ad84ff12ee15744f5890f099e47444c883e307ca0fa44f68a13136e0cb481e90351dda)) (q (ReplayFast.packedGroup 6 0x13fc29c89090b674b4c486434d877a087410c821b207e40841a690088b570db420d85548b43258c2d089b51d2a4c922d0c963059e16044e7459f8a16086410d88f113b90a1610b821b050a3e222c1c4e912c616044fa9331264a24443b282cf241226ea1a6c34d069e0c3c18890fe8b03086410d88f08abf4b8c1d6455389d2258c285855f0aa624422afc4e912c6142c23a847313b1155e7cd8fa905ea3c7a2aac90111fe0dcc479455388de241a1bac3751291152e2a5891f06e625222a5c371071224a2294c94b13860dfc4cf452792ae26fc1b889aa8a17038c3348ae889d3258c992821b04320acc0ea87652529125e0c88cdc88c3085c10d845b9d960a0c7c0441b81822ec21fcc53b10050d5610e821b073e268a05cc0b917610a4610b821b05210c561aa831487d30d8c0e88a5506c906860cd81a087cf063c1d781c487cb0d9c1b1862d0c390f8e33b867d0d150f6660e8ad30a7630421d2c5f511cd0d0e01f8342868b1dcc3b2870286871ec41fa43299df642540d48f5084cb07d40f981f114bd068610e821b0e560daa064c8fd120223e448e88ff26562422048c01d0d5e1adc6c2402f83fe4e72015c2090aae4eda012c2db0cb1007600e80910192022428c8342803b024436b802f004a00ac00e890504ca068416489d10c862532132c5830121083e242934083931e743088704836321348f141138eda1d52067c6c9064d02464e9809104ca2722048c0cf012200bc012802b003a2414089864b1299044e08982bf12c9044e16481b0819f02440d781130c7e273406789d0822702440d78113139906be3cc913c822702443c5820527ea03242de802f005616e41f185b312ee272c089892f0a7248e40d889b70f362cec4a78279071e453446780a51342156c0d78cdd073a2fe48cf8915090e46ac176831d063619ac194411392ee0f8c1f481390abe136c34f811303f60ccc3f241b9841e38b2048c9d50122274c13286bd1391058e1c38333111502460b18977019209fc0488517139a1e142de85ab0d72274c0e488d3119a227c45c81b908da0d14482936b2772228c4e8434588da1e141f183e507ce4e4405e844d0c8614d42ae873d1b2906e63c280c907c60fa451c85811a9645e44db85350e3e136c1d2813927fe06e41cc87d283930324896832b06660cbc4db898d037316f4017832522de4c620b1c5ab0b7a1ae41f183e9037207241c9839102c624820e4c02b0b7207240d88279136e0db42de802f128a0dfc1ca8973124a063c62383630ec20bb419b89c683930e1c1c5894482c704e40b141b9837226dc1a089b7040e16e42d58be70c9906e62de85ab0d720d1400e90fb005e0f8c1f383e9079206e40e4853509b60e9409c9439076e486417790dd12ed072606483d9057a25ac4b086d312d906e604285bd0b561ae41a281c907b20b240dc43d9819216f42d585b90b6621e44a286d312a9072601585b907c60f9c1f4853509b604e4a1c921904f64cd20dcc0c903722e644bf88fb1cd6035c849833112dd06e606481b91cd60ccc196891b1336035c84941b98f0e03244fc891303720ccc06b927f212644b411281c913290e961f183e909a605b426d434587c60fa428b855109a50c2604491c684cb143c32a41b987ca0fa435e86bf11e906be1f283e7103d061e1c091ca82c7157426d40c989fe19540644113a2ce26da064c11309fe03240b1879f1399044e2ba9389022624bc0c3836d07b2398c4db8385035e261a0c3c0c909fe0f8c1f48187035e134c26a869f024a275429c81f50f0a4bda0d7c0c909fe50ca0c3c1af030e1e4c2c141af819213fc90341878d6a032427f83e307d213544e581870a7a27520c3c1250d3e0f9c1f49219256614ac64981830e1e474443e87df0fc6208c4718739130e26cc961899c82c74e241f484ff01920f8c26985bd0b5608249db85530d71044e06484ff07c60fa41d240c988960322067c3e507ce11b4237939113890326067857503724e1c064411183b605ea064c0c90aba24ba064c1b9019e15d408893890b7a00bc17680c9003a13fc015833d0d922a947fc9397047e05f426787088223058c08881131cc647444db8977065a2632088c1b9019e15d49c481870b56007406490fb02c606bc4ea80c902c616ac00e90fb030e06bc1328393022109964c383d9022106be14791c482230d1c088418782c6044c7318347136e04441c2895e82230f941f4903320b2417428484e102221a249ee849482c7263c0644113819e15d427f86552711033e2a881b92712033c1b685510a9227bc2ae89370ab627ec064853509fe16ac00e90fb12fe0a2c5098347136e1e1c0898125099e1554384914b047e20d45439373065a2652089c347142648940be824b047a508415a89bc819f15442ae89370a9227bc2ad81b913ce032406783450d3a00f408983450a1629fc1f74113868a00f4132808f13f616ac00e86d707de212c3e781af024a43ec4bf827f115207c405640cf8aa2156c4fd855d126e06e418493888193044c20d81630aa215a426f80c905b24e248e8855b0aba15244c689d5125e272c1de81430f0a061c30880ce830f061c0fa846d08fa121c92c89c507f22412067c1130836156c4ea854913961c442ae892f030e154426f938907b207d43c280c905b247444c6814302c61e7429a8829138a) (q (ReplayFast.packedGroup 6 0x3c472d8c648e3f13d467c86cb05d91c563b38765044a07940f690d70292149c64682388c0f1dcc3b28704891317bc10c84888c0b181c2ca86048da700dc03d46c386662f5c997401d803a506a35bc01d164d1ad600e94248d6700749cc46a3803a1aca34fc01d28511a7600e92b48d1300748674673803a35f2335c01d2805191e00e86468cc300743914659803a4fa232bc01d27f5195600e94008ca700749d9464f803a497a320c01d278118ee00e86c28c5b00749da461d803a487230bc01d235d17d600e882a8b83007493245bf803a19822dec01d187116ee00e8d8c8b73007498745b3803a48aa2d5c01d25ad168600e8c2c822b007408a459f803a463a2c8c01d1add160e00e91328b0300749394555803a18ea2a9c01d2385152e00e88de8a8b00744644533803a4572294c01d21ed149e00e90f480630074018450d803a170218ac83710662074411831489df4adc51a44e99f120a0c768449d803a0f1c646915125a9122600e91150c5a500a230c03d1a9a0fd222ec55121d1106e3b6867e84bb07d412e43f9871a0fe21dfc3c90f690ea61d09242871f081c2994379807a0fba1bac0df24f9073e2df81ce86ab143424e4337866e43921a7c5451a0d0d362a28e068643151472a43118a8a366a187c5451a7d0aa62a28cce854f151471b42a58a8a3932148c5451cb90a1600e82a1018a474a12ec78524f1073e36688e883430a0465e4183877a35fa05cc78b1af100a62f98ac88037060c31f801b034202e4014828512ad00a601481a109d2006a0d0c01b0306459c0d041b9818a06e416182c7137d06e65a880c483430d540d080c511ee0b1c4ab4029803600a405d81b908da00a400d81830ac2344498d41b98372073c12e82858036060c0629167058a252a12ec0c50582073e014801b017606e4014821d0436060c8e281cf04ba459429341cf8372006c014821d0436060c8e281cf07520a144a4837912950a1610b82851da109762438028839f031410d8957135609741428ee683730a44014413f81b21fea014c029037204fc1b8836f0c86250a09fc13f037200a4321894b06ee25d20dcc21d0436060c8e288ff03720a9c4cf41b98052494c00d40298036060c8b38028827f060c8b3801a805300a406282a1027e0dbc524413f8052087410d8183238a031416188fe8053006c10e821b030647144cf897506ee106c4a5401b827e060c8eb81b9039e00a400d8355071e247a0dcc21d0436060c8e281cf125204fc3cc834d12460dbc0dc892c839f0d54152821d0436060c8e280290036073c15488f70aaa0e3a154c13f23ae060a152c13f22d20a92153c2c301890a9606282c301ca0d5410e821b030647144cf80290036030c154894a839f45a409fc355027e073c1408582839f031409f82a5043a086c0c191c5042e08644a489530aca073c47b91651296152c3c98553069e0224127833b068e251c4a1875f12b1073e06282c31cea252a09fc183247e0c440c180c5027e254c4dd8641058a27d209fc31108ba0a44188837508ba159410e821b0306471406283bf042e08644a5891f0a9607ec3c981851ff64054153813f039e20ec1e6832b0112093a09fc21d043204fc187894706760c8222ec0c506aa167c4a543758622087410d8183238a25241aac64b03050c4610e821b030647141aa83750622267a1bac21d0436060c8e280c506ea0afc47f435583060d548b28183018a0af4160863f137d0dd68b2818286ab09fc06280290036030c15488f3058e24e431f818285530df423041838052006c1aa827f0a520aa41c781830a6a0dd424485ad0b760d5413f864c86eb0aa40c183751cea1174496853d137511761aa8311857a0312154c52906aa13a41aa8e750343031415e82bf1201060e0c183551cea03140d082bd133d06862948355018a086c12e9025089611820c1c355018a0af42c0821d04360d8c0c780a51cea24b41ba81a1137214ec277898b03a2060c1b287610e1e14a406283bf0432112c22185912082409480689bb06220aa43c2845c8b0314a423083548a530dd41aa827f1cea087410d838b072a14a44d1892c86eb0d540628e75057a270a1aace75043a086c1aa858112ba160c1ba838d06c6063c48f459f858623da2c0c3550b02261420d893f070a160a2c0cbb1018216042c1c2170436031410c8f8105463dd22c0c387071a248a1aac3550b060d1c2c045839cea085c0628219049e36ac2c08611137e022416389008b0339d44ba89c3018a16fc2d682190436270435c86a120220a8c8144553818a087410c821b202a0a8c7fe450b8a8a37aa1aace751296142c73a894b13860d54496839312e90dd61ba894a8a17106c4d844ef843a086410d836506c61dac8f744e9817611821d5c21d043248021c7c0c308c103164b1821904362274062437986de250a1a6c34d06f225241c7892886f30ddc1bc891e869b250c4b8837d124503263b2926680ff052c03f40c592c6142c27480c50b02122a062c9630b06031499885530b3e11c42c08916818b160c4b185a1043a086410d9331264a23c415987730c9e1d943b68917018a07740f184ef06d648243c7890101920b2c47b40c9920207ec47f88fd0aca16ac1a683ab123a23e4064832d164a399429b84ff0b650eae0fd83bd075623e4479832d05b606144658b251afe) (ReplayFast.packedGroup 6 0x21e421d8d408853104c10a80b907b614d41f587e30d0208ec6ab85c907da211c45786a90e6a1a14694421587b608942a1821501720f6c29a86a7047610a426b848d100510a605c8d4907b6089407384bb08511a9e05c85351a5e1374352c2491a5508561ed83eb042a104c11d8d570d0a2b9469082fb1a511a161ed83eb0a6a02e420987e30b5208ec6a48d570b920fb442388af0b6e1a04342888901021a9c36f86a50e5a0a74326468587b60fac29a80b90826137411d8d491aae17241f68843116607ac2b681d90cda1a14040816918ce19ec0808d4101e21fbe2bb8a6c8d0b050468f441390fa0f6a10ac0b907b6089429a854309a502e60ba88890172131c256859d089214d40f5856d03b207842b981bf0f5e10ec31f80fb264e33440d483db0ade2b44217823b103102e61ed8889010221f429a88990b8e02e464b8215024a1a1426d8ae518e1085644487ee817322241ed887d0fde0f6c29a812509b62b9405c823b1a4102e6246808107b6089414b85c707da21043d68cdf268a00e402d83dd065615bc2b98215020e1eac04586850172375472440b9844a0a5c0a0856d0ade104c2288c1101720f7a342c3ed108e22bc42587dd05fa1a1444a86a9033e1cb43d7489987b608ec697488984860f6a43ec2250a87090c9cf43db90fa05d41ed8d1910fa026469a85e70a8635244448d2f113202042e383ed10821eb434d8d45097a33b401f83430dae36721a1c0991a6a171c1f688410f5a1a6c6a284a9020a12f4676868f0a6a0d0c8b884009133093443e488987b621f404c8d350a8612e4214cd4509c215b42b8856f180e302440c85770852350243ec3db0a86079c0ec8899111221f4697488987b6222244cc3db0a86131469788899a32221e98b8c6690fb13440bc483d8c7e1eba34dc4e12261168e312874f052619322a1c5a30a861a6c0f581d9107a110c0b481008f5f15b42b783d90f5e14e429b8ad8907b07ac0ec824d01f11a6e34d83db0ada15cc40dc48b264e350234dc5430b460f6c2b685710ade18fc0b686111a9204e460783d88a87150c2d1853509ba20f434d84db07b61234401881b0c7e15b42b78b92903707ac29a84dd107a05d40ec8101103513ce279856d0ae62e7450d82c1145120f60f5856d03b215cc22181750cf6294234dc3db1a81150e41e83db0a6a07ac2b6857103b215bc2b98449085e10ec2a1869b0fca396426b817501f621f462a8d4090fb15bc2b887e51cb22062401c56f0ae21f9472c8d448d3712ec26388030ae215bc7288e4f0d3638e22a1c43b085e20f42b8856f0a8612ec26388031ca2393c71c84e10a3e2e82401c56d0ae2200c2288e3d1c7615dc2708c08900715b42b7857317fe2ff42bb88028a8710ec2178449107a0f6c29a81d903c215cc0df8ced1a8234ec2a18451159921e62bb8b9490cf503469a483d87b634d4a0685a28d631a0c34286b11a891a9e29a883d1aad168e1ed85351aae168c353883d9a5e328c0038125117a136c358cae51a411a9e35387790ece33ba353cd2301020f6c0f587790572168c2218d33086e35040f5856d03b215cc99386710202026435382a31be634ba353c5731b2e15fc6c945a38892501c0f5856d03b215cc21d89191a810f6e0f581d90492091c0408d231a5613b410886b1107a0f6c02c935101f2168c70f8ce90b8e1a9a2d1c08109da34ac29a84db15ca07840ec81bf0b4606a44338dad01d60bf450448678b8a1a9e07583f087b734ac29a84db15ca02040a084ed0ef21d9c64b8c7d18e217141ed8d6d117a0bf43428841108e317c3f688af0c2a1aa42eb829b0d4d20f60f5856d03b215cca03883d10ce10f4528486783d615b40ec857302024c9c644483d889214d40f5856d03b207842b981bf01f2122c9938cd1035203ac50646b1849213b46958d230102091c0f381d90d6220f443384c502f1219e0ec81eb14b203e42ec85350ade15cc4338c7d18be35b44208843109a21bc459887d095e21e466e8017269921f663e814117d6390243ccc8b021203a42158c8490cf14d40f081d9037e4c5c2b6856f198206a40758a17141e14dc508483d8e9e1ac241dc0eb19811ac60f3824703b2092469581790ece07641ea853503c2092469581c109da348c123876f098a1bf441d883d06ce1ac455e8c77262e377a358c5d9042e1de42b887750ae61ac4325863521f6143400a84090bf520f62ec93830d220bb400c864b21f520ee3ba8d5c9063079c0ec817e9057150c67648299cb2373240fc1690e0d1af60fd85010d7a1b0a40dc56d0ae64c9a40ccd3b0a3e3512208cd49082233b2401ce3d0a3e39823f4c059052d1f96676875b8eb6355a3f1c4dd19c6134a3efc05900b60a5a3e9c5c51aad1ede319863d0a191ed61e087a527891ec606e80e10b551c7e38f814f09ed1e7e2e686fb0b850b0e55a853b174906e6062879f05860b1c0dc8981243625d23cfc8f90373240c0dc921b018a0b0c4da43ab843a086419d91c08373240c3cf80c503720b1c1d589968f3f1e7c00d80c503720b1c15f89fd12ae0e9c1cc8a0106f626aa3cfca1303711e6606091a08f1f07f48fb81390221126624c84f68f1708245f9407183ce07ac038478583be075c9d7475f8a4e05e23aec5cb0c991d660ff80bb0aba1d2e32781be8e7b3f0417e8f948e730384018472380b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416195877503ce08941938105042a1aa402a891502521d4425a8d491a8a33b417a8d210d220bb401082230b9a103c2e18d350dae049a111c10519da04a402a8915042a132c697803f1a9202040a086e71b39085602a8915098204a66ab830319d9041602a89150986352419580b900aa245425b81051a8a355c37181e703b215cc0bf8e251a6a049e34d88530a11041605c842901021b9c02a8915096e0cac3ba81e7044a0c9c0ec8d451a420464176817f0e3216c4697881315be34d445a850881730154267891480e31024640405580e202e40f381d9025234ac0bb8071024e4e7c05c8055025234ac27682c3035208546e2877503ce0894193803b020a1f5487e8099044637f41ef8dac842b02e40f381d904290b0e0938071025234ac05c81e703b2085405c8071024e04a42768d2b00aa14d43b381d903c237146608a5907a607046ef82ff03560f2c556412780e204a42768055010202e43b387750e0a049c6e288a51c3d049e09383db00e21dd405c87670e0a0b0c2248ce8858701c4161412787b6049c038877501721d9c38284ed1a56020429a856d03b207842b780a5035206fc21d83430b8a1b841818aef15e614dc35543438686397a1edc07109da34ac05c853503b207842248cb5037e06a41a1843b1b950d0e2b6857315a61ebc31f8d94824f026403884ed0172230446387ad0fb60f6c1a18dc7024e32d411e843d0862358c6e5857d1b91049e05c85710ade06a401d81270a8604244148da687b7231c3ed88c10f5a01c427685710ade0f6c67481a90076049c2a181091b7a396473443db813238cc11e843d0862360c72f857d1c910d0e038877501721d9c38282c389da2294040412980aa01c404080b91a4a34bc1618d5708921ac4651800703524f841818129118d0b0e05c81e703b2134410ac4c502f5015610a80710102171c02a803f09da319c16183ed23ba1002161c0710b3a0f6c2768081273e13241a18d4880ab01c404085c701720fd44238843115e22cc02a8d2508024e7c1618adf09923522200c0b91a4a01c404087670ada1dd42b787051aae1b843588c15183614dc873405580e202042e383f510961f741f582150a6a34ac276840100aa4e7c26d854315ca08f4638440180e213b469580810b8e0fd442587dd07d602e429a82250952136c57291b90132150c2008da68a8702e4083812b05ea0bf46ec44a981721dd40f3832700e213b404085c707ea212c3ee83eb020a06a40d582230a8612a2111c0711a5614d42b8856f1cb2088c26a44a99b52296465842238bb202e43ba81e7064e085c03887790ae207842b9869105da0bac00c8021044610242fd850d04de4c2428c85c2820b049c0828107021212a49c98db48a8701c427680810b8e0fd442587dd0172041c1f9812705ea0be40d48dbf14b232d2292c2fd23b5100642188b3108243f40a086030dc236f471983df861a24aa161c0b91a4a085463380710102171c1fa88431166212c3ee884121fa050456f86031a921b8404c8d571a6a12bc495832f0d4d085603882c30b3a020405c8215098e0f7c6e28d0f00724c5c4258c6f0e2d0f7e03882c30b3a085426384ed0102050420086e107be34ba200c0710586167410a84c70802020470f8d0f00724c5c4258c6f185108560398214880301cc05c81e703b233ea1edc07101721d9c3ba937d0e0901ee01b807b0a4a1fa2161c1d903ce01cc05c80e9824a05da038c0b903ce07641ed8071098e05dc1ed8071095a03a41258d4481d301c422483db00e2131ca06853503b207840df82c301d210ec1258d3510562b746a042c3885e01c2074c24b1a75032e426886f01d101c61ed840102d6032c0388d2e816b0b0c29e8537156501c6200813302760f6c28c80cb18fa02e46e2940d03d6079c3b381d90eea085c2e8823f24960c9c0388b3d0062450405a883b1475032e20083db02d60f6c20084c91036032c2e48543047e4de463345438b92150c1ed840109621d6c6358d771a3222fc42388af1c36434c39a8d668eb7221c2a183db0802132429a876f0ece15b42b7875b0eaa2e4a3adce1b0801150e3ad840110620c042a18c671c3631da418c3db0802132440dcd57192e08fc98b8d828eb70f6c20080b90eb605ac63a475b87b6100426480b91bb2150e2e488bf10961f0c01c912f0195100629a840109b62b942a1881b103220c4125875a90632064418824b1aad20c65728aa30496348240dc1e7017207640bb440188021f8c2a1803f1033092c67647e38fc600fc01c8c628fc733fc01b8c7c880310042a1c5431a5d10062a1840107b612bc6a28ab119d910062a1840107b61be42e680b91a4a33b417a8d210e9e170a200c0b908021aa66928ced05fe34a2200c53503b207840e08ced08022aba353cd451aca33b2342c1d9049605da065c3db281a34d406584c90a8702e412591b88197503469a8dfd0172371c29a8e330196136c6808ae506062a8c6d740cb8b920f6ca0684b11c52150c06583f5108e22bc70d90d30e6a378a065d40d0072032a2a1c0b91b8e0c0470d8de285bb0c3416e440f8ae215cc207442985ee355a207c5ed081d104e270869b26ba4cea1edc0b903b2079c0bd8139107a076405c81e707b6092c0bf43db842a15b42b980891035085641880b987b608ec10a841308521a9c05c8d490ada) (ReplayFast.packedGroup 6 0x1eac0458141042243f43f687ab178e097c15094191a39014e6a4807b00a601c402a891503ce07640bc84cd019a355c6a28d2f18ce172401c83f51082212c42387ad10de1f0c441869b021503360f381d900f605e402a8915099a01c46ab8d2f18ce039c01c8d0d00b24d8a03dc07b019a33b2082c055088a2452066c169017101ee0298071024a352426c857300a6351402a89150ae2111c21c8d4109ce13845fd8a7510ae2eba038c0490172015448a84b509821d440948071019a1e7c040939f02820be46a28d491a5e00fc2e383f51082212c42187ad0f8622cc34d8d3500f6204c2d2810480f701ec63342f98172015448a84cf0982104a066c0cd00aa245426780b90982079c0ec83d31a41088e2ae83b68427174c2d141298092015448a8751099e02e4066859d0f3e33d2082c5c30dae180a024c0490172041411181751a92084c9cf80531a8a020402a8915099634bc2e38129007e0fd442087ad0d36139a111c1050092015448a822309823522111c213020a21ec09285e08427041402480b9019a015448a8d210ab61e7a093c4cf02f104160248d57020a01246944105809202e406683051a4217fc02482131a5e0c1467680b9024e21043d6810504863462093c0b91a1a0f7a082c049060a0f6c0828573024e389434d8d34824f012408282131a5e0c14676805300aa24542618d4918ce3434423888310961f0c420886f0f5a00e4086810b989e1a0c02a856301ce049c02d8509092a0ff428280770dba042c08780c708e207e4889858484270c142148cec820b01246a2805380aa245424684b5096e200a024c0cd00aa24541118049096a2b946de4049844602e40668055122a01246de824718e20414040939f00a611146d64053828202e435280cd19ea00dc2544049817209243b781e100920da41118055122a0be422284ed0076103c04080531cd2369464b8e1f07c20424109808d0fbe477c687440f848e02e217cc76f03c201241b4822300a64d44674405381721dd434882f88093103c11180b90d4a07640f08049037a041404084ed0282115c123939f00a6317c01b8071198212a62e38b5680e30154265891480a74e7c0f580b903b2091c02480f9042213b461985710ae600ec2548c8b190a0f84084808f281e1f143d5805300be01c2254c4ed034e0a1c075828f140d115e024825b01721f5c6748457048e325a22bc1a70076023c734810907c202e43ef823b1b0608441439376881f088c05c86a500aa24540f381d91bee091c21842f98af635741754049809202e43bc81eb051a43ec2d3823b05725042111c10509da0c1411193511975088e2b7857101721a941118e59020a13b41828def02121a0c1f080810b8a050401d82f91b16084c04684570fce1ecc3ef840e88af015448a861b0866379a17cc10509da0c1417c8ddf08230a3c28942f9817204142768305007602042e291e905f2103e1238c7685f3041404087df26c5088e0668da9060a33d2082c24901730334082876f03ce07843ba8da7017237641118dbf060a349467b84ed047e0c9c9608c3b06d1088e0828d25044604140668da70ef207ac2e882f905160d6487d823f002e0ae413a42f9820a088c2e8917b1b0e0a640828cb5049631d43bc81eb03b208fc6b182b901f20a8c14182c381d62862111c1050ade15c40668da71cb2373405c8dd90d060f8402a8915010205042e28223081e34948bd8cb50586361c109843305323724289861b1b8a1fb44208d6885871d9c0ec828b06b245041d742238bae041469240b983ce076405c8222819b033417c810505f6104416180b919ed104668a8d57082234aa161c12904920b0a1e9c24702f10b0e02a8915099e33b2094c055122a13b42ce8007273e328c2238d2f02d2221a066c2d9020a079c0ec82c3024a0bf41e98dbf019a37dc123812902f1104e1238ada87a70b0c17e810503d6079c0ec81e107a637646928457010204a46e78413047e358a209c10500aa245425a8dcd281a104c6e34457820a0bf46ec8d2508ae12a4021934c895308942fe825687a70b0c09282d900aa24541e9808109521f9426084b5273e35246a2841309ce319c02c86d30f86212c68784cb1a5d12a612382c3024a015448a81e703b210c41e9808105fa325c11d8d830bae45ec67484a91596387a254c0eb00b22daa1e9c24907a510c6260817887a7049416c87e5049a015448a84c115c10b0e08282c307a633dc67682490b390f4e08283d31c3634921e9c10500aa245426783d3082209241ed824900aa245425b8d4502d2319c2148d2f1a1a210443785df10cd10a602a84cd122910466ec82491aad103e02a875312290f4e0828d2b07a63492200c055089624521e9cd2b07b6015448a84cf1a56355c04087d307a60f7e0b48c6687b7041420843d380aa24540a086df0c0622dc4248d0d088a34ba161c1051b7e34a412484ec820b0414161824b06560f4c02a891503ce07641a143d38656079c082868505850d0e261817e85870414276830305860bfc6fb8299065634ac93791b885870cac0f381051a560764111c17b025301542608914824f351427080e6820b015448a81270252130c093812900aa24546ab810501ce12dc6a2832b0ece15c43ba8d490e0e13843718c0c842b01542618914824f015448a84c10656079c0ec80b902f5)) (q (ReplayFast.packedGroup 6 0x114428f844914ba3ac40778a770afa065429691f327c61fe434e819904fa3c4436c459d84963c7a259c24b09663c7a2ccc51f0b2e166463c9101092112ce22280890bbe16741258e25089210bc2fb84b308a22d0c75845f79d7e3d94077845114cd12ce75c8f631ec203bc2bb84e114da12cc53445e1a81615dc2598bfe8bbf092c7128f1a8b3b092c7918449097202241258f1f1e4e3ac42c686e301de29c22c6c61127164c9a2c5c625082515f642a857c8b0b1174993457b97be23545da45739aba1b34319850c84eb09fc9138275089213a22b8c12b05d915be5278471176515b65f68a5a8ac71984298455b807634da2a2c42f1f99150e47691f31cb1065e0cb80308a6704e43ac45259fce06a476845099d923ebc0d48f14884b109429644f3972e2e3c2378b9489e32cd45968501166113b629e853715a1139e0cb81930061132e3708c91118622cc30244b7806a35c2259c58d0b16074c98f44ab886e49aa254c1d5244512761e2814900ed125616782c91752190c58b433d867a4a22246c0dd01a6122a244c20501ae01da22cc73d1e2d115e1388197246e0ada223c20902962db216ec2f705b901ae035806700ed11062e290f8887315dc7de443186be02740e5442d813a01da19cc6c9067110a638983812575104e14992ee881f0ab49af44018b9615149d24007800e1ed21fec00709110f8e00383e287f7001c9e343f3800e12721f7c00724b90f86003942a87bf001c6ac43db800e1d021e9c0070d6d0d0e00386f2861b001c67242f9800e1d5a178c007177d0a5e003916c84bf001c3164095800e025210ac007278907b6003868a83d7001c86a41e7800e4f320f0c007224107660038cf28283001c386412b800e495208ac007022904a60039256824f001c475410b800e1c72082c0070bed03a6003853281cf001c88e40cd800e44e205cc0070dfd0266003910e8103001c885407b800e1df203bc00703d901c60c28713253101560fe8c4d02f5014e7cf830d1ef9003e228805b10da11da002c00f000a02b2024c00704321cfc3a286350bee143201bcedf047a39fa003c07b042a15cc024803700e2001c712807700a600f402a89150866020469a8d4901ce34ec1f784e1011e114442087ad109a0fec2cd84188103012401b80710496001a03dc049006e01c440c800680e3100401b8049193a328c1258d2a806f00dc41f8076806f01ec0408071006d020642188b300a601dc04081410b8e0bc201bc84b0fba01dc01f8125006e015448a8d57096a1a9a03dc0490172092c05c809900f621043d680530092015448a84331a7615f41228d188173210c459809900f601dc2e4805318ca020203dc0770b92210c45980531a6a01c4040814105e101c6125804880a7014c03b83eb0092015448a80711ca205ac26084ab00f5014e0298105017213840668055122a12dc02484ff03ce076463640cd81d2342c27f804900aa24543b38775099e207c01b856d019903a602484ff03ce07640928c6c80a7015448a80530882015448a810b096e167403b80810b8e03a2085c053020a02e427084b280a7041405c84e100aa2454029859d000e12dc66a405380ee041405c84e10216049c04080371aae1b7c029412780aa245425a8d448217020408280b909c201dc0248055122a13b46b6884b10861f74459810b096a4e7c1238adf1b99042e03b84ed007e020427f80370ece1dd4381810b1cd22b946de81070255042e01b9346820b015448a81050132389c2208cc4813302640244105820a012404c8d3501020a5c03b85c7007a0fd442188b315be371c1238048820b012402a89150ae6389421f8e26817300dc22c407780aa24542228049013237f401b8055122a15cc5c780711c1211442198e0280930124195807680a71ac483740498092014c0828d2e80a7012405c805302da33b401b8055122a13042558d5722b63512074c03700aa24548f38e4f096a2b9472f8b7d1b6502e605c80491a9102e605c804918cd039e02a89151a8a12dc67640b980aa24540f3876703b21dd405c80e7024e1c0a05cc1eb03b202e405280f901d600dc52040b9821602e402a891501d207842288129198210b466541e180aa2454278844708823822094c055122a111c21a8e02821700dc2b98b8e81d3014c07386fb0dae012401b80391aae1ac486d40e7806e15b42b88b91019b2e542808b98817350340248d3480a7079c0ec80e900aa24540f581e703b2078467b80530986373a03dc0371a12397c727915b1c110126024807780aa24540f381d9068646e2029c1e703b213fc0bf404980aa24540f381d90d4a10c412484ed0476348c03b80810b8e00fc0a08b570092325c2e3852500a50126084804880ef04149a88c7d03d61de411d82b90492348c01b8055122a1d9c0ec80f9198203ac51482a31b1e10fc1478e090cfe13ca024c5c707e600de01b804903b2078403b82990bae04f487d4077806e012405c8055122a1d4c14c8be880a715c42b78c711cb2322a01bc0b900a605b401b407180aa10fc48a403780e2355c01b80530172015448a84bf02ea1f8c6978c670b92016c1fa884b0f8601dc02a891501e203ac6a08441194500de038880307c2014c0248055122a355c3588d3501ce33b4a0680990212020463387d30fbe00dc03d88411a1e12fc697407b8422) (ReplayFast.packedGroup 6 0x104e243914485bb10ec7d9417182e2125413f82dd0825115633a840282e3022424a827f02e2096416ec24f045b17bc00d92df0c4a172c00f809d04ee143486f872506cd05c624a8d3304fe4c6457f82dd1a4e125411692df0c4a026c04e827708aa021451b840302e23efa270c039001d137e1818fc0892b0b747c082831d9611247d9849501ca4ffc26f8259049e3a3c01c91450cda19ec7dc84ab1f6a10dc0078fb6895712ac03744df81121252266cfb5036210dc7db41b18b8e319422881b1116112ce3d086c4892b4c64986441384b202241eece7526190b7620993ff05020f7468d822d0796006c13f808505ba451433c8211025607b486c8b8685bb0b742094491820a08e2209c4131ba608b41e58b6288f3193c9df4413850e0a041ee8ec5145a0f5c1e783d103aa1d9422184371f121fec99343dd87ba09fc96f809b1a6648521eec27f0c4a4b7c04e809b18d20f7420984558036184412c815f08a7364438485d30c75104e1ee8dd304fe189413b92df013a026c6348d33050e08b41e58085194a100c12c8ed902e31b9c950815f82e2057c03b4403803618242e58679025214321eec6251a660a1c116827f145a0f449e887a10c9a13bc185c5cb0ba63b643708eda85bb022412c422d9f460a041438f7f1a663b22113c64f00ed083608c8030829b018495f412d97de0bac0a680ce820f06e406185270fb1017e50f8a1d0662289a008c05f1441003632b852e800b0034195820d0c7e089c362800507821e6c9e8874303b10016222843b21d2083431f82270d8a17ac52e85cf048a00341958089025a112421d8107049600147129327045a00447f28275a57a13c2116c4e9279e31a4390807b0e8a043c51d82c9059a2e2a113c20d0c6a02240dc800d0656173c31d8dd0841b022408382450b9e089c10686eb0c9a189415a8afe841b001400681070112089c0dc842f089210ec12285cf008a18cc33c86750c221824108845d010615cc106822d004e1a7413a81df03d231a40514275888a112421d824b024a07b410a84d702e2057c00884e925f610b2116c681085e1114224843b0496049402280310a4e128c11681ed0256135c091801103ba064c13a422d83d20f0c6348e35199a392c6cc8e5304ea156a113c5cf24364e9c509861281ff075c0f480fe842318243db420d8af64b742b783310ad90696330852a83470514091412d8292033a083c27f001a0cac00280450876112421786430c72192c12581070112020c008812d097204940dc81a3034a05ec0e881d50422048c10680310526028a108c6910ce62d9a106c29f0372049409190e3006209a452441a58372078c0a481450a4e17d48d482e9052609a48718a48825b0014006832b0892111413f8107049600443c7812c8347449c98c82930be904b621d84491da2111421d8fe7000a003421d810f03522aba008c445089210ec26284ad021e3b442928010821f0c0c7f54011807610ec08780af011e0042087c7cb222e04b40848fe2820f190c21d80890b09033e06783270bd6184a006c24d0019034652584951719017e02f8b2a81571dc4298400d885e003202fc4711661003612580d1088a09140028e251f4a3e9c224845107ba04947b98ec90a12084402f85e70076023c07780ab0f8a1eb442687ab0806105c084810709be14747d58e591f250016002824d04960034068c43b1f510036002824d049600342178fa6801b0014126824b1c4a3e9478a84c7099a12ec7d68faf001a3eaa029c4491d690036228846d0bc1001625984d104960014006842f1fc1003612584b3099a0014006842f1fbd0036712824b000a151412584b309760014006842f1fb5003612584b3098e0014006842f1fb900361258005048a1b8c0068011887610bc7ec400d89c215dc281887f0f5a1a6c2178f78800b112425984bb099a131c122824b1c4a16340028ed51dae3b0c7698ecf09c2147c341859c800b12cc2c684bb099a131c122824b1c4a10ec0028fe71fe63f547f7845101de502c5338e4509ed001618780111fa63ddc6988fcf1fa203bc2bb851f00a61154229800d05420a8c7c2862501a23104a028f9908263ed41808287079606b439a8005072e20b43e540d18c4a21dc4398815111e0b7429f8f990e6a104c7da400d8a3e1b8c698800d10ee21c443987b91102216c4478c790a7e15042cd86190e6606940d18229254a141a006c6830a3e34c46208491280a3e6427284e3021e0034430889318f214fc2a086190e66069487f400d801a1ee43e78227000a0c2c14382831f6a3e141ac92c080a71a0c28f857701de023c20b886110ba21643e78875112221a424894050a7e150423c84e509c60034002810f0e661cbc0d2866f0582034487f4011841a00447bd857d1ef9004628f805f0bce00442cb859918f21384430885d22561ee43e78875045a1b64a02805305420a8c0028f8d0b164a82106cfe31fda1144077857714ce08345ff40118bce017c047851f0d06004430a861b0bbe3f948958f8d08a2105c430885d0f721f3c43a822d0db2501402982a1000a104c95045df8d0613842cec49110e2213c34d458d8976134426684c7049638947eb8ff71fe23fd421d8feb0afb11442f044b38876092c25984ad1e4238941258245096612fc256859d0112163421781b9008a3c9478d8f0f1e3a))) (q (q (ReplayFast.packedGroup 6 0x104c304850c882707b409587471481100676884c7088a3b549ea87ef1dad0ffe007828701ea0be4768845b003609fc1ff42dd800a0914956422b801e0a1c76882f90b96116c31280f5078e09fc2008e7b01e208ac32f867905ba006c2f7850d03da04ac76d8ec705f62902200c00f050e3b4417c845b0c4a03d413f84010cbe091415c8403279d100600d83ff81424ab40d8422b8072003c14380f505420ffc761805904550ffe13f82f908b61894007828701ea006c15582ad0bde098476d85c91c190f5653982cd184109861e3826085f30be400782871db203d4150827f08763b342e383d5255a3b0c0b885e50cda37b21eac27f05f2116c07a82ab055a0f541ff866d001e0a1c76c843b1d9a171c7678cab19050ffe235817087ab0be4037847d07a90be600782871db23b4433880f505f239ec0788a6f0cbe504c9198a730716296a18ec44f108a343a17cc00f050e3b4407a827f05f24ba40d8830b8cbe0c2a17cc00f050e3b4407a827f00ca0be49568c0303620c2ea099233190d0be607a827f08b6003c143942d1db23b44338862505560ab403782410ff63b241e5830b282648cc5f28395158a10cc17c430b801e0a1c76485f908b603d41568625078e006c13f93a927a20f4418e919518421e84185839515ad09862e986b3045a1932007c261001e03d4956827f07fe19ec0b843ff84c203d400792ad08b6189413f8fb90362197c16ed111080621aa130c00f1eea3efc2f280f5255a3b2c22d827f04c2149416e42619d964ab47ba8fbf0bca006c7dc867101de06c4283865f282619fc91991110f463ecc1288a7314b607740ea809b01be29b419585a1088a283421c92928143172c3128508801f116c07a82ad0c4a0f1c00d827f001e172c2f7850d014219ec200864d017210fc074822d1f761d541218fc10f363e8c3718a90814311dc747845b0c4a003c2e5801b0bde143407a82ad078e09fc050806f250e4aa432c872501ce0c749d440a19f723b2c01a80eb08b618942e5801b0bde143407a827f1f6a4ba402d80790f761f0c3d6884d109602842cd85951ad23ecc2178fb708260982050cfb507fe02842094477848a003a050c0a11baa466c219819b227d003e07a8ecb08ee3a3c2b78fb3087600d40758fbf1f7219c421784671f6e003c2ad456f9d1e03ac7078fbe8adb171c0758e0c88ef3b2c07a84771f6610ec7dc80ef085e119c533806f082511de7df845b01ea0ab41558ecb078e09fc23b8fb90ada3ed42f1852508d710ac2354525807a14922b6c03d0b8e189400d842b0bf201bc9438fb70482113c04783f51f462104421884d116610642cd852f0c0619b437093a91f82174c18e44778b8e19c40778d69108622cc4348477089e320c2adc06f1f69151615f82cd1c311496297866d02e1100e0ee84028a3b03c470645098a1219321f7c52707dd14261e382ad0bde12aa27bc6711be5139607a921707a90b9e173850c899b025c8c692d5031e112c26684e1810a0ae2266c04103aa0a1409881c08957184c074c63b01d10f9629383de87bb1e6c042941682e305c424543d59cea298218ec64d0e3614343cd8e12845b1d140f641b1a64e05c68b493a881ef0c742b840f587ba03d413f822d01ea0f7433d80f724c606c4929916908b6473c31f844b02e20a0474580f1141a0e5453941719d1e3ef40788a0d14da14f453940f781ea05c407b8d33089214241f28281261a03941268e8b04860f547b843e581ee029422481171a66142407a83dd0cf605c47c0930d01ca06c47478039048618247ba8059054601e43dd90fd0db24fdc7da422d845a13da1eec0f502e2172c8a284e508b61124284824d08860f7412191cf05023a2c7b880f107ab01641ea43dd82e203d48a2824d1d1e172c2728f8108b61124284844304863ee47ba80f105460c6a1eac03922b10c6e02c8039045701e43dd87c321fa212c1158595117d06c607a824d02e103d613f83dd01ca03dc0528d330892045c28480f50362082c931916508864e9c8e7843721920f541408f8f1d163e1c18d8f8487ab3efc7478fb71f6a0c6e33884e0836303d407b8d3308921424052811707ba03940d882811f1e3a2c2e38039228a19b4129831b090201bc9308f8486370a04745817104fe473c93b87231f0a17e49ab90c9063607fc1f28e2a836303d407b8d33089214241ee80e51f7e3a3c7c085c70072388c8a28f750cda06c4240806f24c23ed20d8c0f51d1e03dc69984490a123efc1ee80e51f02388c7ba91cf0956133207ac0f71a66112428483dd04fe03d407991cf0a3a498c8b283d5274e1d9421b813f1bfe06c41408f8f1f0e3e14338857e8a3b03dc1ee8525228a02ec28e452581ee34cc1ee80f5239e112428481711f7e3e0433882411eea0a8c6f941b19f7e3e047db81b11f69104e7db84511f6903de1ee845b04fe4b7c04d80f701f2082c20980fc8a3b14741c482bd154d1476562863f21e503de13f845b25be027404d8c6902e2149407b851c8a5f171c6eb452584fe116c96f809b2405116e22d8281050e3b1228ec15d00ed14267d982811f050afe02c85e50072171c15f45078b8e354c6b444e584fe189413b92df004e139454e44f78cea4b7c31293cf013a100a272c335010a0f043cd857126a90afe3f88601057e396a271c0590bca318224ad3670b79) (ReplayFast.packedGroup 6 0x7f41c48449088a2a0a1c4c0bf00a10c763d193c28637085426d407d81d601f217cc43d15ed017610a812280330064007827f24de0be402e8389010a0adc0ea91410e920c7202ec5d700ba0c6a1c4c23b010a0ad218ec27f001e175c87d80170636386c37582b5056e08ec254431b85ba0e740e542f984fe4ea400c800f0bae45ec90b42cb8da21b3428642bf854203141e3827106be149c03b41b3808206cc90482070e290a1e315807a84c31bc437b807a836b0a8406282ab04e20f920d8d3cf056900ce312850c803309fc00c82bf14264ea200cc01905420314007827f010a0afc9d481b100662284165832f05f209441eb8233046206d41438625055609847d886a107aa0c2e3a49208836b0f5c15080c5001e09fc0208c8d036a0fcc22180e3264e3ea217cc27f03a50b2e5db82cd149d0afe0448018850f468c993848b09d10a067c782831db108ae15080c5078e1894156813483df048c142401984b209fc00c81d386824ea20d8ca71059a307a0b8c07b06d604ac36a40f7854203141e3815902ca097c03b835f0759028615080c5078e1d2431a8645042a143200cd21704b20d0400c4033972e0b345204019888609fc73693a8802b1d0c3a4807a801f003c00a824904fe175c87d80430066133400c867b1ba603f4986401984fe45149e884b307a10056019800f04fe175c87d80172206010c2668513014211e418e8477057e0e2411d80150cda374c98680e501fa1204230846a802b003c05084cd006609fc2eb90fb002e440c289847908ee010c18e82bf071208ec2478019002a45149e883cf07a24e9432693a703a2074c3b183690b6e0b2a050c033001e09fc2eb90fb002e440c0218e15099a144c14082871d660ffc11d80a107960bfc73a8b86806f2eb41978be28067003c13f85d721f6005c019823f08aa05c2019c27f001e175c87d8043006605c470a8037095246ca01bc27f099a003c2eb90fb002e010c0198257046605c4270865f045e089470a80f70a26006c31281cb0a1a00dc2728dd304ae08bc9e4830b1476116a01bc6811ba619b41e38eb71de200dc1f1843906063c1201bd3c9006e28ea0b8c27f001e00cc042841307b900ce007827f0bae43ec02180331c2a03dc15084cd0a26092411d81710cbe23c488893cf03ba19b400d81ef0cfa10fc215812907de1edc2ee822b03623a842838ea8836303ac18d4171801e08ec956824904fe175c87d804301ee144c17c827f02e206c4804909720f20afc751445591e2444431281cb03ba1152272c67d237604a2270c65f003620e406b80fd1c42072c35a867d025103de27080f71ba618fc64344e181ee003c13f808509c2104e9e8841289c309fc07b800f07bb38542669225275103de13f800f04760f1c2eb90fb00320f7432f88f122224f3c0ee81d524a2321c3cb80f702810f7613f800f0a261334124823b048e0be49d483ff07ba0b72266d351001d12ce9d384b28997075c0f48100891f32dc1418d888807100c24790a50dc64282247c6e10dce428a115cf031d6e08ac77b446b80de11aa23ccef70506407223bcf030506409a235cef90506407a230c0390b8e498222dd0631d3a15b482b44399de23c0c2658f0488270f3c16e91528807419483186df20bd0ffe14082871dba3bac73e82bf1dc903de07b91ac87df3a5c76f900f1e564014806900701d6171c0d4808f08c107be1f783ff03de0c6a200c30b1df50c6e02c831b00f2123c83f43ff9d523a8427b8ea287df3a5c76f900f0ada401215fc54505820afa0f7c30b03dd0e267fd82831dbd0c7674c82831cfd0c2e07780eb1d450b762eb8a9c85970bbc8c54037806e07be0788efa826b03a432640a181420a041438ee281eb08940f2812b063e0f8428640a19de20a0c80c4061844a079403b852903d5003e00780f504fe028417c8061088607ba030ce79026a133403082b283df03d4050800f03de0b2c32f88f122221894201918c859707bc2e5827f01ea028417c92ad03624ea48e783dd153907be12980a1801e110c05040f383ba07540e040a18142018c00780f504fe021464680f3026b010400d80c303fa16cc23c40f3991a010432983c7003609fc07983ef1071028600780f503de172c2f780a10cf20ffc33c80f50cbe0f1c2f7801b0f6e07b410a800f089618fc64685cb08920b2c9298401017e07740ea8067006204a409a42cb801e03d432f8c8d04fe4a4426d40a183de03d400d827f014202148d191cf107206c20f7c00f089207bc33682cb1d1e3ecc7dc8fbf007203c42e387231f6a0c7403742cb81ea0c2c0f74289851243cc562428987160e2456c41ef801e029407a827f010a0b2c7478fb91f7e03c43388a6f01ae20e440891470202096412d8c1917c207bc19582890f26201c1e642cb84fe003c042844901ea10dc233806f059606c47e28e911fd23f3c01c8686859710dc233844b04fe508c05d88391022451c57182dd23e60b2c6548bdf17ba2b1429c8fe68803197c00d91b30d6a46340c7812887ff006c06b86b50cbe47c493b812923190be606b84e0821f043c78f422b807e14ba007c00f0456121c27242dd95aa0e245f0422b81ea3264007c45b01ea006c13f82f9001e19ec05092ad02e1003e17c83ff0cf203d432f800f050e3b441158ecd05ba39ec07885cb08b618941e3801b0802)) (q (ReplayFast.packedGroup 6 0xe3655f8ad906f62aea0b1cc2315ae30f45e7400f8c86003a06bcaaf170e0e345cd404796422cd41998b0e801f121c0b1808926de003c306820523c203f406980d70952011c8b986330b01003e0b1808904b2121c00780fc866b196c30386410e9e006a13ac25124de095a0b1c48702c5082e590827502dd06d60da807a82c7058c11281e506560024105820507b20d1c12082430676478407e83ff2812035c24893570f2e1e8c05d81cd0739082e0b187a50416090411d8243066a48a493b802924650f6611281e500c649dc03541638c7e486c2438347065600241ec824d067603f49b885fd16622cd458c8b3716422c3c5bb86bf0d424a2c0b143d98112367c129402380121e74011425d870209721d9d24105d10e7654d8b3716624a4c590435d86ba0baa011c0230cfd09d654d8385161d09ce59b838d1535088e27f914909e1073627f8274836f157c1db40938c9e024a082c1e5020905be5908e651661057e1ec84ed15b214e460b41358cae14b2055c1df015503fe0ed80a30a5100763ce9409003a174c382409f878601da049c4e7076500ae04f8657084d006660d8bb50dda2b4a007c5d722e5002600480190b96024c0dc800f04fe0734125824d048a05bc9568b55036e182c50980ff056a1dcc3b293490e9e00ac383848b264e05ac7d4810f147d03fe1e3862501fe057c09a41cd801200642e58093037209fc0b781cd24120d043b2879b08d62a7412782b70462036c2d584a8839b00240498a60836f0f1c1ce416f80120064049800f04fe2bfc1e08a130739054e0a981e30ff5041e1038be68013486c004404185964842004c27f001e041c2408019001246cc47881d503c6090c916400984fe003c0b78445086201048fb800882df09fc00c80930372120430485cb0c4a143433c83c70cea003c10087530445041e31f8139076d010613f800f0126006433a816f191a06dc2248107089619e42e581b90c1207340ee81d503c611dc0bb8245008206c447882730ca511de3048611078e19d433c85cb04860cec0d8831b019907361e382010d6905be90d8480800f0f0400381ed09b502e60b580b8820f486c083405d82560172083c0190cea024c0dc800f04fe120464681b708ee041c0b781cc8903024c986447983c6090c15c42af813a4342083c107008205f20afc2af02bd11de63f81e30a4e0ae4043824302f911ae2e8824b047e492c22dc4a9057109ce13983590a1a128c091431b8a1e1b54100c1ed063507360be8243222207540f18c7e822b063c1d740c584022f9a05cc16d049d02de2e581ce81270064007827f01260f0497f921b073902c605b80b10c2d024e044845b022a075c04983470399024e08a921501a6116c06280d5012616cc06c80d70112075c00c800f04fe46941db83ad0e420b0412785ef0b96125405c42c18ba2492a049c11508b600649128249068e024a08ac45b003209fc08a8243010a49fc8a241cd8032003c13f839c822b08140448019001e09fc23582c1049e08940f284770462035c08a81cc88ef116c8a2446b811212a493d4461a29e3c647218d4688b702249ac827f001e02ec004445583da085426c40ff8c4a2a742d1863b0e921c1a049c019001e09fc1ce80ff0876024a1cec5cb0d8a4e9c3a48743052d0e3e156824e8027004c29e853715d90c2e3b987650e0d0b062e8917a857b17b427d40cd878601ec066839c85071c941b54281a0ce1b84859402d8c761c0a00cc455005a006490d930c812709fc6348d1b0506045a016c02d003209fc049808914262bfa0e7c3e10c99031606282c1018a0af44df41b38e564422049c019001e09fc22a8aff061609fc016808724da09fc00c845515fe0d049d3809309de2bac21e82810c4a0e3c13b409384fe006422a8aff001e0c2c13f802d008249b413f93a700321154007802d15fe01041a08449089606e41288063047206cc1928093036e073c01891710242136a22ac089005910f62e9937b0c9910e60f692ce85033e4414086e125a10cde6478f18805b0cdc90d802c8847108c3fd402d803200b4986441b97ca2e1c3508be287132f2c5da8389172900b619b935901760cdc9ac83370c7e0cdc20d80191a66003c13f83b50416121c31e80b1016e49dc1ff923302020dac01680d5043a00c220dc00f066e09fc00441d783ae07a407c43ff8ec2106a19bc3ff28760cdc00c827f08724e9c21e433787fe0cd40078e1b066d10f612c82570bae4b3221cc34107fd0ce63d08338866b0cd412c44138682095a0ffc1ff037d0ffe00c914487e70b2c03d43ef9f623e4c17e8f1487cb037c1f1c5ab02f10f763ca81e681ef071c38f40198032486c07b8019001e09fc58240f7803203dc47882332366077432f82a1018a0f1c1ee879725c604ac2aa43dd803203dc47882332366003c13f83b703aa077415080c50f6e483409e828487ab18841cec7250a1903de00c863f0032486c07b41b59c261b3c28640f781ee09fc93781b486bf1afc19788ba836b03dc00c865f05420314007827f076e0ebc1ac827106be020c04385270b6606d43298251277a048c0ba84a3001e46842ae844922e2137207bc0192436006431f827f001e03dc21883b726a2468207bc019243603da1c4c37b183503de00c863f04b2094c1558231078e003c13f83b7075e0d7c18680f7036a) (ReplayFast.packedGroup 6 0x8cc34f845d0c960a4c14e8299041210ac22a8051066e179a22ac16d005510e6014820f08710f8e104851707c510e601484390886117221cc0291b82192421c8455051e08ec15985172409115600d8209053e014413485170ebd10e621c828f094910e600d8253053e08c413485aa866f10e4149829d085616243a5833688730a4c14e855908660cde1d8920d050a162a162cbe518420b145b940e5949220842c6402f8ce229ba014c02f052a0cdc5ae8e2103ae0a3c10d82530c96484c102835506760d1c04d80d500521ea42d5843901ca05e2204c00b09c103a610d8233055a03a219bcdc1068e0cda1f2c48b08563d4a19bc64b0f5200bc13383c7052a0a3c149821b04a608c411982ad0d3e07b409583e50afe05b422c833714810f961e38269043616ac22a43379d1e03ac765402f805e030419b436186c2185a19bc02f017a110c325829d0536035c19b91a31b810cde9938fb882cb2e0c5c38373155d049e943911926ad0486129833b26ad00be09380fd16ba38840eb8165005e1bf432592cf0f5211fc1aa8554805f048414c81271c420594017864b01ae085c07e846d09fe0cac28c816d0a1e10fc21584db0a86087c19d83630c3a0e240ca8e6503ff123c5c34121824e38840b2829f02421bf43a784c122e2460c26481ff07610486093816507ca192c31380e580a22d7471081d701ca13fc19581730a1e18740908b8900421024299833717362e1c5ca9293155d0cde19b8460824303f430e81210ae5093e0fd824e89f7468c037842526ea0aca252c04b0476046a1f2c16d02c9049e32581b902ca05b428783e505320144093879903ba193c6e085f1028d049e14c85190f5205cc0b083b11b8219240dc8253046208cc1b5869f07aa1dcc9068197024d0f9613f860d01ae370415091a3091612920f7c2b303ba078c0f741bd83ba07540de436b846608c434f920d0b7505960b2836b240a484c313823b07ca3702252d327080213ea1b5c16500a20a7c90292130c96189c19d834709b237049029181056e1db41b583b103fa129421985e689b32d9c0e384d88c574c8434f41658c4e059208dc2b5084a0acc3b9876d050a046408d46278432085c1294165826604ec30e81648c430a1415b41658c9602066e0802b826604ec09c8165078e468c1f28285047608c415b8081053e16ac30f802b23520ec22efd1850eee177a30ec5b924250f9615981d503c6036c1f24619a2fe4b3a30bca41170e0b3c5cb418b8afe062c06b460d8aba4ac2302c15f1f7911be23786a114f5037606e87388c03019c23445ff86de2afa2fdc0d30bef03542d541138eca044a2f3c5f502f113e62d184f88bc3290423a8b9485f70bec7dc4361a64e0f32177c07706c20bba2efc14b09f206d63b181b48bbb064429641b58ed61dcc0da45c18ba6192c21f8e4085f70bec7f545a38ed61dcc3bb81b4879b3ee47f583051e3d0e562d991b086fb0df41ca8bd0849f07e4505410784ae190c08341bb8b1a28345278a5b14e2290453981f30d7e1e340dd83cc820f093c2e88107001e492c25491110a4d100620080ef01e239fa293c009260d0b2e16588e68663149c8d84037806e0cc2216c09b08590cc65cc8b7f06622e1a2d0c0bf0166149a0adc15b012a4a42144d1231de509ce144827287032a6c1c08b1c8b3b0024510458d96ca299450540d78b1a035a07fc1e301fd120629d8c3e87b31d4c8fc41bb83760f62203c7a309064a3a15ec2bd0a1a1964240406980d2101a2cdc40d0be236c2193c1d90a190aee1658326833b19a407182ba80d7007c0ce806a8b33003c520446b823e0da2177c46b05dd15c62b881c70232135a2cbc773259516562df84628b1b16345f283931589125e9ce855d092d14962db85248b1b0e1c1c28ad88aff4cb489a8b9a88df15fc2378a8f08e630aa237c46f08ea29f22c5d1a9006111663a384588b0b1d1439f83f28b0316948f242f185de4d9c178457f952631242388c2e88d70474235457d8ed631ca2bdc72103b10b4640682d08ae710fc26d456f97362e0c4778aae8abf174c1f0873f0c99027e9c98691023e047404f82ea8ab71e543824555a6ce07b2143c627050d152e5cf8b9d148611bc52342fb85f63e6a1edc64b010a0f6a277c6f709dd09ce1398b2087e70f141f94545a12a3c2c0d38f668a5f3c340d38f6a8a53086c0908d1704da00c2292c5a90c9914262cf82b889f741e477d92ed20410c8e165832289ef060442f933689df1bc41f0866a802715d400940498c8a0122048c4e9012113b627486b484bf07f412f421189da0842244d3250d39115e2d38688884b13a42a542d180120b4216bc00905ad0b4e00482d286bb1a641ae42dd851e0b720ccc19908490dd606d845686ab0f1c2444147828e0dd20a7c14f06a913b600781b889d34cc40dc4105844a0412272c5692549138601c9280899b1dcc9fe44b383ea37e2252c1fd15050b9e10e85c08327064c173409d813602740f0410f821e3ea224ac7a3251d0efe1df932d17c9123e20d8bdd158a4ae45f244878f0248ba191c3230c3900de01b832d1771120610a84f888ef0a2c9c642e780360b9c1b4446b823e01da00cc01917bd0e36557838d15ad109e0f9842688630ba425282ea884f1e1c91843d98f021a84374438987123072173c26f05ce0d9a1cec2150349)))) (q (q (q (ReplayFast.packedGroup 6 0x3e6a1b0c5650ad215ac613404180820b2a1aec79d0d5e1952170c43b0327190c00c40f5804e064c13e404181ea010204ec09d0b5501be170806e866f193c091432983762aa20f4d2e503d10a0e1418b1a816702cc8fa431b8736493a186c4e908ad083610e820c8067086c01943058372003c4e742198ec60c6a096c6910259001e3d2800680c3086403040f5843a03d217dc3bd09c90bb65a38b3f0a762a7a140c28115e62be429b8aee857707a487890dc81ff03fc15d42c587a21b1c1e7411382261baa158c24f035a06ac75a429d811a35ec8c4826285070e0c1bb839117910a0619b853d0a723112132c2ed08d60baa026c04d0a89093e79d906103523bc208fc2ed05d6047c8cf424d8dc211020f5c2850b3e0ada0f4c1e903d6137c78b41eb86020bfc79341e99f463ec41828f1483771d8c2d1418b95162d6437186e7219905ce14090b082e33c040768ea6824f07a43bd87fa8147063405140ab8b6202ac1ce41218ff61194332840c81a317845cb40b5868e00ae01580190baa02d422280d105320a4c090804502ea135c22a8dc08243062c12940d180321114224843b016a0cec01580d1008a091c0ba8083053e117426b852908b2048409340d1803200ac05a84452742192c224843b085e0cec2ea827f01a2013c147845d02e24c9c22792ad02422de451582c501ca083c1bd902911ae423a0b8c171084a10e490683bf08020ca45064171858a039484c40d184a61b1452e85ed08c6117499383cd01a1048652492ad0a9503467f3804d14122adc1678aac816b192c00c843b065600ac19d8241047611242178445010206ec149845d0f524c9c1fb822503ca06e405a81fd073e04841d98bf6816b117411281e504760cec1d891f3016a4b640e3835d26fe135c082830d0a1e05cc0f582b102e102d606880b51fcd06ee9d0829f08361004093802f037504863258293053a08cc118869f0e960ec41b5920d0562162a040c23b0486090419d846702420202093c3cd0c2d0206231846500ce4c0a037d0e100610136240832880570064026844503721754195802b0bfa131c21d82430c9618e41a3815927961ea425d81390266184c52e84f90bda1224040932700dd02063d8846880df2de45198a3114c60994127402b80560a4c3258019089206e40b4816d010100ae3258019089210ec22281b900de046466184c7068e0cec9e587a905d215c42f4816904ce00aa037c019089210ec2178445024e12ec03741278032175414784a51b8101be026829f02d205b49e58253026601bc0938629264e0bec52481470b75065e11885ba824f4ba423183450bd101be0378467024d006600c824d00d70d0400c808900d6006432581970ba605a40ba83470aba39020cbc01902d20d840dc806b0ba60904123864b02ea0d1c04180871c82170c967855108de0a4c1d8920d032e0a0a237c0d71b823ee4956932686c301ac00c816906c1106e1df826701c90d8600c8175068e1702035c01901120d0403541bd94822e5c1638b5280d737041a081bd003209040358293113a0acc0b481d5056a1d9495682470c964ef4123861702ea0cec2c9932709b24b620dec019048201ac149889d0566075415a8765255a122c21f8bf280d7006412092ad048e06f414a806b056a22743b2844302d205d49478360837b006412082470c960a7c133847908de465c0de876519e24ef420d41bd82d206f220dc2470afe106a237c0890482091c9de8247068211ba23cc019048e0904325843f277a36ec123829f04ce11e43b2808904824ab43c5848a88f30904956824724fe122c8b4846f877e106e7e0861708360ae43508a71059e307a15cca7317ca0b3c61041bd856a0ae414a81bc88c316046ff442384d210e21f2c03101ba108a1f1c56b25e10b165bc8a490d42083e5298a2e8193468c06441d7884a483421c40c989f601bc2d28ba680530d046e040198032145c00c820f003200a406482930a2a3a0c0c5c24308dd032600c8515003245a46e080290b96184c2d8801914ba090c0dc82b50a1211e413480df07c5006600c80bd005200641a0829504860d1c237406b8566032415a40198682192c01485cb0bfa0cac03584ff0e021ea41f281d701fa3884236824314ba0a5c21f927f0e1e05cc19d91a10316006473282c51f962b121f2c02900d61c0432585cb0486184c52e8dc1049216c42f682b9255a1094134826707ca07549938293092e0efc7dc406b868e01ac014824316ba172c30985b508c101ae1a38029048601ac149846f9b82172c99f82b480d700a432585cb00d603f45ae8e21087e10ac98d846f0036092430580d70ac61812237c01b0052090c2e5861308c317b49c78205167a05e406985aa80d70d1c03580290c96172c2c0861280d718346e080290c96092414f825b0486099c95683bf1f820cec245840100d611bc2304481835606b475d4461879a4b0417d43b3a6da0fec15883b280530d040144455884a128c21cc28505650cde2408c4a80d7292c5238a09140628f2014c029066e01ac14e82930e9e1e9c28a83b122e2460c18b81dd1c421d9415b8dc080d700a410780290a2a1e9c325833704124b3c5b3868d0d1e0c5c2a8851708ba13543b28769085604cc09d852b1b822344244806b0b750cde0148439053a4d6c6e084390052189c14c82530462) (ReplayFast.packedGroup 6 0x28c42808b78820f11240528117020e0f1c1e0808905362bfa083c77b0ed233bc0a981e5044a05ac0b6810685070d8c39482e30a1a08dc16540b78ef61d943b98675016d09e61a3817d04961c22130c28304c22e3458b8371170909863968b4f06fe0e2c5c0417b83fa146409c834702f602240dc8590818702fc06141298036139c09441b5a4d223420a9c64302a505de94392e902ed054e33d849500c609e4130867b0cf219d42e5800f037208443198215057606d40a984f4857709e433d86090cea01a49648611001e106c00480111fc909e62e582610cea19e400781b90c12188c286821503da10bc21984d2840b07540f1817a83770024102417f82fe0ed40dd427780120042130c3c70782003c114c6430a4d054e2f6806902a60af210ec74f0879056e2e993a50dd6098421e400b80163e82035c16700d5028e364855a80d702240ad400b80160a640518513209201ac01e821d04961744160823f1d3643ec79c9001002e002404280eb163e1efc3e480ad26d2023c80b904d0c5e116c13c421da0aa08749378e9a843b144c2b69048801701ac98c800b208601ac81e800907962c3417f8e151e71002e00580a3a6a23bba005c00b01463a6c11e900101de41441259055043a10ec824421d8bca01ac81e803d0b8e0fd4a0a884110860b1c87e88b30db208a48c9828f20960cbc0648b528017028c74d824b20aa410c035903d001608f480083cb0bca034c10e400b81463a6c13f90430016000405687c7101601ac81e823d2002068410ec28f202d070e1e5805903420a8c06987371011028e147803504fe410c80b80eb26d21f1c40581c3209201ac81e83cb03420b5c800823f20aa19c405141c384fe405c01a80eb26d21f3c42587c71016410c035903d1a1e41540d0823f200101ae0e18e9b26a23bbc075824920aa01ac11d85130112400414785e500b2405c0698643079202d2035c1c31d36092482a93511dde00d407580092092171c044823b2002288403584e28387091c7d040a7801219c4599406b8cda01aa051c43b20a10276004817480c7092410e405580aa0d0404480a280ab022431e806307ae2bfc031820907ae174c2e5870900aa175c2d4843f0c8a163c1db82730ec6100c71781c280c7015404484430c7a175c2e985cb0b5a16a42d385a508da10fc2458645085609641288063014e09dc11c80e323463d4c2cd8251044a079412c8063013a052c89342778b52172c2e985d70baa029c2d684dd040e0c9473a8c5906b61ec424e40a7814e4b8457f40a78e120edc1398403014e070e15d8b98814f0db41da91f305023b5c0538a9b142a0b3457a40a7814e2a3454a8db91511029e0f880a716822d146ba8b4a82af0a8c1bb405581120154051c63d275101561a085d70b96096421f87a700aa18f42d681fd010e020c3278443038606fc17e864502ae12341ef83ae80ab18f42d685a707ae110c21f842b0636015413b82fd091a028a02ac5ad05f20b7c02a42fd80aa020c2d942f980ca3d4c24542df82ae097a06cc1c501b22a6a116c7970b9a1cfc3188675045a0c9a168c7870e7509562e584aa843b08fc1258106843714342bd8ae284170bf416f420584e62a6c59b8427164106ee200859c836f15840e24177a6ae180411c41759666288423a8b3082cb07741f64161877a0ee45d6411f95aa28341678ac48203101419440f980f2469c65940d981b23af429740d99eaa3bfc0d4909e81a7441415182d10fe9033e59f853b168d02f65878b3716320dec58e40bb88ee0eda058c16501620e142ff4099837613f204ac691023d022604480990176025204cc0951c42468204ac0890132052410280f9078a0254007833b06120eac2d5823504ae32540674099811203e405e809881634e6c56240998162026400d80f9040a034c57b91e1099605e404a85f68163026400d80b1027604cc2dc821a81a7110c07c40b181f2026400d80b10a2e13fc102832b0682003c0bb846d0202036400492f48133022404c80f901a604cc09d936f0b7249ea069c089013205f428c80f9001e09540584099868203e40b08c5b040a056404a81330276003c0698019076e0eb404c817506aa5064971417582c203e4221816924ed05861a0800f01a600640b081750415058610e800f01a6006407c80a5040a4d441db81170ea61d3c1ec84db02c2071c1aa8095283206da10ec1dd043749ec07c417f82fe0df456c837f157d05fe1c08b3681f302240bf8205244a03e49b785fa82ff02240bf420b87b20eda0bfc34102fe04cc09d80d3001e388430e821b043a006c00c81b682ff08148fd80d3001e00641a0851709fe0cac07e846d02ef002410540fb8ed61d842af40d38112034a06ace051bfe1b3c38540d381f6081406982f901a903ee10280d316ba03560bf84c702ed034e06980bb0876034c68891a081a703ec09d8133040a05a421d81010b72006c10d80d301aa083493b80fd017a0d040db4099878608741ad85b90131110698a919b04f61c9c29540fb887603ec0ba8c5681f702249028089040a03ea20dc00909e103ee224843b01f50fb60f1812301b903de67c80f6876708bc9564337866e289a1cec5c707d90cde0048b071691030e0dc8031066e030a1c8c00915f50e0e58b8b1315320974585437796122a5c57e825d16050dae08782f718b2)) (q (ReplayFast.packedGroup 6 0x3d5c00484430856122c75b81c51e9e113c04780131536068420b8539144603ac743926f1e2d06867a7808f0012218442687cf108212dc9f78e870002174c5e18f1680273d3c0478f4b007a113c7ab80090032192c78b82dd1e6606848f183d1079e21843b081d1100a1f3c2988181015a0b1c00941a1811e113c0048f332346478c519820f10c214f43e792468337029c7ac419984ce075a0cac53b0e2220d445c82d0831b0224993417f84de09b419141778b7a181a0b5c26706c607740da4167878e0f0406740318106021c018407d80fa291425b415781ba119209fc61504c504f678381a720f103e6097870102a5016e02d80f8825b003c3218a2082570cb416d830682531db421a84a7188504360a98452807300e408641158ee20452093c3c9019d048e2e6812c81d30f1c074411789d207aa08ac69905dd01a62f6806881c3174c2c24077832215341828d43083e1dc40ca80e103fa0c142c8807681c3075409e80dc819f022406740d784124642067c2291b8103361968a4e8187145c2c140b9972a2e3c27984710b3102d61a38708815715bc1c4409780120362049c2b1049e3bd40d38f4480c31e444458c1880bb2f7c23a8be08053199423185ed0bf204fc233802900ba2bfc030834104a101862d28bc308262bfa02ec4670cca04fc23185ed005248cc29340298c861994231813f08ce00a42fc85ed1b820944028c2991ce90006793935100a2018402e801900023a240048ec101d6019e0448a2080bb00047448f4900ce017404293511d82019c000821700120144689823f01263cdc31282dd04aa17ac00a83db1eb606dc7b681ad1535024e79780851d123b04075800904b60a8c15a80891431019e7b780011d1200240308f5f00ce3b04075806d8b8e01b2033c0611ebe00047448f6f0b8e110c28e8f6880c310ec028808900c20d04035406180a2019c0308f69012612a404485cf0a2e14649f593268127019c030817d06820224028806b816a4ea2033c06700d63a22033c0671ede0294075843b00e601447b4802f81fa00ba036c40907e101460288ec100da0a6c793406d801201ac744800f00da353c7b4406d80a2110c76040518c8601ac744800f00a101ae0008f2680cf11247604001a4de019c7af843b051e0a6414d8f691e6e3d6c76080ef00c23dbc3388247047a3d2479783cb0546068416a880f00021f34275406780d63da40308f6f0b8e0024147829905363cdc7ad8ec1011a2b1c0d6806680d701847b785c700120a3c14d8f371d820234077928280cf10fc7b6406184963c9a02ec27f05360a3c11f82991d823cdc7978f5b01d602340e14051801203ac510400d84a204145754007801a112c003400d800e054c261800700c611140288211000e10cc33a867b0cf2003c0dc800d0ff6049c0ee81e300ba0372006c0070aa2190c031867b001e003400480111a79003600781530cf219ec33a8611000e018c321863f0422003421985cb03da04ac0618609001e06e4904808300c21b2c0668261075e00242008a1a80c301a40a38390801b15242ae82770012130427f8a9b001a0db409483cd0705003659b800d167e2d048aa8b10801b1c447e58b30800f172c33a867b0cf2003c0dc82cb000e005c00f80270c8618fc10883e5001a112421780ab00c200240088a9b019e0b02030c18d23ed01060e28011009a2a6a006c153000e007c00781b90cf6009c00b867507ca084431982cb0c1219e40318041042a06640308621001a02e410040619862025c2264041801e06e433d8027003e005c33a83e50c7e190c007867b07860f0413083af04ee37a2006c5cb0486010411c4007842218fc04986430596054c27f86750cf20034030800704020edc13983c707860794634800902ae3622030c6090c86024c00680630c7e18cc2e586750cf619e40a9800f037201ac226806d0b5605ac0b3813b02da02e402081770462019c0308dd5033605fa036c00f0c66172c0dc8328801b18fc31980930c860b2c30485cb0cea19ec0a9800f037212b421781a501ae0454160800900224b243fd806d01c2003208ac0091541035e32185cb0c1210bc00781b902a612b40d2863f01260b2c06b800905d9035e32183f70b9643ec31f80930cf248241db80d71f79024e32186750cf218fc1088139012611240e291f724120452061c27725b1003600781b90c12172c28686750cf20034052844900c6030c94881170401030e224800f037214342d98785042a04ac061409380c61e14100400d801a003c0dc85b30c12172c28686750cf207f48fb874b03be0fdc100400d801e06e430485cb0a1a054c00680930962128c256803100c6014604380508127003c0dc86090b96143430886750cf2054c90485ab059a1ddc3668695043218fc1fb80310126048a166c6790c12172c33a800f037203341d683b507820052006c2cd0b9619e400781b90cea182433083f30a1a054c24f913f088200340ee81df07ee46cc100849100c602e2166c6090596172c33c800f0372143433a867b02a60b3426384ad07ee10bc0048a9b009a004409387fb02560592166c00f0372143466e85ab0a1e080420693f2859719ec33c91fe8583018c7f3410785320a3c162406b820e04e403542bd8eda314c621401380262bc2067caa1019d0a0e1b482830e4a43c215dc0891466) (ReplayFast.packedGroup 6 0x56c05785670aca06dc04581c3015e056c0be81a502fe069c2e2808b00ae07240db408b836e15ac2b38565197e332421f911f19b621044238103109a224420e8417082a1504656808b0c2a06ac13d8cb906920d641058cae834f06dc0d38cbf199233842e5867b087e447c66d81cf9082211c4268891083a05ec656872d1539069e2b38565034e070e700843f223e38fc0e18846834f069c0e4c5670aca10fc9ed93e71c21070e0d493e4836f0aa415381b5869a069e2e4805682ff06940ad80af087605fc15441a582b602bc21582a9034a10bc1a641a5834a159c2b293ef0336211c39a88910a1615040d4834f1c360c3a0d2c4330641066e2b38565267a4fba0bec15b015e05f421d82a9085e05fe15385670aca11149ed832110ba21d444893df0a820a940d484bb069d05f60be815b05520d3405785c900ae0a9c01e85c90ace15941fa8433108e0c3c1908891053214fc39a850a82fb05fc0c980af0336370c21f842b1c2238049ed886102fa4fe46ee419b82fe02bc2b38565033505f639a81ad02f9066e2e4803d087e10ac1fa8841108e213444893db1c7e066c2a08299035a37920cdc03d0b9210ac1fa8841109a4f6c69c41979942092c62e417f815e056c650828f053232b465c843f0856336c6648735083a4f5c0bd417d84fe20bc69682991bba0f2c180839682ef10fc154415b815e056c0bb417b8ace159429f41778ace159422184370896112418882a7069a0c8420e885d109a2244420853f223e1cd41a78167861e386c285415b8012110c69982950ad6159c21b84671672463422591f2815f0a4421d8e1d1aaa0024148843f088610ac7398ce71c8e023c01e93db10c21f3c0578523035237d470d800082a315ac2b493d2828302240dc8087010601e206cc009039a036209ac02926864b2208ac1670859043e0b3815a8217059c116410582ce095207dc167043503d60b380fa81cf059c2aa40e182ce13ba069c16707f5030e0b38296816f059c0f0407b82ce01ea059c7a30906151c8ff40a382ce0ab41fe404980122c0451082c71665009e0b38048802b0054731802702ce028c19f86c90166156c04481b902160cd407040b38c2202da051cff923a20cfc05180b31926030c37c824502f9030e19f86c9016e14646c840b7802a398c01340b3802a398c19f86c90392009a051d1d105c63fe419f80890372028c2f981770c3e174c28640a3867e028c05b80151cc602cc0f340b78a32461a059c79d004d028e0b391d105c600547fc833f011206e42f785cb016e143401983d5068649141229176802b284c06181671426034c0a48ff923a20cfc364808903721e543a78015014619d40bb82e505c64eec0a88245075a0bc4059839481a705247fc91d106b243b46d180d3150a0ebc0fe811507b9034e8e887a1040e2f1424e40a3867e028c19c80c382f60eda013c08927762bfa00bc017004d02b61cf816a80f3059c0fe8226804f009c21140778412030a037c1970911018e087934f0aad012e0b381d9020a095a00fc1670b961bd4377860b07c21a8c0e7401d80f22f4c025801f003a018a00fc04b003e018e9a69078803f40ac833924d06da0f2c00f904506960bcc03182c502d62e02031c66d00c639d45c0406387d24ce200fd24d0096176410b869121d6018c00f8151046a0c8c364863722e9018e3488c59249a012c2ec821709ce0a0a00ed24d009617641b6801b00f2419c03b83cb0d2231648758119099e39d485780ad2056045c6ed84bd215a01bc0319409003a154c0a0861880df059c00d8b6917e20a8c809851f063e08dc11a90a90a1a01bc14340ad85ce08d40bf4079a49a091c11d8eab0032404c02c8249216217949a8828f1e0e40ac47880eb024e034a03bd04506da419c1e582f300ee018c6e983ff051e0d94815834b170101de73a8b8a80cb006c286827d0e4a03d2008c01100ca10fc7a84065802200240328f4b089610cc75b8f4f007a03bc04780ad0f8e1f3c3de884b26c23d6403b8e8700f2016478b823f1e5501de008844b1d6e01947a5803d01de00242198f4f011e02b43e7884b26c204d47ac4065888a004600881a502ce00442248eb700ca3d6409a8e8700ee1754004801b08da03f4020844f085e3d3c014808f096e1f144268419082e478c30a8b5f1e661434349869701ce05d41478f16808311b461a8040826b092c78b406580ee00442248eb71eae002421d8f5101de19c40328f550aee04b460c40658022066c03b81a7085e01940228449038a3d5c004801b098a12b428c8001026a2d7c78b82471e761b84140864b1681069e2248eb71d0e03ac004812d005e069621d8f50805f11b4017419b9e9a112475b8009087610bc7a88f4f01de19c4228812d18024e4453740778022004e21d845c8023004c32180130336003c3368f5700122cc431f8b370a6e14f45978a9b00ee071400884431ea1066e90f80138336004c8b481a181124ea20cdc01322d23d5c9d0864b03363d4421584851e9e002406782b9023e0a8478b853b051e13dc799419b802645a47a580cf1e2e0a3c79982a103020a6c75b418180124ec2009cf57001202240098f51264e060421b841f038a05d4325815e830302240098f51264e113c0048f4f089a119c6998f3323c62184402818105463cac78b829b047e066a009c0891e96))) (q (q (ReplayFast.packedGroup 6 0x3a14075808b1e8e08fc0408eb50012010c7428f3d00a63d0c2158f41011e12dc3e387bd01d600f405f409380a610ec7a1408180a6110c7a1405381263cf402980b701263cf42178f410012023c25b87c70f7a3c540408f4701da00d411f80bf998e3ca2040c09301023cf2049c093017e19c47a340bf9e2a4d4400480431d0a3ad4076806700863a1413f80f11e2a0a6c1478eb51e6202fc976409381263c5205bc0431d09024e04993511d69024e0218e8501da024c7a380a508da03f478a80c3016e3cc2061c181017f0a8c05f40b780120a3c05b863f144902fe11f8f28816f001c16e409380863a14076808b801201b2021c04324de3c52021c0b71e8e024c79f85e301163cf41f580431e863c54338850705363ad2049cf15017e37fc11e8299255a024a05fc5b10b4a3c5411e828f05321094049d319019d010e78a8f3d0086092c7a340438012010c2eb84431d6a10ac7a0808f087e171c563934b0125022e21d808b016f092c78a408b81123d1c7a186710012112475a80ef025a29ba040c0f10ce20024224842f1d6a3d0404784b70f8e202c16982d70542049a03cc2990439012e0078a2080670744088402b840e05243724027861a0c8a011c1390115005606587c524690036325802b0e9a1d3c006924d26a20712006c00d00561d343a792ae801b00cc01585d30e9e1cfc3a2874d0c9602240dc80270d5a008c00a8347003e02040068131026e045a013c02b0e9e1d34013833b02720202013c02b0e9e1d34019925b0c9602240dc8027009602dc1188079010346dc8da80f3028101e62d0825e8097009c01585d30e7e1d1404481b901020032013c0330056174c3a7873f0e8a1d3404481b900f2009c02580818216030a013c745086e18fc22180270102039a03cd25b00561d3c3a6864b011206e405b823101ae46d407980bf00f1035e0ac825e816f472439881e304be03ca019c02b0ba61d3c3a2874d0c9602240dc8d33231a189496d8691006603ec119804b04a1000e00187d0815f000c45640a18006229a04dc16d0fd5012e129815d02d203cc0a082528057192c044802b22ce18fc57f402b8c9618fc01581fd0ac202240dc818f24b60e8c138809b038235842d9402b809602140d88233005501d60fe81bf189a07740a091ba805702bc0fe8561005602240dc81b1056e08c40ee81e301b6097c1ca81c1010e1d2431080d30142068a025c1fd0ac200ac04481b90c4a463403a919d055e06fc05b87430e92385412c804b071e0412057c1fd0ac200ac04481b902924a24717929b0d9a1b4408a809b0c8e072a04dc7211581022e62681fd02f206fc0ee814080570d1c044863f22ce00ac9d440758136072a02bc00f00ae29b45ef82c91661015e007803f0a7a2cdc53982c917c900fe0048a9a8047110c3088643004500e60038612800700e40019351061d00e6221800380ea00e400193db109a21041bc803e8007015c001803f0072159c2b28e3f1a0606a42a08891108e20fa02bc43f00ad000e057808b00ea015c01f83eb000615a42b284cf097a1324295852d0ed61d840e881db25a60d8423f847d150230dc07a82cf03262b9a057d3ed0117000c2b585670ad2022c05784bd184a14448c28763062d02be0018075099e12f443280d6811711ec02b40758856015e0018057069e133c02b834f02ce0c8401f8057069e00e401e80030ace15940d6854111261f3c2bc831117a60c3a02bc00300ae0a9425a8039007e00f42b38565064206a42a088911779015e01c849310e6216c44785670aca4f6c153843327b20c8202ac0eb00e900fe01f808b19fa00e4057805500ae384202ac0550ad6159c081847b0a8e2ff2081c5670aca152460840af8a9e015401f856b0ace040c10181bf032202ba081c03f0ace15949828c10815f11ec5fe408b8876015601f8039069a0d3c02a84450642015e0d4856b0ace15945668ad316462b4202ac19f0072153c1908055111a213404540558ace15942a0403f8072000c01f84d11a5a2f4c70d80c91cea033a01fc003007e13446fd403f80aa00fc1a64055807e040c02a80af02a2015a081c03f1c2e01549a9403f89a2000a01cc003007e326c01c84d1197d00e608185690aca141444288830f86211c6508039073a338201cc15b047e317401c8ca68207335c001803f0992326a01fc2a9000615ac2b38103197e00fc2158cc902ee335c2578cd3092621cc43a885b108e4a7c20a4177820632fc0bb8cdb024a000c2b4856509fe1354347883f108e220c448850302f61b5c39692ce82b7092c650410388760aa2057c56b0ad22932045c42f27b60a9a02ac85110b610ac9ed8e00800705fc00180af020601540ad8cbf011633f49ed885d10ea12c49ef8e0a80af35ac1228c7a8007040c05785c900ae0154081808b02b602bc64d80030986336a001c003108221bc9ef84b119a5000e2e4856b0ace0fd465080031c36105c65c885d0e6a22440bd40558206022c0bf817d02b602bc0cd8055034a069c2e4805719ae336c0d58ce10cf6073c6868196835715a42b286df0a0629fc1ce41a78ace159465f8cfd1c224f6c42e88910a8206b46ee8e1b1a590696057815b02fe040c21f819b836a0aa2081c08b02fe06940ad80af19920a9c7008d03020610fc71f410383361cd46f28e1b1a71022e0bf81a502fa) (ReplayFast.packedGroup 6 0xa8c8b980091e0e022416140058a26190c0338acb0112176c01484c70a2612fc9d08005047a013c325804a805302241238029005e092c01987090a26013c10b845d047a01a4321932700d61dcc3b28d5d241200da035c06d010611a41f283a502660514893803680d3092c1238029005e00cc38485130316432c5cc829906020012014c4110066176c123824b009e019c0348089047a01ac01482b302360812035c24b0bb6091c019806901121c2422e8067047a104410b9327033a01b403582bb264204042df842080d71c242f4846880d3190c289404b877e0664072403380ce08f426884c50a26091c1258089006608143cc864300d202448c386af0c963fe4025806b05160394002406b8a260a6413240698a26091c26284d100661e64033864b0bb6170c35c868d0095019e02885128097012c05d836680af058c60d404b876201ca022c0c10aba04e403a403584ce06ca014c70903162de2011cbe108e6296a000c0d30001006685491d5202500460118011003200341a0813903fa019a008c6430021008e00886430022006400680408033004432180110c7e0d0400c80110cee001c18e8011003219dc33e802300f61c3c19580570375008e0118011001e06e431e863b0029008e319801080330104008c04b0c9600a4035803509a202241a384c5230211242228023097209fc2e98341011606e400c832b085e170c35c85810ac61a340228367077e00440af817100d10116109938c80530224045806b006a10bc02580290c9612e426280450ba6090422284d108920d0400c83470046170c3d486b901ce07bc0cc829300e70efc0024029808a174c26881b9029a00a4039862b081901ae1a0808900d5022e1a082e103410066044808b011e00641708445098a4f2a047c1af021e022e045844508764a8c035408b868200649d4408187422342033c443087e0f9c0df40658a32019490580df040a036c2d540658cc60c2c333866a80a71c4c47391c10d760b6441280ae804f4a241348026809b0acc2cb82b4801700f43aa400187de002c00040478f4e2f7a020c08526ca0052005c2f706063c4a000c00100160bd41f7403f9482033452d403b984229cc1638b728073002419b40358032012a00fc5ef0072028c067401b87320e9c1c64015802a00247cb8b0f166a2cdc3d3921b16622c8402386bd19b22cb4597857d260100560048f97161e2cdc0078a21153607c41c9921b1642011c462883511720fe459780b309662cc2009c7132332061a002c005002610bc224843b0baa011400d824b0029006e2338639003600a414f869f26424d0c682806502ad0056022843b085e001423380130c86192c22485d50036091c16e8015098a007c30385e8802b053403685f50ff6048424d85be800b004c321844508760014874818c800b004c21d800520420a3c7dc4005889210ec77d842f2112023c2229095000a425c009863904fe1754022801b04b6186c14f8247047a416c80480ff0546098c27b87ff0a3e1fcc84881c70a4240fa008c011212a3bec844804d212200ec00a4013888a112421d8013098e00d4020803f08ba0632020c035000a11142248013098e10ec042800f007e0c7402040358026131422285d5003e1974089401f885e10ec231850f00524d0a009c013003e019c2228449087605a4040401f8036019c045842f087617540228005006a014c00f84cc8117111421d90e900ce1114224843b010213442018709011239d45484081807e022404e4067888a10bc224843b001e101c040808b00ce08149f8804180120102033c1530876175400d806709720d7421d8153011611242228633080e10bc2ea801b0126177c09a80d480cf10ec0a9808b0892111404b8247010218cc20385d50036135c03380930676071c20d8459020202e2049d40901b1022e0b484d10c66054c00d810d0806002459a4081887617545e18fb8807f0714026803e80e71654232868f0d22059201cc5cd007101b63d8820480d329cc5068a6d1482296c53886a10965019e0a9834501f1012e04481d2807b192c01e404394e2307c1678be2807b02243a9863f27a24ea2017c03d005e3a7c9378fac807b3eb401e86430536012a01ec64304fe10ec3258443087e10ac8348ef320e641ac01e80671f5a010c16e901b224a186c14e4067805e3a7c11e8fac80970224836804b20ea19c477980ef14dd012e0178e9f04963eb2017cfad26a200ba01ac06900a500be7d680091de600bc83a804b20da00d48348067051e406c11f91250301019e025906d1de603b403340359de6012c83680ed005e41d401a823f2006144c7798299051e417c80d842f00da4da2025c02f20ea3bcc01a807300960a64147828920be406c11f900326d210ac036c7c511ba41aa025c02f20ea3bcc01a8073051208fc0a99129087e10ac839906b0086023c54d80a9001a1f1454e875d0ffa406c892813e805f00bc036906d01e2002402580a6805f17f4039802f1de60a6c12c402f80da41b407680a500e6190c017406d80e6002421d906908863bcc144806c808706a40d680431c36417a034c4630ff601a40a780dc80a7173c73791fd0c2500b60a9800f037200b4319810c805b014c3ce800f037218f407086330059014e00781b90b5e0d1c086401582120052021c0931e2a020475a8f3d0086)) (q (ReplayFast.packedGroup 6 0x565db82db030a00ca004c0090032049c1e48021045e002416781f70c2e010c199802506de4e544198823002a3084014804d02aa096c60583570d7a2b543d38c1880530f2430b8043066600240fb82cf002a3084350802506de1c4c2438535272a20cc41193a9024e0084117801707660b64476802903124bcc56a8c1304b6177415e82b4802b0f2400a402180120b3c0fb83c90c2e010c199812705422edc015802506de0b6c1bd9395184220dc419800d00222074411811f26463a341a880212236096c064903680570064004c3c90c2e010c19993812752049c004802b001629cc1c3803b015a00d408f8a6b032a4dca01dc0110792010c00481c70c2e049c9d483330056002c5398387149e1afc01d938116ce2ca41cf811f03e64dcc0ca86c314d613fc2a484d68017004436d83a10e4207440ee816b2476027c005402b8792010c0048a4f0c2e0ccc9c0812714ae00ac1b782db001a004408f9373030a0c540138143035e29a42459327086240e2004c3c90c2e0ccc9d48127037208bc19d92890012099c97091c1003a048c53986a11f6100ee09d812507924ea40938617006e00ec02082cf0e1e1db4527806f023201241e480430d7e0b3c9c093a9024e0ee49b988371066205c050803d0ca2295c9428a6680834e041e48043027604949d481270c2e00dc01d82cf149e010416c811925820a141338bf50566047c112937326520c4a020ca4f079200dc30b93a9024e0104024ca0d001a02b40154041a7020f2402193a9024e07cc9b98837102e00f452b8035010229ac5ba8a72807b0e14095403b879200dc30b8043024a4ea40938a6f176e07dc01e803b00324e54012883705b6205c183403d94de04ec1e493a9024e008408c92c115aa0a146af403b86da0dbc0b58bcc80430b641678ee9176e4e041e48043024e06e430b81c7070a4dcc00c8837004a0bac174881d030a3a342d885b70b52008408e80271816102c04c402985b20dcc0c283c9059e4c2c4118833237e00a40218333172d00a65cb8127065a4eec5db40198792006408f80292752049c0dc8039868e0192019c183005b01fc6054019824e0f249d4839f1abe02b41ba80df00324b1a014c2cf172e4e041e48043024e4ea413380c9059e07dc1999373106e20d440e88b900224a245db802918420ea439083a10eca020404a800a80531afc19986a10d860fe427f8c13006a0b6407b92ab1815000e40e8002804f4ab48d1822504b6209c189402597820b3c5e6401d8026001c00ac64b275100063ca86a30001002610f8221045e009a003c0130c8618fc0048b0f1642033c32f8007008200549d5846d005a004413a84ff045e2c64196831d02dd006e5c38bad06f62f8a009d21b003a48243cd920f0682081c73a8a130012004c0248b0f02ea2cc45108b37166a038c1d991a303f202f458c82bf06be021c1114013803a48243cd877f1cea0db49078341040e284c0dc941f073200cc00983b321de468c00d825b005600ec01c8c2117762f4423a8029004900ee06880aa807300ac0fa81b900722f345e78bab08ea00a41af4039837200a412e402b949e29c45208a5706f629ca009ca13007606f401c803d0fc207d429e92e700261a841bd8125085201c427f80ef0056293a019cc1914da0e2416383b316dd0076904879b241e0d0473a8a13264e0074a0f8399006600ec0de8039007a1f8460c8a6d058e2dba01eca0d15aa0b1c5534039979a295c1638b6080674c9c1a0941f0f360e6402b877f040e06e415088a121de006c1c481f50052161c44d8897103a218c0198a7318422eec6028b9b17a2117c19793231d1a446a019c1f500662edc5bf8bab1c62293a019c587112e1afc1af8b8f172e0f8c5c1402989fe160a00ed20f264e122c904879b0ec60d041038a13001201245878b3114422cdc59a8f97114207e458c832f06be41c411184610399006609d820c801f003c3218019001e0074064828f1f890076044800f0022419c7e2829920f200a4524830105fe42cc00e8f5c80530144007401980520064067402980520d04833402986564c647e28299001d00660088fc525d20a84853800f0012087c1108029047e092c80980171d56016436c87f90fea1f044008033051a10e41598425056a00640ee812880673c1c8ab80548053003c7e2829b214e0a847e280291eba42c40078221043e419c0048f07006608f480981990db21fdc87e882d11620934859934d020e41e409e83cb265a0bfc1cb4033801e3f1483380891d56095c075822f020e00fa014d0b10bc64d4400e8f0702e642cc2e28603116243f436c9013047a3aac8ab80eb00b5003e0448085007a003c09780291f8a08f475585d7001200cc57f823326a208ac783902b011a01f2019ca13001f003c04493a9011200a47e2823d007a175c00893192412386c03c8749095205cc29293a709da00e2007c03d001e0214919867f0f2e09cc1db9078801f004401480850066012c9b2813903fa3f140079067001208f49a88eab275a3c1c075805e80970684019c00d007a004483390b1018a46542508525087a0e6c0b990b317322294019836a807b00a411f8fc4805300f40148fc4807b004413a40298012001c124824b0ba200a49388f070c4a1934006803d153642bc0d480339c2a3d72014ceab0ba2404c042902b056a) (q (ReplayFast.packedGroup 5 0xdc0018bdf00ba07e400284ff06be45e45f2889b001620745e08e8d0a1e2f6a002c0090026296c001805d17be000400e80370c2e00440218bad019e00bc94e9321000a2f04175801b05b62f9481c800d0916047c0588185004d001600480130002010c0018bdf0022007401b802f253a052c52d805d2752033c0dc8267001603240a3849907a607fa001c01300224ea406781b900ee43bc18b4001868e00040098045275100060098009001e2f040028225003a2eb40b08a5b019e047c0f881850002000c16d8b868003004c9d4828f00264ea400e80cf000a08cc007801504d609a41558617081e06e400b86a30002026c05a40178026185c007801d2752033c1d8809103d10056009860f000a08fc004800f1782047c0c28a5b03e2089400e8bad02c24ea4067861705b6000c135801f01d20ec40f440038192468c03f8bd917b6031c360814300060c62007c0110026033c9d481b900c900161a380132752005430b8009019e4ab45ec80230dae00745d682a104ae0944110821f03322f0416d8017091600140078019209e3ffc2f285c7220e367200cc013003a033c9d4801504a2088410f819925824d3c28c8278802f004c9d4801504a2088406781b9061a18ec28d8256802b004c06793a90c1e00249568bd90046185c00a813b03322f0409c811f0a2a2f7c3f0864b17c900561a38013019e4ea418681b90ce6005c00480151782099c90682b3006212a200ac0130042047c30b80cf00124ab45ec801d175a296c00a8019030a07c432880c70f061c4c71882fb17be111c5ed40218026185c06793a9037200249568bd90046005c00e80290f4e122c031821f04960cc200ec013019e4eec0098009003a00842ba8046803b005400980430f12002408f802517820eec00a80090026033c1d98bd90ca208bc19d801d00a62f92012c0132752009406740218026033c9d4802100264ea419d80448053099ca0e8bf480430084012c26725190086009811f0c2e00245ef801514b62f047188019803a2f9200ac00900262f82004c3c92752049c0dc8009007200540128a6f00120f2430b812714ae0dbc00c80c9067a293c01f8791106e2074746807f14d1006600a8a570792096c00c8a4f007e0084012c1fb03e629b43d38a0c80430f2430b82db06de005453780210f2229cc419800d10460d4408f4019824e4eec004401580120f2430b812703ee0b3c00c8025002a096c9dd836f07922edc19682db00423084006811f06a2208c41981af00c1008616d832d06de0d4c99740158792185c00c8025059e07dc00481270192468c19e8c01176e031c196801515aa0034610932b0059) (ReplayFast.packedGroup 0 0x22400380130002010c004801d175a296c9d480cf0c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31661 : (runProg 6 (evenMask 217) (s31661,get4 s31661 0) p31661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h76 h84 h88 h90 h100 h102 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7331,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4726,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),(R (R Z5765 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6539,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z172 76),Z3726,Z7697,(R u76 Z172 76)⟩,⟨(R u24 Z1078 24),Z4890,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2066,Z5996,Z2066,Z2066⟩,⟨Z2912,Z6726,Z2912,Z2912⟩⟩,⟨⟨(R Z404 u88 88),Z4006,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1301,(R (R Z5317 u36 36) u100 100),Z1301,Z1301⟩,⟨Z2248,Z6136,Z2248,Z2248⟩,⟨Z3117,Z6988,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z617 76),(R Z4410 u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1510,(R Z5521 u90 90),Z1510,Z1510⟩,⟨Z2475,Z6290,Z2475,Z2475⟩,⟨(R u63 Z3265 63),(R Z7191 u18 18),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7437,(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R (R Z4789 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1900 102),(R (R Z5787 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6570,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7724,(R u65 Z239 65)⟩,⟨Z1129,Z5087,Z1129,Z1129⟩,⟨(R u106 Z2116 106),(R Z6035 u18 18),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2978,Z6829,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5363 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2302,(R Z6184 u18 18),Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R Z7047 u18 18),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z679,(R (R Z4476 u36 36) u100 100),Z679,Z679⟩,⟨Z1535,(R Z5572 u90 90),Z1535,Z1535⟩,⟨(R u49 Z2520 49),Z6338,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3297 127),(R Z7226 u18 18),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7584,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1965 102),Z5865,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u118 Z2794 118),Z6616,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u102 Z293 102),Z3842,Z7787,(R u102 Z293 102)⟩,⟨(R u24 Z1186 24),Z5133,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2174 106),Z6064,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4188,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5410,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6208 u18 18),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u118 Z3211 118),Z7110,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z720,Z4546,Z720,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5653 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6454,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7247 u18 18),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7639,(R u65 Z115 65)⟩,⟨Z1044,Z4856,Z1044,Z1044⟩,⟨Z2003,Z5958,Z2003,Z2003⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,Z5170,Z1273,Z1273⟩,⟨Z2191,Z6091,Z2191,Z2191⟩,⟨Z3086,Z6927,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z601 76),(R Z4316 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1492,(R (R Z5444 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u102 Z2394 102),Z6246,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7146,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5714 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z6497,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7271 u18 18),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7346,(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4754 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1813 u100 100),(R (R Z5775 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2680 84),Z6544,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3735,Z7705,(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R Z1101 u18 18) u54 54),Z4896,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z2076,Z6004,Z2076,Z2076⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4026,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,Z5326,Z1311,Z1311⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6144,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3121,Z7004,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5536 u90 90),Z1514,Z1514⟩,⟨Z2498,Z6306,Z2498,Z2498⟩,⟨(R u63 Z3269 63),(R Z7195 u18 18),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7443,(R u65 Z29 65)⟩,⟨(R Z939 u20 20),(R Z4799 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1951 102),Z5833,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z268,Z3769,Z7741,Z268⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨Z2135,Z6040,Z2135,Z2135⟩,⟨(R Z2990 u42 42),Z6836,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4142,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1393,Z5372,Z1393,Z1393⟩,⟨Z2318,(R Z6192 u18 18),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7056,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4500,Z689,Z689⟩,⟨Z1542,(R Z5585 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z6408,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R Z7231 u18 18),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7596,(R u65 Z67 65)⟩,⟨(R u84 Z1011 84),(R Z4823 u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5870,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6628,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3854,Z7824,(R u15 Z314 15)⟩,⟨(R u24 Z1196 24),Z5145,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2178 106),Z6071,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3051 127),(R Z6905 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4266,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6216 u18 18),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u118 Z3218 118),Z7117,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4568 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6464,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7252 u18 18),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7647,(R u65 Z127 65)⟩,⟨Z1052,(R (R Z4862 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3881,Z364,Z364⟩,⟨(R Z1282 u90 90),Z5182,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,Z6100,Z2198,Z2198⟩,⟨Z3093,Z6941,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z605 76),Z4348,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1497,Z5461,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6254,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7157,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6506,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7275 u18 18),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,Z7352,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4764,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,(R (R Z5779 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u84 Z2691 84),Z6555,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,Z7712,(R u1 Z213 1)⟩,⟨Z1110,Z4901,Z1110,Z1110⟩,⟨(R Z2104 u42 42),Z6018,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),(R Z6757 u18 18),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R Z5335 u90 90),Z1356,Z1356⟩,⟨(R u76 Z2275 76),Z6160,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3127 63),(R Z7038 u18 18),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1518,Z1518⟩,⟨Z2504,Z6314,Z2504,Z2504⟩,⟨(R u63 Z3273 63),(R Z7201 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7482,(R u65 Z34 65)⟩,⟨(R u84 Z949 84),Z4807,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1957 102),Z5853,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u118 Z2781 118),Z6592,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3793,Z7751,(R u102 Z277 102)⟩,⟨Z1174,(R Z5109 u90 90),Z1174,Z1174⟩,⟨(R u106 Z2166 106),Z6052,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2997 106),(R Z6884 u18 18),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u76 Z486 76),Z4160,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,(R (R Z5378 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2345,(R Z6197 u18 18),Z2345,Z2345⟩,⟨Z3187,Z7070,Z3187,Z3187⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨(R Z1549 u90 90),Z5605,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),Z6420,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7237 u18 18),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z7617,Z87⟩,⟨(R (R u84 Z1018 84) u88 88),Z4832,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1978,Z5890,Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6636,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z323,Z3861,Z323,Z323⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5152 u36 36) u100 100),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u106 Z2182 106),Z6076,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),(R Z6910 u18 18),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4296,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R Z5420 u90 90),Z1468,Z1468⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6224 u18 18),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3222,Z7121,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R (R Z5671 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2571 113),Z6476,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3384,(R Z7259 u18 18),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3699,Z7672,Z139⟩,⟨Z1063,(R (R Z4866 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2039,Z5980,Z2039,Z2039⟩,⟨(R u24 Z2878 24),Z6692,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3886,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1287,Z5187,Z1287,Z1287⟩,⟨Z2214,Z6108,Z2214,Z2214⟩,⟨Z3101,Z6971,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z609 76),(R Z4374 u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1502,(R (R Z5470 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6262,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7173 u18 18),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5744,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6522,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7282 u18 18),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7423,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4784,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5783 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),Z6560,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7717,(R u65 Z227 65)⟩,⟨(R u118 Z1120 118),(R Z5074 u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u106 Z2110 106),Z6030,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2956 113),Z6782,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,(R (R Z5342 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6172 u18 18),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3140 63),(R Z7043 u18 18),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1528,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2511 49),Z6322,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z7218 u18 18),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7571,(R u1 Z39 1)⟩,⟨Z969,Z4812,Z969,Z969⟩,⟨(R u102 Z1961 102),Z5858,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6604,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨Z287,Z3808,Z7760,Z287⟩,⟨(R Z1180 u88 88),(R Z5114 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2170 106),Z6059,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3013 u90 90),Z6893,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4178,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1427,Z5392,Z1427,Z1427⟩,⟨Z2352,(R Z6203 u18 18),Z2352,Z2352⟩,⟨Z3200,Z7106,Z3200,Z3200⟩⟩,⟨⟨Z716,Z4534,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5615 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6438,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7241 u18 18),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z7634,(R u1 Z91 1)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4843,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1989,Z5942,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6642,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z5156 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u106 Z2186 106),Z6084,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3073,(R Z6914 u18 18),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z594 76),Z4306,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,Z5432,Z1478,Z1478⟩,⟨(R u102 Z2389 102),Z6234,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R (R Z5709 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2576 113),Z6492,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,(R Z7265 u18 18),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3719,Z7690,(R (R Z164 u20 20) u36 36)⟩,⟨Z1072,Z4880,Z1072,Z1072⟩,⟨(R Z2054 u38 38),Z5990,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u118 Z2896 118),Z6708,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z400 u88 88),(R Z3994 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1294,Z5192,Z1294,Z1294⟩,⟨Z2238,Z6128,Z2238,Z2238⟩,⟨Z3111,Z6983,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z613 76),(R Z4392 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1506,Z5506,Z1506,Z1506⟩,⟨Z2466,Z6276,Z2466,Z2466⟩,⟨(R u127 Z3260 127),(R Z7180 u18 18),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4716,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,Z5751,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6534,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7291 u18 18),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7338,(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4728,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R (R Z5766 u36 36) u100 100),Z1791,Z1791⟩,⟨(R (R Z2671 u20 20) u36 36),Z6540,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3729,Z7699,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1079 24),Z4891,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2070 102),Z5998,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2920 49),(R Z6731 u18 18),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4010 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1304,Z5323,Z1304,Z1304⟩,⟨(R (R Z2263 u36 36) u42 42),Z6139,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3118,Z6989,Z3118,Z3118⟩⟩,⟨⟨Z618,(R Z4412 u90 90),Z618,Z618⟩,⟨Z1511,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1511,Z1511⟩,⟨Z2477,Z6292,Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R Z7192 u18 18),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7439,(R u65 Z26 65)⟩,⟨(R Z915 u90 90),Z4795,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1901 102),(R (R Z5788 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6572,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z244,Z3764,Z7726,Z244⟩,⟨(R u24 Z1130 24),(R Z5088 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2119 106),(R Z6036 u18 18),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2983,Z6832,Z2983,Z2983⟩⟩,⟨⟨Z455,(R Z4134 u90 90),Z455,Z455⟩,⟨Z1389,Z5367,Z1389,Z1389⟩,⟨Z2303,(R Z6186 u18 18),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7048 u18 18),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z680,Z4484,Z680,Z680⟩,⟨Z1536,(R Z5573 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6340,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z7227 u18 18),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7587,(R u65 Z64 65)⟩,⟨(R u84 Z1005 84),(R Z4818 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5867,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6618,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨Z294,Z3843,Z7803,Z294⟩,⟨(R u24 Z1190 24),Z5137,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2175 106),Z6066,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3045 127),(R Z6901 u18 18),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4258 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1438 84),Z5411,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6210 u18 18),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u118 Z3212 118),Z7111,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5657,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6455,Z2541,Z2541⟩,⟨Z3359,(R Z7248 u18 18),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z7640,(R u65 Z117 65)⟩,⟨Z1046,Z4857,Z1046,Z1046⟩,⟨Z2024,Z5960,Z2024,Z2024⟩,⟨(R u127 Z2847 127),Z6660,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5178,Z1274,Z1274⟩,⟨Z2192,Z6092,Z2192,Z2192⟩,⟨Z3087,Z6934,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4330 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1494,(R (R Z5454 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7147,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6500,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7272 u18 18),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7348,(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R (R Z5776 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2682 84),Z6547,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z194,Z3739,Z7706,Z194⟩,⟨Z1107,Z4898,Z1107,Z1107⟩,⟨(R Z2081 u100 100),Z6008,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2940 113),(R Z6749 u18 18),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R Z5328 u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6148,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3122,Z7018,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z5539 u90 90),Z1515,Z1515⟩,⟨Z2501,Z6308,Z2501,Z2501⟩,⟨(R u63 Z3270 63),(R Z7196 u18 18),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7446,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4800,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5834,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2743 113),Z6584,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3771,Z7743,(R Z269 u38 38)⟩,⟨Z1167,(R Z5103 u90 90),Z1167,Z1167⟩,⟨(R u106 Z2163 106),Z6042,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2991 u42 42),Z6841,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4144,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1394,(R (R Z5374 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2342,(R Z6194 u18 18),Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z7057,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨Z1546,(R (R Z5588 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7232 u18 18),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7604,(R u65 Z69 65)⟩,⟨(R u84 Z1012 84),(R Z4825 u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5871,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6630,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,Z7826,(R u15 Z315 15)⟩,⟨(R u24 Z1197 24),Z5147,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2179 106),Z6072,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3056 127),(R Z6906 u18 18),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4270,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5417,Z1452,Z1452⟩,⟨(R u106 Z2380 106),(R Z6218 u18 18),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3219,Z7118,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4572 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u24 Z1617 24),(R (R Z5668 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6468,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3376,(R Z7256 u18 18),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7662,(R u65 Z128 65)⟩,⟨Z1053,(R (R Z4863 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨Z2855,Z6676,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z365 24),Z3882,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),Z5183,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2204,(R Z6102 u18 18),Z2204,Z2204⟩,⟨Z3094,Z6943,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z606 76),Z4356,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1499,Z5462,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6255,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7163,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4688,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,Z5739,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6507,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R Z7277 u18 18),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,Z7355,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4765,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,(R (R Z5780 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2694 u100 100),Z6556,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3749,Z7713,(R u65 Z221 65)⟩,⟨(R u118 Z1111 118),Z4902,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R Z2105 u42 42),Z6020,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6759 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,⟨Z1363,(R Z5336 u90 90),Z1363,Z1363⟩,⟨(R u76 Z2278 76),Z6166,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3128 63),(R Z7040 u18 18),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1519,Z1519⟩,⟨Z2505,Z6316,Z2505,Z2505⟩,⟨(R u63 Z3274 63),(R Z7215 u18 18),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7567,Z35⟩,⟨(R u84 Z950 84),Z4809,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5854,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6600,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3794,Z7753,(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z5110 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2167 106),Z6054,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3002,Z6886,Z3002,Z3002⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4168,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1407,(R (R Z5379 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2347,(R Z6198 u18 18),Z2347,Z2347⟩,⟨Z3189,Z7071,Z3189,Z3189⟩⟩,⟨⟨Z705,Z4512,Z705,Z705⟩,⟨Z1550,(R (R Z5609 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u113 Z2532 113),Z6424,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7238 u18 18),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7622,Z88⟩,⟨(R (R u84 Z1019 84) u88 88),Z4835,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1980,Z5914,Z1980,Z1980⟩,⟨(R u63 Z2815 63),Z6638,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5153 u36 36) u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2183 106),Z6079,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3063 127),(R Z6911 u18 18),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4298,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1469,Z1469⟩,⟨(R u106 Z2386 106),(R Z6230 u18 18),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3223 118),Z7122,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4584 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,Z5694,Z1655,Z1655⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6480,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3403,(R Z7260 u18 18),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z141,Z3701,Z7678,Z141⟩,⟨Z1064,(R (R Z4867 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2040,Z5982,Z2040,Z2040⟩,⟨(R Z2880 u54 54),Z6699,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z390,Z3978,Z390,Z390⟩,⟨Z1289,Z5188,Z1289,Z1289⟩,⟨Z2224,Z6112,Z2224,Z2224⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z610 76),(R Z4376 u90 90),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1503,(R (R Z5472 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6264,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7176 u18 18),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5747,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2633 113),Z6524,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z7283 u18 18),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7429,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5784 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7718,(R u65 Z232 65)⟩,⟨(R u118 Z1121 118),(R (R Z5078 u36 36) u100 100),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u106 Z2112 106),Z6031,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2958 113),Z6817,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5352,Z1369,Z1369⟩,⟨(R u76 Z2287 76),(R Z6174 u18 18),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3151 127),(R Z7044 u18 18),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1529,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z6323,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R Z7220 u18 18),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7572,(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z4813 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5859,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 Z2790 118),Z6608,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3823,Z7762,(R u102 Z288 102)⟩,⟨Z1181,(R (R Z5117 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u106 Z2171 106),Z6060,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4180,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5404,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2358,(R Z6204 u18 18),Z2358,Z2358⟩,⟨(R Z3201 u54 54),Z7107,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5616 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6440,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7243 u18 18),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,Z7636,(R u1 Z92 1)⟩,⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1990,Z5954,Z1990,Z1990⟩,⟨(R u127 Z2837 127),Z6644,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨(R u106 Z2187 106),Z6087,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3082,(R Z6916 u18 18),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z595 76),Z4308,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1479,Z5440,Z1479,Z1479⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6236,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3240 63),Z7127,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),Z6494,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R Z7266 u18 18),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3722,Z7691,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1074,Z4881,Z1074,Z1074⟩,⟨(R u102 Z2058 102),Z5991,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u118 Z2897 118),(R Z6714 u18 18),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z401,(R Z3996 u90 90),Z401,Z401⟩,⟨Z1295,(R Z5313 u90 90),Z1295,Z1295⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨Z3112,Z6985,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z614 76),(R Z4400 u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1507,Z5507,Z1507,Z1507⟩,⟨Z2467,Z6278,Z2467,Z2467⟩,⟨(R u127 Z3261 127),(R Z7181 u18 18),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),(R (R Z5762 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6535,Z2645,Z2645⟩,⟨Z3506,Z7296,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7343,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4732,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R (R Z5767 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2672 u20 20) u36 36),Z6542,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z179 84),Z3732,Z7700,(R u84 Z179 84)⟩,⟨Z1084,Z4892,Z1084,Z1084⟩,⟨(R u102 Z2071 102),Z6000,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2921 49),Z6736,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,(R (R Z4012 u36 36) u100 100),Z406,Z406⟩,⟨Z1307,Z5324,Z1307,Z1307⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6140,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3119,Z6991,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),(R Z4418 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R Z5531 u90 90),Z1512,Z1512⟩,⟨Z2478,Z6300,Z2478,Z2478⟩,⟨(R u63 Z3267 63),(R Z7193 u18 18),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7440,(R u65 Z27 65)⟩,⟨Z917,Z4796,Z917,Z917⟩,⟨(R u102 Z1906 102),Z5823,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6574,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z247,Z3765,Z7731,Z247⟩,⟨(R u24 Z1133 24),Z5091,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2125,Z6038,Z2125,Z2125⟩,⟨(R Z2986 u42 42),Z6834,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z459,(R Z4136 u90 90),Z459,Z459⟩,⟨Z1390,Z5370,Z1390,Z1390⟩,⟨Z2304,(R Z6188 u18 18),Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z7049 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,Z4492,Z686,Z686⟩,⟨Z1540,(R Z5577 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2525 113),Z6348,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z7229 u18 18),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7590,(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R Z4820 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5868,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6620,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨Z300,Z3847,Z7809,Z300⟩,⟨(R u24 Z1191 24),(R (R Z5138 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2176 106),Z6068,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3049 127),(R Z6902 u18 18),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4260 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5413,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2375 106),(R Z6212 u18 18),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u118 Z3214 118),Z7114,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z722,(R (R Z4560 u36 36) u100 100),Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5658,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6456,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7250 u18 18),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,Z7642,(R u65 Z118 65)⟩,⟨Z1048,Z4858,Z1048,Z1048⟩,⟨Z2025,(R Z5962 u18 18),Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z6664,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨Z1277,Z5179,Z1277,Z1277⟩,⟨Z2193,Z6098,Z2193,Z2193⟩,⟨Z3088,Z6936,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4332 u36 36) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1495,Z5458,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6250,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7148,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6503,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7273 u18 18),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7349,(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z4758 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2686 84),Z6548,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3742,Z7707,(R u1 Z200 1)⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6751 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R Z5329 u90 90),Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6152,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3123,Z7027,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4432 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5541 u90 90),Z1516,Z1516⟩,⟨Z2502,Z6310,Z2502,Z2502⟩,⟨(R u63 Z3271 63),(R Z7197 u18 18),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7456,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z4802,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1955 102),Z5835,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z6588,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3773,Z7748,(R Z270 u38 38)⟩,⟨Z1168,(R Z5104 u90 90),Z1168,Z1168⟩,⟨(R u106 Z2164 106),Z6043,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨(R Z484 u42 42),Z4146,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,(R (R Z5376 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2343,(R Z6195 u18 18),Z2343,Z2343⟩,⟨Z3177,Z7063,Z3177,Z3177⟩⟩,⟨⟨Z691,Z4504,Z691,Z691⟩,⟨(R Z1547 u90 90),(R (R Z5598 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2529 113),Z6412,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7233 u18 18),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7611,(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),Z4827,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1972 102),Z5882,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u118 Z2801 118),Z6631,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3859,Z7831,(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R (R Z5149 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2180 106),Z6074,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3057 127),(R Z6907 u18 18),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4274 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5418 u90 90),Z1464,Z1464⟩,⟨(R u106 Z2381 106),(R Z6220 u18 18),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u118 Z3220 118),Z7119,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4576 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R (R Z5669 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6472,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7257 u18 18),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,Z7668,(R u65 Z129 65)⟩,⟨Z1057,(R (R Z4864 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨Z2859,Z6680,Z2859,Z2859⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R Z1285 u90 90),Z5184,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2210,(R Z6104 u18 18),Z2210,Z2210⟩,⟨Z3096,Z6959,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z607 76),Z4364,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6256,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7169,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4692,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5740,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2623 113),Z6508,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7278 u18 18),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z7412,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4766,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5781 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,Z6558,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z7714,(R u65 Z225 65)⟩,⟨(R u118 Z1112 118),Z4903,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2107 u42 42),Z6026,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6763 u18 18),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5337 u90 90),Z1364,Z1364⟩,⟨(R u106 Z2280 106),Z6168,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3136 63),(R Z7041 u18 18),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6318,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7216 u18 18),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7568,(R u1 Z36 1)⟩,⟨(R u84 Z951 84),Z4810,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1959 102),Z5856,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6602,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u102 Z283 102),Z3797,Z7754,(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R Z5111 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2168 106),Z6056,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),Z6889,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4172,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1425 84),(R (R Z5380 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2348,(R Z6200 u18 18),Z2348,Z2348⟩,⟨Z3196,Z7077,Z3196,Z3196⟩⟩,⟨⟨Z711,(R (R Z4514 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1551 u90 90),(R (R Z5613 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),Z6428,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7239 u18 18),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7631,(R u1 Z89 1)⟩,⟨(R u84 Z1020 84),Z4836,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1981,Z5922,Z1981,Z1981⟩,⟨(R u63 Z2820 63),Z6639,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R (R Z5154 u36 36) u100 100),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R u106 Z2184 106),Z6080,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3068,(R Z6912 u18 18),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4300,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z5428 u90 90),Z1470,Z1470⟩,⟨(R u106 Z2387 106),(R Z6231 u18 18),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3226,Z7123,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4588 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z5701,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6482,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3412,(R Z7261 u18 18),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3703,Z7679,(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,Z4877,Z1070,Z1070⟩,⟨Z2050,Z5984,Z2050,Z2050⟩,⟨(R u118 Z2886 118),Z6700,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z392,Z3980,Z392,Z392⟩,⟨Z1291,Z5190,Z1291,Z1291⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3108,Z6978,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z611 76),(R Z4378 u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1504,Z5496,Z1504,Z1504⟩,⟨Z2454,Z6268,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z7177 u18 18),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4710,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5749,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6531,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R Z7286 u18 18),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7434,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4786,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R (R Z5785 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2724 u54 54),Z6567,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,Z7722,(R u65 Z237 65)⟩,⟨(R u118 Z1122 118),Z5083,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u106 Z2113 106),Z6032,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2961,Z6818,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5353 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2295,(R Z6176 u18 18),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7045 u18 18),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨Z1530,(R Z5562 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6328,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7221 u18 18),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7577,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z4814 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1963 102),Z5863,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6612,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u102 Z289 102),Z3829,Z7771,(R u102 Z289 102)⟩,⟨(R u24 Z1184 24),Z5127,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2172 106),Z6062,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),Z6896,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4184,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1429 84),Z5405,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2364,(R Z6206 u18 18),Z2364,Z2364⟩,⟨(R Z3203 u54 54),Z7108,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z718,Z4540,Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5639,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6448,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7244 u18 18),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,Z7637,(R u1 Z103 1)⟩,⟨Z1025,Z4853,Z1025,Z1025⟩,⟨Z2001,Z5955,Z2001,Z2001⟩,⟨(R u127 Z2840 127),Z6651,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,Z5167,Z1259,Z1259⟩,⟨(R u106 Z2188 106),Z6088,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3083,Z6917,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z599 76),Z4310,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1480,Z5441,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6242,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3245 63),Z7130,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5712 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6495,Z2594,Z2594⟩,⟨Z3420,(R Z7267 u18 18),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3724,Z7692,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1075,Z4882,Z1075,Z1075⟩,⟨(R u102 Z2059 102),Z5992,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 Z2899 118),Z6716,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z402 u88 88),Z3998,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1298,Z5315,Z1298,Z1298⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨Z3113,Z6986,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z615 76),(R Z4404 u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1508,(R Z5509 u90 90),Z1508,Z1508⟩,⟨Z2469,Z6280,Z2469,Z2469⟩,⟨(R u127 Z3263 127),(R Z7183 u18 18),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4722,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1787 u36 36),(R (R Z5763 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6536,Z2647,Z2647⟩,⟨Z3517,Z7321,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7345,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4752,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1812 u100 100),(R (R Z5774 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6543,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3733,Z7704,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1090 24),Z4895,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z2072 102),Z6002,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2926 49),Z6737,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4018,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1309 u18 18),Z5325,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6143,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3120,Z6994,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z622 15),(R Z4420 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1513,Z1513⟩,⟨Z2479,Z6304,Z2479,Z2479⟩,⟨(R u63 Z3268 63),(R Z7194 u18 18),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z7441,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4797,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6576,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3767,Z7734,Z261⟩,⟨(R u24 Z1135 24),(R (R Z5092 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2128,Z6039,Z2128,Z2128⟩,⟨(R Z2989 u42 42),Z6835,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4140,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1392,Z5371,Z1392,Z1392⟩,⟨Z2312,(R Z6190 u18 18),Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z7052 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4496,Z688,Z688⟩,⟨Z1541,(R Z5581 u90 90),Z1541,Z1541⟩,⟨(R u113 Z2526 113),Z6404,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z7230 u18 18),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7592,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),(R Z4822 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1968 102),Z5869,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 Z2797 118),Z6627,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,Z7811,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z5143,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2177 106),Z6070,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3050 127),(R Z6904 u18 18),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4262,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5414,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u102 Z2376 102),(R Z6214 u18 18),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u118 Z3217 118),Z7115,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z723,(R (R Z4565 u36 36) u100 100),Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5660,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6460,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3373,(R Z7251 u18 18),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7645,(R u65 Z126 65)⟩,⟨Z1051,(R (R Z4860 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2027,(R Z5964 u18 18),Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6669,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨Z1280,Z5180,Z1280,Z1280⟩,⟨Z2197,Z6099,Z2197,Z2197⟩,⟨Z3091,Z6939,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z604 76),Z4340,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1496,Z5460,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6252,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7154,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5726,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7274 u18 18),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7350,(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4763,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R (R Z5778 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u84 Z2688 84),Z6552,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,Z7711,(R u1 Z201 1)⟩,⟨(R u118 Z1109 118),Z4900,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2096,Z6016,Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R Z6753 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4032,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1355,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1355,Z1355⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6156,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3124,(R Z7037 u18 18),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1517,Z1517⟩,⟨Z2503,Z6312,Z2503,Z2503⟩,⟨(R u63 Z3272 63),(R Z7199 u18 18),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,Z7480,(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z4803 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5836,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2745 113),Z6590,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,Z7750,(R Z272 u38 38)⟩,⟨Z1171,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1171,Z1171⟩,⟨(R u106 Z2165 106),Z6051,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2994 106),Z6858,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4152 u36 36) u100 100),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1398,(R (R Z5377 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2344,(R Z6196 u18 18),Z2344,Z2344⟩,⟨Z3183,Z7067,Z3183,Z3183⟩⟩,⟨⟨Z694,Z4508,Z694,Z694⟩,⟨(R Z1548 u90 90),Z5602,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2530 113),Z6416,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7234 u18 18),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7615,(R u65 Z71 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4828 u36 36) u100 100),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1977,(R Z5886 u18 18),Z1977,Z1977⟩,⟨Z2806,Z6632,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3860,Z7847,(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R (R Z5151 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2181 106),Z6075,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z6908 u18 18),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4276 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5419 u90 90),Z1465,Z1465⟩,⟨(R u102 Z2383 102),(R Z6222 u18 18),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u118 Z3221 118),Z7120,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4578 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),(R (R Z5670 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),Z6474,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R Z7258 u18 18),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7670,(R u65 Z130 65)⟩,⟨Z1058,(R (R Z4865 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u24 Z2869 24),Z6688,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u24 Z369 24),Z3885,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),Z5185,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2212,Z6106,Z2212,Z2212⟩,⟨Z3099,Z6970,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z608 76),(R Z4372 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1501,(R (R Z5469 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7171,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5741,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2624 113),Z6512,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R Z7279 u18 18),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7422,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4767,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5782 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),Z6559,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7715,(R u65 Z226 65)⟩,⟨Z1119,Z5073,Z1119,Z1119⟩,⟨(R Z2108 u42 42),Z6028,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),Z6768,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z5339 u90 90),Z1366,Z1366⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6170 u18 18),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3138 63),(R Z7042 u18 18),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1526,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1526,Z1526⟩,⟨(R u49 Z2510 49),Z6320,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R Z7217 u18 18),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7569,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z4811,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5857,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 Z2788 118),Z6603,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3799,Z7759,(R u102 Z286 102)⟩,⟨(R Z1179 u88 88),(R Z5112 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2169 106),Z6058,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3005 106),Z6890,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z496 76),Z4176,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R (R Z5381 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,(R Z6202 u18 18),Z2351,Z2351⟩,⟨(R Z3199 u54 54),Z7081,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z714,(R (R Z4516 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1552 u90 90),(R (R Z5614 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2534 113),Z6436,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7240 u18 18),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7633,(R u1 Z90 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4839 u36 36) u100 100),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1983,Z5930,Z1983,Z1983⟩,⟨(R u63 Z2826 63),Z6640,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5155 u36 36) u100 100),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u106 Z2185 106),Z6083,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3071,(R Z6913 u18 18),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4302,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1471,(R Z5430 u90 90),Z1471,Z1471⟩,⟨(R u102 Z2388 102),(R Z6232 u18 18),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),Z7124,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5704,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6484,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3413,(R Z7264 u18 18),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3706,Z7688,(R (R Z163 u12 12) u36 36)⟩,⟨Z1071,Z4878,Z1071,Z1071⟩,⟨(R (R Z2053 u36 36) u38 38),Z5988,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u118 Z2888 118),Z6706,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z397,Z3986,Z397,Z397⟩,⟨Z1292,Z5191,Z1292,Z1292⟩,⟨Z2237,Z6124,Z2237,Z2237⟩,⟨Z3110,Z6982,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1505,Z5503,Z1505,Z1505⟩,⟨Z2465,Z6272,Z2465,Z2465⟩,⟨(R u127 Z3259 127),(R Z7179 u18 18),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4712,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5750,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2635 113),Z6532,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3503,(R Z7289 u18 18),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7435,(R u65 Z24 65)⟩,⟨(R u84 Z902 84),Z4788,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1899 102),(R (R Z5786 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6568,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,Z7723,(R u65 Z238 65)⟩,⟨(R Z1123 u88 88),Z5084,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u106 Z2115 106),(R Z6034 u18 18),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,Z6824,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5362,Z1382,Z1382⟩,⟨Z2300,(R Z6182 u18 18),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7046 u18 18),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨Z1534,(R Z5563 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2518 49),Z6336,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),(R Z7222 u18 18),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7581,(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R Z4815 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5864,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6615,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u102 Z291 102),Z3830,Z7782,(R u102 Z291 102)⟩,⟨(R u24 Z1185 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2173 106),Z6063,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u63 Z3025 63),Z6897,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨(R u76 Z1430 76),Z5408,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6207 u18 18),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u118 Z3208 118),Z7109,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z719,Z4542,Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5645,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6452,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,(R Z7245 u18 18),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7638,(R u1 Z104 1)⟩,⟨Z1039,Z4855,Z1039,Z1039⟩,⟨Z2002,Z5956,Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z6652,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1260,Z5169,Z1260,Z1260⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨Z3085,Z6921,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z600 76),Z4312,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1481,Z5443,Z1481,Z1481⟩,⟨(R u106 Z2393 106),Z6244,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3247 63),Z7136,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5713 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6496,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R Z7268 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3725,Z7694,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1076,Z4889,Z1076,Z1076⟩,⟨(R u102 Z2060 102),Z5994,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2910 u88 88),Z6720,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z4002,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1300,Z5316,Z1300,Z1300⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨Z3114,Z6987,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z616 76),(R Z4408 u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1509,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1509,Z1509⟩,⟨Z2470,Z6284,Z2470,Z2470⟩,⟨Z3264,(R Z7190 u18 18),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z4724,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),(R (R Z5764 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),Z6538,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3519,Z7325,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31661 ok31661)
