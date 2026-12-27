import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s31227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 9003074065242245660740) (lf 57349)) (node (lf 1826967) (lf 123157785346106) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 122606955348004) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 8560235080896750436360) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731907717) (lf 3293533) (lf 9731907717) (lf 9731907717)) (node (lf 128654538793098) (lf 8265069188806141919290) (lf 128654538793098) (lf 128654538793098)) (node (lf 1843407) (lf 909820589593149482) (lf 1843407) (lf 1843407)) (node (lf 2007157) (lf 828743699055018004) (lf 2007157) (lf 2007157))) (node (node (lf 1187981) (lf 8264843985735028801552) (lf 1187981) (lf 1187981)) (node (lf 135801968418983) (lf 138553498501216) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 882808885621522468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828746454143238280) (lf 9150512885654113337368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472891) (lf 105012755988492) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 6567671468958578475016) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 9002839868166017318962) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 136352864600136) (lf 12953329821) (lf 12953329821)) (node (lf 1044945627757707400) (lf 122609103093796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 8707529812508821061644) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3228009) (lf 5033517067) (lf 5033517067)) (node (lf 1581231) (lf 119859653066816) (lf 1581231) (lf 1581231)) (node (lf 1522266157846519826) (lf 990896933328093234) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8121147479) (lf 9002812830075578630164) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 8265006115321614434320) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 122609103093823) (lf 1515703) (lf 1515703)) (node (lf 1567320846287716380) (lf 1004418178912763974) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719069) (lf 7231889380094826070054) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 113260167282716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 1004411577950584844) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 8559955857719852957704) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 9002857885863061717048) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 1324087980348203014) (lf 123159932829786) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1663173) (lf 860280998456541222) (lf 1663173) (lf 1663173)) (node (lf 1657395039200706664) (lf 8560090967907697573900) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1206980094170578948) (lf 3195253) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 909828286174543928) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 9002893894868871446548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312389) (lf 95667712540696) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184537) (lf 801715506838388744) (lf 136902151184537) (lf 136902151184537)) (node (lf 778327) (lf 1044946171204460618) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 7453367402570055188518) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 109961632350236) (lf 103914386186389) (lf 103914386186389)) (node (lf 178127595151364) (lf 105013292859412) (lf 178127595151364) (lf 178127595151364)) (node (lf 13282196226605860044872) (lf 7231925392399170682888) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457297) (lf 8707809059874974351416) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 11208417415) (lf 11208417415)) (node (lf 1908921) (lf 8855301946572114755638) (lf 1908921) (lf 1908921)) (node (lf 14832672909) (lf 1004418176765280294) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 134153036562610) (lf 8043744299713359953998) (lf 134153036562610) (lf 134153036562610)) (node (lf 8120967241) (lf 909830485197799484) (lf 8120967241) (lf 8120967241)) (node (lf 1153058410180968632) (lf 846767993437601828) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 990896930509520904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1044957723861254236) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 8117414162626811232298) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 1425454) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 1004413777510744084) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 8560136001704948105224) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 9002920938456868274236) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 9003056051943247773766) (lf 155655)) (node (lf 2214830105) (lf 113262583201856) (lf 2214830105) (lf 2214830105)) (node (lf 7047028745) (lf 101161445556260) (lf 7047028745) (lf 7047028745)) (node (lf 1639378441399517284) (lf 8707908112678497615880) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268844169) (lf 3408225) (lf 10268844169) (lf 10268844169)) (node (lf 25841409253391) (lf 8855419042361449857082) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174932169) (lf 1044957720505810986) (lf 16174932169) (lf 16174932169)) (node (lf 1675405039932162148) (lf 1098959680723779604) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 8265123247394833252438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 1044942872669577284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1062952873400696868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 131951596797976) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 1004393985764278284) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 7305541231908302716936) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 8707746006181656166450) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 15100813465) (lf 123159127523406) (lf 15100813465) (lf 15100813465)) (node (lf 1486237360290619402) (lf 120959097602084) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040943791) (lf 882782497342259212) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3260781) (lf 13624254603) (lf 13624254603)) (node (lf 1581201) (lf 8855446067257749012544) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 1062954527366152242) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 8117396136133673811988) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 8265069165716397735952) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184567) (lf 860264503768612872) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 1044943972181205062) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 9002812839971183280166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537051025421) (lf 123155772080156) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 945860934504169484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 846751500763168776) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 8117450199120411656248) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (node (lf 14832722117) (lf 860288695038050342) (lf 14832722117) (lf 14832722117)) (node (lf 1974511) (lf 7453313345080875483148) (lf 1974511) (lf 1974511))) (node (node (lf 10537279629) (lf 3342709) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 9150548940839411433544) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116066455) (lf 1004423675531460664) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034793) (lf 8707754996888236507156) (lf 8658034793) (lf 8658034793))) (node (node (lf 5838675991) (lf 109961363914776) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 860290892048072712) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1062972121162809418) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 9002902911963730853926) (lf 909407) (lf 909407))) (node (node (lf 103914654638229) (lf 117658213859356) (lf 103914654638229) (lf 103914654638229)) (node (lf 125357748953220) (lf 1004393986301149204) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257865) (lf 9002812823478508863496) (lf 15638257865) (lf 15638257865)) (node (lf 3277077) (lf 8707908139066776682552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 113261912113206) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1044957720237375526) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 9002893890470824935436) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 9150593980134220103758) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272712) (lf 1044940129527726140) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8255332411) (lf 1062942977795899428) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 7379562404179991855128) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 1044940126038065160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1098999263142862940) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 8707746001783609655338) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 102266795671606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 990873288258060308) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 8117450172732132589576) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 8707908141265799938108) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 8707908148962381332554) (lf 1138821)) (node (lf 2214797329) (lf 131954281152576) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 107764957872164) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 6124985642184786214924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1646737) (lf 882810542271004722) (lf 1646737) (lf 1646737)) (node (lf 16712114419) (lf 7231871355800711905300) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 119856431841296) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 9150666047623862812768) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1062972120760156228) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1062957271447273508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 9150548914451132366872) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 860288693293219852) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9002641686692668473352) (lf 16443547845) (lf 16443547845)) (node (lf 9482761497348356702400) (lf 9002920932959310135346) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 19596091396) (lf 1785946) (lf 19596091396) (lf 19596091396)) (node (lf 14698537163) (lf 127550328922148) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 7231871351402665394188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (node (lf 133055269986450) (lf 1098976173398679602) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577880247) (lf 7453331363877431509012) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891726479364) (lf 123154966773776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 1004384089891045384) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 1062972120894373958) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 8117396146029278461990) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 102265050841116) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559201) (lf 1004423672578670604) (lf 12953559201) (lf 12953559201)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 8117459206319666413624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 15503646887) (lf 105564793733166) (lf 15503646887) (lf 15503646887)) (node (lf 15906463885) (lf 882810541465698342) (lf 15906463885) (lf 15906463885)) (node (lf 17248952557) (lf 8707691942095406694412) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 3539321) (lf 5301739535) (lf 5301739535)) (node (lf 12685041813) (lf 9150593976835685220424) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553853078) (lf 1062950674377728056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 9002920916466635718676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 123155503644696) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 891817738707189768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321697) (lf 1004423677276291154) (lf 6510321697) (lf 6510321697)) (node (lf 2105583) (lf 9003074048749571244070) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 136349911810076) (lf 121508719730837) (lf 121508719730837)) (node (lf 43435608825863) (lf 828743701672427540) (lf 43435608825863) (lf 43435608825863)) (node (lf 16712081641) (lf 7453313342881852227592) (lf 16712081641) (lf 16712081641)) (node (lf 3375389) (lf 8560172059089269456956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1342130966160039946) (lf 123157516910646) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12322920488879339945998) (lf 1099000915765919782) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 6715299469142098378768) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508503) (lf 136353804124246) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278219) (lf 891820491177246788) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 882806686598234148) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 8265006119719660945432) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 1062924286098661384) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319460) (lf 1062977070374420584) (lf 133056612319460) (lf 133056612319460)) (node (lf 8658034801) (lf 8560199070791429079082) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1490998) (lf 1564833) (lf 1564833)) (node (lf 1035945575462789254) (lf 1044957719029415956) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726059) (lf 7453376393276635529224) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8707908158857985982556) (lf 1204363)) (node (lf 6509830161) (lf 1638472) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 108858027065380) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 8043708263219759530048) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 1004411580500721714) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 6789167512429386874900) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 7084369458605781860368) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695606) (lf 122606687084582) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725987057693) (lf 909835989198389318) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 1098999263142838308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 9150593950447406153752) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 882782499154460684) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 6936642379230459625480) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 9003056040948131495986) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 160535408844804) (lf 2064508) (lf 160535408844804) (lf 160535408844804)) (node (lf 14698504331) (lf 129757338239012) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 7231889365801174908940) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 1378164162030911539) (lf 8265069196502723313736) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 5839151175) (lf 882806688410271800) (lf 5839151175) (lf 5839151175)) (node (lf 9150697582724241866934) (lf 7305793440084505690132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 7084252369413516525592) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 860278797419986952) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 990902981514461258) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 8117414160427787976742) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85835946946058649289785356) (lf 105563585773596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178127595176005) (lf 1062954524816015372) (lf 178127595176005) (lf 178127595176005)) (node (lf 108807751488355205487820872) (lf 7305676339897124077576) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326221) (lf 8560199078488010473528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 1908903) (lf 7600923349557583544374) (lf 1908903) (lf 1908903)) (node (lf 1941725) (lf 909832139229970470) (lf 1941725) (lf 1941725)) (node (lf 2105585) (lf 8560136003903971360780) (lf 2105585) (lf 2105585))) (node (node (lf 5301723143) (lf 3416479) (lf 5301723143) (lf 5301723143)) (node (lf 16443220153) (lf 123159127523406) (lf 16443220153) (lf 16443220153)) (node (lf 6510272537) (lf 882808887433527356) (lf 6510272537) (lf 6510272537)) (node (lf 9445854497302812360888) (lf 8707908119275567382548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 7379517368183718068248) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 909801897895477256) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1062972121699680338) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7453313361573549899818) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 100067235512366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106405347334) (lf 1004410478975811604) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 7231970428395444469768) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 8117459208518689669180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3539291) (lf 9731907719) (lf 9731907719)) (node (lf 129204361715851) (lf 9150593966940080570422) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714439) (lf 882798991828877354) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 9003001976861882023948) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 8264825971336519286800) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694859) (lf 909834883244310596) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 990893079265738788) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 8265042148516679974936) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656064114716) (lf 1099000913752653832) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258149) (lf 1099008059235991647) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 8707908131370195288106) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 105565599039546) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 1099000914557960212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 9002902895471056437256) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 9002920942854914785348) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 8560280150977884684358) (lf 90117)) (node (lf 1564815) (lf 131953878499386) (lf 1564815) (lf 1564815)) (node (lf 7047028805) (lf 105015306240036) (lf 7047028805) (lf 7047028805)) (node (lf 13429788193594314408036) (lf 8560280116893024223240) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268778629) (lf 3342685) (lf 10268778629) (lf 10268778629)) (node (lf 128655344099466) (lf 119859250413626) (lf 128655344099466) (lf 128655344099466)) (node (lf 1974479) (lf 990885382885965866) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 846758097832935444) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187977) (lf 100065222246416) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 136355548954736) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 990899676537126980) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 891816085010481188) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 828750302635278472) (lf 117657945423896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107357) (lf 76972189581324) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 7305793456577180106802) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 138551887888456) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 115461539381284) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 9002677717688710758412) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (node (lf 1522279351986053138) (lf 1004423675128807474) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 8121147447) (lf 6936804515414115024916) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 9150449830861283524624) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 122610311200831) (lf 12416639129) (lf 12416639129)) (node (lf 1567320846489067548) (lf 990900782491205702) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224719037) (lf 7453250308979743342630) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 1277980) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 909832137485139980) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164197927) (lf 138553095848026) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1810635) (lf 1004396186532397094) (lf 1810635) (lf 1810635)) (node (lf 132507192107241) (lf 8707664920497642422284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1206980094371930116) (lf 3228021) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1004413779926663224) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131113) (lf 7453376399873705295892) (lf 8121131113) (lf 8121131113))) (node (node (lf 702645114753925252) (lf 100065759117336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622809) (lf 1004400582565707784) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 1044957722653294666) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 8117450189224807006246) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 8265042150715703230492) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369576645) (lf 81370236092436) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 8117369107938839773192) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490065) (lf 8560280143281303289912) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 13355901063) (lf 13355901063)) (node (lf 1908873) (lf 7896107283534492270646) (lf 1908873) (lf 1908873)) (node (lf 15906414733) (lf 990896932522786854) (lf 15906414733) (lf 15906414733)) (node (lf 7986896979) (lf 8117450174931155845132) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 134152768077972) (lf 8265105228598277226574) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510157849) (lf 1004418178241675324) (lf 6510157849) (lf 6510157849)) (node (lf 8389615707) (lf 882796790993436708) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 7084387477402337886232) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 990866691188293640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1594336947366314084) (lf 1062970465587028060) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2023615) (lf 7305793452179133595690) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 117659421818926) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 945837291984273428) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 8707709954294892953608) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 8560280145480326545468) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 9003074066341757288518) (lf 155659)) (node (lf 2214830097) (lf 1572928) (lf 2214830097) (lf 2214830097)) (node (lf 12101532526851584983048) (lf 122607894986788) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1639378441600868452) (lf 9003056017858387312648) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 9150566947541339553850) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079631) (lf 1062972119015325738) (lf 16175079631) (lf 16175079631)) (node (lf 1675407238955417700) (lf 6567788569145960087572) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 9150566962934502342742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1044957722250641476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1098981670956531748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 136349643374616) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 860280996711710732) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 8117197971152999383048) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 12953329809) (lf 136353267253326) (lf 12953329809) (lf 12953329809)) (node (lf 1486246156383641610) (lf 120952655151140) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040911055) (lf 1044912086343516172) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 1974465) (lf 9150593972437638709312) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 1062972119552196658) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 8560117993903508357140) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 9150512881256066826256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 630578720997998600) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 1044957722384859206) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 7231952430489609371686) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 1004418175020449804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 882780298319003656) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 138555109113976) (lf 11745419399) (lf 11745419399)) (node (lf 13624713357) (lf 1004403883113906214) (lf 13624713357) (lf 13624713357)) (node (lf 16175177961) (lf 7748461250260765179916) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 12685090995) (lf 8265123239698251857992) (lf 12685090995) (lf 12685090995)) (node (lf 1108007568553951430) (lf 1044940129259290680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621024313) (lf 8117477200926966628372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3691175955) (lf 113259898847256) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 882810539452432392) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 1098989372571549770) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 9002920926362240368678) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 119857237147676) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1004396185324437524) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 6936804508817045258248) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293461) (lf 9003074058645175894072) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 13745036271623) (lf 13745036271623)) (node (lf 58827831894059) (lf 8265069186607118663734) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 1062954526560845862) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 7453376395475658784780) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 119861129461846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145536024) (lf 1044957721713770556) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 8255135803) (lf 882803388063301668) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893641) (lf 7600923333064909127704) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1044909887320743944) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1099000919389798492) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 9002893906963499352106) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 105565330604086) (lf 1319067) (lf 1319067)) (node (lf 1035945575865450695) (lf 1004423673115541524) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 9003056046445689634876) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 9003056054142271029322) (lf 1204357)) (node (lf 4362346521) (lf 136352327729216) (lf 4362346521) (lf 4362346521)) (node (lf 15638012103) (lf 107758515421220) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 6789068428839538032652) (lf 16980517101) (lf 16980517101))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 8265042170506912530496) (lf 11745452199) (lf 11745452199)) (node (lf 1974497) (lf 882803389875388466) (lf 1974497) (lf 1974497)) (node (lf 16980549875) (lf 7453232284685629177876) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 123154966773776) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 105012488036360) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 1098986074036666436) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1098986069003108388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 8265123213309972791320) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 1004403881369075724) (lf 532543) (lf 532543)) (node (lf 1099008067021611204) (lf 666607514057605128) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162371) (lf 8560280139982768406578) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 19596607525) (lf 1835104) (lf 19596607525) (lf 19596607525)) (node (lf 15772278987) (lf 127558314950692) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 8117315066942334484492) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 113263120072776) (lf 32439284424723) (lf 32439284424723)) (node (lf 133055538421906) (lf 846777891391242296) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577781975) (lf 8117414150532183326740) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243008891927830532) (lf 136349106503696) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12953526425) (lf 105012487553032) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 1099000917913403462) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 8707691956389057855526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 8264979100320919928860) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559293) (lf 1044940126306500620) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8560181064089500958776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 119858445107246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810629) (lf 882796792805621798) (lf 1810629) (lf 1810629)) (node (lf 1974509) (lf 9002839847275296391180) (lf 1974509) (lf 1974509))) (node (node (lf 3154239499) (lf 3187075) (lf 3154239499) (lf 3154239499)) (node (lf 16443220147) (lf 9298167929425630068808) (lf 16443220147) (lf 16443220147)) (node (lf 9076798001593970114710) (lf 1062972119954849848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 8560280123490093989908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282175639) (lf 131951596797976) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 891787499385962504) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1044950569250971730) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 7231925411090868355114) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 138548935098396) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834057990151) (lf 860290892853379092) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145161) (lf 8117396129536604045320) (lf 16175145161) (lf 16175145161)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143286557491204) (lf 3359067) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130966965346314) (lf 136351656640566) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12322920488879339913230) (lf 860285396771553322) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 8560199054298754662412) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 7084234350616960499728) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278171) (lf 891820484734795844) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 891813885987192868) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 8855301930079440338968) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 1062972116733624328) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1099005865245966440) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 8707773023381373927466) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 123157516910646) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442438) (lf 1062954525352886292) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943819) (lf 8117459179931387346952) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 8707755023276515573828) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 80273610948740) (lf 3391803) (lf 9003056064037875679324) (lf 80273610948740)) (node (lf 6510092321) (lf 119860189937736) (lf 6510092321) (lf 6510092321)) (node (lf 13490495625) (lf 122608834625572) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 7453151215494289850380) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 16040452263) (lf 8265069192104676802624) (lf 16040452263) (lf 16040452263)) (node (lf 63227757748243) (lf 909832140035276850) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 7231889370199221420052) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 100065222246416) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262908952) (lf 105014501302310) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1567320846489067610) (lf 909835982755938374) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245757) (lf 1062977062656868388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 9150666008041444212760) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1004410478438940684) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 9003074055346641010738) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 134153237332004) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662171752) (lf 7453250294686092181516) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1378164161762451474) (lf 117661166649416) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 7986667603) (lf 1004410481391730744) (lf 7986667603) (lf 7986667603)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 1004393985495842824) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 8707709970787567370278) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 8265006121918684200988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178125716103172) (lf 1062926485121916940) (lf 178125716103172) (lf 178125716103172)) (node (lf 13282196226605860044900) (lf 7453250292487068925960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375377) (lf 8707773031077955321912) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 1810573) (lf 909818390569893926) (lf 1810573) (lf 1810573)) (node (lf 1990771) (lf 8707709956493916209164) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3473789) (lf 5301985295) (lf 5301985295)) (node (lf 16443187349) (lf 131955220676686) (lf 16443187349) (lf 16443187349)) (node (lf 8120885321) (lf 1004410481660166204) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410315284664) (lf 9003056024455457079316) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 7600878297068635340824) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1004413776705437704) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 8560118005998136262698) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 102266258800686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504451858438) (lf 891794096455729172) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8255283307) (lf 7305757404690416893960) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 8560181066288524214332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778631) (lf 3178845) (lf 10268778631) (lf 10268778631)) (node (lf 129205167022219) (lf 9150666024534118629430) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165199) (lf 1004410480452206634) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 9150269686876188377104) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1004413780731969604) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 1044936275599491108) (lf 16846250171) (lf 16846250171))) (node (node (lf 6789122479188201341064) (lf 9150485864056349065240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1423205656265465884) (lf 860268902083624972) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 9003074050948594499626) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 109963645616186) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 105014500835364) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 8560199052099731406856) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 9003002007648207601732) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 8707854103567829532742) (lf 155653)) (node (lf 8191210140627507527822) (lf 136351925076026) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899512329) (lf 122607492284452) (lf 4899512329) (lf 4899512329)) (node (lf 1639371844329750628) (lf 8707854069482969071624) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944579064422538) (lf 123157785346106) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695889) (lf 1004423674591936554) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681444) (lf 882786895388770324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1319057) (lf 102264245534736) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 1004423676336767044) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 990895278289027108) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 828750302635262088) (lf 119856968712216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091067) (lf 860278797688422412) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 8117450195821876772914) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 1687630) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 115455096930340) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 828739301008506892) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 136352327729216) (lf 1974447) (lf 1974447)) (node (lf 1522279352254488594) (lf 1044940128856637490) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 7986667575) (lf 7231952420594004721684) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 109960827043856) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 127558314950719) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1004423676470984774) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 7231925408891845099558) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779568160) (lf 909804096918732812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 7453367412465659838520) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368627269638) (lf 131956428636256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1941707) (lf 860285396503117862) (lf 1941707) (lf 1941707)) (node (lf 16175194349) (lf 9002812825677532119052) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940491) (lf 3277173) (lf 9731940491) (lf 9731940491)) (node (lf 12550824083) (lf 8043744296414825070664) (lf 12550824083) (lf 12550824083)) (node (lf 135804116164807) (lf 1004418177973239864) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 8117459186528457113620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 102264782405656) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 860288693024784392) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1062960575552520266) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 8707745999584586399782) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 113260167282716) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 122605478903828) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 8560090965708674318344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 8707854095871248138296) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (node (lf 15637880969) (lf 8043681236124437119030) (lf 15637880969) (lf 15637880969)) (node (lf 15906611341) (lf 1004423674323501094) (lf 15906611341) (lf 15906611341)) (node (lf 7986896947) (lf 8560172032700990390284) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 134153036513428) (lf 8265123242996786741326) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120967193) (lf 990895278490615868) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 828755793682972708) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910037) (lf 7379535382582227583000) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 1004423672310235144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1062972122370768988) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 7453367404769078444074) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 123156980039726) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 1004418175557320724) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 7305793433487435923464) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 8707854098070271393852) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1161938600137375748) (lf 3359031) (lf 8560280153176907939914) (lf 1161938600137375748)) (node (lf 4362346525) (lf 117660629778496) (lf 4362346525) (lf 4362346525)) (node (lf 13490512069) (lf 105015977410596) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 9003074032256896827400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490069641) (lf 3490145) (lf 13490069641) (lf 13490069641)) (node (lf 11142112669538808283150) (lf 9298167921729048674362) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843401) (lf 1098983323848310826) (lf 1843401) (lf 1843401)) (node (lf 1675407239156768868) (lf 6789149498030877360148) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3422740499) (lf 1179664) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 9150593984532266614870) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1062957277017636932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 891820483057057828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 138548666662936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 765688908842614796) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 9002902918560800620594) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 138552290541646) (lf 15101075617) (lf 15101075617)) (node (lf 1486246157188947978) (lf 122610311200804) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040911023) (lf 6789149493632830849036) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 1974417) (lf 9298167925027583557696) (lf 1974417) (lf 1974417)) (node (lf 133055538446547) (lf 1098976173398417458) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712130743) (lf 8707691946493453205524) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891927830546) (lf 117657408552976) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16711622839) (lf 860268901815189512) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1062958376529264710) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 7453313359374526644262) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477269) (lf 138548935098396) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806492703664705568800) (lf 990896930777956364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 891787497707962376) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 8707746009480191049784) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 100067235512366) (lf 15503581351) (lf 15503581351)) (node (lf 15906611403) (lf 860290894061338662) (lf 15906611403) (lf 15906611403)) (node (lf 16175177961) (lf 8117396131735627300876) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 3424633) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606357) (lf 9150566955237920948296) (lf 12416606357) (lf 12416606357)) (node (lf 999917328870719638) (lf 1044936275599810616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 8560199058696801173524) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 1245208) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 882780300131205128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1098989367538212938) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 8707854085975643488294) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 801722103908155412) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 7231952413996934955016) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 7305793462074738245692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342104577880973322) (lf 9150512902146787754038) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 43435743043599) (lf 1062972118746890278) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 5756068777307456864272) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796951) (lf 123159664394326) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956272664) (lf 1062954528037240892) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599027) (lf 1098976173398310948) (lf 16980599027) (lf 16980599027))) (node (node (lf 3825410069) (lf 105563317338136) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026781) (lf 1044957718224109576) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1062977068226936936) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 7453376411968333201450) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 109963377180726) (lf 1319063) (lf 1319063)) (node (lf 963883583378350214) (lf 1044940126843371540) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 8707745983091911983112) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 9003074060844199149628) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 9003074068540780544074) (lf 1138823)) (node (lf 6509830169) (lf 138551351017536) (lf 6509830169) (lf 6509830169)) (node (lf 13490512009) (lf 122608700391460) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 9150485886046581620800) (lf 11745452175) (lf 11745452175)) (node (lf 1843345) (lf 1004410480989077554) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 8117315071340380995604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 122605479125012) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 1098986069003329604) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 1044943972181000228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 9150566928849641881624) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 860290892316508172) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 6272559592575707807752) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 9003001997752602951730) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 160535408844804) (lf 1966192) (lf 160535408844804) (lf 160535408844804)) (node (lf 13893197963) (lf 129755190755364) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946281) (lf 8707610877302113878028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 7896134315027861192776) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113170) (lf 882806686598291512) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577781943) (lf 8560136008302017871892) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 138548129792016) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688377) (lf 74773166325768) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 945866978798223434) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 7231970444888118886438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 9150422815860589019164) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 1044912086343999500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 6789167505832317108232) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 8707755016679445807160) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 102266795671606) (lf 1515687) (lf 1515687)) (node (lf 1941701) (lf 1004410480183771174) (lf 1941701) (lf 1941701)) (node (lf 17248952553) (lf 7231970430594467725324) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723147) (lf 3219847) (lf 5301723147) (lf 5301723147)) (node (lf 16443138197) (lf 117661569302606) (lf 16443138197) (lf 16443138197)) (node (lf 6510272585) (lf 1099000916973879352) (lf 6510272585) (lf 6510272585)) (node (lf 136905641238713) (lf 8707854076080038838292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429659287) (lf 136349643374616) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 1004411577682149384) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 1044957723190165586) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 9298167905236374257692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854519879) (lf 882810540257738772) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16712016073) (lf 8707691939896383438856) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 9002893916859104002108) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143287027277830) (lf 3440987) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893198023) (lf 860290894329774122) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 8560280119092047478796) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 7379382255796850196496) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258023) (lf 123159932829786) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1004411581708681284) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 909828284765110308) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423172670715281436) (lf 1098983321566609416) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852597349) (lf 1099005867393450088) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 9002920928561263624234) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 131953610063926) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1062930883168428052) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8560181037701221892104) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 9002902928456405270596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1089541) (lf 3506491) (lf 9003074078436385194076) (lf 1089541)) (node (lf 10805813401) (lf 123158724870216) (lf 10805813401) (lf 10805813401)) (node (lf 128106595131529) (lf 111063492804644) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 8117234002149041668108) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 9150512907644345892928) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026183699) (lf 1004413779524010034) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863588) (lf 7231925398996240449556) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 9150404794865009737744) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695576) (lf 107764958093380) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1567305453124927516) (lf 1004413780866187334) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067180221) (lf 1099005860212703268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 100066027552796) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 891817738975625228) (lf 1564859) (lf 1564859)) (node (lf 7449927719) (lf 7453151213295266594824) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 7231970454783723536440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 136353804124246) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 134148203995172) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 6789203536828359393292) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1378164162030886930) (lf 119860189937736) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 5839151127) (lf 891813887665029176) (lf 5839151127) (lf 5839151127)) (node (lf 8121147497) (lf 8560172037099036901396) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537345173) (lf 8264843990133075312664) (lf 10537345173) (lf 10537345173)) (node (lf 12953526425) (lf 860280996443275272) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 1004423676739420234) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 9002857875967457067046) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 9150449837458353291292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259681832964) (lf 1098983321835044876) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282160193960349040712) (lf 8560054936911655288840) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408145) (lf 9002920936257845018680) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 8043645207327418089526) (lf 15637733513) (lf 15637733513)) (node (lf 1941645) (lf 1004413778718703654) (lf 1941645) (lf 1941645)) (node (lf 7986913395) (lf 9002857861673805905932) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 16443220117) (lf 136353267253326) (lf 16443220117) (lf 16443220117)) (node (lf 5839069209) (lf 891816086688284732) (lf 5839069209) (lf 5839069209)) (node (lf 1121531563521933496) (lf 9003074038853966594068) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 100065759117336) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 945830694914506760) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1099000918718709842) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 8707691958588081111082) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 105564793733166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504854511622) (lf 1004411578487455764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315742795) (lf 7453331357280361742344) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 8707755018878469062716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3244381) (lf 110511187370119) (lf 110511187370119)) (node (lf 102266259726474) (lf 8265006138411358617658) (lf 102266259726474) (lf 102266259726474)) (node (lf 8781650092016033906830) (lf 891806191083634730) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 9003056020057410568204) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 7084252365015470014480) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 945863686705791044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1062950674377408548) (lf 16846119099) (lf 16846119099))) (node (node (lf 720660063086346376) (lf 9298059816646293913624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559227) (lf 666609717040283660) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 7231952437086679138354) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 113262180548666) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 122606686879780) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 8707773004689676255240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 8707908145663846449220) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 8707908146763358076998) (lf 90119)) (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 105015708942372) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441600868458) (lf 9003001974662858768392) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 15101190345) (lf 1044940128319766570) (lf 15101190345) (lf 15101190345)) (node (lf 1675407239156768882) (lf 1044916484390027284) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1204243) (lf 105562780467216) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1044942878508122180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492541) (lf 1044938474622779428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959660571) (lf 123155503644696) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 747674510333100044) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 7231754255613330292744) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 8560172053591711318066) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 119860592590926) (lf 12953329817) (lf 12953329817)) (node (lf 1486246157188972619) (lf 122609640030244) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040943823) (lf 846753699786424332) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 12953444497) (lf 138551351017536) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421138) (lf 1044957721042681906) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712130803) (lf 7453313349478921994260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 9150485859658302554128) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 134155384815679) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218715) (lf 1044943978019749958) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 8707664934791293583398) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025429) (lf 119857237147676) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 1004413776973873164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 828737101985251336) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 7748515317645549535288) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 136354475212896) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1663117) (lf 1004400584578973734) (lf 1663117) (lf 1663117)) (node (lf 16175194345) (lf 7231952416195958210572) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246859) (lf 3309941) (lf 10537246859) (lf 10537246859)) (node (lf 16308986035) (lf 8265105225299742343240) (lf 16308986035) (lf 16308986035)) (node (lf 118211661586583) (lf 990893079265796152) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 8560181044298291658772) (lf 8121131065) (lf 8121131065))) (node (node (lf 3691192343) (lf 105563317338136) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 828737104602660872) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1062960569982378058) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 9002893904764476096550) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 8265069172313467502620) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 747678908379611156) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 8707664918298619166728) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 9003002001051137835064) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555698213000) (lf 9150485880549023481910) (lf 127555698213000) (lf 127555698213000)) (node (lf 1062970471896088716) (lf 1044926379995160614) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255332435) (lf 8707745985290935238668) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 3473791) (lf 13892968591) (lf 13892968591)) (node (lf 134153036562580) (lf 8855419053356566134862) (lf 134153036562580) (lf 134153036562580)) (node (lf 8120770585) (lf 1004423675799896124) (lf 8120770585) (lf 8120770585)) (node (lf 8255332443) (lf 909820588183601188) (lf 8255332443) (lf 8255332443))) (node (node (lf 31338296188949) (lf 8043618169236979400728) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150619963546) (lf 1044909887320481800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1098999268176199772) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 8560172049193664806954) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 136351119769646) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 990896931314827284) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 7453367386077380771848) (lf 8255266859) (lf 8255266859)) (node (lf 3195173) (lf 9003002003250161090620) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 9003002010946742485066) (lf 1106053)) (node (lf 6509830173) (lf 123158187999296) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147973) (lf 103360468844580) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 666609713080860684) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 9298276008120105762874) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974473) (lf 860290894866645042) (lf 1974473) (lf 1974473)) (node (lf 139104933028083) (lf 6936723450620822208532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 117657408552976) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 9150593986731289870426) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1062957271447494724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1044942872669356068) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 8265105198911463276568) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 860285394758287372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 8707493781512778776584) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 8560199075189475590194) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 1753174) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519692063694858) (lf 127556167467044) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040714415) (lf 6936723446222775697420) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 9150666030031676768320) (lf 131954281660560) (lf 131954281660560)) (node (lf 119861130453138) (lf 1098983324385181746) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577880279) (lf 7231970434992514236436) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243006692703223812) (lf 119856431841296) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 666607518017028104) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 1062958370959122502) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 7748461264554416341030) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521677) (lf 100066027552796) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559225) (lf 990868890211549196) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 1044909887320260616) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 12282290311) (lf 102266258800686) (lf 12282290311) (lf 12282290311)) (node (lf 14832722061) (lf 882796790993641510) (lf 14832722061) (lf 14832722061)) (node (lf 17248952557) (lf 8560117989505461846028) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 16443187379) (lf 8855446071655795523656) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553951382) (lf 1044957721445335096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 8707773011286746021908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893331) (lf 117657945423896) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1004410478170505224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838173) (lf 1099000918181838922) (lf 8657838173) (lf 8657838173)) (node (lf 2105591) (lf 9003001991155533185062) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 131951865233436) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 1004400583371014164) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241481) (lf 7305739390291907379208) (lf 15638241481) (lf 15638241481)) (node (lf 3277083) (lf 8117450201319434911804) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9739988966106397196292) (lf 3293529) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342130966965370923) (lf 117659958689846) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12322848423038629232654) (lf 1098983323579875366) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846332147) (lf 8707754992490189996044) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784716) (lf 83572547584016) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424767508531) (lf 131955757547606) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 1098983325056270396) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 846777889042399268) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338296188937) (lf 8043645190834743672856) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 1062954524547579912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1062977062656868447) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 8560181056392919564330) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 113261912113206) (lf 1319055) (lf 1319055)) (node (lf 1035941177416278150) (lf 1044916484390510612) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 8117459212916736180292) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 9003074072938827055186) (lf 1204359)) (node (lf 4362346513) (lf 113263120072776) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 108864469516324) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399416036) (lf 7231790286609372577804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812045835) (lf 3260771) (lf 1812045835) (lf 1812045835)) (node (lf 16040452267) (lf 113262583201856) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069697294480) (lf 891810589130145842) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16980582645) (lf 8707610881700160389140) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937331224) (lf 12818571300) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718605853) (lf 1099000917779185732) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1044956066809085988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 9298140881439586730008) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 882810539720867852) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 6789068426640514777096) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 8707908135768241799218) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 160535408844804) (lf 2031736) (lf 160535408844804) (lf 160535408844804)) (node (lf 15772377291) (lf 129749620613156) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186217) (lf 9002758782482003574796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1378133375436873746) (lf 8043708267617806041160) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1761367) (lf 882810542673657912) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8707709960891962720276) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (node (lf 1515673) (lf 122604673597448) (lf 1515673) (lf 1515673)) (node (lf 16980353181) (lf 1004418179181199434) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 7453331373773036159014) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569869) (lf 7379562406379015110684) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 1044957718492545036) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 7231889363602151653384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 8117477220718175928376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 1368201) (lf 7379562420672666271798) (lf 1368201) (lf 1368201)) (node (lf 1613965) (lf 1004411579695415334) (lf 1613965) (lf 1613965)) (node (lf 1974505) (lf 7305757406889440149516) (lf 1974505) (lf 1974505))) (node (node (lf 3154239495) (lf 3391869) (lf 3154239495) (lf 3154239495)) (node (lf 12685090965) (lf 119860592590926) (lf 12685090965) (lf 12685090965)) (node (lf 8120967255) (lf 882810542942093372) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284712) (lf 9003001981259928535060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 909832137216704520) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1062964973599031378) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7231952432688632627242) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 9298275991627431346204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512367419398) (lf 882786897200971796) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9150666052579048063176) (lf 9002839845076273135624) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 7453376421863937851452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143287027277828) (lf 3490139) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 129205167055019) (lf 8855446061760190873654) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197967) (lf 882810541734133802) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 8707854071681992327180) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 83572547584016) (lf 9731956873) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 131956025983066) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 909834889686761540) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 945857082320945188) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 7896107267041817853976) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423205656265465914) (lf 1098953083654496264) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047258181) (lf 1099008064269221996) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 8560280135584721895466) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 136351656640566) (lf 1269903) (lf 1269903)) (node (lf 4899528773) (lf 1062972117538930708) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 8707754990291166740488) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 8560199085085080240196) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 872488965) (lf 3522875) (lf 9003074085033454960744) (lf 872488965)) (node (lf 10805813393) (lf 131954818023496) (lf 10805813393) (lf 10805813393)) (node (lf 15638012041) (lf 111057050353700) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 117660629778496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1522279352254513235) (lf 1004418177570586674) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8121147507) (lf 8560090972305744085012) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 122608834625599) (lf 12953526455) (lf 12953526455)) (node (lf 12839492374438441861148) (lf 945864779774967878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 1099008059235991588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 109961632350236) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 8117233999950018412552) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 8560136028093227171896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212746) (lf 134155384815652) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657395039200723048) (lf 7231925394598193938444) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1206980094371930122) (lf 3178869) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12550856883) (lf 123158724870216) (lf 12550856883) (lf 12550856883)) (node (lf 5839052823) (lf 1004411580903374904) (lf 5839052823) (lf 5839052823)) (node (lf 66528440295481) (lf 8707745989688981749780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876933) (lf 9150287705672744402968) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 860285394489851912) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 1044946177043005514) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 7305793449980110340134) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 7600959364060951412764) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259681832964) (lf 1098955282677751820) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282196222757368004680) (lf 8707628889501600137224) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440913) (lf 8117513249515194957880) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 1515657) (lf 8265006136212335362102) (lf 1515657) (lf 1515657)) (node (lf 15906611397) (lf 945860936248999974) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 7305793435686459179020) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 103366442500244) (lf 138552290541646) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120885273) (lf 909832140706365500) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 828753594659684388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 8264961083723387158552) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1004418174752014344) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 1044956072647655516) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7231970447087142141994) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 113261375242286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 909808494965243924) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 8117414143935113560072) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 8560199080687033729084) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490004103) (lf 3277149) (lf 13490004103) (lf 13490004103)) (node (lf 128655344124075) (lf 9150449853951027707962) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695945) (lf 909832139498405930) (lf 1695945) (lf 1695945)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 85771570872336) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 136354475212896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 945863680263340100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1098979471933243428) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278484) (lf 113259898847256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115557187741) (lf 1004384090159480844) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 630578717038575624) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 8707691962986127622194) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 1523770) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 105014769303588) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 9002920909869565952008) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 9003056050843736145988) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p31227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ba3dbc8850f6d219e4428866916f22e445b485b9172216a425c8cf109522be46c88d69037236440d489591c622523d0c8e30f4121ce471887290b3238c42c481991c62062406c8e310190636457818c918b22bc462487f915e21fa436c8af10d920864578820902f22bc40b487d919621f2428c8cb10a11ece46587b290d72354435481591aa20523f1c8d30fc51e4e469879290c3234c430474b91ce1d2a44dc8eb0e952266474874a912f23943a5489591c21d2a2b1c8970ac5224e44a85628fc7224c2b147e19136158a3efc8990ac507a63f081e88fbb1f7c0f447d98fc607a23e7c7dd03d11e863ec81e8831b1f3c0c6400d8f4200323cec79d00191e663cc800c8f271e4c00642398af608e21a7c395069d0d461ca835089fb14fc27e446f8a8611ba239c54308e5443e1ce910ea1df0e6c87750fd8a8a43f2866c549219943c61ce90f0a1d30ccc87450bb843242ea848c77b2121431e2f490c6a15319f485451278afe41d283dc05b20f5077e1ca81dea0870e74821429f87420a7a23ec54b08f9141e2a38506860f0e7c183430b873e0c2a1b4c39d06d10d8e1ce836286c30e741b0429d81560a72269c54909a513462a484d0899f15242674305873e0c12184c39f0611132e2a484ca899b152426643b587360ed22aac5450aa9143e2a3850e8a17151c28545098a8e1422286c5470a1944561979114a09f15248275063873e418a85ac2bb216a04c23edc7db03d1449601783be901f233c4075121a2421a22891c689077e448641d88c6a23f0a5488ec0ab0501446e32a88c68c231834308857080b301640328420a23301942d883f2a22f038c06f801aa22b0e7c35681530611444e0aa9106a223061c0de510f8de60d8a886c0370791367e1cf81530609233646788cc9b1744346c581b5036e35f26c5cd9f0362362a886cd991b0a06cc6ef510b852609fa884c74f0eae1cba881c67d2205441e2a486b307c61342882c22902fd440e09284b0a20300e430550ff8a8a08a43c0855486cb0e741b250fd8452155287dd0f5043a07d40ec50f9823612ca87bc2c9003609d40cd8366895b151c2a484ac8b5716bc2d58768a1eb08740bd50f3823612c2878c6f306c943be3c183b4a1db166402485bf00e643ae45187ab910a1eaa874c39b044e0e2c1da503f8c7e1ff681f87fca1cf033c14847a38b3e199417a8563048e1e8c44d4367873a0d9a872c39d0de60d9a871c19303b543862fd80b30505437e2bb85bea1bb18b43148570a1b7026413950d9a052108286bc4e7158d2b4626f84d909ba2b4286ac17102d6384a869c4071d3315dc1df4db59b6a05ac74c50d18eae1d3436f50cf8ed61c4a866c155099d21562f48855218d432e01590c4a19307ac0fa817ca18f028413950c58afa0f023fbc57d0bbe026401582730fee0f0241dc8851075430e0f581f503051f2e825812e8cab22143e546478caa191c3b447cd90461f32860c39b0f1e08b41da50bf8f061cd285ec6210732033c14750bb8a7a1ddc2a950b98af61c2c30450b78afe177c04c907504e240f43f250b5900a1f1a859d0970efa1da2858c54b0a920fca857c17102d63a92856c16b025d42ae0508270900b234c4024185830a160c2bf9000830b3c442bd8f12830306040f68184a153049425a42fb872e0bea853c6e1106942461c99090a14b00941de50a389b226323e9c8e30ff906ee29e85530376222446c87d2a143089c84fc155030542763bb853d0c3e11cc84dc63f213340fc42c50978dde1bb42b850958a7a086c8488553212720b4446c88f1119424610d83aca11f054c11383270305077e375818b069d07760ee81eb03bd41e62b190790c1142360848130846f15e411b508b8b42014c1ed5089846a421e03887a78fce1b8646a87a68dbb1b843a786dca10b1dfc39750838c0e420645387e8a0ff1c24304507d8f2a20ca83dc565082a0fba83cc8a511a6224a83bc7090d1541d60148238a0e7177430250718bbe1812837c70b0c0d41b6113817ea0d708740bf5069877a1824833c837114f232c45350618e161a2a3fbd0610fed1e7e41d879f20cb1fb411a479b8f36231434550638d6e057c1845059814a4162426c84d20c3234c419505f8366030282ec84d11a61f9282dc02b0b0a08d282cc0150022028c07e809120af05d40b98204a0ab160401783c0a0a7042c09850518b0608e2827c6b702be133a826c13120971fac3e4c8af0f91412642688d30f5d411e36886d30ed1182e05380cc8c0f182c2ac8606a08b177430450438df60d8a3fac117022a081239cc54b0c5e11f239bc7370e9a1ce23d1c7a30fe9211e4428846a0831d2c31f88e1207f238c458483f91a621323cac795107d40f646987f6a0770554102489f8bbe17747b248658f3621923cbc797113d20263cd880890831e5c420503990a2232c4314855885621543fd503788320f2281ac76b0c7d21563cf88548fe3234c3f84807900e1fe646587f8a067166c2df40f381e6222e44587c191721f02818c15902ba006a817c15b02ae006a816c151029e006a1d5c0cf01e102061c983aa80f301e4040801a853b0a7413e502b926624c426b892ca0530fc423f83f2a04f07b40fa81daa04b1d543a6819306c9408e02e8061040940868109023003e008c7075023a042364c0148d7ca0430084013802d1afd) (ReplayFast.packedGroup 6 0x2ce463185850afe490c62841d383a60e3a59ccbfb005a2ce46378583046a2ce4637923717f6160c62f802d0fda1fac32a88c5247d2ce662f8bfb005a494c59c92570fda1954098812f036a05a492a5257a3de2fea92acc4d05b23122929cbfb005a493c628858520ca2fec2c2802d24a320ec1e0524f8b22493620d910ca49705b4097523f82621a2c37f923ea4931b0c3445239834648e24b1c33712c5491e1b889f8a48b1fac4628684a47f068c1ce839b036a48fa921c45f18d54906338869ca47f0e3c62652378cc248dc6224c5f8216042462f8c45247b0e741cf923b824a19f416452398dfe0e3a91bc39d073e196c32f82c9024a317a912c39b141531062ef9225188148d64538602a46708c4918d21f0179201e001800504e6201c15e4a61955e0c4c530522f87420e6c916c657055d48ae1ce83a1243127de509830f13ed48a61ce83a122bd489e04c80c0a44b0e741d085d90bba0a140598c58a4470d1c910c5df21b5487e3d987e8a43b20ec90dc40307794866053827ca42f04bc8258236a42b10042cc804907b5484e2c8910ca423023c0c1520f805a4836097920ba09608d2904c3f90b32437a903c3a107360aba902c5a707e1480e3358113094548060818090a3ff08d434491fd918a1faa8fdc41d0b1644328fcc67121f147de310863ca3eb0e543728894a3e7203441251f18ef2451e10b91468cef19ec33b51ef805a08c28f6c22902aa15548f5c74f09a111c606d8470a3d305540be421f8192087c0ed51e780e647963d38234a3c71e1c36d51e18f0e476a895d12b0759477e0c391dd8dca0d3a3b6c76d0a26154a8edc2230aa9463610c918ca3b31fbc3f0502fa05e006c1608308a3af187c31e47d5916e1f528e9c6a306261b3a86bc313028e1a8c17e4b0d961a3f24363901e961b1b0c3668fca931f137c576497995a226644bc84db131d2b4656890d716192b265238a1d09ce2542521d1d3131526464c88ac8935b269c52185151359269e2898519134d264627189908e2b1b8c38a4ac9a3ae2b242728976a3af135c26c897a9323138426a8990823f048c08f8204a1c7076c8718191050547562718ac0a3a713844ba4a898dca1b8c54451d18a2e10b28e7c193070607528e6c39d032608128e5c195086e14328e4c249053d44ce0c880e12265209e40d8826a33f467c1de51c78be20a028e2c19321e1470e10b90bd0ef21f4c8e0c825075945fe44a917e9117222c07751bf90ca12923eec7dd01dd46f601980cca377011c12351b98bf20a0a8b2c20f22c946de01a8090a36b22ec31e51b382be13428d8c15509a1204e17d881311351c563b68714a35f10e40ce850ca30f187c3dd87c310b222ec8c351ad829a1a9483b50d3a1a603c28d5c6e50dc62a2a8d4c81b0ffd41fe023859b20fd469e01c80cca34b0ac418451a383ee14328d0c7b910791fee3ce87faa33f16fc8cec7971069466e3ae8734a33302cc1405173873a45ca8cbc0352112006a8cac5ad07e1464e0a9817ea323065429481daa28b0a0413e85fb228942468959090a31f1f5c416518d81a203ba8c5d159077d01e60c7819100f145860c39160a313063c0c8801aa2c30dc48b0518788e60ff431f5185832a076a8c1c67121e51f763e087dca30321648bfc8b10c7945f63c78554a2f71d3c3ab8734a2f31e043798734a2ef1dbc1b79146a2eb1abc3b444718c4a11c28b9c6f706ca19de33b8768a2e31894147516f8b7e45b63cb87e6a2d71bec1b351698de2149c39a51678f261f9411a514186e645028b2c5190eda154a8a7c373229d458e0c391618dca0d428afc5f104fd40ee2c883c88277152481d4135827604d400d515d90ba22628adc21b212545663f7883ca2af42f48aac7d30f75454e817830aa2a3036c239514f841a1464849514d8dfa143a8a5c4232247187c891514981a211cc200863ea28f020489580eea28b067c286514382a60c2a38ac7150aa545063b78080a27f0654286513d8c3e11c289dc5b107e113fe37184fea27315fc89bd127226b42043045133886a02d2898c4310c83067c37e850c8c77190439e863aa25f0834896c779010144ae3e1882ca25302dc2118466a1271dec04090930aa5448e0688470a1db22dc31f48bd905e22f2873c88d11751f163e280f0a1a721643dd50ad8c4a0a42855c7c50c7d42564328838911307f40c147158e2a22bc444508da176222c078508980aa015c102507f8f3a1f7a079c0f3217541de0f4889891d703bc31e87c58f8a22f2474c5812245239e06880f091cb207c44848e38e2615ec38a48e1880243b20ddc20f03752366011908891af008485648d58af641da469c58320c1233e2bd907e91970e4c84a48b9804a434a42ac0a110a9223e1cc90e6910b17a48554877805a4142418c02f21190eb61c983ac851f0e6414743ab842e0eaa2a9c53d0aa50bf61cb82fc85230e64148428d87320a3217fc39705fd0be61cb82f885ef0e5c17b434d872a0d321d4c39307510e9e1c983a6874b0e4c1d243bb805e0eea27fc53f09fd11c62a184708fb320c43ec482f906220ba40fc831103d204e4188812900720c440147c590621f120f4c88f03d11f5e44787d690bb223c42e4823911e21da3e1c88f0f850036411800c8fdf208c3f747b990461ee23d6c8230f591e76442879c91032214440486f910a)) (q (ReplayFast.packedGroup 6 0x23143cb8d2d1696494c693863324cd349e686923d19fa0bf42cd839d073e16f42dd83f51a4e344c16a867317aa0b240168019002e042c01980fb0122058409481a32379499e07d82ae9a5b2e5c6969266a4c70e741d085f124e134b617e859b00d21f9c3cb87eb118a2e5c69685bb0c66496e08092069a5b16d417e823b1a4e344c16782669a4f48f467e86c50cbe32dc16588d319ad348e2ef88ce9a33026c278842c98a342043024b9d880249d217ecd2708ae0bf25a8c6050937463c45642fd9a5a349c92d849b16a215e417e8c510882114c11a92630fca1fb43f48b9d1a32348c41f87b723a3229c8e852698a2e4112931c2fd04ae34b492d849b16a215e411a926324d22ca2931c49b24b62d442bc82350fce1e5c3f687ab0b32100402485bd0c66498c03852698fd2229c3f687b70fca20fc69384530882496c24d8b510af22d845ab91d1a08a17748e8526381d6481a696d26b24b6126c5a8857905fa3144696859904ae2dbc200804924d2498c11a526b88aa349a930c07121d616f2693d25b09362d442bc82fd18a249ac03482350fca1fb43f387950f5620ec3cb8d2719e24a8c94f859924c149ae92d849b16a215e411a925b09362d442bc82fd18a21fb441d926b24da0bf293dc6cd0b7d49ae93583bca2b3456411b526788ba343292dc2fd04ae126c011802900622d2c22b8b2896a30bf412b925b16d22d44933927b1a0e349c41e87ef207e126a93dc45716a1499e24d925b250215fc2318d6c96a3496c5a88d6d24ce496c22a9280a4cf496c5a88d6d09362da4011823524b61fb441d8d2708aa341a693c49b0046349a5a8d25b1766126c5b480230afe22945a88d3f0136499c3f287ed0fd220fc3db883b114e10b406086090a2e357c2298d071a4f349c1de5267893615fc81fc02304692d4692d88a509362ecc2bf8b690046499c643823501321f943f687e9207a1edc4538271017a181430486210ed640fc44748a58bbe177464392671a7d126e17e8257114a126c599801f1701229693d849b152a229252eca5d004a007c5cb4a5d969600ac594449b89362d44452c45718211ebe2cc85bc89374a845c08c3516a2304492d8c2f05fa314460b928317fe177c2208c1d03f21d74229850d185202642b98599073e0e6c12b82551666301c024840109361e943d7889d114a49d491385bf208a0c54189851714b9126e3ca87e30f260f6c32d849b020e12dc25a8c22a5074a0c17e52a58f5e20fc21552a39696012467852a196a21154608529f969610046784b51a4b630bc2bb82fd18a2095c5a883bd106a1e5c12a8c17180e1b349044d27a4b60bf4628840707f6349a94ec02d23822cb294dc67109614a162ee9284970b1c3c5c25299861e240a94bd18b04692a5601880251665295e52b831315294a562b782849ab7042c1ce839f247a0b243398d5aa52704240859291980648f4611528f8132026c63b926719ed4a3635d85d6a517192c2eb5289804a20f441a87ad0f2e01cc18990dea50f0c4c18a89ea96a30fe42038b50a50b18cc3025283873a0e7c1d08bfb84fe2fec13e5281a50215e42bb8c10a503341c2c28c2e8f9f203c3e7527f85ce49e4170527d8f2e16ea93dc25705f949e61ce839f24ef046416451f7a3ee1ff44475273806249cc11a5275809201ca939c7e70f2e4822935c3f9080e49aa938c0a7050949be04c80bca4db095c5a5526b84ae2d42934c0230fca08da933c39d074249962fd80b30509498e3f687e70f2a1eac3cb926187b601cc92fc4df0b7d47f68fe88d4a4bb45b42de525b84b20bf292cc5e90855470601180211781203640691c0a4af0424635911b11ad49562728b0898d715d4635516f8af245bc11b524389b22c3a478c8f1062223ca90bc109242d31ae330924898c7160c6b94c598f3a1fb2628c39f074231062d8806504a52fee2b5801504a52e162bf82352102411217ed24318a20bf46318bfb24aa2e1401492570fca1fb43f4883f0f6e229c22a844118d631642bf8c41208a474604d91d10181495e5fd9255170a490c628912708aa31aa92ad24308ae3142929c3a10736194c08082aea4872fec91fc031246f1614912c79f0781463e3f7823498df181445687ef04650bf628882fd244a2fec229845908b6110c6288c6b170a31642c280311882449c04d87e50fda1fa441f87b7114e10b40608609031208341b99141231e06f262fc17100e5313604d8c498fda1edc0604c4589722bc259cc59907a92c6e02d83f0949f02842f4842c912f026c06042fd98be2fec01692570fca1fb43f588050caa2314098812f247e48dc63782fd189a0b640b68c4885fb490c62f92570fca20143f588c517f600b43f68655026204bc91f923718de2ce46358c410fd2229c9128b1b073a0e441d0836d06e6180c3bc925318920b3c62282b70cd219940a382fd101e293c3108896a4a7317c92b8bfb005a1fb432a812f244a0e741cf830f14a9490e62f92570fca20143f588c517f600b43f68655026204bc91f923718de2ce46358c410fd2229c9129243189a0dcc3045243a44a0b641698c49188a0c3c15d5237a44a083491b868b0d120dcc3b78315189a0ea462488290596203c62290d705752ce65fd802d18be2ce463192570fda19540978131244a0e74393816d18920b646268a8786da0dcc543523f97f6) (ReplayFast.packedGroup 6 0x12d608d84b4a58715242a392c2a58b19c425652c3823612ba960cba122322e2295fc05b07d914d63c0853523b54af64e992bb8a26272a95cc6fd033e0d9a334c6690dca0af289dc06522754ade1c290f0a56b1e1436f432b86560c2a8ced19d0b794ac6201857724f549262ba92489027014c1224623848a091c31186a310254ab62b084a4a557169c1f747b58f921ed2832c7b720c949c61a990e0a09b413489352638d861a0a928c1b120a548e60d887068b731b0c2dc522580d602ea905c09b017945de1a282c8a16b166c0238244a0c3026c6934d5b8b32100402483d89a4f17742154ced8de61cc266fc59b2375323e2cc84010b7d31d63e6812e90131f2c89348078052008c6c342b7900e156c11987e5207a201415b48078572201c40487eb04610ade15c82b70ac2002c1394b95806223462c283c0813f027404f8b9511a125762c18661046a0aec40287e491a3074c6488bd5021231d44ae88d105b2344a468c02d0b06234263ac6611a260b644aecbd505fa07fc0f8839f12ba32da5cad23f01392576175817f02da2572468c8d1046929d68a089638f422092468c39d07361fb43f58655118a04c491c868a8ff716149334707a41604c21bcc11306f1180e2c2803104690de633584a4813f02740e9809f19ae2e540188585046a1fb441d8379218a33b21bccbd3006216146478109046a1f941bc8b4904be0b7a1bcd26318ea0bf402387930142114466f409f813a027c11fd23f172d063617e839d074208fc11e87e10f2617640498284813f02740e9923f013d043e175831a813f2f540168c91163a0b7c3018d0d0afe08d43f287ed0fd61fa481e88050caa229c1bc8821061a042417e8391068e177c0c682bd056e09bc13987070e061994179828b0512027c44c88d103d208240874603821200b417e839d073e0e849318c77068e11444f489db19ee08f405087fb218d0de69158c76835b05ac039418d82120bf41c883470bbe09bc13982bd06ee0de415b860305160a2404f86650cd21de40d682f320ed043e1a3882106ea084c3b783ad105a20940f48895021e027c371818c91a30e741cd812906e6258a461c82f11a102760e98b81013a230a539c8c51151230e4618c0292371dd41d648c3981a48ac5ff8347073a27fa04ec1d31822246c6038c03073a0e6c16b82d9178230ec084802f0cc2230c46386550262068c04e838e91871604017839d07361a2c37f838f0346230c098409d987619842c0802f0dfe1a2c92888c680970274025800c94b7159c52ac56f0d39246e60182fd05d62e0448d855b0afa160461a8c3b24c62ffc1ce839b149a0d1c6068729071e0b740d18bc1021200bc85a4a4d873a0e7c52a491b98060bf41758b81073a0e7c1cd8d271782246c0b08a5b14aa0c545398a4d05ba1a5c606836f14e9293660182fd05d600e41868c3b05c2198434481cd117e050c40281070575246e17e82eb17022c5c6ad810f021a04041c8839f07420e6c5268a5b1236033c10b87dc9ab72f045c0810105fa0bac1ce839f07420e6c6ad8c3b0cc20aec40288bf0d16293448d8a5b14aa033c10b91769ab70e741cf839b14b6257452a82dd027a30341b689ae9a4f300c084802f02da04bc461c7c910720f020e9cd27255a30445c081d318760b541698bc11ab6494c5e08c0d24562ffc61a85df005e0e741cd83c1107a20dc3e688a7026218241b9924683a7349c5c081d324562ffa0e9cd2718224ab45c081d324f22f04017839d073e0b24083923d1846197c9588689244a415461a883d20c21f34606812f05964aac60341d3a47a308c32f856f24e22ffc0e98c351186489623284511852307405085e909e2129481c842c9187074c61a923d1846197c002929317820b4460683c110722314345870d08ca30a20e9c56f24e22ffc2ef923d1846197c0e98bc105a23034385868b1186229c85c41d3a47a308c32f9225118e1a2c37f839d07361c2c3848c0d03a630a2959c4130bad4ac691288c6a55f1fc412252ad9a4e4ab42c08c10a55b349c91e839d073e304461d867305920b540838c23178200bc2bb857d0ab60bf41ce839f0ce60b3c1648017185e2e0461a8c0724c62ffc92587c710c2128c25b8451183a02843c9804700a62ccc60b85a7082e0fc2693cd270b0a160c68982cf05aa32dc5ea802d1ab647bc3f686552495489641d9054a12b42542514d27a44a349a6adc1071ab54aae1cf839b250d4a8e2d3929ea517161c9454d27a546349c91e8d07172e33f45ea802d245e4aac11a865f02161f943f687eb10c2195446284a3025e137c34452ab81d600b417e8d13059e32dc11a87ed0f564a9c07d8b4aa54f011c0b4806ea0c3197c83052a39a4e0b5493c865b0ade0b3416892251a0e2e5c6898cb719ae49c463b82330fca1fb43f587e90f56231445382631696008c9538cd71a260e841cd82af0c6619349518d0ca54f0bf402387f1073a0e7c075806f254e4aac187831513d20dbc34252ab85fa0e741cf839b13d627e4954c23f04d61f8a953c2fd07420e6c120830f13b94a8e38585df0c05463e8c788c8a4e30e741d09270a44b00c491252a185fa08ec133529f8cae175a941c04700e549b63628688a2b3456445c4d27a4ce349a935c013002e4802933c031046e34b692887ec9a4f08cc5cb83a107361fb43f587e70caa))) (q (q (ReplayFast.packedGroup 6 0x13c41bc476d868e431a260c6530c2d113691391a1218905960b285450a9220c457841658a8a15243e6404b889a35842608bf1009605946858591007a0f249628d5525ba012c9628d5502ca342c2a4854715d613c443144c1809605946858591098205ac9268b6c889b4ba40b2c44d25a60592226c58518650f6602985a107b1059684e83bf10ea012c9628d55098215142a4816515da12e4695844d17e205ac20a8b6c889b1d843a981650a8a1524260898f15fe1b7c16d804a82cb20cc02592c51aaa130459287530a9214ec3b085470a9613642728ad515d62bc436f887915e6144c6b0844d02ca0b6c5f84165842a042c0b280d50fb222443b64879898213642a484e515e21a5c0254875898215142a487f79576136455f404b8fee012c22b8d0a9063136457f47f78096342c5db87f7127e20c4431c4411a8520c641884531ac120c604d8ceb1a5613042a4854709e2355485492c3194e2fc40848027036605b40988ccf0f8e1e4c029825b18d11fde3fb8d4300964b623fbcb6d0fee3584260893f02d613c496747f7a5d2012e969804a889b13ec0c58d4325ea11342278c891ae21fdc5db404b898215142a4804b0f9b13944c7404b9aea012c32f85810cd344841e0404b90c635d42c083c1107223144198805107a130459285490a76151c6aa90a9194e4bec33087cd0b0220c4084868b0d1208240c48669057a0aec28b84fd06e2051c43a8879101e207c3ec90d70096458a49fc4c10ea615142a487610a8e1b5c49f9243161524fe2a285490a8e137c92a48638a92151c9288aea89834bc46a184c10bba24fc6858afb1ac24bb46aa84f110c631d46ba865f094a002c002842d25fb21348624c75a5da355457d8d6125e2350c278893f1a1613044318379194e31d416a8bf090c71774431886510a220e42168003218931d649f8d0b25da3554260802f021631d2976c4c1127e342c2a485472152329c9618bf1005e042463acc7521892bee2a2854715f614e40d1893f1a16116c5db802b25e2350c04d84c1218a4bae41e87b901812bee22d8afb176d4b3e9768bf095f71bfc49f8d0b00564bc46a192eb098124fe229893f1aaa4b3c6ba84c10bfe4bc46a1875b0ea6151c6b0872f09e21c2457d493fa58624fc100854903e6151c25784ad002615a41e4841b02f94b3e9678591127e4b5410081f3097234ac675817d007a10341e44ceb8a92152c67552e78f3620e284ed2e707ee34aa260c4c1176e11746b844c19ae24bc46a184c108b235849628d5509e2152c2a38ad70a8a2bd449f92d50ea61d8426b84d515f22af436f848f09220c341a08af7125e4b345504ceb80b610441f644c1a5e2350c04d8d711aea13046b08ceb2586355497e845f1a1600ac2c083c1213a20ca97ed2c31aaa4b5424c92518a8a151c57a87530ec21b5c26b8af8a13b152c2a492d5097234ac88c8c69127e1e4c020804707da023c5b64ceb9aea2fc401392fd1aaa33ac3e4883920aa4272675c10b004e15142a3812b24a2068c675872d0a714bf62a48547095e041c22f812f1a161f2441c9054a13b117c68544c19ae2130401584551a15130697e845525da35d46858581078220cc430883f25e2350c04d865f09e2346421484a50bca04449788d4309e24b5459285450a8e2bd426084d5157913062a2854715ea14ec247849115ee24bc3bb821901a2130484e52fd927e08040f9833702fd4bee9618bf098eb31d441e52f1a5e2111c5db52f98a8a151c4e98afb0a2a2c0297bc13d0a714bc69788c32a5eb151c2a592f3816617ec21f52f1888a35c497792d8a5bb103496e52efa19620f4972c7ef224d446e395853889871bfc29c44c189861304236846b20ed259e00a80cc927f446c97285450a8e24fc37f85390ea607cc0fd876112ce1b7c97792f105b20752978c45b127d4bbe3b0875312ce1b7c16d92e4a5db4b0c6aa52e78a92152c1fa840507da016c5b6511b927e4b9c5f8911b1ae2110c22d84531a862edc685802725d715f41e08837114e4112974c4531a15035606a80d90f254b9e88d898d12ce1a5c9734967a5aa15144b352e78eb61d4c3b08d750e620b5c66786d90d8e262a972d2d50ea615143b086d712cd446e22c893f927e35842a392e50a26261249fc93f1319265e2a48547215126562a485470a960fac1f6856b002a10fa4b3c98709ae262a49fc93f1ac21d6c3a981f303f6259c4ca873305b607644b749958dfe0b2c39482d7194e35d45f88c33021219842c1802d025e446c34549678eb61d4c39a82d90e5d24fe6b0875b0ea61d842a389670db2265c399838d25ca4b9c4ca8515127d4b9e66789670d8e35d2972c545130d4b8e184830b05864b861288570932f35842a292df0a8e26124b3cd6112ce25be2a28547130a261c28a893a92cf35843ad875303e607ec2a392e319d60ed40ed81d905aa4b0c1b28d5512ce1cd42288d4309e226124b3c54725c225bc4b3836f132d4b8e2a3838d130a4b862a292df930e144c4c652dd897234aa8b8c0db22e14b6e3098496a5b3110468552d7953e456c57652d58a9228ba969c03118654b46275886b90d620d2967d2c51aa94b363bc861f042e439e87683aca1771ddc85d90e70c7d0e9e3bc83a6a1db43b441552cb8a8a152c039806f25930fd4075849695a31aec2a2854909ca2b42963d2c31755) (ReplayFast.packedGroup 6 0x2902311c00d01aa012c97a8441191600a42bc8c7b1a5a188a34fc2af04aa0a7a311c02910050356222800d801a035431186e70fc21a7c04d85dd009615cc43c86ff0c1222ac41d84c310be21d243cc00d01aa188c373804b0ae61a7c3f0809b0bba130c42f85450a8e14e40d180c10f7220f443ac45324363052261c5450a8e1fb43f487b70985217e02586e70d3e200e2b982348fc31a7c02586e70ae6308411a87ed1076432c2298cfa8987229c06086090346130a373cd4901364b0c6ac804b0dce0b3461c8cab0052218c08987e50f26097c12a8b73008e31b2373d2c31ab2012c2a4854b19a61b9c16a8c39195600a443181130cd61f943c9880505760bac63691191a62012412b8b728dcf334c02587530ec235ec36c86c5146d1b060e885450a8e446a34fc45300521a7a35ec59b0b791a7e0158c148c47116400645e58be20a0a2f0c2eb18a912762cd859908572ff488c8c1a81ab00345f080d508a62f64015804b0aee0fe41de845917ee026c41b88a70a8a151c21581a30a721bfc822442b97b200ac025857707f24bac1de40d5801a035436040d98f2612743f140d5801a2f8422c8bf70bba00345f080d517ba012c333802b0aee0f0441d87df0dce0364122c5490a960fd420383ed00b62cc206cc667005615dc1e0883b0fbe20cc41f809b085620d43cb85bd0a9615245ee91191792199c58a853b0c6a18dc41a879710661fc42df869f1132217423980d901b6091206acbdd03e607ec05b85e103aa114c5ec804b0ea61d8406a8b3100b61af48588bf90aca15b4395869d05b21b7a06ac02b0aee152c2a48bdd22322f2404d8667162a14ec023840701aa0ef45fc8833106a4b143f8883f0f261e5c5f28247085a052c08985bf0b7a4a242f287710c4517862f086c188a62f622f0c04b013615dc0158403077a20cc41f842d0bba17845fb46bd8096100c2a5854917ba44645e48667162a1d4c29d87610a8e1a0406a86c30dae2cc420a8acc8bc3012c3a985450ec2151c29c872717f21b5c3618af881ab15d4023801f0136101c1de8833106a1fc441f8797048e091421684290b7e16f435180db0c421794360915d08e5003605b81f303f603540068beb03ae1782333c5490a96166c2cc8bc922322f722f0cbf900961d4c2a287610dae1b0c1ecc3d915fe14544e8411188120ff45988ceb17b9003606a800d022217843a987610dae1d6c3a985450a8e2be457f8513160e115439745e1801a035408885e1258615142a485470cce1b0c02545e18096353c35e86c30bc11af63a987610dad178602592c31a6e1784560840907fa2d6c6758d1c8bc315242068c451a3912d62a4854b0b36166462e91191a3912662a4854b0b361664212cc55223233d2088c00d01aa012c3a987610dae044467d8d170d860f6427892c31a010f662a38af882231d8406a87530dae003402583d90d8604421ecc04b07b2166c2cc84f287b3012c201802b0aee0f04419883f1a9e126441a8797107a1eb43ca87610ea61b5c08886c90d7a1b3466a87e1096a15b42f083cb0fc60f64638842515a2096c93a8b78884b096c21043d9879615142a3908b07b2135c26f842513262b2c0bc84208bc32c9c3f8804b0a9214ec2a584f31a661f8c2f485e10bca226c40183eb216210540208b790b7a01c485e82448fc315142a485470ccf35742788af509ae2baa279c5490a9631c488c8d32822304446a792c30a8e35742788af8896b15242a384b4893315242a385610cb6346425a8d5c822300ac2bb85450a8e0f0441c88c515f22bfc289868c801b03540068029185900366b592c31aa2197c02584bd0aea34f404d87530a921d842a384f31aca177436b86c315e22be424c84b90fc2044400644f389e6115468244f3a586354432f84bd0aea34f404d8547078220cc3f18a31258635442a4854b09e6109456a44bd8a92152c2cd85990977319488c8d24822312f469240d5809621e408880d5097634140158577258a354404d83c11066218433383790aa1199e9628d5109e6199c08985508ccf21849628d51094619ac2a8c2d5194513ce24c8793097a12e469244bd808215242a5911907da319420a804716c912ee05b846701aa026c962887509e234042bb802b078220f43dc80c1034606dc28b8ce30e524be2237c5f10c2d03569628d3719f615dc01583c11066218425d80d506f20b5464e40d59a7a4b1469b8d49005615dc1e088330a8a15242a584f30aa22bb456c849901aa15142a58ad90a922bb4590853b080612f425c8abf1a3a11bc248841510be24c45ad80ed0fb115469628d371a7a13cc59085490a76152c28985150cce2bcc56f849901aa12f425c85510fb2217c2374667816e07cc0fd872903b6268a25dc0b70bfe119a088d2c5009615242c8803d07920fd422a841b081a124424781111a6e347425c8a2e82234b1444881111ab22d7c6908573003e01242cc84bb1086199c1ed44bb90a212ea333c7a91142497c96544bb8f664742088c5450a9214ec2a3854b09e22bd456b8aeb125e2bdc10c80d10c3e1ddc25c8b1f1a6211cc2ee84bd0976217c42d8d190fb21d2c42981110cce46fa448c09b258a35446b28b651a4a15cc2ee801f0092166425c83db1092210c4238851085a1f7c24e800c90f34b145f58be117ca13c443ac5471461218e2bc90749063)) (q (ReplayFast.packedGroup 6 0x2b0c271898c964b3fcc7fa87091fdd0ade17e8ccb190e32941a382eb056d2c868f2806e91db083410b821311d92c7e30f80d1105a20ac3e1885d116e45240784b198c4e15c2465c77b119511ce068861f08e52c56116917c961719cc34e4afb814e0a0a57cc7510eb21cba577c77d0dad266611083b4931f187c85d496f867605fa451c311061e266227cc661057510961fc912487b713e496283db084a114c6a8442587b6228c27c85b5084a049c0068453176110962da842509f212e4088810b08a616d408884f911460f6c2a481f303f62ec40eb89c90362339c616896f02da0b64664496f804e202421543db884a228c27c85b507b612e4288854903e607ec4b789c903ae049c006898f09e211045d3496f897215142a4898f0a2a2bb21edc51111464b141ed81f303f616d45d5800d024e075c4b78aef02da096c6624aef914616d49628bab001a06cc01381330f921fac4318c2692df049c10081f302fa2d7c0b5896e931f15242a384b915d5228e22b84f995f616d44c781112586109427c83db07962be42da800d114610941fe83db15de096c5858c05184e2c5425c866b02264252585c57700620ef4419883d10c21eb493a8b5f16862b4625c9202914715dc21283fd07b62c2c5688aef04b64824451883b11422c5645c8b36961710941ed83cb0b6a2be257dc5b5131e0b540884af984ae1082577c7610b6a1d4c36f83fd0a92151c56086cd198a2e4c25c844708b62b1466184f119912b360858109193d263e4c7825707b5263e21283fd079615142a485b508421fdc09381f3040205f421283cb0b6a10841fe897489f313e49628d0089f3263c0858c150af200b427c923919b62b340b682d919752b362bc810b241d13e65cd84250972111c67d845b0a92151c27c8d04931f10942da81112586340425c842507fa0f6c1e585490b6a095c2108aba8e0f00b4383492d839a4402448d2bd1399198e2c684fb8be222fa235c4f1255a34621edc425040207cc2da83fd07b611ac62a84fb024e263c59d817d112113ee0068afa88d713ec2bb83db084a0ff42a483bf107223142358c6109722aea27dc03117f90f6e57c8c550aee2b3462e842507fa15242a383db1712116c63283b9107223142358c61097213e62788aea88d715242a3846a87b72be462a8577084a16d45668c5d07fa2c6424c85450a9214ec2a3854b001a009c90d883310721e5443088c507b63184235d0a9258a311c6358c7087b7042c25c8aed15d62b541ed84a30922123c27d84f908da11ac0288663125a2bbc10c877720ed2be657c8afb88ae2e2257cc20103e607ec2da80b7001a049c2298c6503ae106c0d98b3b02fa05ac49d4acd888616d42238b89001a319497a8c43084a0ff42208c550aee00bc1df8447107a2e243dc81b3244d263e01b842507fa1d4c3b085b520761b5c56086c318e1211e42387ec927f075429c442b88aa3592212c425085522460b58974885715242a5842a893b008c11b4425893a16d40068891127e115c212493f927e263c4d3c02322b126560809100884b15242a58424893b24fc4c780230af205ac90b849d132e2b34085920c927f13cc4ca48c9a4ba08d245fc7290c2d199e0e691a689e710543ef44bd805a08d225ac10b249512762a4854b15f5126624e85990b36126427986c30ec216d43a986d7096a0cdc4c5449d8ec216d43a984990dae059224cc5990b3612649628acc8933126425a85990b36155c16d849d0cce00b4085920d02d6263c675825b18ad126624c855724ce127225ac59b0b322c2c566893f0b6a2be424e8111001a224401c86cd0ec21d4c36f85570abe499c24c844b096a2c5427989a7117e232443087ef046a001425284f108c212f258ac20103e616441e481652422262a585c5b515f24b0c0884afb993244646234af9840207cc093817f0b32166c49f816d0ec216d43a986df0d9a262a566c5490a96318488c8d20934f155c2af926c932b095c62b498f8a92152c5aa9119167524fe2a4854b197e446462548918a92152c96048758fe21e9224ec5490a96127242fc0a705011f7e2a4854b257d091688c82668487008c02391e6822300345bf811108ba2fda088c04b048609140888bd884872f1443a885f17f2090c02586670af21f7c41d889117b2228601883bc9123003422b8b7e90bf2f140068b7f0096130c42f85790062462c11b487980624a5a42fc24510be16445ec48758bba177c5f092f51795217e1fa824517b21b9e01d83c88987115c5ec42438a92151c32f866117ca42a45e740f3843203ca06ac2eb04850036006844501a90de60db80c081ab0de406a8bc486f3130c06a800d25ea012c6008443185a0de42208c1486f3177c04c857300561b9c61f92c3184e432c419883d106e21843dc88a705aa03043048c050a2e0de2401c5170a322bd2341c7090d051f86201919e8dcf348c83390ca898730e406ac00d0096035426185790dce00a411a87ed10760ef42208d108dcf0fd44ca83fd1a61188e02388d8848b09141fc8bdc8987188c014804b0af2130c0d186e68987188c014804b0af2130c373d065244d130e00686230bbe0264014804b0af21b9c26182348dcf177c01485790a8a152c3f086050c1218cc37384411a0a08d43f687b7107649bc96483bc8fc300a42bc849a8dcf15142a38517134e) (ReplayFast.packedGroup 6 0xfe46c648bd917a275292cc0a124b14bc650589a306da27fa3d3c7a704614bb62c08f1ca5870b9c96182e0a5d715e480f52e98afa15dc78d52e38af215fc2c28ffca5c3198434552dd807229ea939c65f0d152c860238b20a41b1a5c5774765820612443b2495b8622256a3b2c2a324e612543b28255148608949064765855a0a8c939849514860cdc242876504cd49ce3a8875f24e54b663a8875f221d4b4e816818291d300bc47452518cfa4942919c09924654b3e0168d9aa55b15fc11a52438afa061266ad243140d24f649e8cd493ef27dc4a352738672443a876c77921da44ba921c99f06da27ea817c2dd030129661898a58998727dc6618954954b0e141b3496d954a490c4b64cd5a05e49ca564c11f095d275e2db863e92bf33544ba92ad1581228e45189d7062a257a521ca4315910eb63bc83aca597161443c52c989a225e217cc6a305f14b0e08c8142a49b0fec736520da49a060a547ca8f135145960b58ea295e32bc426c898aa2c3166c8b7510f8d2e1b6a664c8bd22592a3e1b68a008f9b1f346644a8d86424b8a161c32102be353c16192e094f3443c90690f093ab1de431e493da05e084c106893c936727541b7837313652756546836d13a923968b288e522c1275e4518a78936b275c1b783731369275e4eb836d151d4b060fa81fd016a40b295ec053048d23f6109820911f94ac622d8b14a4a3049425945278a4e1cba926c15324a1247609382e292330afc926836487bb014c1ee48fb80660242478c8fb11e20c54189891891f7248c47d830f12392f960b08a4317ca139c55f4aada2da08ca53ec9bb14fa0dc45564a7b8236050a17bc14705ed21561a388548ee71dcc3ba8aa892c32584188897294c329ec530525180c24942817c21b041e085449c415b82b640ba957d2af080610246ec52af9fa210146f052ad89be2aea66accd509ba139c5784cd599aa262a94bc51515794a265bf897894c716248ea49918b520faa318c5650c6125e64c88978829305240a38a62a4e725c410489ba8ecb1d9c3ac87650ea22de48ea86318ace18c2545c189030e2a2a63ac57d18e949463b387590eca1d44928526d814a028c102526788aa108292fc05f07dd49762fa8280a4ab02bc10252518b56094a87dc21d027a0cdc87d81d9010601ec8c4524d83ea0c225f2cbe515fd492e00c8142a48713945515239802a0fba91ac5f504fd23361c182c71199489642e882ca4370cdc0c05217819e277a908c56d0ade18c2625c36318960d92906c19b0501482640e834e8dd71bac51952038bd6185a8fbc19307060afc1b251df8bea217a8eac5a30bad421e011908709392c663158b18a3a30b1c1b251cb86721a448f151bfa24228628d9ca37129a139c50c51a1a36231b45e4519f8496019a8cec0390285464626b8a0ca3171d443af83390d221b628bec4cf099605741f75163940e0c3c4f649f7a50e27da8aec67d0ae1358602180708dd735844a642c385860c2227ec6eb031613f28acd1412293291c26a8a3ca283138426d8a3aa24328bc26d8a36a2373c541fd8f0ea1d7138c51950e9a0621342862c195096542c610788fca15314ac286505d89a2417426550a78dca0d3284ec373135132fe19c8cbea12b0654296850c8a5f14bc89f509386a609fa834c019002e03a2833ca47062627ca53dc315061e29ea82ec15909650bee0a382faa09b14342838199096135ee20384011e1935d62cc916e9ae300c41e04d6189ca28da6aec70111290f762d083dc9ab3067c0cb84b29aab12cc2674d4f82be0c2a6a4d2af0fc9350e00b80909a6f38247fe83fb200d34ce91a87e8902716844094d2d827a469a695c02920ca49ba690c02920ca02fa68ecd1d1bee0fdc6f64d1d880a0ffc7f94d19a0ba10b2685c35305c533ee08488d699c7143c29c4cdb86a60e3a66ac4db1305071605281c499a700dc0484b038a561cba4c4c9891605333e0cf836887531dd410983a8931326242728afc94872f945214967801e259a664c95109ae253a0e2c1c5019933166628dab07ee36b2662c3ff080a3c32637c01118dd0ea686b91f30751330e1888942997f1d443af86990b9a1b62655c0211b55329e1ac8282993b10042038ff2993343ac0384c8b80320332644c2490615030e124832a817f030c00180be98eb009463a4c7b882e016c9554c7580e231c685390a4919b064c1b248b5919a22d2637c015012121d60128407008e42d443a807098db016c1f74c6982120af2630d19d077931760988c578016030262ac10909f1312e05782809643008c59047e18aee1f82623c57f18dd3116014904c901300a44044c438afa41a2341c57b0d0530ce01492388e2b144c38a4c218c4247da600c57724e52d0e2d18b4297fb03ec8de48bf8b1a22fa212c57708492fde2cd92b097e300ac1e04be589ca4752450c2192125093e2c288a082b7056c127432b82a60caa403c031100d2f861b891de97bb14b48e54bcf841a45025e5c22323212f26114909e976f1e0c8744bab81322e9e2ef82709727160420283be9713026c912879296ff1adc8d94b798b4616943b442fb8d460bea5b9c1950a152d6e37a8b5a96db018c1f64b5f83ea07b40eb4b5b832a12a4296850a968717ac2c38570967716a41f74b318ece1d7c2a4815d09a22c9e02f8204849f093c185498d9602)))) (q (q (q (ReplayFast.packedGroup 6 0x27ac1b6836f133a1a1409e9287128512d61cf839d247633f460882fd03a600a4947810b14fa2d2c11887ed0caa097c25a8cb6847b304417e839d073e0e84526879d17aa027c016928f13b608f411887e50f2604240858c91247633f23cec2fd149a0e741cd89f90eaa1d8c3ce830d05d60c446488a0505aa1b6a3cec39d196e098419c82db1a0e28143618d128f3311d463d46af804e06c406045518afe314489344bb861e254a251c3a3198510ae07d88fa87a7084c10b88f8834b1a5c35741338bbe1822028c0990f250136616804d00a2115c682405180a221e45b240518b0a00c4028804b046a1fb441d83bd07ea0fe43ef8d2480a301342a2854b01fa107c9dd404d8aa2341402684411a7901362a88d05009a15fc215404d9762026c25d8b650aa234146758d25005208d43f687e90f6e229c0288133009a35aa028c09b0a8a152c006841d017a03ac22a8497250a3592026d3af005208d43f588c50fda19543f28861207a026c59185450a76152c9d6879d1866483c098868b23fe014c028804d19ce08240d287db03d2206c40884e521ae25746518be1132e431c6a88c8509460d4c1e98a8082671fb46758d250f324eb43ce805318ca04ca3ccd1fb001915465d88029246d12ee5d880290aa235ac2c184bb1a7a08d43f6883b088234149dc83be897715446b585831762026c25d80290a8a152c11a88790fca1fb468287930f6e4eb400680bd01d64ef22a8c551097715242a58047009212ea2a8cbb1206e34f497a8c85013221e468292c51aa21e649d681130aa22faa81bcbb1013621e46828799275a40da3ccc0290a8a152c3ce87990fda1ecc24e80bd01d6012c9dec6570832125a81bc59117622fac006803d206d21e62c293b910f1319612e8c64a777195c24b53b987ea15242a5840707f6012c9ce8d24a31f160c8c79272a76f029c9dac1cd276704048d353b18b0e193430b53ad821604249d653af8cc2197c9d6cca3132e35429d5c10b094b197c25253a98b0a101443c53a78af212748b68c8e9a93352411a506d867a41b29d2c38121e14e8e35584caa7430e843168768a73f0b7416c817ea73b169c1f5538b8a5646ba0cec19d27151c464178710a73721f428e5399a70a4dec28653978b221a7221ed3850ae210f428647cba3de00b408487caa72b0c7c8604b738cde19c45b9419f833e1bf41b248df8682089c1da482f91be20bc04053938b4e2c6a9c8c5890d394e3e29f854119f233fc5cc8113094e40e49b2537b8b1a4dea9c6d3490ce219b40ff84cea717066400d538986760602357c77d06761b6a254c4a90d5e45f28a6c19f22994e1e29f853d15e94e1637a86f90ae14e0e01e83c8a497004492553818a8614f456c40038a8614fc001537fa6ca06cc429887f0a394df62f685ef0a0d21c63f78870a6f717bc2b8537990822ce29bbc02b26ca21341de46458c8a1da2572c5430a7e02842f4842e87bf150c29f85410a7a2c241ef8ae4a6eb4da49ae936aa6e71e1435586d6a6e3005c0a1536f8a7e14f4296853315954db62ef91348007210c3ca8851106610a400183bca6cb150c29f9364a6d714fc29e936a81f30294936905701f223ea9b5c7090a354da62a1853f0bba109a59cc5430a822ce29b3c86d09d54d9604d8428a6c706cc28e53618a7e150408584a0a6bf10a49aec83f10f54d6e08d801aa6b31e5490a535780920f5a9aac66b05754d4e36684090b854d4628184b3095e1abc8d8442d8bba10b2238c0db08e14d3e1cf86ad0ed14d36032934ea047408c129511b9ec63d9c2008db69af74d346bd911aa69f16c41f7534d9b5e36ac1fc8daca6971acc26851b986b646e28ffc58323fd19d633c86750ed14d26337866d0ed142b606d90aca68f161c2eb53458d521a9c2b843358f120cd499f53438f0a1844353868f0db144ae10b912a865f0cbc8a15341a4164124830512ba25603c299fc38913314cf62e285cb212d01de35584d080eb01dc0008074a677162c1e4533987d6264499bc5ad0ed14cd65bc85d6a667163c1e453318f0e155262cc25518b14c8610b92fea33f01ec8cf50c9844614cc990813d21914cbe58a8495055d4c7e02f83eca193075c5af931f21914cb610b8080a657085c3bc8b1f01011ff631082910ffa275a994c6210c7a1ff414849d78ee2275a238c62508e20f6c148532782a605ea992c02d046a412c0944a558b1a295430b53238ada175a990c223018e032c09e8337205a05fa98fc25f02fd4c7630f92fea63703448f853198ce60b2298bc5650ad6185a98ac5ed0c2d4ba61c592dd8662430262cc25702f507863ff87d3103620941a881e122590f6e42e880082670f6c025412d826600140964a7d808e316411849b3936629f2953c021254d490e2c292e8a38b073c96e51518bfe490a552c6f3154923f610888fc8ee71dc43b942fb86260bea6a7c62522a12e4e0128b92919b1bdc466452f8de214ba5eec6b71a9d2e2637c8bdc870f0e1c8e24b3b803e2e2223cc47916754c4e16f872905c548ce014923295e31f345788afea1d725348758a18a6232afc56084d715754c3e4a68a3309b228ba986c05b16754c2e1ef8b7ea6132a8c4dc851515414c1e2c7910c90fb21f441b5305841a22f645e83aca607253426e8a2ea60315e4200804911b12a3e5478a0ea5ff22f489652fb9b12) (ReplayFast.packedGroup 6 0x77e0ef91a9215921e62a3887927fa28e42898a30a7fb151451948798a2207cc0fd81db0eb61d4c43c53fb840207cc36a817ea7f31eac0d651e18cbe198468089971929461629991e08ca31d7c3a8862b0c4e4fd436d431f863e40dc48c83090e9a4612322c6510c894fde307861526894fd634c86910ae14fce24182aea7e30cdc9f7c08f27db04f40c04b038de22c0a9f5c6ab0db54db69b69126a7d30ebc15753e787ee39b29f2c5870c2d2c9e0318b268b97172c2e28570a7c7465c0eb53e1a312075a8c9c0e500350c8e1919192a7bf1cac3388d5921e1423610c908ca66f0004004812e8f8b084403685c38f8a275a2e0c5c30aae17020d6c021035916a62d49336a7bb096414f53db8e12181a9ecc561119d4f5e33091fea7ab1aac4b782dd0db54f4e28c90baa71b1aac95a524383f2490a62fc62118bd2f560328bd4895315b425451cb8a924e328cfc0e3233d0d560908354a1531bc48544c518b022fc2159c58505650c9e1938c5087a715e425e418d84360f4a0abc15703191a9e35391ca87530c3c1d4516986620aba1a8c78122d109ae1a7826b06a14f463a7918583da0ed23d1c221230909ae13587a2a31b089c87750ab82aa01da1a5c7770c3e42ac8c642f386960bcc17a90769a4b0e3469253cf81a244aa1d6c21707594c1630f9304a79b07f414f531d842e4c729e5c21b25fd4f2608080cca78f175413353c5891a0f229e1c629053d4f063ba912aa06f1d5c3a7837d206e0d929dfc36506c24ef62fc885ea287086c30f90e699ef33dc8a153bb8d5216ca9dcc20f041a082c49050e78ef2439a9d7c581077d4eb62988d50a2ab11f424b43ab875645544474815902a1f9a9b3c7590e653dbe2038f6ea6b71e243c282ae94eb0e4c0c48a74a6ab1ab4185532786fe266297ac02518e14bb62db8ff68f1b1e3499f511186e2444295ec21d03aa07d40bf52a986860432947c76f2255317e3bc863e911b223462f433386664302942c6e30ede1c4a93cc09b0bd209ca413c82717c149561fb92caa48707ec3b452378fde180a911c6ad060d487e0c98360894f150429f84a6a2cf00a404d9166a3b315fc2ee91d9046948063198469092d47460118b518afe2d4247cc2bf060e0c143ab88f883731ab40dc50a58afa4292638cc7100e547363ab874d0db5443e3be910ea2eb168495e51378db2435e3ab8730a1a70864077488b8432222c2a9503783d60ed2788c2bf05c13a1e0aa84cc9ad708a46b2c7810a6215526a8c229266134f60f7829e8f171e2c8ed473981ce1ce2692c21d027a0762689c2a50501063e0c7813903b13436110838903b1342e68582e69a0f08748e6496f82aa25ba682c6990db933f61858cf78b5a1adc58d4cf18b5a1aac58d45eb8bd617b43b4467f8e9a19fa676c77d0dbd33ae33884b299cf02ac05685fc99af1d7c3a886de99874b8c9218f110ae63c3a34ac68f0d2a15c23cec7890f3932de3c18cec99472c2c16f4c618aee166c6304c919df61b0c77f4c859c5606cc7434c7782aa319635584ce98bf083c28a855298a3089c9934c2d8b3649ea608c17124e92fae0238c5e97ab16c412a906304a52ec600a801124012e5e23a934c96cb02cc2fd8280969719d42594845a6ce21122b3c567253d2c8e2b685690bad2c762c4929e950311d41f7432f8d5a0cba3e7c1470f9e0bea53ec30f1179237e3c488de86f3026c1bc4a4d81ae488a4fcc263030527de2a4917493b719dc164435586aa0b224cdca61133526762c28bf092bb00d49ad48f983ea0d9243cc45d0e69204606890d308e51f7e37b91d08fb71bcc85f47d984fa02ac92a47d18d2e1b723cec3290dd31ab436f44f982264d5225ac5790465128e2e385cd0ae108fe11f8b80858349448fc82e08577128c4fb42b58b0a15e47d542b38aee4bb211ec029046a487c05d41e18ad6159c2eb41b98ba21e1419686de831b0b041824167a3120752086c08f0301035e81e87e5224d013e11e8c11163a0bf41c8839f07420e6c25a8c91031a27644f5804f172e027c915812718ee0d1c1a4828919ae0b740e68d13133a160c330820d046606e43f287d1100a1e8408682ba809f30440148231251e0e6c1cf818d13d60e844ec84b5192208f4608839d0fca1fa43f8883f114e013c004810917aa035c63b90e1245209fc67b8d0d0bb215fc8309137085a18148b8836f0dc6078206bc18d096a324411e82fd068e335c16b82470b36341c1318b4b196e07fc0f8839f030605c44a1404f8fca20146088029251e0e6c1cf818d13d60e844ec84b5192208f417e8b1d07220aec53e879309f2156c2af86e90cca2d2c02980d7009e344c678825f04c632dc68382b318ee0d1c0b38cd705ba2f52159c7e5107e0e741d090e1245209fc67b8d0d0ad64184234841518d9059e3f387970fd6205c1a4828b0566043c2dd81670ef241da159c775250e226c99281ab0fb1063625a8c91047a304417e82b305d632dc0c68cd705ae2f5404f802d251e304417e8a7d04be2d2a0c6c23d056a0acc608839d07420e6c1a38c77245248ac13f8d0d172e17642bf9127005244dc3f287ef06de06344ee44b5847a304417e839d07420e6c0e98029096a2f5416682d124f20b5465b8cd70cb615bc689827f0b0608c463b87e50fd623143ce87db255227723edc36f06221a123cec39f0736)) (q (ReplayFast.packedGroup 6 0x26be114815502fd265e88b829e930f0a4c5b249838aea40ca4b1cd9f17ba440a49fc581224923a60df820091af1bcc1c0873291a302bc100415b8642056a460c6ab0dbd219e433817102d63a02433cda702da364a405c69d101219b4337854690134c8c34e48038afe08ca006c00d164d16a600685a88feb00349f14645801a19122f5c00d0bd51f660068b4a8ed300346834761801a1f623a9c00d13b51b5600693a081f3003407c46c1801a2b22345c00d26691a0e006926c8ceb003433a4677801a4d22323c00d267116ae00690228b4300349a7454b801a415a2a4c00d16f1151e00686468a8b003433b411f801a047a29dc00d232d13e6006917289ef003484444f3801a16aa26cc00d2165130e00690468973003482c42a7801a1fd2102c00d0ed10806006820483e708745af817e831748ec220864082234d1436d408b801a2c9c1f7404d801a1c5c38f860f0b5615c2025d2b70d390036045804d07ee4b5400684c3083e15142a49311157e07cc26c400d89ee013496a84b90096044400692c68097022c02683f725aa12e40c5804b040230fc36182a68403022c92a804c83174b140c58c26809b022c026804b080608040c58c1a840313cc261418ba596022a026c08b0986062c026854b18f613dc5d084591a62080486544f78316116c02642018986152c63d883d0fde449c60d41f383160134100854503e61d842a381a5067614e4257c13d02fd022e345808a893306c411e4165a24e00a4918408b82ca345c8f084c300d2062c3a985450a921d842a5849900961b5c2ba86c309ee2bc43448aff15ba4c44460808b0f2e40ac29d80d1211912660b284c30a8a15242a58c7b19ea107c24c84f9095e168457684e30676260a2d0c5450a9613541e68ad8895f15142a484af229113e60b28d170ea615142a4876119761b6c363914889331d4c2a285490ec2200c36d931083f716843f1416583160134345816508b62e6a0b2d2c50d16340426185450a92152c0b28bd9001a31ec67a81fb15e20b540bc84f9192a202c4338ad083f71a2c9628d010a96130c63d8cf509721b5465d81fb031601342a285470d2e4bda0fdc6d50ea607cc0c5804d0d820ed410085490ec22a7c4c182d5061e0c2453741658d164b1468084c30a92152c093849918f633d425c81650daa4fec65d816d1305059634585490316013409380b7040215140f981fb0a8e2bc40b2939f11a2344224cc68b098615142a4804b09ee1264578808f26211266345804b09ee126435d86831829059634592c51a02042c0b288091829130e261830d040207cc0c185450a924c3a153c2a711d12346393893e8a2b19ac15e44c38a2a0ce42614879804645ba401c5450a924c4455f8abb0676136626c89748a2b302c3458cbb0a2a4b2a2dcc5c90ae114562dc85148eb71754578451587ea13dc025851516aa101467a44f787ea100c27b46a580464a0a350c01905051a2e0c58453009917861759174825f0424097446b907e218423544f99976325412e85e109f116e61ff83f7169d14ee24c85b88a2b15242a5939c89ef0ff42a4854b19ea102495f8b4e89eb12e484544a5885a002c25244ad8b064b82153c65f0cc20a9c61343d984661fac3f488c5114e0ca6345856121710a9e4cb8c0483170a9c0c584ad06520f6225fc3f9259512b615384c2865315142a48af1011e12ba153c3290d2e0a9a1ecc2010a8a15240f9818315e1062e0c5854507b111b622a8734854f1d4c3ad851106520a9c39743298316200c97c42a78bfe062c288875b0ea615142a3854b10064be4399861306d612b415389cd138a272c4e784f509ee187c9e59309070226c41ca854b138a187c2a289cd0eee15244e482010a761d8431e917f11621a84352881913a226bc1a7832923490a9e3ad87530a22062c40192f90e660dac30985ff0a8a152429d85470a964ff428a820f15d62b5c57b87770c3e4bfc984838115060e540c382a708da46d425f81e8854f151c2a58ad710f222ec42e84731a9e24bc1538a5290f3151c2a58ad70c3e1ddc31e44ad8316200c97c8545095a28ca401c18b0a8a151c40192bb1399200e2a28547100512b630985ff0a92151c2a588790a2a2bac56b8af7095a24bc24884d5252d21e630985ff031615242a589cf1392271425688ff092213544e044ad8c3e1ddc8c09122831712b443c820103e64e7c2a285490a8e23440c58af515d613644c248d1895a21e410081f3273e0e342a285490f932c048518af2831712b443c820103e64e7c16c876105a60c241c183890a2207ec9ff81d701920dac2a285490a76152c289893115462a1456c8aed14e2261c10883930ede4cb40c580d1029a258a341c02d22dd12b68568879059612b4261c337280112be2a2854922824c42256c51103f607cc9ff81d70d7612bc5e28bf90b0612b434488c7107635c426144af8ea61d8436b86bb034612bc3418c3f005a04c43e4883911ae234468b48d78a2207ec0f993ff08ae075a341c4af0a2207ec0f993ff03ae068c25686830262235c017802d166e47ec60a46838f92195441c88c720aa1a2434185831872118c60a44af8a92151c08384af159912b632d865f0cc212b464f54018a8a152457850ad83e64ffc10087530a8a15243b0817f21594ffe43c82d7027a0b743a985450a921d84856c6db15e1) (ReplayFast.packedGroup 6 0x500c87b542b9472282c1b989a2937b26d44de5429a82208d2859c71f0e2e42caa13c19f0a714f760fa93dca84b067428754238ec61d5436b5403823a500a7e9cfd31faa1c247e746e98f0e1ba236cc7630eaa1b62a10c58d0bd61c5c30b45f7a42219da2f9c5f30bed507e6758c64895712ac632541d8f124faa7d9d41d1f560fdc7d9541d87fa100c7d1541180625042683c77d1a0d506e03b894ea6734ce450354198efa1ccaa0bc1ef08f942ce1cf90b2a82b4174578529586ba4a541645413a7ea4782707c02b1c1d5046014802d1c2d503e34b8736a81b1d5c3a686d6a817502c93250838e16420aa05c19f25e546563be9194936326c44e9836f137150062b48616a7bb07b40ea404d8c2a0132608c3ff18214f5619d93d494eb083453a4a7d842629f207cc0a301f11d961568764a72715fc09946b78c5e4f72226c02b08990b0e35b82c28def1bdca0048d78f06235a8cfc151233d105e20b9392a813106c98354078ad212ca9a8c08700fe006a279c23b09e546b62a091ac94eb14fc53a47cf872e1f3a53ec62114f903e600a80f8941b048c9a849ab9356284a4d2c9a514193ec6171835505cd36e61ff8fa2897f3be47d48fb1097e3f0a451c8a31b71501634a86daa80704841005401858e0d8a9ffc13702fd2d2e33a8b4aa7fb40c426753fb9442281c18889eca7cf25445238315141d27de4fb8204a69f4d3c4a353e3929228842728a1ca13b427450753db85c60e141645195a68a465438b8204926f24dc4a353a196fe253e3fb894f274225424d5c9ab06e6292a9e5c13d27114e864a784dd14754c8e9918cf4a69f255c1b78944a13b42745244a3f86de28024d2c9a506e628fa9a4c1390282006a9a1c7750ede292a49bc95706e624da99cca2306e6267a4a7c7f709aa138c4a744d7946e135c5195335827e04dc00d47f78fee2522996d09f14dd4b168c492c4a6474d0c3548cec89e70bf427944d789ae28ba984ca1925f728dc2708a32966f07e459b52f986be457a97bc58d0d394b862c692d4a5bf14644e04985a5be26121b4c2a702850c261c7830906d14b5633b869c9c1f00bc70745b38d6616ca8a0c1cd22810fce031815507e50da615f8368a58f0a9c8ce514185a24502962c197071d4aee2b2856d0d394a66816801b054e05fa941c5f904fd191e3c286d70ec61e1436b93730eae191a91cc1550d7141561ad8a57073a16a452b83590115299e2d286b894af09fc13e856b247125ee52b897b12b20c444b4467b8cf60b8252bca57061e0c545334a5194a245c454b4d9582da05c46ca4d7d9afa4152936c03d2665329e0578ca6a4c302bc14152558b0e45628a8c5810b0a454478f524d8b121c6c345524386d21bdc82b44fb8be211bc27d93450e4a1b6a918c587268e4c5c392871d0d1547863af87510db546d637b86fb094546962d3934aa32f1bdc1b44fa19f421d828cad3450dad46063628f66a2e71d8c0ff92c8a2cb17bc05a51598bd6185a1adc5f906b5333e37e8ccea2931e24460435b86b609fa258c675096145061b4838ea24b15942d55123801a0fc288dc8131e89435627985aaa1671ac410243098eae0d5c1844325864a4fd436c50a3a1464bec203924ca15b116458a50a39cbe39942008d86a113247c94c88f6a0d717b437b857093ef27dc3598570a0cb419472f83fd1cc9419620193e69e1b419478683fd1e1d419620183f71e2936e652f8db91555416610a88f2a0af1bec2b84e719ce239a41fd8d909afb43540b68d7ca0ab43546c150478d86393a35ac5a907dd1ac635a86b10ae140ce1d0827506b240b4100502ba70a408e0ce850c8bef17dc1024feb86a609dc9fa82e29b1310241fe8d889fb717c42b84fbf86b202bc2f24fa186b208027b7c71d0e4a08126fbc483269936e618989709ae307bc0fe850302f531760b88c5c8ecb1d949014a5380c6294a69bcdcb080a3e72698c0ab01d1340668086cd0d8e3faa68cc6c51fa9345e68b8fd107fa3f3268bc3f708063f6a64ecd37193a37b41fc8df69a23446c6888f6f1b7134461fc83fb1b79341e9a286d89a033e843618f9e99eb30fc3ab8cec99b7029c9df827c997702940664c9f8d5a1b6264ac4d90c2d31760b68d98989345946e54c3f8d2e30e63be8730984f1d5c3a686d8824b049487b44d9a68a136260dc71f0ced305625b908a9817011c2cd9260980b4ad436e858d26892fe68c4820097b3046400d40f581fe03d41004bc5a12e1cba5d0d02d20d5240e4838903062224525cdccdb05c52de653087ec96ab46c45374b4f816a006a5a5d3850a0d298601386550f6e31724cdcc49046125865308961133529b654e830f14d92cde3ae850c964f3efc0d98e4a95ff449c84093da95e715fc2c18edc95d700a48328acc95a340c42664acd8052482a564c86d09d12a8e2ee8550953f177468c40b1816202b42a545058a0a490a449c70f0c0d219651f8a2309aa29223dac09b0366009c06087b50259158e9c2850c88d7042c0d9802708d61f1c09844f181360592252c57b0bba13c432f88930ac6214443284a4950b067421c80b495070d043c486da94e3389477c81b31d0129be8ac9310832f066c0cb801a94a713248ca49db873e054c10040dd81c2037424b49cba5724942281c137027e445a18fc2bf06fa0c7a280c4c50a02140c102800d08f1))) (q (q (ReplayFast.packedGroup 6 0x3c3a4c8d13b053e50dc4c852e78b024b9aa70c7570e9a5082a6fcfc31d5606cc7275125a24a099aa6ec5790d9a2382a6dd43f29b344ec13352638aea498a78dd4d71e3615ec78e54d78af215d42b98f1ea99b1bdc2b84dad88120ff46d6542f846a4ab4a1749ad935a533282cc62121d9357631a8d5c831b063482c4a01831a280410889209403063482c8970935326a45248371140110de21b8570a8ff15dc1dc48bd8ca611fc2468339066e0cc42ff830d117923de109821711ed416610c9058921717aca3f40db819e036c485519d814603a249ccc8b233923b6476893892b7256c4b554d5a186222405a4ae38a7a15042a18ae2a9a7523c03b47e18d2a4d1436a44f389e6094a17fc6cd0fc1051e0a382fea9a307bc0fe850302fd328e65182e6980b193460254cf8f56002403952c3891a2bc2556c579155a16fa94ac5d50db926f692589bd028529b601e92c294b3296453643d98e160f62899c0af252940fe2c1903e8c57031c89945b38c5616caa1ec78711814e6606f943c996f0e0465b44ab82b212aa35bc0e70d6d1d0620c8ac884d71d0413542f3872a0bca996d32d14854db62bf936c96ab2d54521524d8e464932192c6ad0649202e2c4880a87b315ec1ec51ad872e46b230ec58d2731186e30d861d0fc553365248a410a2e26a284cca35121a426451248bd931222f430f94c8a997457c46b846ea96f52dc4ab54c992fe2b642728adca98f123437554c5a9022bc2a61c6410de246bc2f254c18826019a52cc31514b1146628c8a32a91f07d40fe948ea97f4d9c90149cb939617c48ae499b8052266aa5ed18903b552ee126829e991332240fe91c8a97309244cb54b79496139452454b58bde4f92a59c53303b9346668c8fd0a9631ce41574a798be229e48af54af84be4b0a264c4c90401524651a8a251416187ca4854ad921a28945058a3525e24c72a55c249055d52061248bdca1631d3ca40506b843242c2546d06b06cd016612c805904a51ac63588a8ca9533f1c3618fc2a94f09645ee54a5a582060a181c30322d5522e19b81428323064405a4b4b8ada2cdc5a551e9845247a2789c1c9038213da6a1c0131a850acea4582b31e2615d478754a3985206cc5e04fcf9f9e48fc782419d833a51e223cc05b082a11e2a50c66112db491411948bd931222f44b6549f804601ba6f8cdf11bf60fe46f3549d83de1552a4dd1a500ee4d1aa4cc7170e3e1a2a45ec18d117924a630f8928a92f1dc431e4e619c722214730426d868e09b2a4ac8851b6d364e012802f1b25144e2898ac2a90f440ca4382e481cb0394129549383864dc257bd13b209e3102497cad7125e2a8498e8af6a48f3c1c3618f0aa327121c92348998c422262070c0e123254d9e3a89366a807500c3a9549191da22f22d9c3e70b65072e027840508062da20e1c1cb03860802a47c0b52061126604c80eb09312d3e361916087c30f8423d8475169d273e3618ce89373425c39948ff939e26e447f931d138952360d88e74a9170acc2c185791ffd2c165538b0515be4c7449a54899e164b2c7ea436386c60d843a681eb0aa9521e33a90f2957b3c149658fce8a27144c55e54858e9e521233cd2b924a20d8c1b086791ab145562229154a90b1d5c3af89f6a90711646a854818eae1d7c3b189f69397272c91d547f8b5215c2a3ecf051d0606cc713547b945a28241b789fc8d430df446f435f8bf20d7c3508752a8f34e142874c71804a011c63854778cae099aa3ac6c70d9a39f25adcb8916b615c2a39ca0f148e0c444f95471a12e1cc2a37c2a510bd333e1c782d1199d12c61ce84b1229951b64f88a370622282a468c0ab11a135c66b8829ea23b013c965809ca103181c84088029917004c6454fa1a23a3e82a35c0cb018e40b28d3c683234d4f369e69354a8d351a46c684031b0d51a620284091cc9519e50389fb06de288aa32cdd7080a3eba0eac1d908b60752388c76f0e21485e473921701e1458e8b18948a8c72d94233546196922dd43858b6e8cf719ec6dc545f8bbe2d42560cac112ea0c54548545d920e245418a88ee8c23306c38b85a90c21516e1528b64a8b300940188da6a7b73ea49658ef8a4ef4f6c1734db985c249dc1734ab1956236e46e64d339a6608d24dec0e9054d26d64da89bca8af3ee43618fbca8ab4c6c4a5545388a62c52a28c31d102a08d2a27c4d112bd0c2e9a6830aa89b10246f24a5394a611f2a25c5a708f951262fa93f4a88f07c40ff8182a88b177c2a8544387660d6c102488983de2222a20c4d5134950fe2d39122a87b09e414f4b6d8a9215c2185cbdd07d62db42d6830aa8771d444cb54378c5e50daa1cc30714a60c12a1bc0e7053d50ce13b9432a7a3132c9e884cca80308142d486b8a6e3003c9b8525d8d620c1a2fac5f50bf2130a08ad19d2496045c08a80f5234d30fe61f8757221d0c0e0fb829e853b0ecc1d8835b17f648d414e820506063e82164d4030591475e9258282959300f499d468d90721b0c56446878d1a156c3435099a3ae42642395047a08e394a923d1190841373e14b925c956310141fb8dce94ff1e244cc422b84561e241da49bd937a29fc1b88ab0950f15bca0049b1950e26c49238aa6a86b06cc5304a87950e26c2464c5790b362322a19d117278550c64d48187140150be2c1901e947f292451f8a0ea85b) (ReplayFast.packedGroup 6 0x211c24e53ff8efa171c2e69470a1a703bc8698a00a6db1a3c25150d78e9e435a5b6c7210e3219dc5b646cf8eea1b3a699c57f1a654d0e4c88738a623092c15752f3855e491614c8266960b1cbc5828c4ca343383c1e04df989024bca43ec87d07813136613872e960b1bbc37684a294a700a46269074943f285c5038909263a287a47fc583248a08d23fac1fd14a50fae082806707d5163e267895e897f0cf415743eba62242b46fc858d0b0e1b7408287f50ca6163c2b485650bfe0abc22c8615088a12049b685550e9e1d349a180c323420fac826942b11fe24bc582851728da12fa9b6d31104524d0e6fc858d0b0e4cf636e91b28fb31344266874f0eae14343ec53119bf216342c38f1d8dba4c226fcc6150ca611fc2c685870dba04142c785ff1e3a37e4a6341a186fa06826fcc08f0dba10848508df89e3b11fc2c785871e3a023c12284209e3b16342c386dd298d324664886cd0d8e3c72082c491020946261808252820b040c6258105092a161c2c686dd26591fd62c685870fea012c248849523124c1636e8a42a313312c3fac0670fe9232e46585138a262afa3fac5870fea163436e918925f31bac24691b2a31316342c386dd043a427c8df848d09ad1fd622c858d0b0e1b748c4848d0446476c22e874f0eaa1204864907b1a8631bc3fa81f5289d462697c821d010601ec8c4845d027a075a97cc5870b1a49b636e86eaa3cf050401f460d8efe162438b860d0c86306c5b641a58d560692192d1b50649475e06786210f8945c61858b7ea24b104c95551218b36129261cd33d1871443e2ef8272a1ef17bc45f4e0fa822383a413c827179d317e6648c5ea1c71df49fb860f280912ee25d8a1092db160c4b649f58b0616147d744bb80960ab425d89f4a0cf419c4a848098b12202284cc1b313353efe90294d889b3161c26c93469503169c2098a809e2b008c8f34769a05a0a0c14091170ed137d66fa86530e521cb47df92291bea3c547b793f7090211fc5374fbf8c5e532c24282ae9beb120c237406780ce22f6329920680cf098412f806681d301540744067917a019c64cc33705c9019e24680670b1a194c85682af066e0ce464c86930f021c9c38b90dd0aaa07bc34f85f113ee257a64cc653067229524cfc3e709a11516202854480cf117419b865300cd15161fb8df480cf22f403382e58672290a033cc9908aa019c01f8481215a116418682af04aa0b9411193e123b6075c00b87511f7e265a172d0ad0bfe5242033cc992966115422c8481215a0c3419c80670f0217fc4cf4067855e17fc2aa81eb03da07bc0338759052e0d9ca56406785ca00fc157825506720c842ff869f0a8a39c41af90f70e66019c6fcc3cb1bf1326622e8c991b5f0cdc19c86ea99330b5c2ff833706720cc432994c724da32646d7845909020b5c1988339066e0c3412a82af133e04e40a0943b23b536be2988d6526ce07bc34f4c99866e0b5c32985f119321e0429a85311b5d40263c085310c2a26e264cc5f106720cdc16b94c724da0cc418685ff08b212044cf822321c5267e4cf8c99255d37e65059343213136be39986f323ad36b680483fd081237e24accdad12b236ba539c7090d0e29cc82250a3a1c2119a804d00907fe382a1edcd4f07b645c233fc74f0cfd427643084a0a0b3012c08a45f98bf20a02546d31708de2a32817c70915853c56392871d0c1e27da743cc6b1bdd39c600c82c50bc9335624a8491009643aa64cc9ab09ce24da625c04b067212542488a42987f10244bbc3ff200d25661ff8f148b5f42a498b8562829305244bb814d12b113ee64c85be811328bc26a8a3280970224025813d2435053e0a793fe844b4eec9cc93f48097040c025822503fe0cdc0c1404b8206040419b818100961d04112909f218613ec20994da89f7012c19b82a9044a0a8c0c1909f218606041568491092a13ec16a902f027e53a47438cd5265a30fca20909c89f71254248804b066e089415185b50306427c0c082ad027e13ec17085af0b0e116422292c108de4be4a0c8a6e8b5f060409f822525a6024c84f82a901d616bc6258cc51a3a05941ec8e7089f70cdc0c0813f0922012c2da822503060ab41b585af0b0e48c422284fb258116be0c28a190b5e3312743c5b51432331468e857f0b5d312e9888c3f267116be40382350fd6205c11282a3213e0584156912115621aec18e89e1146a41644d1404b82020cdc0c082250306054c86182a30922012c11291252705012e24a8491066e0894151818302a6427c86182ad04ce16ac2d7804b262e443c537404b84ce15ac11282a30306054c84f90c303023a1c16e82d5009643446258bfb21462862025c56d0aca099c02592bb26222fec37f936c9d0f089484f86dd14dd28368f68a0d1d0d267e4cf8a1f140e4c1450b43f18b520fc2a7cc405080636ba465ca9111962afa78dc57f1e3553de04d842ca2a30e741c7927e830b45440c254f58d2e1854a7554f380ca006aa78c023093a50baa77d18b197e2c62a76c5912705268650489a106da27f2a72c2d32485428e075826729ca428c68892331af54db61338c41193a35ec688936d21450c461888a08a9d7425ca0c54cda162134a821d0432999466e3aa919a99ab33548789338a9d3163416a84452582539e53c846ea9cb01942d88491090a0fbaa71cdab0812)) (q (ReplayFast.packedGroup 6 0x149a768c6ad02b539c610e94bc994f0d0c36e45b98b9e16e23b2c2090416083447946b18eca07b422c82a30f0212346538615245204142f880670d6239c47608757284219ee38e867a9d831854345854921c539c630a86f3070a1a2c2a494f4994f42b408280671ed9306e00c8e71256e17923b2cd6505470fac2374105892a04142378c1b0546457c37987650096124422c94191485306e2f882a9194e1d9402582a30502457c849801100324adc1c18c4b02862e6a53cc5f124523e823b2c1030cc616342f88765276248a438b871f0a9215c433982a314f11d9615187650cc6163416794e68ecb1d942c6846f2452306c02682668ecb16343b241a187120682744c4cf099a16b41f74e239a0a0f2228cc9a30a3228e26e4c21d27c136962c686169a17434466b85fc990b0b8c685923a85ff166c17f4af39b4a2bcc7608405080632126d2ce8915e64b2c7604d7388ea31b2579ce8908823b442298ed708aa3b7422b8e2315e62a7e04d9127153e17745298517227133be2008cee9a671b340b888e099df01240118f15046a4e9c3f284df26b132360b88f14990b36941318eda91d7440c17581648d971b2c4754b75990a3c5a5a8c1dd1345264689d9437263e2642598d1d52896175a3ecc01b001a40c459887d8939f0d1c13745d1880a15f497a45bd8bbe024c138441183fe1d8c5788a4308221342231d25b05fa08ec231826104c651da231c0b7139e16f423181d28b7b16f44e7922b0ba21d740fc839b1b920b824e7c5bd139e02dc5a8845703a52d462e882e0939f48ac2e8875d0eaa07e41cd914108b61cba2dec63304be494c2e882fd066e0b5c2de8c0d19d22d244e786d7804610248b045bd8eaa1d742e887310ec61b5c915839d03e20e6c2de89b5039e155437545bd85fa2d44a308b750b36535c3618409187616f48b694f096eb35cc3858d6c96a32d443618c2f16d222946b680231a652d4661d8d77191a2dd401185df1a65273e4e78cee93f3161420286228ba32d444fc85d124b527e616e8f8b16a207fc0f889f903fe1d9c3aa81f90ec63e448e584cf234a4e448fc91c50c3a466a7c8caf11f1b12344af4f8b84c22d465a8848f24b52d4617e823b16a20b6c1334b51a9da2d4405b911c96a3013c05b809d006248ac2018c8701fa111c69f88bd240e17a46b6863316a122964528d6c89770ab425d4f818812157c2ad927a86ef1dac3bc83768c1b163430694988c871d9c3a8875f0c8649527bac263030124c610e813d068605fca3591ce91973ecc465491f9262456c48f4f738a764b4a7b6c2af1eb30a4c13344c98992081268ccd191f393d5666b9194872f0824106894687270e5c1c989ea9e53065c8724f238ae243749cc4c398d2e30e467a4eed8946309a773c57f00521fe43f482348113022450c4ea1a90a132a722c1ef03fa05fa6e4c613228132b6004806b2649178e00c801104ea265a037cee70bc601bc12a8f228bc73d646568f710bc637246dd4e3b97aa44ea6e4c0230af203ac204817123ca01d2656c06f04b23c8a2f1c06f04ae3c8a037c103047603ac6dd802318963d642f18f7500de3d9471d8cae80df008c0238cad0fda1eac0b8806e995b32b46e44e3b8dc21f9c3014dc98b221b9c71d912708aa3dca658c1b1134532b60118171083210347b894dd1ed92fde0da812c91ff00a447f85612271178e0758f59207e1fb43d58f23008e05c4a4f43af855e0ebc133434f80b6104404841659dda2fdc3f6883b02ca3e2c127834f080a37221a7cbf70fda20ec77681651f16093c13184031f3105961a781651f363bb42bf8bf70fd2229c3f2883f0882114c7c88f950136411452985170859059622a8f8b0bc63e6465681651e523bb42f18f9904c637240188bf70fda1eac657c40517d5178e5fb87e70f2e1fb441d81651e5222e42f14bf79dda32bc72291271f3611545fb4caf9dda115c5fb4cad84c23e025fbc6031f15178e6e4825f17ee3e021a7c4571c89077e0038d4882cb059412c8f9882cb05941498f55050e3bb46588cad0af2095c6e482551f02077c72294d920ea1f943f3903d0f2e532c44282711f2215742f385e3069e16f42df87710d7e45fa0efc2571b9209546578ea10476077c1704caf9dda0f4c3f6883b117252421a7c40708823e2a11ec5790802012478a416582ca095417090c71c8a536477682591f3215e40d1838904ae08f46e480eb069e0aba0b2d05904b23e64776849d0fda1eac12a8f8105c20d3c0b280eb26023e345ea913b07ea05c403a416582ca0aba1a7c2591f323bb424e87e9114e15e4319834f0ca63e6a1a7c60520e641c42ec8f9123323d520b2c36b04b23e64776849d0fd2229c3f6883b0fca40f48638e4529b200a411d8caf06fa268c14e8f55289e3e6c2ef939316a2443c0b290b70c6a061c372834f2352223aa27c8b9289d1ebe20087aea18f431c12a82e0a18f095417182591f3208ec0ef905984ae37220efc039039a0dac776849d0fca40f441f9059019a44040548f551f22293c92c888503be431a82cc1cd195e4162a65c2870526532aa6cc09b01323e444c38f54a9972eac7aa549188ae3e2aa27c4551f15412e825812ca4fb449c2a887e70aba49f23fcc0990ff21ecc453922101820dc40995441a876382c2018deea87710142048ffea80b27dc1f848479ab6) (q (ReplayFast.packedGroup 6 0x7fc5de8243009e2a7c2298d668487013c2208d4a8407052c136801d0352080c12f8b69004600ec6b688a5046a09b43f488a70352013c304870908a6357a101c25f029600740ff820304862ca2139d22703662d82121c02920a21fa4453809f009e0e741d0933308a62dbc5b08a9f1a462d5c9328b3c8407052c17e859b08121b0c43c41ff88ae013a0a5cc3b035230bc2ba82fd0b360074027803b186a072c6148709088230742ee84a5184648f4601866120f100ee04f9333009d00760ff82030296080c0ff804f007a00dc01d801d048509b60d4857918c5090e02782fd0ca62ee45b78bf31aee011c43b87e50882351404d87930212042c654923d1aad080e0ff85ff0c66013c01b803b00221d741ce875503f20e84249845308821cbc2868203048617642ee85df050a31fa121c55123a22ca2101c04f007607c401e81f903ae2e04a518891185107fe0ff8495240d07fe027803d006e06a404f81ff03e205f4a118a42835348bc24a81a90096027c0ff8763099e253a0d4d23d0396013c2c5809f079211040098b3719d609840d441d38882013a0d4c1a905c5072e229804e8353027c564804e81d729644ad8980817715fc121409f891e124490340718eca23f4476406f80f6020c00d404f809e01c4037923f185d01c604f825f00e201bc0278b3303964b2a04fc669180e1fec027409da5762802038c09d00de4a0417e8047009e0094034809f047602ec20381a901d601c43d6883d04ce0b5c16c88d9178224fc61d41a9809e01bc04f80bb035201a417e823b07420eba0d4c2fd004a18cc630414b8ca630d205dcc2f017603ac90388bd0c6635b44528550817727e417e409f80de0bf411d809f00d2099c03782e52452027c17e804f0ece080c1cd80bb185e194c34f80eb13f102ee17285ff24520274037809f05fa011c027802525021d9c10183910736101c0e98b17181a2ffc04c86530d3e03ac025807110ea13ec60587a50f520a2414587f100a21ecca4b8cdf029602ec45d8397035207a20e9c2fd080e011c84380eb00cd027e172922903a6027c5a281031179027e03782e52452074c15b85ff009e0bf41ce8391073e097c54a8b4916662c4c59e82370fca1fac81e8821013e118c1668b29167e02641a3826d13d209cc145865305ea179c501837722fd027e5998b4905ca48a459e806f2502027c596849911790ade5b4825f1995074e0379281009e19a46748c2f006208d43f287ed100a20ec15b899d03a50ade643830d05fa329415b82eb068e158415c46698cd203ac45e82e48cd301bc027830d0cd21b843d8830d0eaa1d8c36f86cd0806023c49347b180de4a82370c39f07364222334c30d05fa08ec081826689f7011c01285770b36101c27d42e5813a013c33482e5186a100c965804e85cb19a4027839d07420b942ec85df04fe1fec5ff42e5809e00ac334857705ca487445542e5809e19a42bb806f05fa08ec3028633240e012c081849509220b94133466980de013c6b688a50afa30bc01882350fd2229c30286330cd2040c903466980de2da402793a9185d08fe6a1814280df0984859804f05fa0e7c1cd8c0704c62ccc0379447195e10143d2897b0f2a1fc42098c1722ea13d4175929080df08fc2ea90b304c62ccc1308c0700de3034027809d005619a41ce839b0d2e05c4202896512d20dbc4be46698d7630ec93f85810cb619a204ed0b3013917460848128847f012c917406fa0d6013c370826104c601bc977823e89771fb441d90ca80df013c83585d10dc24b2c2c28031046a1f9481e82d106d616d417e81ff03e20e7c1d0839b0f6229e491780eb088a01bc5948b8f17162e445d18b2105d612ec442816f18be27aa037c0eb0b0a00c411a87ed0f6e34ac566806e8f6310145b746e184c6013c8358b810dc203ac91746e185fa2ccc023802b073a0e84370922924ca30d460e8c7526820fd41fd846914ae305a370c02b05fa2ccc5ff926f04c21ec460386e1195d1746859826304c2013c17e8bc11666301c023816914ba174461a4a5d85fa098c599804704c2301c5e09293013e41ac52e81ff03e20e8453c922f17fe03ac02887a5254d42ce91f804ea0d702dc231809e9dab0a7ca1b930c8db3005c09c93e088233b54a7682d70db212542084ed5a9da074401a8091069e3c4c3aa942323b645ca73bc6c5191d396e72d8eb71c4206dc76a4c57836638120d6c409035904ae62b812a98c3101c6304e5b9cb606d40d88e769cb7396c0d98fe4a0b341640da81b31cb14166a468fe294e715ec53943298e1615ec1944fa1a5ce4eba78ad2351e293e6e5b28761250648d43fa82049f3318841484f95a9ea503a7c5c3390db916fe2cc83fd0b7d3db62b890970bd61cd2707c02d10ee483ca6787ec953f15fc54f4caf804a32ba6b9c0e726850d7e3a6835e81f3118c07c45f98bf2451225cc4630971149e3c08526940310546b9434f806e0d3a3fac75f0fe91f6e1c087da933f1acc4cf454d876e383a0c6ca010a9a0632090c12122653c5e2f8911e927b18a49cc4105855a0412066c039019a23a60e3846311d1086e10d854d127a012c8354349874250b2179c34905e53c561cd9442950b00545424edd8a56530a76dc58329411936326949a8eff118c8d346118efe18421afc75906bd045623181149daf163485945278de2) (ReplayFast.packedGroup 6 0x1e042aa8481088207ac0f690a90792003c009850119d6133434b895e88db005c298878108da115439a86ef0de60a0c00893c488db1f6429892e90f021254157846d0eb2527414f446d8a621e0423647d98f66005c24a853125d21e04157829b049a0e6c84b804d0e691ece00b84950a624ba43c08493091a115439b872f178a0abc1e48011237218b6a4e862c8f6308dca1747a99e5e38b47468f2d08d63cc23d2c62d055d0f1e2bf83c68f27127477247679b46315c6c7462d8c5a52ea1e3c57b1dfd005e2c586150a6216442499109078e0f0c24a92e9002e0abca55832102b6030c3c944d3855e0c8464440178c2a14c42c887810ece442458183c30b1612049068017066e46ca08eca1309ce251a00bd1090ad21594171927724a2005c08e83ef09a646fa106c9a3041a082c483479398de099a3b4cfb91df62a7c7e447678c2a14c42c887370f020f0c2c582d7189a35ac8d9401d803a3b023b2c01d1ed91d8e00e8f9a859300741644761803a1f62264c01d09910da600e83688ebb00747b94755803a3d52306c01d0c1902c600e80b08ea7007478946e1803a2342360c01d16d91ad600e94048d3f0074750429d803a0a7226cc01d09b10fc600e83f08d2b0074485468b803a4b82343c01d13791a0e00e94928cef0074a4341c3803a070a33ac01d2805184600e861086bf00741af4669803a5002322c01d287d17de00e94488beb00742fa45f3803a45622f5c01d29c1179e00e85f28ba700742fb45b7803a3dba2d5c01d13ed16a600e92d48a97007494c4549803a49322a3c01d224514ee00e92308a03007435a44fb803a435227bc01d0a01137e00e8c9481eb007407a44c3803a202a045c01d0115013600e804c801b007400644af803a16a224cc01d0c89118e00e85ea882300743b04407803a1d4a1d0c01d0d810e7e00e868a873b0074341439b803a19da1cbc01d0b5504ee00e813a872300742a54377803a152208fc01d023d0d6600e853a866b007427b42a7803a130a102c01d054d080600e820483a70074100412188621ce2030c01d037e4d240e3800c80b30ddc16280a707223d64133827d06b2074c02c885f0ad6045407f812105bd0166162837707223d64053827d10be15ac133835903a6310422b8253072e2d9400b806100ee4a6c8a680590bb2471c19a80c9055e18cc46591631af6311c68e4397820246144b3435990be15ac053827d277a373c1ac838301fe1684080935a81ff007412985ab01fe259a1c8c377014e296c7ac828086ef00741bb85f50da6128c33b829710bd0dde00e93910cde19b41bb854710110dde9c8858914b60b141bb801d15f61f7c46681eb03ee4b1c6514377803a174c9c8866d0cde296c0538afb05020a5c1be8205091a1e421a3cf9d1dde4ea46e542c58096029c696804b058a029c1a342c586ee296c57d80a701961da41c182c505bd0dde1bb821d28d612ba1bbc04b014e44048de9388868f46f40c0432f803a484433a42fd92aa16dc4a942e5a432518a15ccafb214506e60a9832f222a06e411388df05a231620dcc1b9065e012ca5542b78d261a6c2b8428b8baa2302144c01d11a24a62142c01d043a2fe2139c01d0302020c94c4129821206c4094426d868a31a2121c01d0b0e1b4c36885c70bd61a548ac4203a9ca0e3a0ffc1ff07fe0fdc6ec41ff9f9a10146ed41f19d0607c475781db1d6e115c22084531c2a3ac454f8eb283e307c46cc825703e236640ff81f11b32080c74180311d1e076c75b857d04be3a8c1de81db1d6e15f441a87971859080e0f88d99080607fe1318eb483e34ea474141db9d0607c41fa81db25963aba0edc1db281236620f8c1db1b324c1c7578e8325963abc0f884031d69076e22a81f11d6a3abc20381da83f348545ce84df191d07c622a826304b23abc6cc8e8f080a3a0c2c28d99008e4bd413081711d45076e741824f107a1fbc24e41d38d5a23e4788891904a21a643489056839712149f9417b80f605ea0d4c3991131052e8c380f0813f01ec0418196809f107ca60401d809e114c00e403b87a61fac46286c50e121a1a00ec01d0352027c02782fd04761d743aa81f103f2099c01b921326661cbc0ff803b0296076c09e84108297027c02781a9003a0bf411d8267221a15a4909839b22a100ee0ff809f009e06a400e82fd0476099c88692130eaa1d7401b93330e5e15a40f881f90736075c8a8401d813e013c00e82cf0076300c909804f0296115461a414b83fe2e04027809f29da2ccc8e08bc1252606a4617859105fa1d740fc857308a611041e48c1d0a1a004c04d85dd19d641fc3358c22807700ec00e804f013e53b42c881a924260f243738b69253a00442bc82350fda1edc594804f013e53b4596839d074209f40e58273167900ee04f804f003a164437382cf29da07c40fc81cb03ae00ec4d18b7b17ce06dc16c8bd28077013c2c8809f0dce00ec24e87ed0f6e15e4011839d0742052c6508b8f0366489c5298c7324ca326a0a5c49d0fca2184027814b0882013c2c8809f0dce2eb41e480130eba07e45d1850d19d620c45d4414b821212743f686550af2008c17e804722ce074c69c81b3026100ee011804f013e53b40d4839d07422fb46528bb3021208c43f287ed0caa1edc0e58d5f0366489c0948b3b190e499469f401d803a052c101803b1aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe34920497b8af6114c4bd497d8d3e4e8c52d497b8b02068c1e08be9004e110469d8975a6ca412444b45818782115422084530b0222a40d98d6314f234ea454c5430a7a22a4246847f138d16064ba844117be4d9442788410b022f6c206896492eb09944ba924f165d25d6229844104ca493c4ad48a98a8614f44df8481138515ee4b283c10af622a4132886b082a2d34501893f893a304a454c26510d61f9441f936519f211d42a1853d091a28a2435c40d29d915ee132857b19e653b422084190836346c6948b5326ca215c3f7849d1831211629f853d036e1c3c28f457b8af6211443e88490fde21ac4fb8d0e90fb0f742c0897c90d715ec57d48458af62114335c66b1a1d21162bd8d0913ee2ce2335cd09167221243f7857314ad15ee13294ed0882106420d851b1092210c3f7885126ca35045ac849d183d146e59c858116d50f0613283c116fa146c5cc845529da2eec22083f5081a10645d28b9f176a15ec9b4451b970600c428d886b175d146e5c1866b173e146c965466b8cd61e5441983f7049e2e0a335c3f707ba012459c8b870cd62caa28dc403080a2ed45958b170a3519ae12e8bb4894f19ac08984a6884b100c74c43c18a8214f44228b99005e0f045da857708060efc2128839173e21b4275816b1656192e20a89648783192c20f84130781192e13188451732049c2a0853d165610140b58abf157647a44ba451b84ca16243cc8ba51706231c5ca8bbb0c96146a422c2650a8214f49278591165621140b58b9f081a11041e48ba508aa003c4b28bbb08124da45da88530b4e4aac4368483251a13b2212c93f084921ae22c84431776231c5d244bb8bda0a9a1e0cb2b108a2e7a132c3c104ca25ec4358bbb0976114c2208baf26ea2e92435c457078121162a0853d02d60ffc42285818a8615049ab43c190d622a425d8a950b02009443e83c1107a1fbc81f487d92f612ec615887d186d2a5625d897b1a1e22a4681937519f209942238b9890d722a4132897b097621ac5cc8d0f1a064dd42238cf891d3015c02a88e890d72a54454897b10d6358c6158031118e111c69d486b92f621ac91f8c3690d712ec2c0936b10fa21ac43d887f006220fc41c936907720fdc6188b35183e1e6460c4a959152099454a8b1780622e0a43ec58110f92a5625d858104ca25ec5dd8baf10fb21f49b549e98152029c4f4499d804a00bc59748c7a5fa4da2454c26512f6116c2218bbb17322e949b4883f106626723a0cb7910ed15ee9bc884e84cb1d0425d82651152110c015857b078220f43f7884d118d25962a1853d157e249e2408ab2918f180c60f48a9805615ec1e0883910fe4dac41e87ef224e30aa3a0c26509762a544b2844108a61d0409389268e8312ec1328a9512ca114c2208d3b26d62204463887f11521c245ef87411a822c4e9ec9262924f307c69d8bdf26d6249c43b4965952a33e4132897b0976150c4b28d030e124dac43f88a91a4631e45898df90a4e10c456f4b13a70e10c49c04965952a259257dd12718252a5625d82650a864184429887f26d62a546818ae58a8614fc566852515b3120456b4acd8a7a28ca54ac4530a864184429887f26d629e646c8c2a91a323444b2c44319f123462a188d1182523fe5ae82631aa50f762a1854107b91b1636288fe8d1b026c2a1853f26be2592132c97b04ca343c2208d4714f2162c6b78c3710c61a343f24a79813625ec1328d0f13f2150c29f842910a621fc9c18bf512ca29762298d628d1b20fc9b2426593f225ec25d858100561a344268d6f1a8e099452cca591a5d09964bd84bb0d1a35bc2a0853d07ee4ebc41988390f2a21b402484e916e21b1c1328cd094b3150c3cc847516e210145594a57a0ea304a501c40d082634224fcc5430a7a123423f8ad893ef210c42889eb888a4d9467c49e998f226f65728cf892fb314c12e8b4c92f725ec22a845d09760fac22c897d0b0221345d7886b176a192c28d899d972a2e0a435c5410a7a1b0c20184e910d651fa4becb9926ca215c3f78c130b0641d24bdc455088a117425d8ba519f2307c628883d0fde416a346c5410a7a1a324b2c53f0a7a4d8a28dc833107220fc43f8ae50a362e3437f846e92b714fc29e8b5926fe2d8a4a9c16b17ed21369b2884d17e124fe83e8b388d1b100c34693ae924f1fbc44148fd8f0e4faa28dc53f0a7a146a476c3f9167112ee61e84bb1af223f45bb84551a2a11146a6845d177e101447648fd897635e4a048d15187a23f46a6845d177e242e9b2883f1066267247ec4bb088a35e2476c58526ed12ee25d8c3c919b00ac1fdc57d077901262a1854100920fec1eb44bb919a2efc25d8d1508a611046b48a9f1a9912ee4668bbf097623348938bbe91b3150c468d06125ca215a466c8cd08ae3452466c8cd088e3532466c5430a7e1774213923710ad2306426936889ef43348d882290f0e13dc6a8441184fe3c54208856b0ade054c91c48bda7ee33b21bfc709095907660c9837f03b122ae1d6922508e52296047921a850b020c03d8284913311ec02d82848a8b22642018544913322641ff83fd1bd52266a268ff091230cfc53f48758d2e4a52418c4a321a1202e1578341011e4f1a3ecc45708411ece4f8830f129914062bf91350469005e24985310f0243f4246801688db0a6c157401788da1ecc38d80170a62) (ReplayFast.packedGroup 6 0x65429e89cd04ca076c2958459088614441e081b500561a043a487450e7e14f49c08b0109062bf491f81e703621c4c46d88b7183e231c42685770c71079e04e83c1036a00ac5ef88c717e9076e0ed85430a7a120c51441e38b1a1c7c30784af0ae1076e0ed85430a7a121451441db832a06d41db82650a8214f40f18581092e10c4233858d134628ec2f581e70a0e076c338872925ee185c355878908c5076e04e83c119c2076c3468ce483cf02741e081b1036e2fa20f1c195036a0edc3a485430a7a28a45228a0f122644c42188a8f08ce17fc99041e1813a0f045fa81b31ac5065604e82652702120c0ca845903ba4e1c5c488be832b14fc29e81950a5a2bd20cad38108fe02740da83b704ca14fc29e8b5f08ce11dc23a84310a3e10cc56584d100ee42c4587858909ce15141428992813b099416e809d036a0edc0f0846704ca18440f3867121e61c8c0ca82d5033e078c4d141e184ca06d41db809d07de18440f3867121e61c8c0ca864f0a7a163422c82dd25ee2c6432086ab087a14143c481e0887b09940f3864f05b6184404e84590c821c8c338858d16320b740da83b707de43cc0ca853d0c3a14341f3874d08fa07bc34541958ce214b40ca84670b1a0b74813843c8e470fbc9c0464f84ca079c33890f30c2202740da83b70de242a429581f508ce163438f860f216215c434a934a83cf02741f786110c9e079c28385090eae07d4267468b876a07864d981e083cf184404e914d07de14f429689cd03c71844295851107de049c13286810e8a079c0f1873f0a7a1a2c0de87d711ba1c4c524468b87de1844296853d0a5626a2327c5410a7a2bb2308c3ef270d15ee81c84a689ef1aac27b43ef8a8614fc24083ef0a4a2b5a1f7c26505ba12042a1853f15ae027424082650a8619045e582db218226840f0c1b5078233844858c0e813b15ec240857b088a110c13282db05ba18441a88bcb0c9e07841f78d51013a2f221f7d371150250f495d848d07dd07862bd826505ba18445e5864f088607848f693708c23150c29f8a2683c3110c222857b0c22099416d82dd218207842a18351033e193c831897f152e26c4534830f1965193e2a1854115a918462a1853f0a8247b499a843915c115ee29e857b0a8628a22bdc2650af610c48fc457b88ea110c28f853f0a7a132c266875703ea142c57a451f8a7e150429e8ae308622c220f0c2d504c906d61e0857b0c2206d4132844108aa0784927826507ea53b428f8bdf17ea23645e1451f88a6256c327851f0cd730ac3468c1e8c9f193c6b1451f8a7e14f446c849d1a761fb40d988810a3907866a08d6f11b230c20dac611088209942bd83f50c2253b41e081e1036a114c28f8bf51a8e396c01389748a3f115430841b583c218442bd83c104ca16441fa94ed08a619ac32b825904ca2f7c69d8ce118b6009c0da884510f6220c3ca87b907ba489c68d8c810b4e17dc2eb41e18c2247ec13285910af60fd4a7683c10a7e14f481081e108a609643358bdf1a76307c62d81b3224e1f943f6879510c21edc44083dd26c2489c28f8d1b1a6a320437f85a70bee4902335c8d917861a3461541e18cae0994a7681e10cd629720f0c8bf04860782335cbf50c9f1a346a346118af60fd41e0826511a2340c3088d090b12195c12c8c530cd633e49b28853109e21fc42083dd19e6169c2eb8c130da61b443958d0f0c9e118c9d8466b8cae340c132868b0cd643dc687466b8e36096462985a719e60f7433588488e37195c132858907ea175c36986d10bce4fd2345ccd9088a343c42288830cd71fbc57d464f84ca14fc29e86ff0e52147c0db8cd88c23234468183c10c22304c014864f1a1e111467c8975036606dc5eb82d719b1193e1328c13224e1fb4440884505b23362308c3c10c2221ec441883f0fde27ac57d8d0e8c2315ec2048b4d07fa33cc23c85b507ea099438d866b0c22193c345471b91a2340c2bd83f507820994687884519b222a4500899f0e361c8c25748a9878222a4687499f997209942a1853d08ea2e5c50092bf0616314c95d943d14d60b4c1758c928cd715ec2048b4d07fa33cc23c805b0b6a0fd4132858d088a25ec345899f25ee2c2c920865b0cd5267e132805b08f225ec2c68789262e11bc636847b090a0abc12b8ed48d171a2c67886de92f7163438f860f0e2e1ad2468c8d108b2343a468c8d1078122a6609872b91b233e2335d38f192515ee4fc857a8b0311fc9c0457b8a86150429e857b158e120455a45298a52065411181d68af715ec2c08bd7078219ac3958d03036622a2395c5430a7e1cac2408525156d1cae335853d04ca16042bd8bd70782270c0d88cd90e562b4c2a18ab9088633e422c848326ca343c56788570c02304c3f794288cd74dbc2c082650a8614fc29e866b12f62b2c55c8b73032a11d41f3861d08cd25ee2bd85430a7e25ea335c57b0a8614fc335897b8446075c0ca89c68cd71604679857b16be0f0413285430a7e14f45658ab916e6065421e858d0b1219aa21ec99f087916062bd82650a8614fc2a0853d0b2216044bd85110882280c4df8acb15722b1c5b98195087a2c640eb83e7282d26fe2888b5f03ba099420689bf08fe2b8a4dfc591137d280e2c08b5f0a8614fc2a0822303ae06544fb840d090e476c8f58ae093ef150c29f89c789022ada4dfc4cd00ee)) (q (ReplayFast.packedGroup 6 0x4001800504ca150429e8585036a2dac0ed8b4702da195c02486bb097a21c427641db83b606d60018005080a05ac0da41db80be00841308b6a80bf000c02f816b004200143fd8b3480430084131809d000203f40ce81611862017e0018005005e150429e840325a21092010c09d088e098c04e80010006001401780fd033a05840da84031a82231c22e8d6e8003000402f802116a6001420182631a51017e000802116a6000c0028c19036a05b412f8cbc804300040018005080a05ac0da8c18800b000404e800500be00845a6800304c6304c68481db07a5008602f8003013a099401081e11a12169c609839d08ba17dc6878c79255a1f9412e883f0e3626f21cec2650cae01220f0c05f03c10976001816b0a8214f43f6886f09d5076e3f2883f03b507860ed88570fde24fa02fc09d03c20992001c001013a0994001805f17ae2f6c0f0c591032b1034373405f8006027402f825d038e0654925817503c227a46098b4d10ae008c3f7809d08ba4ab46874195813a071c02f8265078202740f5805f007209940258175045205dc57283d50036046c1ce94ed089606521eac05f04ca21ac02f806504ca0e74a3b867121e60f941f4849684bb000c02f809d04ba0f541eb81bf001a04d21ebc00304ba012c04e803907aa40b43bf439d873a09921eac09d04ca028c05480a502760b548c183d508c227a467f857b19250f562a1853f0a8214f42848ae109022c2212ec09d04ba031c925425d80be099412e83c190d6099404e803914f60e7667f82d5192615ec0ed425d80be018404e41e190d609920cac50907bd017e000809d000b115c67940038002027413280030ce2001401c90f3159a017c0f0839d032a05542638cdd039a29ea0f0c09d0072099402f867121e6046c00d82db03c2427c3ae805b1419078601c805f238a29ec2aa80610e9e43a20cac09d04ca19c487980010a8602a405382d5073a131c64b8c7d10aa346a02fc229044629ea002c09d020200142468581000b001459784050a862acc0008bdb013a11d45ef845d17ea23048524005800a098c5f74005880602740008bdb033a05840da8bc28007000404e853f0a8214f40018be317b6078402f819d02c209745f78403032a13ac002909d10d109760008bdb082a169c3cc841717862f7c63b8031118e4a2c5fa405f80062f8c4ce8b2f00be10145f7819502e209845e8405f80062cbc4ce8be30806065402f817117a1067620a805b11f5017e13288b91066218425382cf179901262c480488007027408080028093169c959400384ca01242c4825d078205c42028003013a00e4000853f0a8214f41278833107220fc430886d09d21aec1ea8d1f0b4e104c02f85d7150244940ce848b15950f56000809d0a8614fc2a084a1093e002c2b0842f07aa32f4660805f15010f5616d8264809309741e081710092099416d8ccc8783000c024800107ae0f546948d53082a0f021eac3d70092000c0f0825d02c2107c1ea43d78092000c0f0825d02c200045b58b5308260f560188001013a0f5c5b58b5300be2a041ea405f802a017a1ebc001236e016c1e08d1e84bb000c024825d07ea101447f83c10062027422383d588ba2d644638b7080bf018c02f80cc8783027401c84b9000202742a1853f0a82111c5ca8833107e2184250800b020e10a400d805b1a35097600181b58a8214f4968824e832b150429e819509d5000e02485410a7a30c46128263166a0094202819509d605c400141958a7e1504434886d10c220e424f855b077d0126000840300921fec3258c188093100c132804916ba2cd4127883310c2129c16a8b408093100c2bb85410a7a00941df883910da13ac0b889a70007099416d8c08800300040da83cb00921514001851a809300041e0819504ba01221e0c04911da09761fb8003809202741e08447000506561ee825718cd012600081b51a120ff459c884310a2076a000c1b50002076c42788410329000604e8447078200041fb80038f2a20cc024884310a2150c29f80030ab2109a024cd470afa0ee2000c09d088e150c29f854100920f741fb83d707aa001c0008557077a20cc41f842916b2097462d43c188ba02721ddc60d0e2e0a9a0f3cb430b124d1c25d857083c3040404e41db813a11742238d0f26d233e20dac457013906561ee8c53032a2ce443e8d08832b0ffc1fe8b4d04ba342204ec1db0886076c04e81b503c2065420183f7080a2fbc5ed8799165d06560f383bb13ee06520f3c09d03c2076c0da83c107de2fbc2228bf5219620cc3ca843703ce2f6a21bc265013a07841f78bef0b120eec0ed8475273a169c254843687df06d41dd840312c907861dd8195162a02740da83c10e92150c240849303c214a44b289c5152e10f456d41e1832a124c24083bb03c22c540ed81b507821d242a1853f1bf22adc54c8ae707de10f60d8840321d90fbe0da83c1219620e443f853f0a7a14742268c82877712340ca41e18776078422281da83c30f040da802b0a7e14f46b18d6f03c24e6c21243bb83b606d429f853d088a358c0f0851d10fe20e41dd83f714b1079e02483dd165e09745e341db8782076c0f39365107e20cc04e81b5172a19ac5e141e783b602740da83c10a7e14f469d8bdf0366147443f8839172a307a0edc1950a4a06542a1853f15b1065629e853f1482) (ReplayFast.packedGroup 6 0x43d220bd1fd10ed048e09190c487f700b45c2439f8bd61c7c1cd81e284b7023c8614237855e09649e141ab8fbe45ac2dc40c5818a029c05187a48317322c305899682571edc32a81b3025504b649088f309ca248a085c10b025a115c712412d88a6115c096827b021639347258477249e0e7a096c27b0216106c12b91fb2812484c1cf812d03561fac46284571c9a1c242568e3d24a2440c5ee818a835700b43d8412da812115c728410b8836040c12b91fb281201a413d9213073e114c0858441025a09ec43b87ed14c209ec43b87e9114e1f9441f8583004e02dc0d981ab29be331c7988fb70b36177427891d920c241cc89c865d11ce18dc20b87ba825b009c7e48fc5046e096c0d987ed07fa19547da812d02c20d3a085c45328123bf4220810b0836484c1cf80b702063be45388ef50e12026c886856907f6350c25984ef085a4d7429043fb8836484c05b91fb281207cc4e989c1002e442457789cd09c22742085d24f02150f1e2bf8a5282170f1c12b91fb073e114c220827b07f609ec01380b70216197c2358c450f5206cca6f859b23b23eda235cef91df63b7c8908ef487f702dc59387411ded0f1e13d94091f82114c2208fc508d63eea1cfc3fb1bae114c13d8fc7073e50247e583c71dfe115c72981b314a50fee2298fc707f609ea21ed20f0fda00249fc43fb82d6115c72987b5073f11047de427b84f60e7c2298ea484f709ec752839fa47e3a0213dc27b1c263a0475484551d5a2a7c2208ea684f709ec7558457073e3a0213dc4571d4a100c740845704f50e7e1cf82631b2d0e7e13d84051d4900962c28025080a1e7c1fd427ba5963a920ecc22103b100ae0158025006235fa0cdc9b103361f7c2b8827b22d50c56515894b062a28221bbc2170422251a1aec7190e42080214bc04b011e175440590c321a213ea057c2970ca617c4057810587d6185a057d1c7015e041432982af0be209fc3c1835d27490a5e149837704ce0e7c2ea94c70ca617c41f5861705260ddc133839f08fe116415081050bfe0a5c8618d2529590a5e149837704ce0e7c209919f021a0a5c2f1933486ef0fac22286530be2185c1498459052e3c5c1318755087a178c1bb807b0106027c60d801a86ef13b432985f107d6185c78b829708b211141318755087a13e43c0837689f3041496d873900b625ec98244ed8ca60fac2f8861704c61d54225443d8be20fac30b843d0897023ca63443d8bca00542f8926107d60414637839121fe4b6c39c8df512f60b9a1cfc297020a17c432982632762076c35884450e724b6a1bbc6f3052e080414984590be20fac2d5839f091a10f41338377000a0e14399443d8be24d14225439f852e0fac32986f30be216ac100934508b20d74082839f1eb210f4399895f21fa37d496d443d870e1bcc082872906ca4c4c04f9371236d0d763798653020a17c41a9835d09da0abc14982970bc6080427c84590e6616343f08ed7088a16ac3348c1b0e72299c7ac9351087a4b6a276c3530de613b428dc4590e6513b61a983b503da0d7437986530be21c9c2c68673088a3f6c2d781e306ee4944a66918d218222f457842e58aea383a12dc6c3005a21dc8b787eb0abe231492441a9888211f202cc33903520164a3b41a9855606a412d80588353097c22b865309da116c2418493091e195c0d4864905ca4eec223851685cb1e1434b8653055a02dc13480a708c60a9412f82e5277a17e449885a11196278484480cf21a61eec3e987b314a106a627684570926123c32b851b0352095402c41a9a8ee0d0c9b981a88a37195c12f86dc8a2f342c9fa405d80ba467202cc6570dba095c3298657088e1a5c02c92b51a161aa49fa45058bbe273a276c48f09064d3419c947718f64ad4678947689d713ac20284031c1113ae7fe84091bd913a6a7c94e289b3484c36e44bb9b1239b41ff8d8c8973015423e40cd98de015c8db8055019912be0ba82888953245402f8912894f05ac3e544a18fd615843cd449f8e121c3c7ea449980464b3a23bc02d10ee1fb432a87e510c2463c9d5851720a503a623b80e8891708a44ed44858136294c44b85592549118e05391bc88c349449ef444d8d6e438439c444b811e2bc221ed0fd12bd10dea1b81ca88530e34214427d852a09f2217d30b148510a629b842905aa0772214c4470196031c297917b0d2e14d487d925127fa2bc2213c4270e521c9c22e81dd204e10a4394858d0e2e1c7c393867121e61a549a587648853109c394872708ba10a434b90270a6a133c53744298e521c5c38f84270932124421482af04420cc41da44298e2e1c7c21382010b1a1a4c86e44278d2e163430790b10a6a2bc4394872721f510969fb8200883f0a5c91a41a98a8a1fda000c0010351105e0008d5c85e7000417943ef800241da1efc0010f9d0f76000904087af00048fa43d580021f720f4c00103d10f0600087a0877f00043a5439d8002226a145c00111290996875828b261d0976349869b1631075e3be8b0482fb2d7c10e817d03ae07dc142405780ae46da0f0c6f1235d076e30786130b4e13620dac33919e90276a0d8a4280bf13944774021957e4b7c56140058b120e6c2b840039446245c036895680030014001802f004210142a0853d02d613ac4368839077e15f4000809d08ba30da010c00100422cd2000c05f0042))) (q (q (ReplayFast.packedGroup 6 0x16249208539088651e2390cddf1e723f9405d8f048e37098412d813d0b121a743ef89b08e33098408646cf8d9e230c48d4713a322284a37dd24112f91be645890348deb3bbc91f8f9c8d3f187c34f46d981a21b0630f909b227912b62568e848d7f47e416f46a18c421a7e3b8863e8d2b1a7c22984411ba61a546e8469f9b9a48fc6d3469588ae11546c18dd5153e369a346c45911ad047e14b811f0f120cfc1324297a30a243414b8341891a286214bc11f129a268c10492e9146a01b42408a390ed628940a5c0d10295047e08f82972192268a14bca350682089c14b813d121a28cc15089e1019e05449e5906d00d2020ca35908d0a22372214bc11f11be0d041138789054227340dc8297138213549ea89c8823f047c5db8a38884b478436d91cd084a442208fc2270f1228d43b581b90d1a354415089e10c4227c4486820b019e14942408a31023e06243718c77235a28ba346ca350f12089c46f82a113c21a3435089fe8d1b18840dc876b030e1b949ea8a33041e27c44868a2f019e46b22e6c5cd1a091a2e2ea833f22911a1e65f90dc8cd71cec3a1863e8293281c50b81491446242450d80d114e9147e361851e832f065c1b340679896019a207c58b081e4a8a2cbc6ef0dda3bb22a3c13d257914de3be93ff226d13d634b86570ca614dca069084800b00143698b1c896f2c6c861854688c7089ca5241118f1204420f3c0fb08c5076e0ed86570b92175452a860f056d076e32b81db03ce171c95d41e7a5161a440f341db8cae076a21ec6bf0b2e45ba1f7c57f02d610f495643d3888e11f21aac7b314150c464f7831114550a2625a860323de3af2081c6f50df220c2048c1870dca0fba046c0910972125a018c03108a600c48fd901f09ea0ff48058103069e058425b8e7f1e3e40740468af307a606cc825408d806247ec80f84f507fa402c12f8b0d02060d3c653808d027a0d541c88289013e3fb439b852f13690d5623d907b27050a26046803123f6407c27a810304ae0ff4805825f00ae33f41a781751ea2166c5868fcb088240540b0805b096e39fc78f8669006e0e441448f7b10c617a43f287eb0fc6205c32d810f06aa059227acf1f096e39fc014803123f6407c12f8b0d04ae45847a844b788ae00c68008031080612da018cf1f200200c40c283bd106a1e5c12f826304ae3f2c80f8c2d1ea1023678f808f011a12de131901e811b0234800825f0b6a10545868c012015023612f8fcb011a0fd41a7841d161a402c80f86690b7e22743ca87f104ae3d4484584f522ea12dc47590168cd315fc975465f98ba312232ec9b11579193e00a85e513210c962d3928a84a30e0c47c82bf23ee094481286fb0649192e13094a68c830ec4157452787ae22c208fc11f065d122e1a882d90a4d07ce86188890915071e09e81f282fb04f40be40e384aa038a080c6c312d9038e1988039088e073c0df81c7027a04e419c80e315e2031c3b040e3867204040e781c7027a15543c58751055e10a40718f8c81eb1f6424b40e3837e071c01c90312692074c07a80e3092645a2164c6730591160622984208aeb11d4233423f86864a5207bc0b7047d03a607b80e88a9b04f4954417b8afe41c20a8c15102f5004e00986d88a9715d473b429d85260a7224cc011150910a6008858084fb15342a540ab815609f2213c42708510676018849881fb03f40ce4639a6e21a1a309c3b7234118462c486c08c1b15a45a54305857e0c122fcc75326e1175e1be90c080fb01f486145af82d609ea2d0c18123f61b722c0c019014e265a2bdc03308c624b447481c28aef18843dd87c30fa622ec7cc823b04ce16d431f45678f0e327a2adc3f5172e15122acc9571446139c52545578f0e17341538110805700ac4038dab003e38a2058c0b1266910963be842480af05cc02b453d8a7a125a2a5d4111c52009c7424201840243442fb86da8a871ab48a9432f865e12ca08fd069023d06d69ff81b48a831dd43b88a10890b1dbc4179284847f049c28881b316a1088e7f48e591fbe3f8c54f8f06843f15fc93e4205805212120e1d101014e06fc0e38bd90036336c14a8204826b023c4c54079883601e2064ccd7277501e612f921305ce00dc90991fb00f2032411f81791a021b7451b40c9809652ba03cc079038e06fc06480c7066a04d40664079820600dc03c807b08a639c203cc057006e024402a81c3242647ec03c81d30446097c9824079827a01e41a79027006e0f242b48123099a00dc8fd825f1c46257a03cc079043d0eee1dd8b928a7f01ec2a544b980b612e229ec0e1035114be86088df261114a60c092bd00662e82290c6cd1ae90b960b5840905c9147e2048982897f068c52943bb907a1eb46574243a3023daa026c6150c1e1c5c38f872908fe111424087390486147c58c8571009a16ac23e83bb277607bc1da84bf12f1147e30a860f0d1e19c434f8a6e84871114a584085810a46342ea94c6810b43bc0f790c108b202140edc2430c1902169b381db22a901f603e8085032d14760108925157e228454844bf809612fa1b4c1ed03fa409c1b44301860213ca27dc21b277226ea27cc5c71f29002e0d886af00164c92278cc270df21bd42e541c987ea481455841218242125a0e0c1c10392074a277c441084113b60188d92895b00bc0168caa88ef15ac2b3446b96be) (ReplayFast.packedGroup 6 0x1456044878d00d20aec2bd85150432424447345158a2a251a2bdca2b09ca252a044c48f0926153c09e821d12de0222208c2270821157e67892b48a9f124c521865709264e344a744af806a12ba29fc083045214fa07cca0f12264f3c51440cd81f203322a6d023227e259a07cc13d00ae03e48de446b81f644040718266860b0a4c5fd4215842a086447a401199aa004423582ae802315349fd830d002252044af40118492055c0a980c304521d7c18280110dc252e2182c0c30ebe09240a9830502ae01bc6b8828308ee099a2a6d3fb061a5204537446b892611ac5374541a2b62872235c30d27f6120c8b840b98ede085c040882d10ba1f0c30f931b263a239c23990ed01721804470443b8b1a194c3948663262e080a21cc13d08d510d61058217136d10763018231096a00a473243f397aa44621d0c7110e864bfc544424585c253b416f418380ce02ba0bbc07d02ee157c025c03d00fa05d40bb8227009604dc20c84570882099c98882af00363d64a6a407d868601f2064c409225501f62a092a90a8200f403e80c9011e427c96984ef086a0912064c54100fa00f42a7858b0b8a1074444909f25a610e421d83a1268a172c9fa867f0db501f62a085d50af600f42a0854d0dba11fc34b82dd11be03249fa8183072201e403e89b08307012c0c192d307e61f64a6a8279055d03262a086dd007a0b74868854f0ad6106c96990c306ca103422b80c9221653522bdc541011e22222a7c57b0a9e0b5411f457b8a9e0cec2afcac91a0a4e0a2a7c54f067616822a7c2cf249e06022a4c5830cd115062a086dd29da164488681808a83162c9c1818123f6136217cd1f305f114ce0c381e88a573354830920120e514562728a1289fb332431d44cd90e613f21a5c34b0dd50e5e57b84cb209e133435981f5072d133e3bc85411425130e37486ad000a478a24ac1cd01c64302154c04323e104b6033812c823f0aa408f41138226145207dc0fb0af512462c5929e88c31c1438083dc8853509c4d8442582d6174206ac59b01a9107e1d19450879316942d185b7262d0e7e35b925e86a34aec129434b80ee4c3a183c53908865092153d407079109762bc88790abe1a22115c25d073e01320edc2e705c60df491d41cb8efa1092096c5f1180a11ba081c6590f2103ae19f822b0cae047a027c43308f901262fd93c2800b0124246804f000a1baa024c1cb009e195c0ed8589253e169459180eb00920014261895f06a24172075c04f0cae0a9c2488261009e195c12c830717ba10640ed841f0206001434085b5031a03ac096847f06962aa453b86a316210d2e0c6834b085224a487344298696439c96687470d9e2ba21a5ca9b12e22aac52f87730d3e22d48e9412d8b6a001402786570206107c1b5834b22b604b4230847f131e12521a5c005009e195c20f89890b6a001402786570206107c0ed841904c209641838bdd01d60634340834b025a450c87387470d9e11fc495434b84c2001413185b5009e195c081841f03b6106412c830717ba03ac34a818d0d0211fc26780b7069648b424a90e70e8e186436784291302199c2d744cf8a9e144400285b5009e107c0ed841908fe119c21186d9299112564b584e5153903ae451896111e21ddc23f80eb131e03441a5851122521b02230c973155e13945544307860e107e246804f0cae0a9e2a484c282070a84153841f0f1e040a20fc3070cae0a9c02780490b121bea153c2a703b6013c32b804904c2107c230838b21de4f440f6923b09a245ec29586be88c30e043ed93d10a56118220fd2e9060f013c0028af0854f013c12c800504c22f7496182610b12013c32b82590092001423b925d05a643049444201a4821a7433684ce82931bc49c541038cae013c2c4869d1012121c2e9404f8cae171c2ea81db0da21b4c0028261083e08049fa85e7009e53b40a489390206119a0a4d33f027205049169117046d040e13086d104b20b5418385890b8e0b7482185d529da4fd434b8149218214e408182a70ca2125a0a4c9a30b8e098c2ea86d1000a0984916823713621adc31481fd24be0a9c26881ff02060522027c5d5000a43ac20f8201023e171c9fa8697009e098c36982610b1248b411b862903ee07bc15385550a6646d410189b10cbd08062fa82610b8e1b4c36894130401107e369800504c2125413241cb800a43aa027c94d000b195c2c4804f000a169c130929f04c62224861804b083e31dc322822703964fd220fc2610b12001402785a7253e098c0c08889009619c48c184a32142072e2fa8236800b09847ba804f04c2001432b81cb25b2298a0e5c04f000a107c16a81ca883f11dc37782a683970014131865704c2430c027804b26da18442a490ff0a5e072a002c26304c22224861804f0096195c12c88090b92107c00245c984c2172220fc7590b8e0b5416e8365245a107c9e193f4800b098413186571012171c444804b000a17dc11b82610302172616e852e839743c424b844d03950cce01187a70d49013e38c804f0baa098c13090a105ba0ccc26b404f8b921a4c38c813f026e09841318889009616e412c922d127a40b4027801a8d471a8c36745c98e320b7413085890e32175412d813d0b92144434e92410cde142c24689ac8b931c642ea871b04b2098c0ed83f502c21c8413087190baa096c2e4813d091a)) (q (ReplayFast.packedGroup 6 0x4b41e493850a76019c8718a87296a4132096c1210b0e096400284590ca652fc11580eb0b8e137c9c294eb025a17bc8d182368457161c329806708ee185c04286fa824311643298121095a08ac543931709f611640338789076a07ac30e86dc89f7116409084ad0456194c543845900ce2954222904d0e9a1d641da867703d61422115c6530de21e0c399822b0cd112b6090838b020b11643298a87020a17b42f7904c820b194c08241218ca60abc027806704ce44ec090421b843612b427d45f1823e282a2afc06721860faca3c42a38ca60a8a2abc1fd11124b22257c5870ca6123412c90ad055e098c2ab91d508ee12bc3588d3c8aaf019c8e691e10aae17c49e181ef0abd1c6e033804f2516099a383c45521b11ade35b86b28973019c08644af8ca635949f2404f8ca612bc98b8263009e019c24b8459088a0fac383920307620ecc1c484b90be61fd438d939f02fe1b7401a902b0e4326b40f28a368e371c1c329894d023e2f9235ac5f90d1112be32984970e36013c38e87250c1e1854257862f00b61ad238dc71b0ca62edc157471b809e194c03387250e3a00743949304815f194c24b404f809e183c033861504c61d54383852f148502769b88688811b194c03381ef01ce43bc157404f8ca6019c0468497009e07f4722847b0139013e32983eb0c2e019c05784970e3214bc52186532406013c3c485f28e330abc12b93c2811b00d4329844507d6480c3298067011a14bc383471193623f3a383c2570df7194c0338497015e10da374d475208d0796a5486cd0d8e406a0ddc1bb03ca222a347c5a3154e4c7456f40e58ca612bc07286ac809b194c347871703c60132257c62f01ce12ba373c01f1e011b6635590e88cdf19bc82b46d3830205dc210457b8ca618cc7d68f571de2511472341c1a5963c2a098c1c126e1035609887070f8e3b8c7788f0f1dd61fc406a44ed844e0cf4047909e895b085c2bd419d89da067425643ed99aa0fb20ecccd503b112a666a84a8895f335425741c399aa070a0cbccd5032d0ab666a82ac8da333543d2421599aa08522a6ccd50a9911ae66a846a84573354115429799aa0a5a367ccd519a503d666a80f48c83335432046c199aa4fa2046ccd5011914f666a853c89f7335427d46bf99aa41a228eccd50a39062e66a818a846f335411b404d99aa0132042ccd50109048666a81208d67335491640cd99aa033202eccd500b9000e66a80028d5b33548aa405799aa015a106ccd5041911b666a846c89a73354269407199aa01c2351ccd529551a7e66a891e8d1333548db43af99aa0eba33fccd525e50d3e66a834e8ce33354988466d99aa287a334ccd525b5199e66a88f6831b33540c640db99aa036a31cccd50c71198e66a94ac8cbf3354497465199aa34c231dccd50efd18a666a945c8c333354481461199aa259a305ccd51975180666a93b88bf733549ad41c599aa07122fbccd50c150abe66a82ae892f335424b422f99aa08ba2f3ccd51219174e66a89128ba3335447745cb99aa241a2e4ccd5120916de66a89088b47335449a45a199aa24ca2c4ccd51221161666a890e8af73354480449b89364e4a299c3950a65145628a88fc8ae753b408542ffa6062862017c02f05fd013e9a28cf1009d0fb61f689af092d157e22c9330844736a42af82231bb1157e91f8da88043008451a41d9855e076490c454187ea53b4957422388ae115422984411b0a378c1118dde89eb1b342df4435891e124c02c93088043124c0109308811308641088435152643244b440218926157c27a82ab011200842a04089867202222a0d3390a8113d627a855f8556281a27ac4f51382195c2af83390ae6287494b915a8ae70dac991455f8ca61e1434b8b028a2b0014a1e44af8ca612048aa4489800a099a025ca6d05cd007e00f84551e11007e00f80791b52012c0f8803d29da4cec0b4840908a63c2c2ff84af1e09012e00f804b1e16049c22984571e0a0774a3e855e8097012c2c886e7091112be39b902e8097114c782401f88a601e46d484571c4e007c20c81690ae610347818d331dde3c142ff84af007a123c24682db1e16491c39b8709160e012c1b48514895f115c257455f8bfe1a04384873713a5145603b87c8895f3c140f8848981ee389a111ca9f1bb905a625781690abe3f420b4c4890882114c05b81691f3e019c111448989123962257c1690af512262448584876f23141bf41bd8afa20f442b88ad119a0fd42954169895e01e46f081bd061a06040f8816908ae07c4229905903ba24ea0dec5151e0e0edc0de84551fa24abc96543b78a2a0edc2c2c4571fa10ede1db855fa55e157a28ac5891cb201e47e88f070b0a14522c4c0791fa233542af83f50199145683a87ed107614522c1c25f00bd15ee12f8f9e8abf4b2c78345159e0e16145f88e58895f3f44244d23f1e0d06f672c81271e0e3fa40de8441247e3f420ded1270fd2229c3f687b70fca20fc2bf80291fbe2a7c04d85dd2416225c83090730c1210b410581890c3e06f43ea9034838700e40e141978066182c0cb42ad80ae12ba07cc6570abe124c984405f892602243c6805f01f2023c98440f98926291c5078775055a01a42a793e7091203e202fc089055a145448a805f027a022424988a5261114560448493261212249f8808904ae124c28a8bdd15e1) (ReplayFast.packedGroup 6 0x4a095c1c90a89048e013812a81cb0dac0cd40df82a209ca065d3b7228102be3588012811b171486840858afe449c250913880ef520c009404f891a004a026c25f0a9d00fe42d8472803b083c10585d28027019c329801d009a07f403b8085262e0fac2378617007e1154009403f800a4a7ca0e82368027021432983eb0c2e17bc98a920308de01dc00e804d00ce4c5c027815f02ba07f40f681f50026099c12982a108b211743568563291e13244d6803f0f221b7416e8a8d0e2101de22e8653003a01340aa8077011a0aba03bc01d009a01dc81883c50ca607f40ac808507d611bc30b9351007e019c98a920307ea07b40fa8013054208dc2108459098e13242858791135a1b7416e8a8d0cb901de042804d07d607f40fa865308de459430b404d88ba0214026801d00ee0f9405782a309724cd40338445082a5352057c04d003a02143298a87002602bc06590f914f60f141f5846f011a333c33c845913620fd400980850a322af2065c0850ca60fac30b845926fa02140268653003a319452a80770026019c2098198815f00740578c65298e0132057c077010a194c0268a870026007403384c507d617cc04687910baa1b7405780cb087502be0428653009a007403b84c507d611bc90184d300ce441c4e582de811b1a2ca634077809a007403b844b00ce0134933801d00ee194c1f58259010a11bc268875f015e023415740af80ce007403b90a10dd5013600e8067009e01349a58b7f0c9a13443af80af01ca099a026c085003a013406f858d0401037e026812307d6019c02785b1269a019400e865301be0abc12990a1085d037e04286530c2e0c9400e82a108b21e442f984c501bd048e033804d064a013c13340df80260214033937d03310136042801d0ca6019c3558c65009a1b7436d858704b2469423786170bf60e7c9e1404d803a1aac0278067000a1a4436f878904560214329858d08de001400985b108aa013410180cb9ab20e3a026c04f0026021433c89b1255e1472009c0850ca6004c1c1819307d62a32009c0670ca6004c157838913321d343a78221010a2a1c00e804d08a2119406580c70a9a063c8188d54809b02143298a8700260abc033838913321d3c110801d08b2063c81387a31aa9004e22c83eb00ce11740e380850546037c00e80670026013494a86ea802702143299317003a2d6c23f8a8708ba021432985ff146a12cc87c812300260774686820706d628cc32f87150d1d013622e8455088a194c543869d12fa319420a804d291d037e04282a30ca64c5c00e8067009e037c14d8299088a117424b86ad087206441f4934903ba0dac1c4825907d62d6c0a48681031a021432985ff146626341d081408293019c98241418e2a2a8206fd437015d02163298141003a021403386f30c1e185416190b1055e037c33d41418c1e007430a90b10ca6021415780df00ce05243be87250282531c8669113079105060f1804f02921df4307801d0c2a42c4033838d09960c9413387510ca602141578299003a183c30a90b10efa09348be86ad0ae21c9414986f701be019c170811927060b0c0a094f30c5651b497886f48283183c30a8653010a0abc12685710e4a0a4c37b9383009e1df400e82c300ce050410d438d82921c94307801d0c2a42c43298085055e037c033838d049a0f268ae82e0871b021437d422b80ce099a10dd46d14324bc469b41e382921c94307801d0c2a42c43298085055e037c03382e68293194c04282af0c1e185400e85ab08b242c406f8733071a0e143298085055e18bc096c6530bfe198a06fc71f0e2e1b5415b408580ce0e2c87781ef0ca6021445e8bb70f06185422c801d01be26e49b394c70d5a0f9c24b40df803a183c30a90b100ce0e2c87781eb088a42a43298085117a1a4c5db871703c6505200ec01d0ca62a1c06f4105827e00fa06fc01d0ca6037c03381050b0e52d4237826308ba04b40c0813f08c504b60a4875b020b04b40a480670dba0074082845903324fc4a6341998dba1c82096c01d01be1634096869c829329bc06f812d8ca6047a06fc653055e037c00e8653088a125c1518d7281bf194c06f812d0ce2095c00e85d5262e1c1a096c06701be4a5400e865300ce16346d2846f2786534498740df81be194c096913b05320a6c356412d803a194c98b871a81bf0074329879100ce2a1c98b82a3029206643af86b9053e055c06f812c8333194c1f585f282930074329931704ae09643388706825b019c9a882670c8602366b894c6809b032c8f3401d809a1c74392801d0ca60e2c1c282af01ce18bc23f86ad0c9e0fc2026c01d08fe0074537808d0c2a183c03384590ca6013468394eb26ce169c2e286ac803b1854307801d00ce116426b869709f2341a00ec653003a28d2090c601043500761b5838b071a019c00e88bd020a194c2ff89a3041a133c09092ff225a187c4168a27111a28a2090c713141d007639486150c1e019c00e812d09ad0076329871d0e4a019c00e410588b204840828149033211143299317150e019c826874d0eb213c4a638677011e157a0ccc459024204140a48653262e2a1c2f5937b209905260a4865300ce11148548edd03d607dc0cc90ef0da24d447ca90c3298d04160908067088a0414394860f0c2a42a4096825b15e104b62ea8d068243116409085870ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x35e32b80d502d202642bf82330fd2229c06b41078cae03540b480990afe18cc0898ecd046600b462387ed0fd2517c2ec87b7114e3dc406b865702d239cc08386ae8133195c06a81690ca6404432986570132111c73d40998ca6195ca2d8f790132266c0db815e81ab195c32980d52022110408d415f8886406208dc65701aa194c91f8ffc81ab195c31980d50882111c085817b0bbe22b42a887ef0c063992085d45b0cae042a089d45b0afe195c3198441088e09f411a87e9114e41c4085d23f1ecd035632b857f0c660354766802d097a311ca2f87e50ac217647b888050cae0a94849827f04da3e3a06ac657021640340e8857f0c66124c22d84531ce63fdc89385510fd203542ec88a70c0e1bfc29c86570ca60aac15286590c92344c1c7835b00320b7425885930b55042e3298511021610d4233410b8cae042c76686570c66123c22b94ed1ce62bfc809410b8cae15fc319802d097a311ca2f87ed0bb23dc43db865728de39cc0d980c1020f024c68940fda1323b6207dc48f0926326206bc6570c6641c483986051126176406b844f28de3dc206bc65728de3dda06ac7e9114e1fbc83881bd1ee102ce32b86530c663824a228dbc815b0ffc70140a19f564b2c77d4053a30647e453d8b5b0a5a0f8c8d786d880a304849f6818c808312049ce401b8036098c34a401b80f23bc434a8fab056a042c7d6801b00823e940288e470236095c79580b304f602b401684bd050e1f940508d49207a014c4428fa31eae03f414a815f050902ce168845b03c102b615a827b097a028402f82af08b63ea41fd83891f3902863f488a70fca20fc22d89a317fa3ea404981d880a3010434a807902163eb47d285dd00363bc415a8fab04ae41d41e3855115d63cac3f2820b0b361fc441f90611022239c02891571025010600d80790d2a042c7d68ef1056a3eac2238e47005201047ab85df014202b412b90751e5615ec3f287e90b360abc81e87f900a2436c7ce8fa3068a0ecc3208479082a11d4185867480a300a412b90751e561f9402981fb207a1fc402882470cb6436c08382e922ed02860858fad0bbe111c72380991de20a1c06b8270808301e42238e47003649c47ce84431f5206dc0d7401b80f21a540858fad1de20ad47d580a1088e391c014801b006a09ec89387ed0f6e01047ab898716ca3cac143859b1a92001c221905f1f51010677884471c8e042c7d6801b006a09ec89387ed0f6e010200dc4471c8e3df40858fad1de20ad47d580d50fca1fb43f488a702361edc3f884471c8e03ec13d801b1eae010601382068037111c7238029130e2d940598f2b050e352440980411f46006c20a847524d60a941f640fb900a111c72380fb050e2d947ab85df149a3e7416e8faf119e081a07dc029216e3d5c4c390e101663cac1a28d49022601044ae8fa681ab042c1078fac814301e47be86951de20ad47d2821b1c8e03547ab8233014201e4723810b1f5a3bc415a87e50fd220fc07d88a708b6268c7d481d9a4d210b207dc0790d2a017c81e88850eda0a1c7ce8389055d03567be8ef1056a03ec0f3845b04f6068c02f81d9005a0424143829301a9086e03c810b1f5a3e942ee8f7d1de20ad47d58cb50052026c10787e50fda1fa441f87b7114e4184a7b80c1241641cc30480d10dc6082c07886370c6a20443dd828b0b3219943f1420fa24e3bc2103c4431f51046e2cd811a83c33e747d68fa90e1e3bc47d29045115a1fbc25a41af80f2042c7d6870f1de200a415a8fab20ea34843f687eb0fd21edc41088a70182224c04a863722560dea08dc2571e55042e7788fab08ba060c7ab8e4710c61f9481e80130ca611642228fa5110a0a1c99740e98e12021203cc4410d2a47ec20d857308a606bc03c8c911dfe3be45398ef480f31a5420d810b08a606bc22b91fb0ae61b7412b803701d21ba47278e2d1ca63924726859b0e1212941ec8e4b00f2046c35a8b07054e078403740e98d2a502420d8453035e47ec2b980e9224e1f943f3883f0f2e083c7e181e51f6e087c2df83c715d6081c830420fa24e1fa445387eb118a2a7c3b48fbd0e122c4a0d7c695281206bc2208fba835f1a54a048efd0216115c72880290836114c7e294ed0062015c8fd8fc90af200dc12b8b0d1e66166c107817500f6086c1fe93d720ea294c5758f7f0fca1f9c0d78bd9107e1e5c37085bb1eba204492c421b805245ba107d1fb28123f2412b8f330b36042c20d94ed161a3bf422b8e5100520d3c7da83fd22dd009e0d98027244d081e10588108407189c2fe42018416170a0f1c4b70b4e16b436f41cb8b8e1aa436f41a5834a078c9d6894c834b0fd434b877d040e1a5c0da836b067606940e585111466135496b41d78d2e075a0f1c20107ea1a5c10781e30405083e0b083f50d2e1df4240820786724fac4a742038672072a100c6570ca61a5c57786dd2212097c24183f50c8e114c2a241b58d2e080403381b484031a5c3be85370b2e146a0fac67f0da107260e48d1700b64aba0f1c531092d07261fa83f11a2d047e155811e81bf391406f41c79b2a36d20cdc005095d03e604780f8833318cc2674191865a09420c7c13d0a5102be32980ae82bf51ac0f3415d809e30e20acd009002505463468cb68113085c044414980ce122a074c5ff1e3502b605680e8806300c47064141a15a) (ReplayFast.packedGroup 6 0xc7c95d80fe82930cc41508611000a065c0a8814904ce1d3c180903682a318440cb8005025a0d9c0f58267076a1d3c48c83508293184442f82670ad62464129412d802e1e0c1c086f3002642fc398812d084e0e1a096c6f3070205443088005032e0a8419890ef03d64efc87291df10be0d74133856b231104ae07181cd05c1047686880052399037e3728187072a01c417882ef03d24822038c6e5072a0e74038881f05da2f82048c20f0d2901c610580908033003c99a40178a6200643c092dd00e21cdc39a91790d361bbc84b8017057215540f781d880e3006496e8781020e01c40c1862c80e3183c15b815880330064027812b070a037c29a87810aaa2c540d78071286e04b2038c0190336005c12b8481009e4d342a28a18803301c412a848d00e20cdc19c81a50f020b648848af90e5e1bb4377838502921e042aa81ed03de0a7c14180190966163a038c78121fa120424692e900e20dac0cf81d7158218a418a932b141501c60eb819f068201c404c85d080e30d04974811d0ef20dac29a92e900e20e942408341163e2b7458f84e712fd08de11e8fa2826720f441b87ef114e08dc0998fc9093a3bf211bc7931eb508ae2028faa843f21748a5421b8c424f4a09ac20f07ea04d420d86c70d9a4b2c7ff4135883604d41fa821b25963af210dc3f50ff6095c748859b155904d6107816d0dba04d2107c21b00d2006c107857d011e0fd412b826307723b7c77d8833106a166c20a848d0f2a1e5c86f8ef3182a1f3210dc069003608661fa92ca841f01a400d804f07ea4b2c77e41fb84f61b1c57941479882051a0e5d083047107267cc888f1ac100b6384802d082e158428040d58e1e1c3401840c5820e029c06380c5071e490c1ab82c721ba03520aac69301ad04ae009872d21fd037e2f28bb1015d02d65f091110562247200ac343002900ae0c0813f25a50056114807d1aa21e1c35d81611446072c00780151792222486184b700ee116c22185450256037c05a86a7094609e42fa86b3198a00ac0c2841e81bf4cd40c040158452003c00a933501bd00563c381cb045201f435d8161144600640aa84b7002a0e8c0a082632562330c7d98f0d20ca00a4a28415589ee05540fd40158f0e072c8648a230d4e17342b880e504c608a403e878721924344a1e807719ae0724673838f003a09dc083400f801e005403d92d2840f0a1c08341fba83e23f200ec01d0e3107d600e81f483cf00742f841e1803a1b4a0ecc01d0da105de00e817680fb007403e41bd803a0a5a07ac01d01e906ce00e832e835f007432041a5803a1b020cfc01d1469064600e853c818b0074062418d803a11b20bdc01d05f9057e00e86a2829b00745984147803a0eba090c01d0cd9046e00e8b2281bb007406e4113803a18c2085c01d2421041e00e82ae81fb007424b40fb808e06b207cc709119e15844b640d9819e08441ef40d7a12e03562fe8570819300b4366916e8167101c35f8674815b40cc1c7409b904607a427f8ac5029a299202fc05f015a400a02cc5a30b920dbc2e5404d87364e5a00ec633003a123c010401d89060a94155801d07ea0164034825f0926160c02680f90242268c04d8a0913ba02cc507409b87ea026c90b87c110562f3c97d81a52156219204dc5d309aa161485584e10b41016602c85e68133139c2d040598136120c152801d00b2277c06880c9061a026406a40c9803a0324204869481930fd42419477269a0a9402c809b0cae032406b894109ba0c3c4f189d9287a4e8206bc0c907ea120ca3b934d054a016485589e309aa035624989e481930a9402c801d0d9a279a02cc09b042e120c15282ab003a036c06480d5242e1efc3dd87c1101e1f4c41580d7061a51dc11d83ab051a1cf43a38269010201643668a2a80b30dac24182ab034a0164516947b179e268c2a3921f0322252c158814713dd035e94793c1145a069451540d588120072064c01d0812189404d83ab047651dc24983f51931026e24182a50556007450489dd0b96124c50782190812026c90b40b38b96086404d840911cd026e3dd885907fa353a04cc77b0191017e20483fd1be50076247848300be18cc010801d01f6195c04c9477269a38ac22b8d7a813318cc010801d01f6195c2a78e2b01f2115c786405f8c66008400e80fb0cae02dc04c947700be124c2a789a301f23c3422980d916e902669a682570c66008400e865712b1007632b865301aa10d473d80fb0c66035c00e94770166123c010865307fe37dc803401d891e195c06a865301f6007421a8493013239ec04d84532032426476c80d9a9da3c7200ec0fb092610d406b805f1346007403480990ca6035432b8f790bd239ec04d802908464b8c2338ffd1a5641d4288848f25961f942a7903d107e03e493c8a4f24b2401c1e783d111ce036426687ba81af035407d86570ca618cc06b80fd1ffa123c010854f01f20fdc80340fd81ae026432b865301aa10d473d809b01f6123c2a7807b054a120c229865120320ab407e40d78cae03543298e0901f651dc3198483091e00849a6897681ab026431985dd188d026632b863301aa05a404c810701ae042c73985511dce0a9484085d91ee209fc14086ff0e161c3c0499013201a266c0d182d5033e124c29c410ba8b6195c06a8169013218cc62390810bbe1c3c08584491eed)) (q (ReplayFast.packedGroup 6 0x49ac131803500ba03f40c8875f29de2d5202ec01300661a2402d8055019a015c5d8825f006a17e4341846700ba0b04568894e8067097c01940b38f12099203bc6cd1ff900ce019808f00661234375803304c6335c043813504ae105401b85fb04c900de11286d9261d00ce131803300ee00dc03480790216054c4d7822921921364240817f0bae1e3c150903b221a044c05982e282ff0044188819f0c32083430f80d11022170c1e68a3c82a7054c882410b80d201e401b926b17621b3c12b814d0902110422984d9057608b4860878f05420cd481d81a11f62042c306414d976200dc5ee854312bd0516067820080ef00cc0a689af237e00cc0a690c902c2005c13186bb037a120400a8d5100ee08347c585110a4a116c661819f13461a040a2827d0ed651441b98485225e286c2c48b1f144d0536019817f25ba053412b814505762f744af417f84c605341b58033090205140bf82a113c20e24034819f1346036c310813b033e28642f385c3146d05fe144881502fd0516034814482ff067c00882bb0c520c540e182e92656187c06887c50631054609d819f140a255454591ab00010536935803304c606f4a1e8481257e054434c869104ae041c0a690dd27764fd4261815902c709dc1814151837a159c092414d8066098ca1e8481257e06f412b810702724eec8c28263027206f400b838f1fd60a7c0fb81fd06120496034923f129a282c4f8830f0035038e1148443258205fa019c2630066136498440338066047c9844033824a43ac0838257006603f421b80e30bed049698482630026330c13e82350fd6205c875816100d21aec09283a3063a051691f801a824b43ac0dc82630fa2041c12b808300f604e40a2869101fa10dc0a6851102a20b7c2a3835f024a0c1a0a8c36b1466456c0f3414d8026056c23393bb08664fd20a2c2631f1503c67fe81511cc901ae72a90b71ebd0006067862107321dac1b8800101e21eec3de87d310320f5c1e088af052205140b1400186e2033c31083990ed601ac0a68801103a2374000829102c7238c135414d8fae07a40b19110818b003401c93b50c1602a4062414b854227820a3c09b020d04462f38a0b1156289204dc94d0222026c46f4111891a13b426b40ab88fe502a04dc5d5067e06e4047814703c1025e37280b50d02433a04ac41904c247ec56481810296290c56491fb0302052c00281cf10ce053450e821508ae35f407e84690882114c00982e305620b9c1b5858b239a47840eb8a23022209a41a989fb01560e5447290a70352268c4cd8205103a070484a8b5f012a025c91d851318ca026a088d1e1239a17f408886b6839f052c8fd8ac9030205344a4414ba3f6005c564800505c60b9c0c085b508a6115c58a84810d660a1c0a58949140e219c0e78d7c8297067c173836b05c606040e188671afa073c2e58a1514120844036876b0295073e0cf82b106d61de4109912d09fa209441590b7103222dc0e3863f0cd60d4c30f834d13f9070e0cf8947038617420d4c1a901f907360b885ae83874cac4a5414d87ea0984002814d15920b8a0a6c3f501fa11042c5826104c6070c2078491029a16942ab41c387ea03f422a84530882098400291cd23c2075c0e1847d03ee14340e641c387ea03f4130845508a6075c00291cd0b8e11042c581c10386141c0e6cac904c2098c002818105ce0dac519811f1416456c271898483874e0c642820322b907062ea825904c6192c9aa80631f7d022e0bb808a837f06fc384870f0382127a0dfcabd0e163c6491f8ffa834b3da49658ee88143330c05092cb19de3e8a0cbd2cb046d064e23d925e822f1ecc0f340418082064c864801713560cdc5e484db1349010604592af04c22f240ff83f50081022e90d83f5027a00f497d822908aa4e0c5648565032e088c0b4801f08021204229844108ae06949a6808b04ce045ca4541a59fba3f5c72b8a9f1fb1065e97d8017027a50ac0c9c3f5067a14ba0acc15905cd063e0af82ba82b7004c07f4159a6320b7a0a8d0b71ecd052608185a88277082c10485d08273462c343412d84561a5208ac2dd0db903fe2ba80fc81e7088c204816881cf005c07e40e3a19203f431780e707a651ac44c4049809210fa070c4812699031ea6a93348147041c1be829c811b2f5486c405d886203f2006c00d007217dc9e480a900ba0b5c16e81150146182c046822702764ac426b408d82822a0c2e691e1239a17f49a2405d807200349e480a32562182c08a88df044e04ec26b400d8072003411080e3071229fc4cc813d092a06fc09c874f054202340fe80a301c20d640ad806100ba12246dc812b0ade15a433e94cd15e102360df813d0072074c063903115e100361be808d001a038c0c9822103a900360468193264e1d341b380a7031e0a8442f856f16ca1d3c8608891044203cc0e781c3227e0034a0a40f3811a0a840c993270e9a0d9c42f8891025a296c173408d866202349d98995014a0d9c3a683b5044e0452046c33101e61e2446f82e7000a0a84308831f0d320234133811d09e502360cb842b011a19ba079c33105ce001486080b7025a05243a686fd076a089c0a8831f01fe099c0348bb10122067c4d684a901e6419a07fc33105420b9c0a4874d076a07ac07f415186620b9c0a4874d076a07ac150800517fa099c07fc12d05ce) (ReplayFast.packedGroup 6 0x1fe01d80950032099c02582d5204208c43f2903d0b2201540c080b1050e0a847ac9245049a092403f8b0b002e1baa03fc673007616442b885d90032060404a826704760ac40da80bd287a4c0c246807e817b0604117851905920d1495c826f0a72071c49b8f608163006402582d50302015408392dd0dd600640c080b2809700ec04a80550096151c7c592f880970154173803b012a0064133804b00f23d641258441018d01e60b080d9020d017606780d30179015601d845500760254165801904ce0b4c168836b0562152411987eb102e1b740c0805500f209ec0b5895500ba0ec4150809b28a64cb202ec19f0476057c4a3894305f20e9a02ac0190302025436e8267033e0dac0c783a307620df41c4838b0542268c4f0813b0c42015417481db00ba026c18985a1140a292c067876b01bd017604a801904ce0e5c4af4055862e0c640b681fa808318840e4403b80ba098401d805d000a0b9c08c80550032096406180eb027e04f40778041143202c416394330b7102c602e80050076015415080c301d60b9c09e8019023204fc07780411432013c0c282330fd62314a3680b0808300ec00c83f5008103be8618259000a06d48f0811d1ae2042c203818b21c202bc91d878719c6119a075c0c300ba096402a82a1000a00ec158801901d60aec4fa82330fd6231408980ef009e173c05882c70b7243740b140b1807600646dc865b068e4b2c058411385761a541fa8d3728ca2ac42028a43064a3eb400b870b0ab103ae061805d04b201541508005007600640da91e10baa042c075916328ce0d1a085c2c702c6128a075c05d000a00ec0da86bb018601541508db90cb61a9c075934f09c628fa075c0190446008c8ff93a91fa9030e02e825900aa00ec00282e70232006415f80eb018604fc09e87570ebe258c0c594b921c2430c0f980af08ce143c86b853881d7017432580551f220afc0e085d50986113407e405d803200ec02a82a100ba0b3c19b8321067203ac18682b1033e03bc21083cb0216121c088410b9b5e0172077c19f033216dc4f68a07144225241bb880d05f503ae03383f51486005c2ac8081a55e510438584ea80ff067c2db89ed140e25248b183ad23e60bda02ec0550032099c1258f59054200ec02e82d5056608cc3f588c500fe4b2c04080eb027e04f49788f29285503ae00c826725960acc11987eb118a09241aa86951f5e3eac06ec6c304b9020600c822302d23f5468c825c80ff017416a80550032099c12482a100760fd403f8f8b00830104984407f80320d544a6869500da179a02ec0190302253400c923f00b5015602a8331020d015602a803b020e430402e8891027a1baa02ec08100aa01fc16a803b020e050402e816101b3051c297405da18203ac2da89e10562017465b80d904d2430407585b5033e12a431090bd0fa622c481a94b681b34ae40cf89a3095226b431090bb13e6291c4a88a410312036202ed0c101d616d44f082b11b7215b42b4811b00ba026c0cf89a3095252dc10d89f3148e50c406c40b19f5a234c7d7408180fe00641338c4100aa0b5401d810721821b742a284210a5e4f8a03fc07f0c9600ec00c810701d643048478af080ff015416a803b020e006484790c124d901763c1947080ab00ec173800500aa00642448c410302151421080811291015601d82e7000a00640839395064e1e74375403b85a20b4c165805d0076006402a80b706d601fc040d2cb00b501fe03f82a1013501fe00c818108fe17440cf9455128d017601d807f030a00640ce82350fda20ec1de80190302252402dd0af0d2a05b46cd403b80aa00ec1c482a113c202dc05889a2807748fc02a83f5033e041c03f81850032067411a87e50fe206041b5803b0b6a096422d805d141625341e587790cce020485788291096102a01dc3f500fe00640c0805b0075033601085b7142e4c6c50340b1833e006408f85e7146e082c06780ef0ee215da02ec28700ba3a444098eb880bb0a1c02e80b110263d0c0168f4681633fd40168fee80bb446c7f9403b80321a546f68deb08b600ea02ac2cb00aa086402e405580ba013c02a405d80fe017204ecd871bda2eac6db407f80320604009819b2679017691f805580320604158805500b742bc4a64057954611cc8304055803206740c282350fca40f43f686951b0e37b46cd8def02da1b1c0428a6128a21bfc0d183a3104e2e6c9108db6809330840a58120807700646cd8def007637a201acd870a56379a019ca9f1d9900763668ebc803300740478033003a05e4034801900f2502404a813d02c253b42a4803507462edca2982330a321fac40b845303ca0c7200cc01d011e098c019801d02f200d429782dd1f160ecc0a08bb702e605d409e863b026e01ec00c82a101621b842338049090214940d98e89237d00d601a825702ea04dc0b98179020e006413185030dc2265c76a875f027246c48df404981ba126429c401d803a1234024825f01661baa024c033003a041c03f804926921bac12f825704c64a5466b841504490126019825f04ae00d40a1815702490076019868900aa016c00b8049030605041f5801d0981012602d825704be098c019803500d2012403c9453029a388c15d404980b61204019868900aa033402b8bb104ae17e404e868325ba2f2c2338049020d016e019868900b6))) (q (q (ReplayFast.packedGroup 6 0x19c00c87370102000a016d23f001600640ce92ad0fd623140168031010a366c16c82230032116c2238de907f6379a042c03b003237046f7866108b623546f44031a47e0984018800b0afe00ec0b580851f0e04249074085866e00c40b585d10032002c0ce92ad0fda1eac2bf81ad05ca010c0228047195a0cdc09d8031005a02dc00582551e8e313c16c8f35034e0f52018c00b04c23af400c819d255a1f943f8833104aa030c748402d8032002c0ce92ad0fda20ec2bf802d0062088c30980190afe00ec6cd8dc11b0e04246194031a75200b413080190016067419b803102d6174412a92ad0fda1eac32a803b010a02ec0b480d91f0d02ee0b5857f081206b405d8cad03623cd2042ce6501f638c2018c02d04c20064005819d255a1fb441d87e5107e1fc412a857f007607c474e8e171d7a29340188cef1d360a1c1ed8eb920c23aec23a940a805b0b64005826104aa48fc00c819d255a1fac462803b005a37ac7438dc0805b00640ce92ad0fce1e5c01d8085005a129c7c3402d8032067495687eb118a00b2042cebd15e6147c7484031a16a22e4748402d8812008c1f780dd15e5002e22b802d04aa025419b8067061a00640058223006236cc7048d8d0afe200c3f588c5010a0b6c01e8e0b0e1602fc9398e01089229ec25f8dfa817f0064705870b10061fa445387eb10421fb43db80290afe00ec6e28a4d1c0606dc46780eb017e03041bd855d2386077a018c01900ce00b4005803b096a1fac46281131b8e03dc16d8453006219841118e0501aa498a07bc0190016019c0898d8f005a15e41118da3036203dc70280190892294c6fe40f780ce002c00c81131b1e00b407b8da28227019c016800b096a1fa4453808505b6114c00c8223088201fc079d0b90e161584080408588a60212075c0190396224c7034085803200b400581dd1b16268a005c02d00ce008c04282310fda1edc0058453012a39ec0b4901906f21104808400b88a60254042802d02d2008c11887ed0caa1fac46280eb0fd2229c00582db06521104074400b812a00b40428169004608c42bf87ed0caa1fac46280eb0f6e00cc0b5800a81d700ec73a8e4106fe39f416d89531c3d03a680d8a9f202503660b58128810b114c042849d0fce1e5c016825500ce00ec06c82db01d203ac0798f4d1e4e3d44330870d020103ce204849d0fce1e5c3f588210fda22043f287f10af200ec28f8cdf216a1b5c35e833302ca407417a86c909ca29f4310863d036e148c293837481d73cec28f8fec81b312743f687ab0caa15e4011803b1cb603642208a531a423b3c65681ac81d339fc28f8e3481b3390c2128e20810b114c04282db093a1f9c3cb87e9114e1fb43d587e5107e1fc43ca8579004600b412a8067061a1cdc06c80e90ff210240fc80eb01e63d3c22090b5201e042e1ed906081e742e4361855d155903ae011849d0fca1e543f387970fda1eac2bc81f908121fa43fc88a70fd6208446287f1112606dc3878d2106f644e451191c30ac2103485a92631e9103a60118095003203cc22080e9153e3f9c5a78f3881d33f845a78f3681b31cdc24e87e70f2e1fa445387ed0f561f943ca85790046036420481f901d6110407440eb9cf22d3c71940e98e1e4114511840d1cd50366717851f1cb902162298085005a09540ee80d91962008c04a801901e60fba06cc49d0fda1eac32a80d9081205ac5fb86a51c65036607d8e2e810b114c016844103e212743f287f10046095404280d9216a3a5454f8e9281b30cc410340859c362e1470e4055a3860dea016c45700ce025416c82d7003240843d887eb118a00b402a803b003200c47048c6b1b8d015601682d9012a019c16b801920421ec43f288050a92095401d80551b4236cc6e28d8d16ce382c3308c5505ea02143828701033e034e30d83dc80ab00b416c809500ce0b5c00c90210f621fac46287ed00aa034c579943508a6381a069c2d705b20254033801920421ec43f588c5005a01540748c6b007600642298dc280ab00ec00c8d9118d63602025c7e50fe2030a016c2d9012a019c16b801920421ec43f68655007600b40258f9719f63b62025c02d05b2025403382d7003240843d887e70f2e1fb43d5825500963d4407d8af280970b94025402d85b20b5c01d802d02ca129c579402d80aa0b6404a806705ae006481087b10fda19540168cfb0fd6231404a837f08a63b4a016c09500763a7c01684531f25015616c82d701d62bcc1988255012a019c00c90210f621fb43d587e70f2e036402a84530882034c204816b06663d3a075c2d70032408406c925705b2025403387b10fce1e5c3f588c505ae095428f837f08a63a5202ac05515e603ec71b4055a4ae015206cc2d9012a019c16b801920421ec43f3879704aa00ec0b282e50a3e3a2a019c0951da6110401940d38fca1fc454f8f4b0187081c85a40bd9eae2eac7d640b19b1e1d9c9138dbe80ff00640188d911c0e2a7c6ff40558a3e3842025c51f1d2d00ee01d845700aa012c1668339066e01fca5986ea80ff00ec04a80550096019c12a8331020e0a1c1678019059a40843d887e50fe202c400b942b044605a40f8807f05ca3cf2058cdaf009501fe11190b502d1012e02a803b012a0064133804b05aa19cc2c8807f03ba109c6518a7f020e06347ac824d0ae2434422f84490bf9) (ReplayFast.packedGroup 6 0x10140cf8023255a1fac40b87e50fe215fc0428171005a037c7a386c70cc2514476d831b0ef21c0417780d2805b05c40cf803b00060b841b58023255a1fa4453857f02ca3c9436380471a92514407c859d21da00b47c2408580464ab43f287f10afe000c01d80191efa519479580470482352417a855d0b3a118428040678076000c17083f513c2041c0d7800d07660df4042876320a9012e07583f5004a008c95687e5207a0074001803b0032099c0338b970526012c16e8541080a10247fb8f670eda3e1a025c3f501d6000c00c8267269a11a40128067050e0a84149824b049a0a6c5cb8023255a1fac46287e5107e40f400e803b05c250ec2c986dd009603cc09593b5018a024c37f80d7174e349c32d92631ee103cea3480c71756063c0bd8f5a81d7009401192ad0fca1fc4001803b00321514075828704b210141ff80e881d7278401280190a8a0fd400e800300760964002810705c200341d883b306fa03ac042c03b00060b841b58085080a030a075c76304fe03f40de847681d33cfc7d18f8301bf011c175824081bb008c93a92871ae9036671f85051c71035631b843d077d03262ed87030a01030e01192ad0fd6205c001801904ce02ac2da8098817f39a47238e650a96397a05dc467164a108c2388846815700ec7b58f211ea601cc7ab409980464ab43f687b700ba0e643f488a70fca1fc481e857f2442489c838849b24661b940c38621206a1dac07688b107ba1f4c40c8f9923ba0bcc2cf91ba810b008c95687eb102e000c2028081807639a47188e471c7e01ce3638171021d019e1fa8003007600641338e3b0a89014e2bf8e691c72398c384849a804b0074001803b012a00f4012805280b7123402ac05502ee0da41a54025803a115c01280338006006404a845705ba1b74133803d0882123423f803304963d6406386ea8067041c0d783890136058431c4025803a0b740018095004a00cc22986dd1442079401192ad0fd6231401d86e9153e1104074837f1f1d00ce0018095003a00f401d803300a70914170840d0b221104246805502ee434402993a3261d015601d800305c2015415080790dd50156001801904ce041c0c6824d1eb205540a44033803a0b7404a80030dba114c51b8003012a079422b84410dd22a7c3669456804b000c00c809504ce007401e803b07ea388ca7682450812114c012824904963d64150804b08ae00ca025c06d013100ce22994ed012a000c01e8e230882000c00c80c712aa0aec374876903c900961fa823b007600640838e3b004a0e2c6d6805f0e12168a018cf5913c100b60e889a2804b067c4f081070c42033c1c5888f0ffa1f4c37c8a4a803b000c01d82e3003a0094018802d259600147fe403180320014275402d8046000c00c803b04621fb400e81cd004a16d42758579030217443f387970fd6205c41d82df06d622e475f8fad01921b349a9859526420c72012c003003a0734011803b04621fb432a8095004a3e5c0978ed8804b000c00e81cd003208f40c0802304621fb43d5845708a610240398033000e39bc764909920090076001801d039a008c11887ed0caa1eac016803b00060b8c00c848904b20fd40018019030200740e6803b05c61224018804b0a8a04b403285b1172e40a471d90630049012e04a845708a6012c01182310fda00ec25381231f25012e01d84a71c8100c6001801d039a102401182310fda1eac32a802da66e01ca012cf590542145c15d401d803a0094001801900760b8c244825927523af2012c00304f6008c01d82e304621fb43d580950b223044763819508a6009200ec003003216d413d857f0302008c01d82310fce1e5c3f588170fda20ec3db87e5100a0b7c1b588b9005a016c74e801d0ba210247c09353191a45bca28831b0c6e18d400380090086157410b914701820af406f8500805b115c016857f000600ec204803104f6008c11887e70f2e1fb43db87e5107e0b7c1b5845308823b2c0e686cd26a641842ee920b112e514405c8500805b10242888441000609ec00c8181004608c43f687ab039a30440168033881a2522018c00304f600640c08023007608c43f3879705be0dac6be86cd26a632342e882a928a100b670c8ec5153e3b0a012c0331c3d002e5e482ba8007009430187ed1076093c001800b00ce098400c84ea804b019c0058019000637b4011833104c209546618ffd1e8a012c11a4003a47e00b416b80190006088c00582db1bde00ec6e086610e1609840808dea800700941308023000600b416d844700620b5c005825508d6227c280845b037d00c695687e9114e00b416d82d700160064a2092af01e60212001c031088600b416b80030016008c95687e70f2e1fa445387e5107e1fc416d825500aa02047ff80859fee177485c40818afe00ec07981651e8e39a46778ff9149a042c85a405582d23cd428f94888063000c01682d70016008c95687e9114e1fac41087e50fe20b6c2bf8067061a00ec12a8031010205947a38ffb1cd22934311849f036e3ffc85a805511910206033802d05ae0b6c39b833706721c2ca638a228063119c39b803b02d23cd47e990b52726288c14380ab1ebd000e01192ad0fd2229c3f588c5005a0b6c16b857f0016019c00c800308865104957808120de42e42b085dd25da1a12001c3f5005a0b5c00582db066e)) (q (ReplayFast.packedGroup 6 0x164c09586dd018a005c984400d8012000c01d8259000a0b84171812b00724edc00681c5020e1adc0c5875901ce032a00ec0030032001c34a8cc30a8a08cc96587e71bd637943cb84f48023115c004c009003a00640048095100e09640028185046a1f943f880110042104c005402184320046001803b001200442d3800505c60b8400c819300421204892939d00c62f240984021802200640048095100e00140c282350fd2229c3f2883f000e056c221923f006a37b2008c009012a096400c8807000a061411a87e50fe248fc005c0030032001c34a803b1b6237042f08de48013004402780110026000c00c8267000e1a5401d80091c7644ec1508249287a002a004c0030032099c0088455083a1f9481e8013002e17fc11d8007030611142408021050e002468888851be100860cf89e1020e036c0de93290ed61dc45254011800600641338025083a1f9481e80210b620194003803b00460fd49658011004d008e001801904ce009420e87ed10761f9481e802100ca001c01d8e3b0526004412780230ab6031c0c0402797aa40a2012c021081a009401e80210006006413380070d2a00ec71d913b1c460a840c78bc92611009600180190042060420680238042000c00c8267000e1a5401d8e3b22760a840c7851521d5008600c8021100e10742a287ed1076093c00c85450006001c34a8de50a4237aa010c021007a110422980230786123401980548047006400180070042114c220803d0d2a00eca768e230a9201fc11986c70fd2288445384bb00be03e401493d71b8d00860018019030200ec16f8267000e1a54011802108820094246945302be458a012d30f21d60f14a6986ea8047000c00c82671eb2028a010c019204208c43f687b7000e12ec229844100be02c454f8d9d004e36ea008c28705260272003c007002200760cd80128023000c00c8267000e004c02780e1000e115400c85450013000c00c80af009e0504133823b0026005c2ff803b08b21204004836328ce0482004c013002e013c0108a230ed617fc1b580490b6d001e008801d0046000c01d802508ae001c12c800505c2061409593b7046a184400687e50fda1fac35b87f11076205c016804125560fd41274007804a115c0088023000600ec00c8267198608d43f287eb0fce40f440288170f2e00fc27592cb1f5a3e247fe8c8d00ee05c47c08007001245bc18d82bd0aba0ba41a28c41060a0a1c13881a4807f008c0128457198608d43f387970fda1eac3f28795016e00440018019193a4b2c7d68ffd1fe64c043d792751ab635d40b7861f01a21b2a012c0110046000c01d8025007e09640028185046a1fb43f5883b102e010412780110076000c0118185046a1fac40b840500833eb47c48f4500e64002016c0030076006468e92cb005900fe0088023000600ec00c8cc309d608d496587e50fda1f9c7d68f891cce3ff40b88c8d0d9a20143d587b70f2e01d40038009008601142e0916f28a23e0407680c1057a14cc2ca88bb13a900b67d68f891fe617847a24025803a0094a7682dd0b22103400c8095003a00f4277858100b50096001801d00760b840198003012a1b740088b0d00760064133801d1442168461f806d00ca38ec9a68955052611d40634011805a009400e80110b6a0964002803f050e0a8401d800300464ab43f287f125961fb43d5804101d20b841b587eb102e40f40258081276e4ed42de80aa8097067c9658023255a1fb43d587e5107e000c20985b7140e0224896882d10ba11cc02b8a1708ea3d045f58fa48083204c6088f2a807f00ec00182e106d64b2c01192ad0fd6205c3f687b713c2041c006837d010201740618099033e09fc31085d9051e14043e986f8802300b4965802500464ab43f2883f207a0074001803b0032099c0cf8041050e3d64150824905360e4c00883cb00960b740298047088e024c052889f174e0d842808f5f1ece3d5c7b286ff019218d406a8d27007e0162029c003005a4b2c0128023255a1f9c3cb87ed0f6e1f94402903d0fd215fc01d80f100d603643fc80bd1ea61b3464681711f02001c004945101820db415e404b804a000c00c826700820a1c7ac82a1049200b4965801d004600ec1708593009604ac22380c5113e1bfc280404b8006067c36e8199005a4b2c0128023255a1f9c3cb87eb102e1fb43db87e5100a40f42bf803b01e218d40258bab017a3dac1218f53191a05c421e8f810c321b1418d80070012010c06080710579012e96592ad0fca40f4730844300a5011e03093b28023000c00c826704923d649228287005a009400e803b084227b400882dd008e02dc1e9845b01ea033400b836328cd011e00e8025005a000c00c842113da004416e92cb00464ab43f687ab0fca40f43f4857f007603c4050806b01ba03643fc8f628023000c00c82670842281c11d92cb00760b8436e836b002228847d583a9032d0106001801904ce009401d804100ca16c40468e3a8083007408389e10006006401680250842010416e80a100f205c44a4404180060064133802d004a10842db8023255a1fb43d5819f047601043e988b10ffe206c40087d7003a003496587e70f2e00ec17086dd017e0df41c4838b144227ec07689a314461a8405a8511017500b6012801d01d6012c2da8259000a000c01d83f52872019c1508393050e) (q (ReplayFast.packedGroup 6 0x1234a2984430012001c034805f020a118a000c005091a000c0a5800521822c54958822d0bae06f4000800f00be002c00682630106017416e80e2801b000c58a81810886031a005c003037a28da000c003033e18848608389134614441b585d70276003400089d7117622c445987d7103222bc04b85c900162512000c13b033e25242db89fb0dca061c000400d800614440de85a10a4a0542005c0cf0f890026001819f0c4206f400b85a31496051451140078006067c0de80170b46292c4ab91d714450016001814b000a01840b086eb0006052c002806102c202ca002d309023e000e0038009219208a400b8003012a0cdc0b08207000a098c12c819b009206140c090c3005604fc021800b003216e400682d1071e007c8cb400ba1860254010803d143100260098003012a001c19b8161000a09640c280090016006400a801121ae0caca364011800e0cdc001826303020024009816104b2025400281850016004400c40158026001c19b8161000609641318181012a00140c2800b00320024103800d00230b446cf946c801b001c19b93ed2186000c00689b1035600dc3ef85b880174c24004c007066e000c1318207002600441b5800b03ae1444004401183720cdc1318181026e04fc9f68005012a019c170400ba7da146400d4003802a001c00890c90452005c1038337003a023c027800b213e00ac13380292326000c4d580e50b22017200ec007066e0044114800f003a2f247df8053143100760038337002208a40a7800f2192005c103804904ae020c29f801d00460e44962809f136228640018d16804708a40a780490646008c17382df02b219cc020875900ad008e8648229002e0e3c00f80570ea243f422d80e2803b33dc02d82ad003e00e40ac4015800e00448648229002e0cdc0b086bb0a2a1e1c03e848d03c6005401f819f0b6e268c50393390172249a008c007066e008c04793ef04b6004c005820700620074552801125e2000a008c0070046023c19b82670026007437f815f040e00c40088cc328da00cc01a8695026622e200ec0070046023c19b8267031a00449f780130016040c00e804d000601744d5401d800e0cdc01193ef011e099c28c89a302be081c0188011021a04dc09f812700a2096c009800b07ea1084012801d004e4f6c16a8428804b0f2c0cf819928e618642a981bb110e02dc42c83e108e60c42008c007066e008c08693ef04b6004c005808f040e08fc0f08875023a122416a85b10a320d9401889b10a2e110c0084023a612001c19b802527da268c0c087d100d6008c0164025a612001c03d808304ae0cdc10380491f161f4466b811d00760ab41628025043a05f40b3851100350096003833709b21f444d1802d004a00fa016ca07143a453c5114025800e0cdc3e8801309b201ec0248cd700760ab47c582c501fe14e428c86910b9a020c07e8307004a16cc255805900dd0096003833722060b7c00dc36b00131a7c51988a11415001e003802d091a1bac016804f00361754004815d040e00c40fa802f252a145c51c8443004900be01685d50036081c02a80630062011c08b402da36643ac28a82fe8037006c246802d0036083c15d802d040e012c578402d840e095c131801b010e083c027800b252a00b408b820e805b1f440318ed124464d5403288f9014e0b549ee89b1005d006e50c8263040e006c0198045005a0aea022c263003600cc87584c3022d006e13180690036011415d801b040e00b6025895e8037067c03490eb0986045c00d83f909020442012c027005a1c3c01240458066100c00d402381160112010c2291792191200ec3f5006a516400e401987ea024401a8c71004500361118019001a0eec010401d804e009400e870b188615847d0406b85ae0452017c1f102d20034017802080cf03bc4f04065a79a2782031c13913c10186143809a803f02b44f040038006007a02fc287082101760018c9080b73b544f040599e46278202bc5e313c1015692289e080a7000c4ac404ba9022782024d4d113c1011e8e489e0808b000c2744043927a2782020c34913c100fe0018f0c807b000c662403b853e278201cc27513c100de13b89e0806b000c778403380063bea016c0031df100a612689e0804f000c777402580063bf2011c0031dbd00860018ee0803b000c77f401980063c2a008c0031e09003600186e68017001c004800b020e023c12b848d1f16335c0438415006d002e004808f020e001c246820f298a0aea004c0070012005c3e886eb0006060416e8c91146d00260018009000e099c1b5929505ba060443385d1020e067c4a383771eb2093423f912d0a2e252c10f882c8013002416e8007021a531a004c003000e099c648800927da063c4aa8a4b1dfa3bfc433870903a23be2004c003000e324450989a31496453c2468a46800f36bc2468337067246ca001c00308ba0022001c019000e004400683f5259637b4005841307ea4b2c0048007000600ec00c82671bd612d4223847f0fca379c1f9903d050e0a4ca4a400b87ea4b2c003801900763704004842104b2001422d800b1bde37a41db87f2801b00440048003007600640068267003a16c471d934d22760a84149802100460b7c02380a90902145c98440238032000c0068267000e1a5416e8181031e50f48754021800600ec00482e105c6) (ReplayFast.packedGroup 0 0x60cc40018005162a4304958814b0712175c0de89a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31227 : (runProg 6 (evenMask 217) (s31227,get4 s31227 0) p31227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h82 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have good : Claims4 f s31227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,Z7768,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5359 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R Z6176 u82 82),Z1828,Z1828⟩,⟨Z2764,Z6871,Z2764,Z2764⟩⟩,⟨⟨(R u84 Z179 84),Z3747,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5683,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6319,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2965,(R Z7041 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4764,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1382,(R (R Z5849 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨Z3182,(R Z7238 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z615 u108 108),Z5034,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1530,(R Z6034 u82 82),Z1530,Z1530⟩,⟨(R u49 Z2549 49),Z6718,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),Z7577,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R (R Z5380 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1868 u108 108),(R Z6204 u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z6899,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3795,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5733 u42 42) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6434,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3024 63),Z7106,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4855,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5922,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6580,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3215,Z7297,Z3215,Z3215⟩⟩,⟨⟨Z669,(R (R Z5080 u22 22) u86 86),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6068,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6745,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7642,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5408 u22 22) u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6234,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6968,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3843,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R (R Z5772 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2203,Z6463,Z2203,Z2203⟩,⟨Z3082,Z7136,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4937 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1439,Z5979,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6619,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7354,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R (R Z5150 u42 42) u106 106),Z703,Z703⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R Z6102 u82 82),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R Z2672 u20 20),Z6808,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3395,Z7676,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5605,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u102 Z1968 102),Z6272,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5823,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2259 44),Z6503,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3123 u108 108),(R Z7177 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z565,Z4988,Z565,Z565⟩,⟨Z1494,Z6014,Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6692,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7440,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,Z6140,Z1798,Z1798⟩,⟨(R u49 Z2712 49),Z6836,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z7711,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,Z7795,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5365 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1838 44),(R Z6187 u82 82),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6881,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u84 Z184 84),Z3759,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1141,Z5699,Z1141,Z1141⟩,⟨(R u104 Z2062 104),Z6340,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7052 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4789 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z5853,Z1390,Z1390⟩,⟨Z2343,Z6559,Z2343,Z2343⟩,⟨Z3194,(R Z7246 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5039 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),Z6040,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2569 113),Z6722,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z7595,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),(R (R Z5393 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6218 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6907 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3814,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5747,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z6442,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7114,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4879,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨Z2378,Z6591,Z2378,Z2378⟩,⟨Z3221,Z7331,Z3221,Z3221⟩⟩,⟨⟨Z679,(R (R Z5084 u22 22) u86 86),Z679,Z679⟩,⟨Z1629,Z6078,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6753 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,Z7648,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R (R Z5414 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1955 102),Z6246,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6974,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3849,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1287 u81 81),Z5777,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2235,Z6480,Z2235,Z2235⟩,⟨(R u44 Z3088 44),Z7143,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4942 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z5986,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6624,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z7369,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z709,(R (R Z5172 u42 42) u106 106),Z709,Z709⟩,⟨(R (R Z1762 u97 97) u106 106),Z6108,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u84 Z2683 84),Z6817,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3417,Z7685,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨Z1023,(R (R Z5625 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1977,Z6284,Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z7000,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨Z1341,Z5833,Z1341,Z1341⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6522,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u63 Z3137 63),(R Z7200 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,Z5002,Z579,Z579⟩,⟨Z1499,Z6018,Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6699,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7451,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5340 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,Z6155,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6844,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z7730,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7815,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z5370 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,(R Z6194 u82 82),Z1848,Z1848⟩,⟨Z2790,Z6885,Z2790,Z2790⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨(R Z1154 u24 24),(R (R Z5710 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6410,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u90 Z2995 90),Z7058,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4794 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,Z5869,Z1401,Z1401⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨Z3199,(R Z7255 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z5045,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6730,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3316,Z7611,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1899 102),(R Z6223 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6922,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R (R Z2133 u97 97) u106 106),Z6447,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),Z7120,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4885 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5960,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u102 Z2388 102),Z6596,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3225,Z7339,Z3225,Z3225⟩⟩,⟨⟨Z688,(R (R Z5131 u42 42) u106 106),Z688,Z688⟩,⟨(R u88 Z1646 88),Z6088,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2636 113),Z6769,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3373,Z7656,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z952 84),(R (R Z5457 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1960 102),Z6254,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u88 Z2900 88),Z6980,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1320 90),Z5784,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2240 u108 108),Z6487,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,Z7151,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4948 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,Z5994,Z1471,Z1471⟩,⟨(R u44 Z2467 44),Z6660,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3250 127),Z7397,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,(R (R Z5176 u42 42) u106 106),Z716,Z716⟩,⟨Z1772,Z6123,Z1772,Z1772⟩,⟨(R u84 Z2691 84),Z6821,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3451,Z7694,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3732,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5634 u42 42) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2001 u40 40),Z6292,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),Z7008,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4738,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1351,(R (R Z5841 u42 42) u106 106),Z1351,Z1351⟩,⟨Z2300,Z6534,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7228 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z585 44),Z5008,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,Z6023,Z1510,Z1510⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6704,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3269 63),Z7465,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u97 97),Z6160,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2733 113),Z6848,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7849,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1856 104),(R Z6199 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z6892,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z5727,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,Z6416,Z2096,Z2096⟩,⟨(R u90 Z3006 90),Z7070,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5890,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2364,Z6570,Z2364,Z2364⟩,⟨Z3209,(R Z7289 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z5052,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6063,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6737,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u102 Z1906 102),(R Z6228 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),Z6936,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨(R (R Z1257 u17 17) u26 26),Z5764,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u44 Z2191 44),Z6455,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3068,Z7128,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),Z4910,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5966,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2397 u106 106),Z6614,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3229,Z7349,Z3229,Z3229⟩⟩,⟨⟨Z692,(R (R Z5141 u42 42) u106 106),Z692,Z692⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z6094,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨Z2668,Z6784,Z2668,Z2668⟩,⟨Z3380,Z7664,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5600,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6262,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6989,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1327 90),(R (R Z5819 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2249 44),Z6495,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3119,Z7170,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),Z4981,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5999,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6668,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7426,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R (R Z5314 u22 22) u86 86),Z720,Z720⟩,⟨(R Z1788 u33 33),Z6132,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2700,Z6829,Z2700,Z2700⟩,⟨Z3460,Z7701,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3741,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1065,Z5648,Z1065,Z1065⟩,⟨(R u104 Z2009 104),Z6311,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z7033,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,Z4747,Z390,Z390⟩,⟨Z1363,(R (R Z5845 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2312,Z6539,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z7234 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z5017,Z605,Z605⟩,⟨(R (R Z1525 u22 22) u26 26),Z6028,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6711,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z7486,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5352 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,Z6168,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6855,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,Z7747,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z7791,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z5360 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z1832 44),(R Z6182 u82 82),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2775 u22 22),Z6878,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3749,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5688 u42 42) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6335,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2986 u42 42),(R Z7042 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4786 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1387,(R (R Z5850 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2328,Z6555,Z2328,Z2328⟩,⟨Z3186,(R Z7239 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z5036 u42 42) u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1532 90),(R Z6035 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2550 49),Z6719,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z7588,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R (R Z5381 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z6210 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2821 63),Z6900,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5734 u42 42) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6436,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3025 63),Z7107,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4857,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1423 90),Z5938,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6586,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3216,Z7299,Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),Z671,Z671⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6746,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5411 u22 22) u86 86),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6236,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2886,Z6969,Z2886,Z2886⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3845,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R (R Z5773 u42 42) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2204,Z6464,Z2204,Z2204⟩,⟨(R u44 Z3085 44),Z7137,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4939 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u84 Z1440 84),Z5980,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6620,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7358,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z5153,Z704,Z704⟩,⟨(R u102 Z1750 102),(R Z6103 u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2673 u20 20),Z6814,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5611,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1969 102),Z6278,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2926 49),Z6997,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5824,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2260 44),Z6512,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3127 63),(R Z7178 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4991,Z567,Z567⟩,⟨Z1495,Z6015,Z1495,Z1495⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6695,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3259 127),Z7444,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5321 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,Z6147,Z1799,Z1799⟩,⟨(R u49 Z2713 49),Z6837,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,Z7727,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,Z7796,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1841 u40 40),(R Z6188 u82 82),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6882,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z1142,Z5700,Z1142,Z1142⟩,⟨(R u104 Z2064 104),Z6344,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7055,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4791 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5855,Z1392,Z1392⟩,⟨Z2344,Z6560,Z2344,Z2344⟩,⟨Z3195,(R Z7247 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5040 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),Z6042,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2570 113),Z6727,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R (R Z5395 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6219 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6914 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5748,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2122,Z6444,Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z7115,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4881,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1428 84),Z5955,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u102 Z2382 102),Z6592,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3222,Z7333,Z3222,Z3222⟩⟩,⟨⟨Z682,(R (R Z5086 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1630 u24 24),Z6080,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6754 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z949 84),(R (R Z5417 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1957 102),Z6248,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u104 Z2897 104),Z6976,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1315 90),Z5779,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2236 u108 108),Z6482,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3089,Z7148,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4944 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,Z5990,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6626,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7376,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R (R Z5173 u42 42) u106 106),Z710,Z710⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨Z2687,Z6818,Z2687,Z2687⟩,⟨Z3418,Z7687,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3726,Z146,Z146⟩,⟨Z1038,Z5628,Z1038,Z1038⟩,⟨Z1989,Z6286,Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z7001,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1343,(R (R Z5838 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6524,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u63 Z3140 63),(R Z7217 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z580 44),Z5004,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,Z6019,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6700,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7452,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5341 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u97 97),Z6156,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2727 113),Z6845,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z7731,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7816,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z5371 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1850 104),(R Z6195 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 Z2793 102),Z6889,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u88 Z1156 88),Z5713,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6411,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u90 Z2998 90),Z7060,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4795 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5875,Z1404,Z1404⟩,⟨Z2351,Z6566,Z2351,Z2351⟩,⟨Z3200,(R Z7256 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z5047,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6056,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6731 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3317,Z7627,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1900 102),(R Z6224 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,Z6928,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,(R (R Z5761 u42 42) u106 106),Z1247,Z1247⟩,⟨(R (R Z2134 u97 97) u106 106),Z6451,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3061 127),Z7124,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4887 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1432 90),(R Z5962 u82 82),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u102 Z2389 102),Z6600,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3226,Z7341,Z3226,Z3226⟩⟩,⟨⟨Z689,Z5134,Z689,Z689⟩,⟨(R u88 Z1647 88),Z6090,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2645,Z6776,Z2645,Z2645⟩,⟨Z3375,Z7657,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R (R Z5489 u42 42) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6255,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6981,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1321 90),Z5785,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨Z3108,Z7167,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4949 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z5995,Z1478,Z1478⟩,⟨(R Z2478 u40 40),Z6663,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z7413,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,(R (R Z5177 u42 42) u106 106),Z717,Z717⟩,⟨Z1783,Z6126,Z1783,Z1783⟩,⟨(R u84 Z2692 84),Z6825,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3733,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5636 u42 42) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2002 u40 40),Z6298,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),Z7013,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4740,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5842 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2302,Z6535,Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R Z7229 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z593,Z5009,Z593,Z593⟩,⟨Z1516,Z6024,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z7466,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5348 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u97 97),Z6162,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2738 113),Z6852,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,Z7739,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3591,Z7850,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z768 15),(R (R Z5377 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1857 104),(R Z6200 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),Z6893,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z5728,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2099,Z6418,Z2099,Z2099⟩,⟨(R u90 Z3009 90),Z7072,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4831 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5891,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6571,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3210,(R Z7290 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z5054,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6064,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6738,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z7632,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R Z5404 u22 22) u86 86),Z917,Z917⟩,⟨(R u102 Z1907 102),(R Z6230 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6938,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3831,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5768 u42 42) u106 106),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u44 Z2192 44),Z6456,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3071,Z7129,Z3071,Z3071⟩⟩,⟨⟨Z496,(R (R Z4914 u42 42) u106 106),Z496,Z496⟩,⟨(R u90 Z1436 90),Z5968,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7351,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,Z5144,Z693,Z693⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z6095,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,⟨(R Z2669 u20 20),Z6785,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3392,Z7665,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R (R Z5601 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6263,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2912,Z6990,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3877,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),(R (R Z5820 u42 42) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2250 44),Z6496,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3120 u108 108),Z7171,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4983,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6000,Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7431,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,(R (R Z5315 u22 22) u86 86),Z721,Z721⟩,⟨(R Z1789 u33 33),Z6135,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2705 49),Z6830,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,Z7702,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3742,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1069,Z5650,Z1069,Z1069⟩,⟨(R u104 Z2010 104),Z6312,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z7034,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4749,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1364,(R (R Z5846 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2313,Z6540,Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z7235 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z612,Z5019,Z612,Z612⟩,⟨(R (R Z1526 u22 22) u26 26),Z6030,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z7488,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5353 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z6170 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6860,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,Z7765,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7792,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z5361 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1833 44),(R Z6184 u82 82),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6879,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R Z1075 u81 81),(R (R Z5689 u42 42) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6336,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2987 u26 26),(R Z7043 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4787 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R (R Z5851 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2340,Z6556,Z2340,Z2340⟩,⟨Z3188,(R Z7244 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z5037 u42 42) u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1533 90),Z6038,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),Z7593,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,(R Z6211 u82 82),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6905 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5736 u42 42) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6438,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3037 63),Z7108,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4861 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1424 90),Z5942,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2376 102),Z6588,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3218,Z7322,Z3218,Z3218⟩⟩,⟨⟨Z676,(R (R Z5082 u22 22) u86 86),Z676,Z676⟩,⟨(R Z1627 u24 24),Z6071,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),Z6747,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z7644,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5412 u22 22) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6242,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u88 Z2889 88),Z6970,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u102 Z277 102),Z3847,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1267 90),Z5774,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨Z3086,Z7141,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4940 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z5982,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6622,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7360,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R (R Z5165 u42 42) u106 106),Z705,Z705⟩,⟨(R u102 Z1751 102),(R Z6104 u82 82),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2681,Z6815,Z2681,Z2681⟩,⟨Z3399,Z7683,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),Z5612,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1970 102),Z6280,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2927 49),Z6998,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5828,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2261 44),Z6519,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3128 63),(R Z7190 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4992,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1496,Z6016,Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6696,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z7445,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5323 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,Z6148,Z1800,Z1800⟩,⟨(R u49 Z2717 49),Z6839,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,Z7728,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3572,Z7812,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z761 15),(R (R Z5367 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1845 104),(R Z6190 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2781,Z6883,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z186 84),Z3762,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1150 u24 24),Z5704,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6346,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7056,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,Z5858,Z1394,Z1394⟩,⟨Z2345,Z6562,Z2345,Z2345⟩,⟨Z3196,(R Z7248 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z643,(R (R Z5041 u42 42) u106 106),Z643,Z643⟩,⟨(R u90 Z1545 90),Z6043,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2572 113),Z6728,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7604,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R (R Z5396 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6220 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2850 127),Z6920,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5749,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6445,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3051 127),Z7116,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4883 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1429 84),Z5958,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u102 Z2383 102),Z6594,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3223,Z7335,Z3223,Z3223⟩⟩,⟨⟨Z683,(R (R Z5087 u22 22) u86 86),Z683,Z683⟩,⟨(R Z1631 u24 24),Z6086,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6755 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z950 84),(R (R Z5436 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1958 102),Z6250,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u88 Z2898 88),Z6978,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1317 90),Z5781,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2237 u108 108),Z6483,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),Z7149,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z4945 u22 22) u42 42) u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5991,Z1469,Z1469⟩,⟨Z2454,Z6627,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7393,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,(R (R Z5174 u42 42) u106 106),Z714,Z714⟩,⟨Z1770,Z6119,Z1770,Z1770⟩,⟨(R u84 Z2688 84),Z6819,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3420,Z7688,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3729,Z159,Z159⟩,⟨(R (R Z1044 u17 17) u22 22),Z5630,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1990,Z6288,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z7006,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,Z4733,Z364,Z364⟩,⟨Z1344,(R (R Z5839 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6526,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3151 127),(R Z7226 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5005 u42 42) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1503,Z6020,Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6702,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z7453,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5342 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u97 97),Z6158,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2731 113),Z6846,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,Z7732,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z7817,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R Z5372 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1851 104),(R Z6196 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2796 102),Z6890,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),Z5715,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6412,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3002,Z7064,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4797 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5882,Z1413,Z1413⟩,⟨Z2352,Z6567,Z2352,Z2352⟩,⟨Z3201,(R Z7262 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z5049,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6058,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6733,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,Z7629,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u102 Z1901 102),(R Z6226 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2860,Z6930,Z2860,Z2860⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨Z1248,Z5762,Z1248,Z1248⟩,⟨(R Z2135 u97 97),Z6453,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3062 127),Z7125,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,(R (R Z4888 u42 42) u106 106),Z486,Z486⟩,⟨(R u90 Z1433 90),(R Z5963 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2390,Z6607,Z2390,Z2390⟩,⟨Z3227,Z7343,Z3227,Z3227⟩⟩,⟨⟨Z690,Z5136,Z690,Z690⟩,⟨Z1655,Z6091,Z1655,Z1655⟩,⟨Z2647,Z6781,Z2647,Z2647⟩,⟨Z3376,Z7658,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5591 u42 42) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6256,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2903 88),Z6982,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1324 90),(R (R Z5817 u42 42) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2247 44),Z6492,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3112,Z7168,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4950 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,Z5996,Z1479,Z1479⟩,⟨(R Z2503 u108 108),Z6664,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,Z5189,Z718,Z718⟩,⟨(R Z1786 u33 33),Z6130,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u84 Z2693 84),Z6827,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3455,Z7696,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3737,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,(R (R Z5637 u42 42) u106 106),Z1063,Z1063⟩,⟨(R u104 Z2004 104),Z6306,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z7031,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4741,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,(R (R Z5843 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2303,Z6536,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7230 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R (R Z5014 u42 42) u106 106),Z602,Z602⟩,⟨(R (R Z1521 u22 22) u26 26),Z6026,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6708,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z7467,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5349 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,Z6163,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z6853,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z7740,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3595,Z7851,Z35⟩,⟨(R u79 Z785 79),(R (R Z5378 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1860,(R Z6202 u82 82),Z1860,Z1860⟩,⟨(R u63 Z2811 63),Z6897,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z5730,Z1167,Z1167⟩,⟨Z2102,Z6420,Z2102,Z2102⟩,⟨(R Z3012 u106 106),Z7097,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5915,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6572,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3212,(R Z7291 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5075 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6066,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2607 49),Z6740,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3325,Z7633,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R Z5406 u22 22) u86 86),Z934,Z934⟩,⟨Z1911,(R Z6231 u82 82),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z6959,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3832,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5769 u42 42) u106 106),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u44 Z2193 44),Z6459,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3079 44),Z7134,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4917,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u84 Z1437 84),Z5970,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z7352,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R (R Z1735 u33 33) u38 38),Z6098,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R Z2670 u20 20),Z6790,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3393,Z7666,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1006 84),Z5603,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6264,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2914 49),Z6991,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1333 90),(R (R Z5821 u42 42) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2251 44),Z6499,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3121 u108 108),Z7172,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4984 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6007,Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6672,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7432,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,(R (R Z5316 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1791 u33 33),Z6136,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2706 49),Z6831,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z7703,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3745,Z176,Z176⟩,⟨(R (R Z1070 u81 81) u86 86),Z5659,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2029,Z6315,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z7035,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4757,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1366,(R (R Z5847 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2318,Z6546,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7236 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z613 u108 108),Z5020,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1527 90),Z6031,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7568,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5355 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1826 44),(R Z6172 u82 82),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2750,Z6861,Z2750,Z2750⟩,⟨Z3536,Z7766,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,Z7794,(R u1 Z8 1)⟩,⟨Z758,(R (R Z5363 u22 22) u86 86),Z758,Z758⟩,⟨Z1834,(R Z6186 u82 82),Z1834,Z1834⟩,⟨(R (R Z2777 u22 22) u38 38),Z6880,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u84 Z183 84),Z3758,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1129,(R (R Z5692 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u104 Z2061 104),Z6338,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7050 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z406,(R (R Z4788 u22 22) u86 86),Z406,Z406⟩,⟨Z1389,(R (R Z5852 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2342,Z6558,Z2342,Z2342⟩,⟨Z3192,(R Z7245 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5038 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z6039,Z1536,Z1536⟩,⟨(R u113 Z2568 113),Z6721,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),Z7594,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R (R Z5392 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6212 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2846 127),(R Z6906 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1216 88),(R (R Z5737 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2109 u33 33),Z6440,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3045 127),Z7110,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4866,Z459,Z459⟩,⟨Z1426,Z5950,Z1426,Z1426⟩,⟨Z2377,Z6590,Z2377,Z2377⟩,⟨Z3220,Z7330,Z3220,Z3220⟩⟩,⟨⟨Z677,(R (R Z5083 u22 22) u86 86),Z677,Z677⟩,⟨(R Z1628 u24 24),Z6072,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6752 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5413 u22 22) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6244,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u88 Z2892 88),Z6972,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3848,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1268 90),Z5775,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2230,Z6477,Z2230,Z2230⟩,⟨(R u44 Z3087 44),Z7142,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4941 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5983,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6623,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7361,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z5168,Z708,Z708⟩,⟨(R u102 Z1757 102),Z6107,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2682 84),Z6816,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,Z7684,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3704,Z139,Z139⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5615,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z1975 102),Z6283,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2929 49),Z6999,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5829,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2262 44),Z6520,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3136 63),(R Z7194 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z577,Z4997,Z577,Z577⟩,⟨Z1497,Z6017,Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6698,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7450,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5325 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z6154,Z1808,Z1808⟩,⟨(R u49 Z2718 49),Z6840,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3489,Z7729,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7814,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z5369 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1847,(R Z6191 u82 82),Z1847,Z1847⟩,⟨(R u102 Z2787 102),(R Z6884 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u84 Z187 84),Z3763,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),Z5707,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6406,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2992,Z7057,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4793 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,Z5864,Z1400,Z1400⟩,⟨Z2347,Z6563,Z2347,Z2347⟩,⟨Z3197,(R Z7254 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),Z5043,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1550 u86 86),Z6050,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2573 113),Z6729,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),Z7609,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),Z810,Z810⟩,⟨(R Z1897 u33 33),(R Z6222 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2852 127),Z6921,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5750,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6446,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3056 127),Z7118,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4884 u42 42) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1430,Z5959,Z1430,Z1430⟩,⟨Z2384,Z6595,Z2384,Z2384⟩,⟨Z3224,Z7337,Z3224,Z3224⟩⟩,⟨⟨Z686,(R (R Z5120 u42 42) u106 106),Z686,Z686⟩,⟨(R u88 Z1643 88),Z6087,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2635 113),(R Z6761 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z951 84),(R (R Z5447 u42 42) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1959 102),Z6253,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u104 Z2899 104),Z6979,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1318 90),Z5783,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2238 u108 108),Z6484,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z7150,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4946 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z5992,Z1470,Z1470⟩,⟨(R u44 Z2466 44),Z6628,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3249 127),Z7394,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,(R (R Z5175 u42 42) u106 106),Z715,Z715⟩,⟨Z1771,Z6120,Z1771,Z1771⟩,⟨(R u84 Z2689 84),Z6820,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3446,Z7693,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3730,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5632 u42 42) u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z1999 u40 40),Z6290,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2943 113),Z7007,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4735 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1345,(R (R Z5840 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7227 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z582,Z5007,Z582,Z582⟩,⟨Z1504,Z6022,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6703,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7458,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5344 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u97 97),Z6159,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2732 113),Z6847,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,Z7737,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7842,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R Z5374 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,(R Z6198 u82 82),Z1854,Z1854⟩,⟨(R Z2801 u86 86),Z6891,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3771,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),(R (R Z5725 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2081 104),Z6415,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u90 Z3004 90),Z7066,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4798 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5887 u82 82),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2358,Z6568,Z2358,Z2358⟩,⟨Z3208,(R Z7287 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),Z5050,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6062,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6736,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,Z7630,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u102 Z1905 102),(R Z6227 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2870,Z6931,Z2870,Z2870⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R (R Z1256 u17 17) u26 26),Z5763,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z7126,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4905 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5964 u82 82),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u102 Z2394 102),Z6608,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3228,Z7345,Z3228,Z3228⟩⟩,⟨⟨Z691,Z5138,Z691,Z691⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨Z2664,Z6783,Z2664,Z2664⟩,⟨Z3378,Z7663,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5598,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6260,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6983,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1326 90),(R (R Z5818 u42 42) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2248 44),Z6494,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3118 u108 108),Z7169,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4951 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5998,Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6666,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7424,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z5192,Z719,Z719⟩,⟨(R Z1787 u33 33),Z6131,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2694,Z6828,Z2694,Z2694⟩,⟨Z3456,Z7697,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3739,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1064,Z5647,Z1064,Z1064⟩,⟨(R u104 Z2007 104),Z6310,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z7032,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4744 u42 42) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1362,(R (R Z5844 u42 42) u106 106),Z1362,Z1362⟩,⟨Z2304,Z6538,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z7232 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,Z5015,Z603,Z603⟩,⟨(R (R Z1522 u22 22) u26 26),Z6027,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6710,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),Z7483,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5350 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1820 44),Z6164,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2743 113),Z6854,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z7745,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3596,Z7852,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z5379 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1863 104),(R Z6203 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),Z6898,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1181,(R (R Z5732 u42 42) u106 106),Z1181,Z1181⟩,⟨(R (R Z2104 u33 33) u42 42),Z6428,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3019 63),Z7104,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4852 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1421 90),Z5918,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2372 u38 38),Z6579,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3214,(R Z7292 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5078 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6744,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z7640,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z935,(R (R Z5407 u22 22) u86 86),Z935,Z935⟩,⟨(R Z1923 u97 97),(R Z6232 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6961,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3842,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),(R (R Z5770 u42 42) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2198 44),Z6460,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3080,Z7135,Z3080,Z3080⟩⟩,⟨⟨(R u90 Z499 90),Z4919,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u84 Z1438 84),Z5978,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6618,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7353,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z5149,Z702,Z702⟩,⟨(R (R Z1736 u33 33) u42 42),Z6099,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R Z2671 u20 20),Z6791,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3394,Z7674,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5604,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u102 Z1967 102),Z6270,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),Z6992,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5822 u42 42) u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2252 44),Z6502,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3122 u108 108),(R Z7176 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4987,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6008,Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6690,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7434,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,(R (R Z5319 u22 22) u86 86),Z723,Z723⟩,⟨Z1796,Z6139,Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6835,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z7709,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3746,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5661,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6318,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2961,Z7036,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4761 u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1367,(R (R Z5848 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2319,Z6547,Z2319,Z2319⟩,⟨Z3177,(R Z7237 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5029 u42 42) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1529,Z6032,Z1529,Z1529⟩,⟨(R u49 Z2548 49),(R Z6714 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7576,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1827 44),(R Z6174 u82 82),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2753,Z6862,Z2753,Z2753⟩,⟨Z3538,Z7767,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31227 ok31227)
