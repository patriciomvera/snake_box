import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s37553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 107762072190996) (lf 57349)) (node (lf 8117288054694580748428) (lf 864785697394393132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953542813) (lf 7084324429206577840156) (lf 12953542813) (lf 12953542813)) (node (lf 13282196222757368004648) (lf 1062930883168428052) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7305658333200028598407) (lf 3342661) (lf 8707691955289546227748) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 107215269593152) (lf 56628540137479) (lf 56628540137479)) (node (lf 1908935) (lf 927833887852838952) (lf 1908935) (lf 1908935)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 3441009) (lf 9002920928561263624234) (lf 5301723147)) (node (lf 1417261) (lf 7600815242275805528080) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 95665565368366) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 9002749773083725561864) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 8707746009480191049784) (lf 1677910035)) (node (lf 1515685) (lf 1134999473395925016) (lf 1515685) (lf 1515685)) (node (lf 942187) (lf 119854821228630) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 6567779557548658819084) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335431) (lf 3227943) (lf 882786896194338836) (lf 1335431)) (node (lf 1319055) (lf 95668451049518) (lf 1319055) (lf 1319055)) (node (lf 2072733) (lf 7600923335263932383260) (lf 2072733) (lf 2072733)) (node (lf 8255266859) (lf 828755796300333098) (lf 8255266859) (lf 8255266859))) (node (node (lf 11342585993) (lf 3211601) (lf 8117513238520078680100) (lf 11342585993)) (node (lf 1384489) (lf 131948912214051) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 6862972516317008347180) (lf 13893197963) (lf 13893197963)) (node (lf 132507192107241) (lf 1098989372571549770) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898505) (lf 3506553) (lf 108863999754296) (lf 44531361898505)) (node (lf 15906218149) (lf 9297942718657935556624) (lf 15906218149) (lf 15906218149)) (node (lf 12618104422856248672278) (lf 100063611879478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 120955406614536) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428900450345598996) (lf 10939449368) (lf 8117477227315245695044) (lf 10330428900450345598996)) (node (lf 65424633258023) (lf 1080959575597105176) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 891817738707189768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 8707628891700623392780) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 8560280123490093989908) (lf 2483200005)) (node (lf 12953329821) (lf 981884785264377910) (lf 12953329821) (lf 12953329821)) (node (lf 12953526433) (lf 6420241649148895789096) (lf 12953526433) (lf 12953526433)) (node (lf 62129722662957) (lf 13288333382) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624254603) (lf 3490135) (lf 108862791794726) (lf 13624254603)) (node (lf 101716168335497) (lf 119859854639194) (lf 101716168335497) (lf 101716168335497)) (node (lf 129757137682628) (lf 927836086876094508) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 3506559) (lf 13288210502) (lf 3422724115)) (node (lf 131403384938639) (lf 981863889644453904) (lf 131403384938639) (lf 131403384938639)) (node (lf 1126020317460381850) (lf 981890277923520576) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 878307490923020316) (lf 9002956974950468698186) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 105558888153112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 9396019212) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 8560117989505461846028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 101166076067876) (lf 1543577607)) (node (lf 55528357437477) (lf 1135009371618508858) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 8855220874082240544808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177901) (lf 16376127604) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605188) (lf 3506535) (lf 107763548586026) (lf 9887652997286160605188)) (node (lf 58827026571307) (lf 1080943082922508304) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071970524325265550) (lf 7084387489496965791790) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936103172250681428) (lf 7305577260705321746440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1220629) (lf 756694357259911184) (lf 120960372670546) (lf 1220629)) (node (lf 12550824083) (lf 927827290380009496) (lf 12550824083) (lf 12550824083)) (node (lf 1810589) (lf 1135020364117213262) (lf 1810589) (lf 1810589)) (node (lf 16980484317) (lf 8707854069482969071624) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 1135014318951071772) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12416639145) (lf 119854821228568) (lf 12416639145) (lf 12416639145)) (node (lf 16040927463) (lf 738671709124853780) (lf 16040927463) (lf 16040927463)) (node (lf 3490067) (lf 9003056020057410568204) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 115458653700116) (lf 548869)) (node (lf 778273) (lf 107213927120940) (lf 778273) (lf 778273)) (node (lf 2072763) (lf 8855211860285916020764) (lf 2072763) (lf 2072763)) (node (lf 132506789404841) (lf 11006631972) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13745036271621) (lf 3293511) (lf 8707745998485074772004) (lf 13745036271621)) (node (lf 100617059377319) (lf 113262784577614) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613961) (lf 92364748783656) (lf 1613961) (lf 1613961)) (node (lf 8855513644349823500462) (lf 108864469598278) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3539313) (lf 8707809052178392956970) (lf 9731956875)) (node (lf 59926403915789) (lf 8855193839290336739344) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 981880384332185646) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122617) (lf 7305658325498614562824) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691175943) (lf 92369915805720) (lf 8117477220718175928376) (lf 3691175943)) (node (lf 16443187349) (lf 927836086473162776) (lf 16443187349) (lf 16443187349)) (node (lf 1990885) (lf 127556167467103) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 738667310071709708) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3506473) (lf 8707745989688981749780) (lf 1597579)) (node (lf 1564827) (lf 1080959575597105187) (lf 1564827) (lf 1564827)) (node (lf 516155) (lf 9298023790048298139676) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 93464864358442) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812045835) (lf 3342673) (lf 8707854084876131860516) (lf 1812045835)) (node (lf 31338833174537) (lf 13087211604) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 8043564137036567134252) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 990907379560972370) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389081661512728584) (lf 3375485) (lf 120958627840056) (lf 10035389081661512728584)) (node (lf 1433647) (lf 9297978747454954586128) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 864793391090106426) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 7231925392399170682888) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 13087211544) (lf 9002956971651933814852) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 864791188308672536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 105012487913480) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 91270471270436) (lf 10000343173)) (node (lf 1581217) (lf 864793393975787578) (lf 1581217) (lf 1581217)) (node (lf 565315) (lf 7600833269868454576168) (lf 565315) (lf 565315)) (node (lf 13429734148749317144620) (lf 1564752) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3490139) (lf 127554489745446) (lf 13624369291)) (node (lf 128105521160357) (lf 1135039058432458864) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970471896088716) (lf 981879282807242796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880275) (lf 6567671468958578475016) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 89620667195420) (lf 129755660517446) (lf 5570453523)) (node (lf 1071961176664227982) (lf 1080943082923016208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 981890277923536960) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824900700) (lf 8117459179931387346952) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698111115) (lf 89620667334684) (lf 1098999263142838352) (lf 14698111115)) (node (lf 35737953558553) (lf 1135012667535654936) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443547813) (lf 882782499154460684) (lf 16443547813) (lf 16443547813)) (node (lf 3440907) (lf 7748515293456293724172) (lf 3440907) (lf 3440907)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 11006509092) (lf 2617434119)) (node (lf 10773348921001831055364) (lf 105564055699520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8855256902879259574312) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 1044932977064927282) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731940485) (lf 3228009) (lf 115460130095146) (lf 9731940485)) (node (lf 58827831894059) (lf 6346382602065745772560) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271052884099088) (lf 7600923345159537033262) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549875) (lf 8117233999950018412552) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 837759150552727568) (lf 127558113624156) (lf 15944596496389)) (node (lf 133602945163411) (lf 1134992876326060056) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 1135020364117229646) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 6272559594774731063308) (lf 1056879) (lf 1056879))) (node (node (lf 10537361557) (lf 864783498371137576) (lf 10537361557) (lf 10537361557)) (node (lf 32439015923739) (lf 6346436651858344083484) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911047) (lf 860285395295158292) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 7748371182666264117268) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 134150351650836) (lf 77978150488493595035746308)) (node (lf 778267) (lf 94568939716652) (lf 778267) (lf 778267)) (node (lf 1581229) (lf 7084333436405832597532) (lf 1581229) (lf 1581229)) (node (lf 16175145129) (lf 990882084351082532) (lf 16175145129) (lf 16175145129))) (node (node (lf 9740061023700435124228) (lf 3244363) (lf 9002902910864219226148) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 113260637388878) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1134999473396285480) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1062958376529264710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 3309941) (lf 108863597101106) (lf 11745222795)) (node (lf 1351139264859242508) (lf 7084324422609508073488) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 64327672045637) (lf 837769591886659638) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 93467615510536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100065692762246) (lf 95668450738200) (lf 8117513249515194957880) (lf 100065692762246)) (node (lf 16443023509) (lf 1080958476085461016) (lf 16443023509) (lf 16443023509)) (node (lf 1990887) (lf 860277697908342792) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 9002749775282748817420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3375405) (lf 7748542319452104507412) (lf 1089541)) (node (lf 1318945) (lf 95665565229102) (lf 1318945) (lf 1318945)) (node (lf 1564859) (lf 85767679016988) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 1062942977796333610) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 3277139) (lf 9003074047650059616292) (lf 5033287691)) (node (lf 57728185999397) (lf 138551552344148) (lf 57728185999397) (lf 57728185999397)) (node (lf 13624713357) (lf 7084369473998944649260) (lf 13624713357) (lf 13624713357)) (node (lf 7986913395) (lf 1098993770618060882) (lf 7986913395) (lf 7986913395))) (node (node (lf 720655664502898824) (lf 3473789) (lf 108864805060676) (lf 720655664502898824)) (node (lf 11142112669538808283150) (lf 864770299064221712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733439179) (lf 102262635135034) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 828737103596027912) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 878294296783290396) (lf 9003056050843736145988) (lf 3959644179)) (node (lf 101717107859607) (lf 1080963973643681816) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 1062954524547579912) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 120955675049996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 747687703466000420) (lf 11074117765)) (node (lf 352291) (lf 102265520816186) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 14764703807) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3318163) (lf 8707691956389057855526) (lf 15944059559947)) (node (lf 1044936279962468516) (lf 702640708586242064) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 1080958476085805100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 107215269134371) (lf 127556905664586) (lf 12013707411)) (node (lf 63225878437907) (lf 9298140877041540218896) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492372788973043740) (lf 981890279936835648) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599021) (lf 8560199052099731406856) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944730714125) (lf 107212853395484) (lf 9003056064037875679324) (lf 15944730714125)) (node (lf 66524279136281) (lf 1135020364117164056) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 909804096918732812) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 9002902897670079692812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 129753378816036) (lf 10134560903)) (node (lf 11611185285) (lf 107215269314624) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 837761897721184296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 990896933730746424) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988677) (lf 3178861) (lf 134151828045866) (lf 11610988677)) (node (lf 96218878664843) (lf 702640712478588944) (lf 96218878664843) (lf 96218878664843)) (node (lf 47834460741651) (lf 8855301942174068244526) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147479) (lf 6789140484234552836104) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187346) (lf 89619862028304) (lf 134155988795496) (lf 10182981046451145187346)) (node (lf 12416606373) (lf 837761893560287256) (lf 12416606373) (lf 12416606373)) (node (lf 2105505) (lf 8053768276) (lf 2105505) (lf 2105505)) (node (lf 1007711) (lf 7231790286609372577804) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 92369916182568) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957843482) (lf 7600815248872875294748) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 91269397528596) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 828743700665794580) (lf 1335429)) (node (lf 778255) (lf 819750800632234030) (lf 778255) (lf 778255)) (node (lf 16980123821) (lf 8855220867485170778140) (lf 16980123821) (lf 16980123821)) (node (lf 7315742795) (lf 12819152934) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731907719) (lf 3457359) (lf 990882084149657636) (lf 9731907719)) (node (lf 8486322024707362447522) (lf 10939449428) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 981877085797302312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084153425) (lf 990902975072010314) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892968591) (lf 3408249) (lf 127555295051826) (lf 13892968591)) (node (lf 11611234445) (lf 7084333429808762830864) (lf 11611234445) (lf 11611234445)) (node (lf 12544308438262509879364) (lf 8855301946572114755638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615731) (lf 108860778528776) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338296188949) (lf 105564055535640) (lf 9003074058645175894072) (lf 31338296188949)) (node (lf 31339772796951) (lf 864786790262095896) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925315) (lf 9127583752) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 93467883945996) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 1098959680724140052) (lf 4630585349)) (node (lf 2214797329) (lf 864791194952532022) (lf 2214797329) (lf 2214797329)) (node (lf 1441187619047669792) (lf 981870486714236956) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1941613) (lf 13153894463) (lf 1941613) (lf 1941613))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 8707628905994274553894) (lf 80396297311661228071944203)) (node (lf 10920940896786378440712) (lf 138549404860502) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906611397) (lf 7600923344060025405484) (lf 15906611397) (lf 15906611397)) (node (lf 7986896947) (lf 1062970465587028060) (lf 7986896947) (lf 7986896947))) (node (node (lf 87970662154376) (lf 3383707) (lf 120959433146436) (lf 87970662154376)) (node (lf 91277957943849737030778894) (lf 9298023783451228373008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1126020867820241098) (lf 927847082126590016) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9298289549712696230074) (lf 8707691939896383438856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85232590957988797898440714) (lf 819744752848519196) (lf 8707854103567829532742) (lf 85232590957988797898440714)) (node (lf 135801968320663) (lf 102260219002904) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906709733) (lf 738667311078342668) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 7748434228663000907788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 7231889378995314442276) (lf 13221798021)) (node (lf 1400995) (lf 981886984287633466) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 7600842277067709333544) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 15570821224) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957888517) (lf 3260771) (lf 1044926379995037734) (lf 24740957888517)) (node (lf 1044936279962452104) (lf 837748699420622864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130855776895174) (lf 1080958476622889004) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727329415253) (lf 6051198663690790535176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013756563) (lf 138549404860483) (lf 14764703824) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 774704900767711256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353243) (lf 113255469711438) (lf 16980353243) (lf 16980353243)) (node (lf 17249050861) (lf 8117513223126915891208) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237020685) (lf 1080971123422527516) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279021593) (lf 8053751832) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986798663) (lf 990868890211549196) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1098955282677628940) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 828752496758816804) (lf 13355835527)) (node (lf 30239724216359) (lf 1080971125838446656) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 8043645199630836695080) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 909834889686761540) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3211631) (lf 7231952432688632627242) (lf 1140973579)) (node (lf 8633913991695816810658) (lf 9297861653864642740240) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361344659) (lf 927837188803641390) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 738665111048454152) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 882806687403638840) (lf 10537312403)) (node (lf 2007219) (lf 92364748423192) (lf 2007219) (lf 2007219)) (node (lf 942181) (lf 1135026961187029076) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312397) (lf 92369916461096) (lf 10537312397) (lf 10537312397)) (node (lf 12550758555) (lf 756690507358601244) (lf 12550758555) (lf 12550758555)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 93468420816916) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 108861583835156) (lf 90117)) (node (lf 270363) (lf 878307491996762156) (lf 270363) (lf 270363)) (node (lf 16980123835) (lf 774704903452196892) (lf 16980123835) (lf 16980123835)) (node (lf 13282196226605860044840) (lf 1098983322371915796) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1122313) (lf 3162439) (lf 7748515306650433257508) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630345) (lf 927833887987056680) (lf 1630345) (lf 1630345)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239495) (lf 3457393) (lf 990885382684540970) (lf 3154239495)) (node (lf 24741897609229) (lf 756683907872915472) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 1135002771931168814) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393785) (lf 91268592222216) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910023) (lf 89620666875928) (lf 9002893914660080746552) (lf 1677910023)) (node (lf 1515669) (lf 783720896249823256) (lf 1515669) (lf 1515669)) (node (lf 106994141370981130044981282) (lf 1135026961187029078) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 6789140486433576091660) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3309863) (lf 7748515297854340235284) (lf 1597575)) (node (lf 1564833) (lf 95663149309998) (lf 1564833) (lf 1564833)) (node (lf 16979959965) (lf 864776895999770652) (lf 16979959965) (lf 16979959965)) (node (lf 7181262891) (lf 891817740988891178) (lf 7181262891) (lf 7181262891))) (node (node (lf 756683911430455428) (lf 3244369) (lf 8560235096289913225252) (lf 756683911430455428)) (node (lf 31338833174565) (lf 131952334995540) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 7084333445201925619756) (lf 15772377291) (lf 15772377291)) (node (lf 141303419347177) (lf 115461539381328) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361882121) (lf 3539321) (lf 111063023042616) (lf 44531361882121)) (node (lf 130303739076749) (lf 7084369458605781860368) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248573974) (lf 1080963974181027894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 127552476479496) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330428896601853558792) (lf 13086933016) (lf 9002920942854914785348) (lf 10330428896601853558792)) (node (lf 65424633258007) (lf 95665565057048) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876069) (lf 891787499385962504) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 9002776796880513089548) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 9003001981259928535060) (lf 4630683653)) (node (lf 1319069) (lf 1080963977066709046) (lf 1319069) (lf 1319069)) (node (lf 17248559289) (lf 6715389554328785485864) (lf 17248559289) (lf 17248559289)) (node (lf 68727060930605) (lf 13557555274) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3539287) (lf 111061815083046) (lf 11476787339)) (node (lf 128105521160359) (lf 1135026963804553306) (lf 128105521160359) (lf 128105521160359)) (node (lf 120959836651660) (lf 8043708252224643252268) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 3539327) (lf 115462009143366) (lf 5570207763)) (node (lf 855780147877691534) (lf 1080943082922999824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 1080969471202066496) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8707745983091911983112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 9003002010946742485066) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 981890277923356696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 860285394758287372) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 8707691942095406694412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 107763145932836) (lf 2617319431)) (node (lf 10773096719422698307588) (lf 1135014320964337722) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953940565910645915652) (lf 783718702192640040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 16375513183) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3539303) (lf 108863060230186) (lf 9731940491)) (node (lf 32438613270539) (lf 79172890460176) (lf 32438613270539) (lf 32438613270539)) (node (lf 62127843434513) (lf 837765193840148526) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272316500) (lf 7453151213295266594824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496403) (lf 774708755769425936) (lf 127557442535506) (lf 15944596496403)) (node (lf 16308986035) (lf 85767544340504) (lf 16308986035) (lf 16308986035)) (node (lf 16980353181) (lf 981897974504931406) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 9003001974662858768392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164980977407000588) (lf 774711505823563816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526441) (lf 131949449314328) (lf 12953526441) (lf 12953526441)) (node (lf 16577798375) (lf 747678908379611156) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 90169885884436) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 120956211920916) (lf 90119)) (node (lf 221207) (lf 94568939438124) (lf 221207) (lf 221207)) (node (lf 12550774941) (lf 774704905868115996) (lf 12550774941) (lf 12550774941)) (node (lf 15638257833) (lf 891802892548751396) (lf 15638257833) (lf 15638257833))) (node (node (lf 22541666230281) (lf 3342663) (lf 9002893903664964468772) (lf 22541666230281)) (node (lf 96218610196615) (lf 113260637110350) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637979273) (lf 981877083783987240) (lf 15637979273) (lf 15637979273)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3178869) (lf 8707854088174666743850) (lf 9731956871)) (node (lf 1351104630041640972) (lf 756683910288834576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 64327135158341) (lf 1080959576134516782) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 7453232278088559411208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 92363473354776) (lf 9002920936257845018680) (lf 5838921751)) (node (lf 1351829) (lf 94563637493784) (lf 1351829) (lf 1351829)) (node (lf 1876163) (lf 860264503768612872) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 7748371178268217606156) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3162411) (lf 9002893894868871446548) (lf 1335443)) (node (lf 1237135) (lf 1080959575597277230) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 927827290783072284) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 990885382885965866) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3162451) (lf 9003001990056021557284) (lf 2885787659)) (node (lf 57728185999399) (lf 138546787287075) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 783720901215895596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 990907373118521426) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389081661512712200) (lf 3391869) (lf 127555697705016) (lf 10035389081661512712200)) (node (lf 25841409253391) (lf 837748701165731856) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694811) (lf 927843783457488954) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 138549404860440) (lf 8560280149878373056580) (lf 1946378251)) (node (lf 93696104730989123407757334) (lf 927841584031383576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258149) (lf 945830694914506760) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 6567788577942053109796) (lf 11074084997)) (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 774711500521963560) (lf 581699) (lf 581699)) (node (lf 13429788193594314407980) (lf 778320) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3539291) (lf 129753513033766) (lf 13624500363)) (node (lf 128104447385737) (lf 1135039060579942512) (lf 128104447385737) (lf 128104447385737)) (node (lf 129757137633420) (lf 1080958476085788716) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 92369916026920) (lf 134153707094086) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 79172890968080) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 1080969471202082880) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 8560181037701221892104) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 85767544659996) (lf 8560280157574954451026) (lf 14698373275)) (node (lf 66524816023607) (lf 113255335444504) (lf 66524816023607) (lf 66524816023607)) (node (lf 15369543845) (lf 891817738975625228) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 115459727441956) (lf 4764917767)) (node (lf 10773348923200854310916) (lf 107215269298240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 819747499211669544) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1062954527366152242) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 3260777) (lf 120957688315946) (lf 10537279629)) (node (lf 90068884478223274941366282) (lf 6420169578360718196752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470322704) (lf 864786791604420654) (lf 184725470322704) (lf 184725470322704)) (node (lf 16980549861) (lf 9002677715489687502856) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 129757136912476) (lf 46731190542357)) (node (lf 133603213598867) (lf 774711497837576216) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 1135020364117508174) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 81373255860236) (lf 1056863) (lf 1056863))) (node (node (lf 10537361549) (lf 878307491728326696) (lf 10537361549) (lf 10537361549)) (node (lf 67623924949035) (lf 6420223628153316507676) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 801722103908155412) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 8117306064141126238228) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 7231952420594004721684) (lf 1106053)) (node (lf 188431) (lf 107213927415852) (lf 188431) (lf 188431)) (node (lf 1581213) (lf 7600842270470639566876) (lf 1581213) (lf 1581213)) (node (lf 1080992019110461608) (lf 1044925280483532836) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740061028098481635332) (lf 3293515) (lf 7748542328248197529636) (lf 9740061028098481635332)) (node (lf 100617059360903) (lf 113262784872526) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 1080956277062549544) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186217) (lf 1062958370959122502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3342709) (lf 11946033202) (lf 13892706443)) (node (lf 11611234469) (lf 774698306382430224) (lf 11611234469) (lf 11611234469)) (node (lf 51132995510293) (lf 7600923349557583544374) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 97865662087176) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 107214597963800) (lf 9002956965054864048184) (lf 13745439023113)) (node (lf 1098979476094877844) (lf 94566053412888) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1892547) (lf 738665112055087112) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 6272640659568023879692) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3391789) (lf 9002920916466635718676) (lf 872488965)) (node (lf 2214830105) (lf 1135002774548742190) (lf 2214830105) (lf 2214830105)) (node (lf 1564855) (lf 1080949679992766492) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 12819251250) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3391829) (lf 93469628776486) (lf 2885902347)) (node (lf 57727112224777) (lf 119859854393430) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611403) (lf 819749695819005996) (lf 15906611403) (lf 15906611403)) (node (lf 8255348851) (lf 1044956072647655516) (lf 8255348851) (lf 8255348851))) (node (node (lf 79724123619464) (lf 3506557) (lf 111063828348996) (lf 79724123619464)) (node (lf 11142328850567594852390) (lf 8043645186436697161744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439131) (lf 1135009369000935482) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 7748461248061741924360) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644171) (lf 774708756574732316) (lf 9003074065242245660740) (lf 3959644171)) (node (lf 135802102669479) (lf 100063611633688) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 1062924286098661384) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 127552744914956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 417827) (lf 107214866645050) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 774711502937882664) (lf 1630403) (lf 1630403)) (node (lf 16175177963) (lf 14765514844) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740152582155) (lf 3514795) (lf 882796791798988838) (lf 24740152582155)) (node (lf 1044928033423917192) (lf 756683904919994384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 94566053756972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 630578719991365640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 105564055560256) (lf 129755928952906) (lf 14161191059)) (node (lf 11289668611578869858322) (lf 1080943083460100112) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810651) (lf 1080969471739166784) (lf 1810651) (lf 1810651)) (node (lf 141304224719085) (lf 945830694042075144) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237069845) (lf 981874339434151964) (lf 9003074085033454960744) (lf 51129237069845)) (node (lf 35737953443865) (lf 5772050456) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986815079) (lf 105012756348940) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 9002920912068589207564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 134151425392676) (lf 11208302727)) (node (lf 15369347237) (lf 981890282822516800) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 7600923341861002149928) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 1062954527768805432) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119757) (lf 3244397) (lf 6789203553321033809962) (lf 11611119757)) (node (lf 129204361732267) (lf 8043483056850111528976) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618214931) (lf 864786794020339758) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 7231862342004387381256) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 107212048072720) (lf 134156257230956) (lf 10182981044251920580612)) (node (lf 12416606357) (lf 864783491727163416) (lf 12416606357) (lf 12416606357)) (node (lf 17181671584) (lf 138546787303508) (lf 17181671584) (lf 17181671584)) (node (lf 974959) (lf 7748299120674179547148) (lf 974959) (lf 974959))) (node (node (lf 10805813397) (lf 981877088682983464) (lf 10805813397) (lf 10805813397)) (node (lf 12550824107) (lf 756690504942682140) (lf 12550824107) (lf 12550824107)) (node (lf 9076870068535266164902) (lf 909808494965243924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 7231871355800711905300) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 7748461254658811691028) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 864786796906020910) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980123805) (lf 783712105122873372) (lf 16980123805) (lf 16980123805)) (node (lf 7315742763) (lf 12819185706) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342520455) (lf 3490127) (lf 1044925280483409956) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 13086933076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 1080956277599633448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 1044946171204460618) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 129754318340146) (lf 7600842263877932630150)) (node (lf 15906218155) (lf 783705505637187600) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509879316) (lf 864791192066850870) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615723) (lf 111059801817096) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759285257) (lf 107215269134360) (lf 8707755023276515573828) (lf 31337759285257)) (node (lf 65424767508531) (lf 927837185984806936) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925283) (lf 860285394489851912) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 6567806579146423091212) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 4362346521) (lf 878307492667850806) (lf 4362346521) (lf 4362346521)) (node (lf 1441222253865320504) (lf 1134992876326535196) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727060930667) (lf 13154902084) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3408215) (lf 97867675353126) (lf 9597722763)) (node (lf 101716168335525) (lf 138551552344150) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832672909) (lf 864785692092792876) (lf 14832672909) (lf 14832672909)) (node (lf 8255332435) (lf 1098999268176199772) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 3408255) (lf 127556503011396) (lf 1204243)) (node (lf 96218744414351) (lf 927820693713305616) (lf 96218744414351) (lf 96218744414351)) (node (lf 990912328639266970) (lf 927847084408291392) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2072701) (lf 9002839845076273135624) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 9003002008747719229510) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 102262634922008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 860280996711710732) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3326265) (lf 765702101975515172) (lf 7231862348606289805445)) (node (lf 1466531) (lf 981891933633462330) (lf 1466531) (lf 1466531)) (node (lf 1459221260487139394) (lf 783718699776720936) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104396091621) (lf 15570108511) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 9002956955159259398182) (lf 9887580933094851559428)) (node (lf 1400875) (lf 864770297587499024) (lf 1400875) (lf 1400875)) (node (lf 113813011087502) (lf 9298239971626505338924) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727597867109) (lf 81372987424776) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 89619861536784) (lf 15570108496) (lf 14161240211)) (node (lf 12550856883) (lf 783712100156669976) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 981897974504915022) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 8560235080896750436360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10477894764999764770828) (lf 89620667629596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11511308765289750265880) (lf 138546787287064) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7986798631) (lf 1044912086343999500) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 8117513225325939146764) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 7748461263454904713252) (lf 11208417415)) (node (lf 56628003282983) (lf 105561169854499) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630405) (lf 8855301938875533361192) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 909834883244310596) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3285391) (lf 8707691958588081111082) (lf 3154255887)) (node (lf 8633859947400709554314) (lf 6420223621556246741008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133055538421954) (lf 95663283666990) (lf 133055538421954) (lf 133055538421954)) (node (lf 16577880247) (lf 7748371176069194350600) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 89619862323216) (lf 7748515317645549535288) (lf 10537312389)) (node (lf 12013838485) (lf 981877083783626776) (lf 12013838485) (lf 12013838485)) (node (lf 827427) (lf 131949449314388) (lf 827427) (lf 827427)) (node (lf 2105595) (lf 6125057699778824273932) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856939) (lf 6420241642551826022428) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642281) (lf 1044940126843371540) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 8707628896098669903892) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 111060607123476) (lf 155653)) (node (lf 270359) (lf 927836092177694764) (lf 270359) (lf 270359)) (node (lf 1532077) (lf 774704903586414620) (lf 1532077) (lf 1532077)) (node (lf 13282196226605860028456) (lf 11006369828) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13745036271623) (lf 3211591) (lf 8117450188125295378468) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 8855364989270316662824) (lf 15637995657) (lf 15637995657)) (node (lf 16040911023) (lf 909835989198389318) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 3482023) (lf 1062942977796210730) (lf 5301723143)) (node (lf 59926403964965) (lf 756683908007133200) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 1080959575597432878) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 6789149491433807593480) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 107212852920344) (lf 8117459206319666413624) (lf 3691192343)) (node (lf 2007225) (lf 819749693805658136) (lf 2007225) (lf 2007225)) (node (lf 1892581) (lf 1135039055815114838) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3326247) (lf 8117450179329202356244) (lf 1204363)) (node (lf 1269911) (lf 107214061338670) (lf 1269911) (lf 1269911)) (node (lf 1135012671697289372) (lf 8855301932278463594524) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16040960235) (lf 909820589593149482) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3260753) (lf 9002956954059747770404) (lf 1138699)) (node (lf 22542605918217) (lf 131948912214083) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504331) (lf 783720898799976492) (lf 14698504331) (lf 14698504331)) (node (lf 1153054011731837160) (lf 120959097602128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 12348686392) (lf 10035172900632860393480)) (node (lf 15906218125) (lf 819734302656217104) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 1135007169977974838) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 129751499767816) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 119857706909720) (lf 1098986069003206724) (lf 10330428900450345598984)) (node (lf 65424633159703) (lf 1135002771930857496) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315726437) (lf 909832137216704520) (lf 7315726437) (lf 7315726437)) (node (lf 2105537) (lf 97865930522636) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 9003056024455457079316) (lf 4630814725)) (node (lf 12953329809) (lf 107214598504502) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231119008) (lf 6862963506918730334248) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788193594314408036) (lf 13556768842) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3359067) (lf 11140726822) (lf 13624270987)) (node (lf 128104447402121) (lf 1135026965952036954) (lf 128104447402121) (lf 128104447402121)) (node (lf 129755929673868) (lf 927836089292013612) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662547) (lf 6051162634893771505672) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 89619861889040) (lf 120959567364166) (lf 3422740499)) (node (lf 1071961176664260774) (lf 79172890951696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 105561170018368) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 9002893888271801679880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 990907372917112912) (lf 14698111123)) (node (lf 1515577) (lf 1080969471201902616) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 860288693293219852) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 9002839847275296391180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 108862657576996) (lf 4764803079)) (node (lf 10773348923201055662114) (lf 927847087293972544) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1876165) (lf 9297942731852075089960) (lf 1876165) (lf 1876165)) (node (lf 15906676909) (lf 860288695843356722) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246859) (lf 3178857) (lf 111062083518506) (lf 10537246859)) (node (lf 58827831877675) (lf 1134986279256260624) (lf 58827831877675) (lf 58827831877675)) (node (lf 184725470322766) (lf 837765196256067630) (lf 184725470322766) (lf 184725470322766)) (node (lf 13724936101522781798484) (lf 666607517010395144) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46730922074131) (lf 878296495001272336) (lf 129756465823826) (lf 46730922074131)) (node (lf 102816619585683) (lf 1080949679992307736) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353181) (lf 1080977167783477326) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 6051198665889813790732) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875768844) (lf 819747502097350696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105565532897448) (lf 1135039055815114776) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638257863) (lf 12819005460) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 7231862348601457147924) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 127553281785876) (lf 155655)) (node (lf 221199) (lf 981879287706239020) (lf 221199) (lf 221199)) (node (lf 16980074669) (lf 9297933718055750565916) (lf 16980074669) (lf 16980074669)) (node (lf 16175145189) (lf 909817291058266148) (lf 16175145189) (lf 16175145189))) (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 8560181053094384680996) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 981897979403911246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1908873) (lf 1080956277062533160) (lf 1908873) (lf 1908873)) (node (lf 62129856946281) (lf 990900776048754758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3195253) (lf 101167015591986) (lf 11745239183)) (node (lf 1351139264859291684) (lf 9297915697060171284496) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 46734814781461) (lf 9298239972726016966702) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 747672310303211528) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 94568939094040) (lf 990893079265935416) (lf 12282159251)) (node (lf 2007205) (lf 94563771711512) (lf 2007205) (lf 2007205)) (node (lf 1876131) (lf 630578720997998600) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049406) (lf 8117306059743079727116) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7748524305053594992660) (lf 1597587)) (node (lf 1564815) (lf 95665565057059) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 927827290917290012) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 1044928579018416170) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3195219) (lf 8707908128071660404772) (lf 5033271307)) (node (lf 57727112241161) (lf 138549404860500) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722117) (lf 9297942734051098345516) (lf 14832722117) (lf 14832722117)) (node (lf 140753663525096) (lf 1044950569250971730) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724190736521) (lf 3416479) (lf 129754720993336) (lf 79724190736521)) (node (lf 61026049810471) (lf 837748703581650960) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 927843785873408058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 7305739390291907379208) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 138551552344088) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 101717107957927) (lf 100061195714584) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 990866690986729480) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 111060070252556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 303139) (lf 927843788759089210) (lf 303139) (lf 303139)) (node (lf 614467) (lf 774711500656181288) (lf 614467) (lf 614467)) (node (lf 13429788191944845590572) (lf 14094426194) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3277149) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 138549404860536) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 94566053740588) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 7231754255613330292744) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 94568939282476) (lf 13556645962) (lf 10134659219)) (node (lf 32439284424723) (lf 1134986279256768528) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567320846287716436) (lf 105561170034752) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245789) (lf 7748542312855034740744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 107212853379100) (lf 9003002015344788996178) (lf 8043618171440365453450)) (node (lf 31339772715033) (lf 113255469662232) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003074085041038983332) (lf 891789698409218060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 8707745985290935238668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 120957285662756) (lf 4765048839)) (node (lf 11611218085) (lf 105558888153123) (lf 11611218085) (lf 11611218085)) (node (lf 12027736550504854511682) (lf 9297978760649094119464) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 1062947375842844722) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 3309929) (lf 127554758180906) (lf 11611021453)) (node (lf 90068884532266470469812234) (lf 7084252365015470014480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 864786791738638382) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 6125057697579801018376) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46730922074117) (lf 878307490117713936) (lf 134155183489116) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 783718697226534936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2105565) (lf 119852807929940) (lf 2105565) (lf 2105565)) (node (lf 1007735) (lf 6567707499954620760076) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 92364614205475) (lf 121506572230797) (lf 121506572230797)) (node (lf 67623924883483) (lf 6715371533333206204444) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 8560027921910960783380) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 7305739396888977145876) (lf 1138821)) (node (lf 778263) (lf 1135001675037114412) (lf 778263) (lf 778263)) (node (lf 2072769) (lf 783712102706954268) (lf 2072769) (lf 2072769)) (node (lf 1925227) (lf 1062939679261450276) (lf 1925227) (lf 1925227))) (node (node (lf 9740061028098951421958) (lf 3342667) (lf 8560199067492894195748) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 1135020366734786638) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 92367030501416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722695761) (lf 111063492853834) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 3252619) (lf 115460666966066) (lf 11745222791)) (node (lf 95119232770189) (lf 8043555114444149587984) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 864791189650931766) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 101164197019656) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301641) (lf 102265520603160) (lf 9003002001051137835064) (lf 31337759301641)) (node (lf 1499191) (lf 1135001672419213336) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 860280996443275272) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 91268860657676) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 945837291111841812) (lf 1409359877)) (node (lf 2214830097) (lf 1135014320159031342) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 85769960718364) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 12348547128) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 3424597) (lf 6567806593440074252326) (lf 5033385995)) (node (lf 57728185999369) (lf 131952334995542) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832722061) (lf 819749695953223724) (lf 14832722061) (lf 14832722061)) (node (lf 7852679251) (lf 1044956066809110620) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 3539325) (lf 13153992772) (lf 87970662170764)) (node (lf 11142328850567594852366) (lf 8855301925681393827856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 1080966173204283450) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 8117396129536604045320) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127819) (lf 783715955829489692) (lf 8117513257211776352326) (lf 6107127819)) (node (lf 100617327796375) (lf 1135007169977434136) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 1098983321566609416) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 129751768203276) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 93469494558756) (lf 11074183301)) (node (lf 1351843) (lf 102265520832570) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 132507057873069) (lf 14764728412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15944059559941) (lf 3162467) (lf 7748515307749944885286) (lf 15944059559941)) (node (lf 8560118005452542083208) (lf 774698303697911824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644899552838074382) (lf 8855419034664868462636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 8559919828922833928200) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 10939449411) (lf 134153975529546) (lf 12013723795)) (node (lf 11289920815357227327522) (lf 1134986279257047056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16980353243) (lf 9298239982621621616704) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 990866690986868744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 981891931620196380) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023593) (lf 119852807913496) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274567) (lf 76972189941772) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 990868890010124300) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 6789203550022498926628) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 981891934036115520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 864783493069537320) (lf 15503843527) (lf 15503843527)) (node (lf 110620845065368920025317422) (lf 891820491177246788) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 3309933) (lf 801734197529428010) (lf 6346382602072256233604)) (node (lf 129205167022219) (lf 8855139796094808195088) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 9298023799943902789678) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896983) (lf 7305649318299359805448) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981046450943836164) (lf 89619862044688) (lf 7231952437086679138354) (lf 10182981046450943836164)) (node (lf 1466533) (lf 927833887449874456) (lf 1466533) (lf 1466533)) (node (lf 843877) (lf 1080983764853276756) (lf 843877) (lf 843877)) (node (lf 974943) (lf 8117234002149041668108) (lf 974943) (lf 974943))) (node (node (lf 10805813389) (lf 1080956280485314600) (lf 10805813389) (lf 10805813389)) (node (lf 12550824091) (lf 756690505076899868) (lf 12550824091) (lf 12550824091)) (node (lf 1908841) (lf 105013293219860) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 7748380189865518874644) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 8117396136133673811988) (lf 1138823)) (node (lf 1319067) (lf 878307492130979886) (lf 1319067) (lf 1319067)) (node (lf 1417373) (lf 7084369465202851627036) (lf 1417373) (lf 1417373)) (node (lf 7449960523) (lf 11409285162) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3539279) (lf 1062939679261327396) (lf 9731907717)) (node (lf 8486322021408760414342) (lf 119857706909780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 9298239969427482083368) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242064) (lf 1062960575552520266) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 3449251) (lf 134152364916786) (lf 1187857)) (node (lf 130303739125901) (lf 8855220860888101011472) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509764628) (lf 927841586850152502) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615707) (lf 9127460872) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 113260637044760) (lf 9002902928456405270596) (lf 84626873552489231146975240)) (node (lf 31339772698647) (lf 95663149137944) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990851) (lf 882810539452432392) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 7231889365801174908940) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 8560235087493820203028) (lf 2483134469)) (node (lf 4362346513) (lf 927841589735833654) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705568800) (lf 1080949680529866780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129722712109) (lf 13154115652) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10403029131) (lf 3424599) (lf 101166210285606) (lf 10403029131)) (node (lf 92919941079177) (lf 1080983768276009050) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906414733) (lf 8855301941074556616748) (lf 15906414733) (lf 15906414733)) (node (lf 8255332403) (lf 1062977068226936936) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 3441023) (lf 129755526299716) (lf 1543675923)) (node (lf 131403384971431) (lf 927820696129224720) (lf 131403384971431) (lf 131403384971431)) (node (lf 1126020867820241050) (lf 9298086860234290741312) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732084845) (lf 882780299124572168) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 990902974870585418) (lf 10537361547)) (node (lf 9076653869361651925158) (lf 927847081589604376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 765688908842614796) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 7748461250260765179916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8560054952304818077732) (lf 1105927)) (node (lf 1351717) (lf 1080966176089964602) (lf 1351717) (lf 1351717)) (node (lf 1459212463387459588) (lf 783718699910938664) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175177957) (lf 15839256684) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652990688889487364) (lf 3342691) (lf 97867943788586) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 927820693310210064) (lf 32438747504683) (lf 32438747504683)) (node (lf 130855776895118) (lf 1135001672419835948) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727597867093) (lf 6789068426640514777096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 15838576720) (lf 14161436819)) (node (lf 12282388627) (lf 819740897712504856) (lf 12282388627) (lf 12282388627)) (node (lf 139103053766813) (lf 1080977167783460942) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 9002956938666584981512) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127537679366701088780) (lf 107212853674012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11511308769138242289688) (lf 119852807929880) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 9002956940865608237068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 8117396144929766834212) (lf 13355901063)) (node (lf 30239321546759) (lf 105564055994432) (lf 30239321546759) (lf 30239321546759)) (node (lf 15637995717) (lf 864783495485456424) (lf 15637995717) (lf 15637995717)) (node (lf 16175194287) (lf 107764957970500) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3375473) (lf 9002839863767970807850) (lf 5301739535)) (node (lf 8633913990596238000266) (lf 6715371526736136437776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119860928987282) (lf 981880382318870574) (lf 119860928987282) (lf 119860928987282)) (node (lf 16577781943) (lf 8117306057544056471560) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 107212048367632) (lf 8117450199120411656248) (lf 85771907383428)) (node (lf 16443138213) (lf 1080956277062172696) (lf 16443138213) (lf 16443138213)) (node (lf 876647) (lf 1135039055815114836) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 6272631652368769122316) (lf 2105591) (lf 2105591))) (node (node (lf 14832345237) (lf 819749701120606252) (lf 14832345237) (lf 14832345237)) (node (lf 9224227823600260169882) (lf 6715389547731715719196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 1044916484390510612) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 97866467393556) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 9932767252) (lf 286725)) (node (lf 270351) (lf 94568939421740) (lf 270351) (lf 270351)) (node (lf 1532061) (lf 8043555121041219354652) (lf 1532061) (lf 1532061)) (node (lf 16175145191) (lf 12819136548) (lf 16175145191) (lf 16175145191))) (node (node (lf 22541129293831) (lf 3227975) (lf 8560172045895129923620) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 113260637093966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1908933) (lf 927833890268758056) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3506545) (lf 1098971775352045610) (lf 5301985295)) (node (lf 59926403964941) (lf 8043537100045640073232) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 1135002771931185198) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 7231871349203642138632) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 92361661374488) (lf 9002902921859335503928) (lf 5838675991)) (node (lf 16443187365) (lf 864785690750451736) (lf 16443187365) (lf 16443187365)) (node (lf 1925349) (lf 1135039055815180400) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 7305649320498383061004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3424553) (lf 8560172037099036901396) (lf 1335435)) (node (lf 1269903) (lf 95668451065902) (lf 1269903) (lf 1269903)) (node (lf 532543) (lf 864776898415689756) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 105014769614890) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3293521) (lf 8560280132286187012132) (lf 1006739467)) (node (lf 57727112241189) (lf 131954482479188) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 783720898934194220) (lf 15772246155) (lf 15772246155)) (node (lf 132507124990184) (lf 129755190755408) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389081661512728588) (lf 3219847) (lf 115461069619256) (lf 10035389081661512728588)) (node (lf 1062944631225090188) (lf 819734305072136208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398278219) (lf 864793388674187322) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 134149546344456) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 119859854393368) (lf 8117513256112264724548) (lf 10330428900450345582600)) (node (lf 93696104730989123407855654) (lf 837769590141796376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 909801897895477256) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 101164465455116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 6272640672762163413028) (lf 9463472261)) (node (lf 1319057) (lf 1135007172595253302) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 7084324435803647606824) (lf 1597507) (lf 1597507)) (node (lf 110016824881924623630630956) (lf 655423) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3391835) (lf 120957419880486) (lf 11476885643)) (node (lf 101716168319113) (lf 131954482544752) (lf 101716168319113) (lf 101716168319113)) (node (lf 129757137682572) (lf 94563772039212) (lf 129757137682572) (lf 129757137682572)) (node (lf 16443662515) (lf 76974940848136) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 10939293720) (lf 127556637229126) (lf 5570256915)) (node (lf 1071961176664260750) (lf 1134986279256752144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 1135012667535818816) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 7453376393276635529224) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550627467) (lf 85767544397852) (lf 1098993765584617552) (lf 12550627467)) (node (lf 35737953558569) (lf 105561169854488) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443547845) (lf 882810539720867852) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 111061680865316) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613957) (lf 7084369471799921393704) (lf 1613957) (lf 1613957)) (node (lf 16980484269) (lf 105015306485810) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 3211625) (lf 11409162282) (lf 11610988683)) (node (lf 32438747488267) (lf 6198808649475800924176) (lf 32438747488267) (lf 32438747488267)) (node (lf 184723389923344) (lf 9297996778346138517550) (lf 184723389923344) (lf 184723389923344)) (node (lf 13724936103172250566740) (lf 7748299118475156291592) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190509587) (lf 819744752043212816) (lf 134154512400466) (lf 46731190509587)) (node (lf 133603213631667) (lf 85769960259608) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 113257751429198) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 6124985642184786214924) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 837761900606865448) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 138546787581976) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 9932890132) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 738671708118220820) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 129752305074196) (lf 155659)) (node (lf 516123) (lf 1080958479508570156) (lf 516123) (lf 516123)) (node (lf 16980074653) (lf 6862972507520915324956) (lf 16980074653) (lf 16980074653)) (node (lf 15638241449) (lf 945846088077295652) (lf 15638241449) (lf 15638241449))) (node (node (lf 9739988966106397196292) (lf 3195211) (lf 8707755005684329529380) (lf 9739988966106397196292)) (node (lf 100616656707719) (lf 1080977171206242382) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556637982856) (lf 92367030485032) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946257) (lf 1044943972181205062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892722831) (lf 3277173) (lf 107764085456946) (lf 13892722831)) (node (lf 1351139264859291660) (lf 6420241635954756255760) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327135158293) (lf 1135002771931463726) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 8560036922513145774088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 107213926793240) (lf 1098979471933440056) (lf 12282159239)) (node (lf 2007189) (lf 981879282806915096) (lf 2007189) (lf 2007189)) (node (lf 1925351) (lf 666607518017028104) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 8707601870102859120652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 855771900466610318) (lf 95668451344430) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1581247) (lf 927827293198991388) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 1062954526829281322) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3227987) (lf 9003056033251550101540) (lf 2885804043)) (node (lf 31338833158153) (lf 138546787287107) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463941) (lf 6863008545114027376684) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 3441021) (lf 134152767569976) (lf 88520417976457)) (node (lf 61026049777679) (lf 864770298930003984) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357895706) (lf 1080966172667183162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 7453313342881852227592) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 756694358065217564) (lf 8707908145663846449220) (lf 6107144219)) (node (lf 135802102669491) (lf 981884780365135896) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 990866691188293640) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 9395896332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8043555127638289121320) (lf 680003) (lf 680003)) (node (lf 13429788193594314358828) (lf 14093639762) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3293533) (lf 8560118003799113007142) (lf 1155085)) (node (lf 828755251310133384) (lf 138551552344184) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523139655) (lf 1135001672419541036) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 7305541231908302716936) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 102265520676922) (lf 120959835799626) (lf 10403094675)) (node (lf 63225878470707) (lf 981863891657768976) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567303803656110108) (lf 1135012667535835200) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599029) (lf 8117477194329896861704) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 89620667351068) (lf 8707908158857985982556) (lf 1286173)) (node (lf 66524279136297) (lf 113257751363608) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 909832137485139980) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 9002893890470824935436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 127554355527716) (lf 9597689991)) (node (lf 11342749829) (lf 105564055715904) (lf 11342749829) (lf 11342749829)) (node (lf 12027664488512300269574) (lf 8855274917277769089064) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 101161445752888) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3342697) (lf 129753781469226) (lf 10537246853)) (node (lf 102816082665643) (lf 702640712344371216) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 8043645202929371578414) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 90169080578056) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 129757942218856) (lf 10182728842672787832836)) (node (lf 1515699) (lf 819747494782369816) (lf 1515699) (lf 1515699)) (node (lf 1810593) (lf 131948912230484) (lf 1810593) (lf 1810593)) (node (lf 1007727) (lf 6789068428839538032652) (lf 1007727) (lf 1007727))) (node (node (lf 14832345243) (lf 92364614426664) (lf 14832345243) (lf 14832345243)) (node (lf 11585104751532957909018) (lf 7084306414808068325404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781927) (lf 828743701672427540) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 9002749779680795328532) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 7453313349478921994260) (lf 1204357)) (node (lf 516111) (lf 1135014320024813612) (lf 516111) (lf 516111)) (node (lf 12953428125) (lf 783712102841171996) (lf 12953428125) (lf 12953428125)) (node (lf 7449976939) (lf 765703202493775910) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740061028098951421956) (lf 3359055) (lf 9002920925262728740900) (lf 9740061028098951421956)) (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 1134999473396301864) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186193) (lf 945866978798223434) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892706439) (lf 3375481) (lf 120958225186866) (lf 13892706439)) (node (lf 130303739125925) (lf 774698308798349328) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 8043645207327418089526) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 107761266884616) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 107214866432024) (lf 8707908139066776682552) (lf 18143619751945)) (node (lf 31339772796967) (lf 837765192095219736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 12818907144) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 6789149493632830849036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 990873288056635412) (lf 2483101701)) (node (lf 4362346525) (lf 837769597188259894) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 1134992876326518812) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 12819300408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3539285) (lf 6789167522324991524902) (lf 5033517067)) (node (lf 10920940896786378440740) (lf 13087211606) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906463885) (lf 819749698234925100) (lf 15906463885) (lf 15906463885)) (node (lf 7852679219) (lf 1062970471157170268) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 3359103) (lf 115461874925636) (lf 87970662170760)) (node (lf 11142328850567594819598) (lf 864770301345923088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 927847081992372288) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8560117987306438590472) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 9002956972751445442630) (lf 6107389979)) (node (lf 135801968418983) (lf 864793387331960856) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 666609717040283660) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 134149814779916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 1368227) (lf 107214866661434) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7084333443002902364200) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 15570108479) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 3195235) (lf 9002893904764476096550) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 819734300642705424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 981879284820557868) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 9002641686692668473352) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 119857706909763) (lf 14093533264) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 756690501989793816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853149) (lf 1135012667536113728) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 1044909887320621064) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129505521685) (lf 1080953531236483100) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524816023577) (lf 131948912214040) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 1062926485121794060) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 7231952429390097743908) (lf 11208351879)) (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 864783493203755048) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 891820484734795844) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3342701) (lf 7748434245155675324458) (lf 1171471)) (node (lf 6862972516324592599178) (lf 702640714760290320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 927837186387722286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 7453223270889304653832) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187332) (lf 981874338628845584) (lf 8707809056576439468082) (lf 10182981046451145187332)) (node (lf 1466517) (lf 92364614205464) (lf 1466517) (lf 1466517)) (node (lf 876645) (lf 119854821228628) (lf 876645) (lf 876645)) (node (lf 909407) (lf 8559955859918876213260) (lf 909407) (lf 909407))) (node (node (lf 14832378013) (lf 1080956277062393896) (lf 14832378013) (lf 14832378013)) (node (lf 16845856947) (lf 8855193845887406506012) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642343) (lf 945860935041040404) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 9002758786880050085908) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9002839851673342902292) (lf 1204359)) (node (lf 1319063) (lf 95663149137955) (lf 1319063) (lf 1319063)) (node (lf 2072749) (lf 819740902141902876) (lf 2072749) (lf 2072749)) (node (lf 8255266891) (lf 801734198536060970) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342520453) (lf 3178833) (lf 1098968476817162276) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 119859854393428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772278987) (lf 1134999473396580392) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323209296) (lf 1062960569982378058) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361898509) (lf 3473785) (lf 107764488110136) (lf 44531361898509)) (node (lf 11611185293) (lf 783705508053106704) (lf 11611185293) (lf 11611185293)) (node (lf 65426780905495) (lf 1080963973643927606) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 115457848393736) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 13086916632) (lf 7748542345840383574084) (lf 10330320810210796666888)) (node (lf 30239992635415) (lf 981880382318559256) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990819) (lf 882780300131205128) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 765688907835981836) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 9002956945263654748180) (lf 4630618117)) (node (lf 10805813393) (lf 100066497560630) (lf 10805813393) (lf 10805813393)) (node (lf 1441222253865320480) (lf 1134992876326813724) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930661) (lf 13289119814) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3473751) (lf 107763280150566) (lf 11476770955)) (node (lf 128104447402149) (lf 119857707155546) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611341) (lf 864785694508711980) (lf 15906611341) (lf 15906611341)) (node (lf 7718199347) (lf 1062977062656868447) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3473791) (lf 134153572876356) (lf 1812111379)) (node (lf 131403384971407) (lf 79170609250320) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126020867820175514) (lf 105558888316992) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 70926889558125) (lf 7748515291257270468616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 864780749122306076) (lf 8117513259410799607882) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 105558753935384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241445) (lf 12818939916) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 8117396131735627300876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 97867541135396) (lf 1006706695)) (node (lf 24741763391493) (lf 102265521111098) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459221259480481796) (lf 8043564134837543878696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 15838576735) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997285959254020) (lf 3424615) (lf 101166478721066) (lf 9887652997285959254020)) (node (lf 25841543503883) (lf 79170474541072) (lf 25841543503883) (lf 25841543503883)) (node (lf 130855776862350) (lf 819750795330633774) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724936103172250681444) (lf 7231790284410349322248) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 16375513168) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 864776894657298456) (lf 16308953267) (lf 16308953267)) (node (lf 2072797) (lf 113257751412814) (lf 2072797) (lf 2072797)) (node (lf 16980549853) (lf 8560280116893024223240) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 1134996726765027356) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953526455) (lf 8053768216) (lf 12953526455) (lf 12953526455)) (node (lf 108203214782563847118569510) (lf 1098983321835044876) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424531) (lf 9003001976861882023948) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8560118002699601379364) (lf 13356032135)) (node (lf 56628540153895) (lf 105561169879104) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277897) (lf 9298023796645367906344) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 990899676537126980) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 3408241) (lf 8707746001783609655338) (lf 3154239499)) (node (lf 8633913991695749628042) (lf 7084306408210998558736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133055068520594) (lf 1080959575597416494) (lf 133055068520594) (lf 133055068520594)) (node (lf 135805928259766) (lf 8560027915313891016712) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 8560172056890246201400) (lf 1237015)) (node (lf 16443138197) (lf 92367030124568) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 138546787582036) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 90169349013516) (lf 2105583) (lf 2105583))) (node (node (lf 14832345229) (lf 837764099630121004) (lf 14832345229) (lf 14832345229)) (node (lf 1581243) (lf 6862963500321660567580) (lf 1581243) (lf 1581243)) (node (lf 13282160193960349040680) (lf 1062954525352886292) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473693) (lf 101165002326036) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p37553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc1de43c188660f021e1c433078513ee22b84fa87fb10c41fe429d84ae0a7214cc25705310a7e12b829e85fb096417e44fd88ae13f214bc257052d0eee21983ba877f10cc1df436d84b60db217fc25905fd11e622984788a03115c280530588a64c12974c5c525d14b2612c92c8a63f19f4355531d82820d5c94b8174a63704dc98cc07705351fbe48e87eea62f0b7482a4347852e0a742f58346900f201c10d531580861182989c17526234ad42304827923a209a42ac8551183234c4604851923a2142987c67d0d494c36371930b88c24c2643f89109fef05046354ff39fe63fda983c7e912214c1603f85f108f14c0e12d872d0e4e0db286ac115022200ba230c44908c13fd600d858b04e913fe22b84fe9fe73fcc7fa851721a93fce287850b1fe54c0621a810d24314bfe12a85e72512004c14e52fd835a077a97dc50f234d200e43a8802a5f306dc39284ef0a594b5e96b90831fca142484252f78cf219dc2d0491b923a246a5d4cba925ee2dcc1e58b6ea5ef0f5c1e88c6697530f641e783d517514bd62f38612a5e701cc02480a2a567172c95952f1827221da86dd043235a14348e650d78efa1e0c3b14c6b8892010c0b992b508c113fe36884fe976731ac5d94ff79fee436c28690d6a5df44fc808850d22cd13fe0ae84fea5db323c5ec808b16894bae22a86350b414ba6028832304e94b9e0258073014520be433882e98d74b9c1e983c918d54b9e63e83cd1a352ece5d98b7f078e2f1a972c1530a014b8e00d802301454b86024817d25bf007c05152dd80e60a7296dc5ef0bd61e321abc25306ad4b6622b815309fd4b5e96b8fe90a0a3faa96bc5130a1a4282931c79d24c54b5622b84fea5a71754032860101264b4647687c591a21f12967d14b22aa133c8af52cd9fa23f4c2678fd8a33b46748d184cf2349482612b85e7053120ee904883aa59703ec19b46b98bb61ae41d08583050a1eec46e52c98c6a032c17e4349886a0d22963c5a90c014b161a292c38d0a1a042d0445d88921172222c7a508894b0641587caa57f3c540918fa6a5771e4c3a251fd889a188c8fe92baa57b00fc23152bb84a202dc17644638b5e118a43fc8d110fd1fa646887e8a5730f6437152b788920764918925f256b22043f5c8670fd54ace02c8274a563090c3bd92af8ac215ca7b1cf630a2a14247ae4f639eb2143c7b152ad8b1e164439c51eb8be247aa955c5b90bce49da954c7a50ae54a9e337842d01f60cd2952c92b125a23fa951c10d02694a8633786430d394a7e3ca843ca53b11242d7845ea53702ac92352999056204294bc1390fc54a561239272908b02dc1754139924a2112099c139044204ca949c10f02614a4694885b50b6246ca948d0890b5a422a947d063054a42fa281c15d0a050ea621583a8a51b00e422f808f25171efc43c52898b7e09d2943c03908bd4a162298079023211e287ac25104a643d2941c3ad23d50da601791f106d20efa940c05104e949fe434927d927220ea93dc223045a04c293ccfe3054a3fc23fdc92d0ff549de39487270b4149d61229273821a04da938d069218a0a9478e427584aa09d214dc257053547ae12b91eaa4df10bc222526d841a049a935c1af0a5d483608c920ca4d3013c908802ea4cf1c940db83eea4cb10c439a92638cee1e32930c2490889490e2c192430c99497e28b814102e949762d58268a4b717740368472a4b30a9492bd1db24ab0244929c8130f7f249c3df52518cfa1aa2927c79d0ec549364798814a49722e449c87eca4930acc8ed52478066048c06e52458f5221da921c8f1124a2352920c7410a2a1b92919c24d007a48ca91fc695247b1864324523b8c360c1c324523988be193491bc87b11e72454479523583ea04bc07a47b38f66243c3725233861209aa446c88d124a21da133c03f04a20c0c2db8266a46316cc021851708c548be35186a10f1948b6287814302e948ae2da826aa45305d4913c8170fcf23ec3f35225911a24943e5522383b20382910c1870de2487e0d28713243b1fcc4698920a43719ec35452198cfa0d2290bc42b030a1bcc1d587130d5b213c49c89168c9f1cac29e464b817e03d22bbc64f0aee192a353c6a70efe1ab290ac6190c99484e2d086890d861e32412c57d0bfd001e0038005104948460a7814d045d483e422892512151ede2ea87b72405483634384dca41710d41a351ff8d0e1382004c009000647fa412c6b706ad1eee3dd8824911323444445209927223f2441c92511191ea63d48882a40f220c49288e49057249441547b7911218043db88eca40b2214447485b8f76216a458c7b31161480e00480012403175423848e78c021eb63d688e690931ecc42448858f5a22128ffc619092d211e4488915115d207e40f8927108d47f624b91fb912620b28fcc88d124a23c28fbc7930d3d47d6493881e868710d41a148938f6e224a40ec925103947ce2eb86008fb324143ec51f1831e063401751ef81f604a28f6c6a90b721aaa8f5c07f0539085e10b820d0e3e0fc43a391e990ba24e4494443f884e10fa8f3c0d7024947967cc830921dd478e7bf9071060e41528f0c3091f6d477e12b80230b260a7a8eec5110a0a464a8edc24d04cd476688d86952231475e03b807b045d47568ea91d7006600dc7b251d7a3aa3b6401e8ec2a3ab00d401d80411d89) (ReplayFast.packedGroup 6 0x4f120dec18303020d5c42487b0837706ec0de802ea7d3070c11753e78fb21fda9f2c8fd0d394f8e32693e18fa223da9efc79527394f7633984d08d971b2c3c653db8ce60cd29ecc60127af1eb44094893912620129eac7a7102209aa9e9c795087d4f4607d8126a79f06b438f83f0a79b1e842b953cb8c560be29e4c7a1255d4f1e3ca93c2a78b1e8c35553c3887e4f063a393bf91c621aa9dec2dd07e1158e3cf8562a777158412192a8a77305ac7ba53b7892213429dac79f0abe4cea9d9c34306921a0417e53618abe1e7c9b053b1a0d24ebe2db93ad808a4eae22d82692753206c44053a781f60b7409392a724fa1f4a9d2c43d266e06929d1d1f10781150639b8540a743028493a539f8cc21a9a9a2c66d26894e7621f9353024d0dae398836aa737042c09b436b83860dac1fe53998cde4d64484869ca72f1ff43f781a0a72b1fec40353938cc24e4630886a6a71f12ac262538d8e8e24d64018934a71702840995389821e04da7cfc3091f3d4e1e0db872507e14e161528124a70706dc297538180e60a6a9bfc67b021e486c09a84b709b94df618290b2a4db49b40f0537b8bce0a6a9bcd353087d4dde0c381a48ac7090c2b18572a6eb157c2b95373838214fa9b8c66d09a14dbe1138130a6db06bc2a4871d0a5d4dae4338932a6d303f4336812905661a7a9b3c49d0a7d4d962d8830924664d8e926864ca6c309242b9535f8942033299ac71f23ce19bc16e88fd24fa217499a8334a6bb03ac09a42178e3e1d1c10b892924fa0cd2957c243255d4d6e0e587370a7d1fd60b581de833f067c3fa88caa6b308dc9abc79b087d4d560878134a6a71f6c4385351821a482a9a7c43f06224d3641b886ea69707648065349835e07829a3c10d26594d1607e84d0a68723e434f5341835a078299fd3090dcd4cf63b2843e921321cc484533b848e15ca99cc3d308714cde3f98870a66b08341f85333835e1c74998c4ef0a594cbe2a984faa65b19f4905532b8d0e482a994c673066d4c9e99381e0a50f04a4943869ea64f1f643ff5325916221f2991c8e10f614c8638e852ca61b4a943a352f9855a41ba222c42f08894b2e0758200a58b21fc402482f905e2022095c08b01ae04aa95bc479091d0906120926ea55701bc038822ea5431ed4402529f8b72184a94dc21b11b54a36093869d250f1f74484526b8cf6137a931c01d014549862d9930ca4bf16e497a525d81fa04a292cd0630b6641ca920c50b200148e63309250a46b19f41a2522b819e04ca911c7450b5a1d1a1b4c43306d1485e2249238868f095c1a346b9849e1ae2900c435258947f6224928ca3df00dc92c51e78f264a825d9c03b2445250e2d6924092830f4490b493f846a479a49ec56725f124ee3949262927302dc8fe4937885a4b2a496cba9176524ae12b92aa924f109c94f44638892118a492c449250d247602192b6908b188c4224915860e4a6a487c56724d524163d092609207112c90048fb808248aa469c24d24b9234602392349193010c92f435384a60d4a131c24d04c50cd6216833485db094417642eb84a20baa24dc44d093521d611e91ee88db112c2364473889611ca1d5c42b07550a1612782848507093c1414287849e0a1a19bc42d066d0cc62168330892f113424b43a788560e9a19cc42d06710cce216833284d309341344265849a0992135c24d04d50d66129835886ab094c1aa443d884e10f221dc427087510e6213843888bf112422f445b8892116a237c44b08dd11c6225847089eb113c27a452f8ace14ba268c56b09a11f8643a87e090e721d4439485790ea215a3fac8750fe91f7643a87dc8437234c10d414b91a6052a400c8d31001226e469889a90cf234c46447db91a61f6a3f9c8d30fe5004643380109037219c40d47d190ce1f423e3c8670f8d2136433884c8f6b23443da48cf91a2233a453c8d1114d1f3e46887ce91f324144814899920a2262420c905108120de482883691ab247446a47b9923a1ee245ac91d116922f648e88bc91c724b449548c7925a231a459c92d1165217e496885e906724b441948d79272235a3e4c9390f91231649c88c4917324e445c48979272225a42ec93910b9213e49c884e91c323ec48748cd91f6233242cc8fb10b106e648a81b8914724544514891922a22423e6c9150f9919d649386749143249c450480b924a202a3d3c9250f4d22ae49288aa8ef324fc3bc48df92861de246ec93b0ef1236e4a0877891b324f43bc48d7926e1de233ac8f90ce9177e47185de91ab237c2ef480f91c2177a2c1c8d90b05203646b8582901723542c1480991ba160a402c8db0b05086e406821a8fef202c10d47e1901e086a3efc80904351f26402821a83731fdc0dc414b8fc2052a3dcc7df029502e63e480b880231ee400847b58f6a00423d8c7b100211ebe3d780108f571eac00847a78f4e00421f7c42907dd0fc621483f08a5b159c29645218ad21482291c5690a4513562b584d489a715ac2694495889a125224cc44d0931124e226849289ef113c27b52ff857e4bfa973c2bd25cd11161248444a5bb095c96e52eb84b24baa972c45725c94a0e2f89282a547091495145038da2140a918c449246148ce2d89232a4cf10a4933525b8896496a90cc43524310d1621a834485ef096417b42fb84b20bea17cc25905f112ae22a84aa877b)) (q (ReplayFast.packedGroup 6 0x53fc71f55699c320a84a7f8e3f2acf1754ab2c5a50bfe1a5472455638baa17faab0d55d2aaa36447038e591c7612bc70c9539054255846df8e1929fe365ca8480910f7a1ea471f8e491c86133c48155619c3254e4a7f8d9700ca38faaaed55d1c0d557e9028496aabb10cc21783812ab724b471b55599b223962aaace192aaa555ea9c8e06aaab386422c95539b2253fc24755519c320c04a7d8e3b1cba386c25e83031b7d553e36292d49b23121c71d954f0b6e10cc70c843524120afc1628d910542534aaa7c4331c3210d490482bf1c0d364602280391b2155361c9954b8b7655263af94ecaa8f00e4230928b0121551631582feaa87533c8ed480591122012aa0c7c70125504e35b9412aa7f0f441eb8cb0aa7b004c13a54fb886210cc21a82f929f60bdaa9dc7c52a5554e615e94c09133226445f5537886210cc0a8836caa6b48740d054bda97a20ec49b553390fa1adca98c8e10dc554be29884faaa5b145c7fb552b80ca024aa53c04103360abca5355298d8a4b62a93d40929ad549616094c0aa4701940cd8092aa4302ac06e551fa9fe10cc21a85cf0baa0a7c0398da0aa3b1e1c218878b086610d4180951b0b1e18dc14f801d05ed546e218843506020c1417c8e1aaa33206443f8924aa2f10c421a95158c6a032c17f5513806e234aa88d4c51285543ea098600aa1b4f5c2ff550b8c46125a752c4cf1d4a149c7514df59d4a07646fa550982463922456c7ad11594f662d593d911a5541e2da8268a4a7494c8ed55058ad6041c10d4ad795ae0f2c56d55038f52240aa80c7b5103153fe219843529fb17c403f829ea9f7163c00e829ea42b16c4135924d242953e64088819102a220c3e788f3092e03742718648a9e316dc02294f0a9ef4fcc0ef54f5a7e209aa236c5d508d953ce05b8623093153c6a67826aa9df107c2108c00a9db1b1437654eb8f222502a74c43108660574368836ca9cf23cc32354e584c6538ea6a80dc9a33354c1e88d18a9c310c421a94cca9bf066c96954dd997e0f2465b54db886210d49e552b98d6e0504a6d8357109604e43f4890b257205caa6dc3cd079e53660b993070dc5535e05580dea9ab1f3440a54d3a99e09a2a68c8d3299f2064a47c87f08bd215642a948ea99b02fc17b54cb8baa53260328472a44f01040b9922704d14b1e2ea92c6a98f09ac37194c591c2205aa61c6b70dc553062198435297f01cc14b54bd8cde1a72a5dc4290e3e235aa5cc84f10d152de3cd939d847a4e72a5ac87311bd52ce022845b29634ea48ed46cf84b2095c1a246cb8d9e1b2aa57c71f0e8d52b611a81e0a9571e8499d53dd820e4f72062c0c501761312a54c037055e16d4a53c093294b494c13454a380c600e404994a1a5161172a4fc469293b17d4247549b83961cdc29e54998212042c01753758f3e4dd2a4bc93f26a74d4c21e5495835a1c7c1f7549384924aa2a48c6fd0785523e37c818b075551d616e93cea547091408692a328ea49d2a46c1870de21482a45c85110c1522640d8808a90f0abc83754858b6e1182a40d071056245ba9d0cf1522560acc83052a3848a043495180bf29020cf412c93a107be5134937877d07fe104417e859901d2520e8f8802f06ba0efaa40c3ff08224eca9d0d3a1254602fc08683ff08224ecc17e858f25ba49d2934c0bf04b249a2a3fc3d1030a1bcc1d5547d9f660c24837547b9f4e0c2483054798bf625023a4c6430e91478683991e122e551de378870e996b06140c38cb482af056c0ab822ea8eb482c1a1877f0d0a49bc1f183df25b951ce38e8545257551c62ab8572a8df03ac099546d8d0e046426f546b8606381aa34c3031ddd4d7e089935ea8cf0b749c3546581ca1284261546388fe11f416c546187e2517421f545f87e2517642f886aa8b702fca2b5459814204daa2bc62b05f5515633782dd061e20c441b927d10de0cd41039356a8a749fc19a53838e4a4e0a3b4c2dd061e20c441b927d10de0cd43b4843ea8a308f4953879b24fa21a421e544f81ae3dfaa10c72528414f9646b93e4a4db08d43ed880124d9513608a829306914f9e9f38126a897011c07a544980c60a12a1ac6872869511e1a1822b0785511631982fca887082c1f854418e3a1d1a9cbd39703c950fea1181dea87b06341dd543b830e086aa1cc0fd01f633e210bc2dd042d50de86a83488a77115c22a853aa86b04641a4542185ba4a9ca1083f0a8674834964932aa86312940e4853ea8531274a14542f8f2608d432180d7251950b63f0889ca857062c37c929aa8531dec3bf853f044e1372a08c77d0efe5042a13c9292575509649a81e0a8472004432542190be20f29c6c1ad0e3e4e340f047df8fde1f7aa0fc0630bae4a82a0ec9350e89506e02780f4a83310a442e87c907de05fc1a583bea82f06bc2965415844e14faa09c7ad1019503e144834506861e24a07489389a613442ea8893093150461448349281f08ac1e0540d83620fba177c2ef26570464995540b81ba50263e88880905b1ed441654078f5a21e2a02c46120c5500e12193cca8030124955802ea7ff4aac05153fd893a130a9fdc227026d4fe63f7886d08794d9e3959366a64f06bc9934f0d9eae3be41538f0ca7ef4b2426053f5887e07849f9c80110e14fc69d48460a7df03f494652398f4248e29f6c5f50106123a9f5c6110cf6) (q (ReplayFast.packedGroup 6 0x21cc21e4e798f3210f2711ce23084939d698586e49cd7161c733c5970dd9392629384f69c8708f49ef47bb8f76220271fc48d05a12dbe0cd8b6e9c5f15fc1ab4e23839e4c4a6c8cd911c330dd47034dcb9b9623d43264db1833631aa6c8cd910b6e16d41bc8e829b2338ec1bb8d911bca36c472c4df58c3619226d8d4e91b62143428985171d623aa42dd86c70ebe1bb26d8c36f275a36c41144dd388c248dc3244dcf808a534a6e5c87f2461371e1668433085e0f926d8c2a31c6d36a615193aa9b4339842858e4c9b371c2c3714d919c76011411482a729a1362e18491da84533a941144787815a149c24c42298f0e36441148d8b008a55426c5c2291b9e3644aac85ab2962234a114c78704523644aac85ab1c3210cc21a8d8b1b363a9c7338265102220643d487cf10fe371c6d08da900e60a7c2c895371b62117c73e4db1897a12e46e98df529ad36863c38d9b1d4e3644aac85ab1c32099440887a91b8e204c3d6881910fe1f1441594ff1d1217546c5824d00ca38bc2ff860108e2024473e87970cda12bca5e88451d29366e6c895590b5655ac6cd803723b6204440c88130f521f143d68d949b371e1c6c895590b56366c0208da11b8e36744454da18452386421984351cd636c46ff80732a6e164414f4d9baab21e1c6c58d910b56476c4088819110621fc22f8e3b1cba12f42578e431b7d362e6c895590b563864a7f8d8b006e476c408881910261ea43e287ad1c9238fc6cac5d500ca17fc04884e308e1362e6c582291c3210c421984350b1e165c14f801f00e60db46cd4d8b845238cc70c8d97086210cc21a80731c360a7c17f8591004a0db23c3cd912ab216ac70c94ff086610d475287872a2e362c039829f0b1e546c7248d950c36388c71388ef1b3b206c1324d95aab21a546c885ab1b89362e7528787092236446ca8d8b06120c14ab64d8b8c723a943c38d951b16545c6c895590b563864a7f91db10261eb47248e271b42204c3d688190f9e3644aac85ab1c3253fc34a8e271b9624547114d958c72362ca8b8d912ab216ac2588d9d060a38ec6ca951911a5367631c8d8b1b2255642d591db1cf239d46ce47879b2255642d58e1929fe1e1c7448e850d2a18646e28301060a53ec7114dc584ca369692686488f0f3644aac85ab1c92389c477881b04ca18e46c8951d1c3108b60328ebc84533644aac85ab049a1e1c1148dc51b4a559411684b1097614fcab5844b0baa3a948ed881110261eb48ef8e271d2a186440586af0d7e13ec75151df9b4a5574116ce1929fe3a941168e3e9d4b55646c88e1905420accaa9422daab208b4ab28dc51b2216ac8ed88130f5a3924713c5d51b771a542ff422d9cba36fc1168da5095e12e4ab28dc51b2255642d58e1929fe10cc21a91df04ae08a46dd94c100e6013415091db1022206444187cf1c4e03340178e1b0156535c7218e891d2a37d4311815309323a9424b4e4381563864a7f8e3f2a3e390a713ce19063653ea6ddd5651b8a3644aac85ab086210d46cb82b32a12476c40c87cf2a4203746dd80a52a89372e6c895590b563864a7f95631b9536eeab28dc51b2255642d58e1929fe36ec7118d951c4e0194159812324ad55966e78da4aac30244aaad2d10bfd540e2ea8065099e1ea42384dcf88b2364470c95611b9e540a6d2cda52aaa36fcab0ce19060253ec6c883031c35555e3f088c3291955566e28d912ab216ac1358dc51b2255642d594b1903221fc22f8e3a9b4b369471d4e75aab23864a7f8e750baa36442d582b300ca476c408881910261ea43e287ad08e202442ff84e31cf936966d28dc51b2255642d59555056652c471755559b4a37146c895590b56386473c91db0542554ea608d969cf33644aac85ab299d36966e28e191c763694a6082a11b2255642d594d09b4b371471d8e19060253ec6c895590b5653fc22f8877110639e46d08d95060a36c425b8da51b52549605b951f8c46133c24b4e799102206c6e28d912ab20acc4694dc59b22011401e8dc52a0639e471d55039c320c04a7d8d911b760c14aa84e799b22011470c8dcf897a12c4a8e95509b8b364401b803d008a55642d58e192a06371c445881b04ca0a8415894c11b8a12f46ce4dc79c3255646c880372a3e00f4022800129fe373c73a8dc7096e39e475e8e7c9b9f3864aac8d91006e547c01e800129fe12f42578dcb1ba63af46e755039c3255646c880372a3e00f402285ab1b165304150826510261eb46df95652acd362e6c88037007a0114aac8e1929fe36746c58da11b6212c46d492031b4937166c595251b893af626784709d2312f42474e2f9b2200dc22f4d919c32555ca818e911d7a364470c94ff2ab238bc902c4b1091d38be70c94ff1c8638fc71795031c92480e2678009240a480aa9cc89111d13af6aab8e189d3b23942ff4e2faa06381c7178e192a723a466cb80331b7d38be0018d911c3253fcaa984b1097a3a9c74e8ebd1d22133c90188871122125c3118e2f062a53eaaa9ce192a72554aa81d5552ac2540cab3ce3b2abb12f472e5503aac2557415095551b223864a7f8e072a72396471f8e3b1b2e12c403295671c92390c47284cf2a055586aae8d912ac2381cab48e58aadf1efc0485569aad23972ab6cdbb2a2e373aab4ce192a720a84ab488ed0f8a55ac6cb8dbf00ca5424048556b9c32) (ReplayFast.packedGroup 6 0x1c4aaf4c0390122579e9458924abcb04341a155e3867a1a223d8c0ad0f61578602185170d6e4982aefc6b702820d62aeec03f1d773aec22f45ff8bae17faaedc175001e037aaecc1412b01575e19e82f8aacb113cab247b184a61ec2a8cc50f2a3137162d88dc49b6316a46d85497847a525a095c23502550da62ce83689b37169c6cd559b847a566a6ddc5a51b75575601f845e81c300cc07054b38b6e52caae9d47d22dd1d263c98748a7331e6c9cc55a18bc256826c5c03d1b15574602082689c93142472455cf8b524c52753c24d1d4d389e2d28e26a47f169491f54ef882a53baa82c42d2a09573611e93d0a667151c999533984724ce2adfc3072b7d572e3d1926eab3b063cace5249806e49226e3c2ad1b8d34460228d10a8e3090ca3855c9846e4f4a9b3c55926cd4af622492bca5530914954484584a22112482c42f120923ee12688faab5b012cad6545b863a516a935c10f24d5571e1f18424ab8b08741138134ab8706fc1fe55c18b522492985c5b70a264c2aadfc0ab0c360baaadec5b308c156ee250811309b556e62f085e30f1956de37983a8ab6b155ca0155b3817e02ec90555b18d4e56be25e8132ab5b0b2c94455ab838214f2ad4c7890f0a1b4c97b55a789561302ad2c225043e0802ad1c62d0955568631285b90b41567e2ad850080f301e4117559d851e0f02a43c2b5290d566e21c927f126d41062888517208156660a09228ab2f08a41528d96934708ec0d049a19342268c2d05595846e08f411d8ad0ab2713bc2a3903aab2319fc2d054298aa61274a148573043a088429f878509b9563e32187930d39563607e84e30cda134aac5c6c70dd9562605f82fcab0f1dfc3c28762ab0b091c09a55839896022c58954df8b4e1c2c95c94deab031adc1ab4e4982863922abfc1f9017e0c64a0d557d83b202b406d557b83b248a6020922904d13a8645c89168f0f149c7508786a533093447d92991089548e01a9522aaf30094255557783f2506aabac87708c155ce28786e2aae3010c2308877027205041ab947f18d555b6a628268aad721ecab4c8f30c89544e1599512aacf02fc17d488b8f8e222aab2c1490d7e3a528f7c06323dd5576267951aaab3133c4789553910637b2924c5ab249155462d591daaa9b18ac17e55458fda0692a16d42d09a1477e234848e8f6311348ef81490f6154de3158668aa3f16ac01e826aa3bf149c8ef536f88ba4dbc440551d860e535ca048462aa3701b42ee8470aa331ad4983922c8f6322c43d855178f5e53e64488deca9eb019c3d354e18d6e1b92910c3d9244122be30c88af1162224443e84990006118aa69c7b310f953460a08172a90b52140b954bd8b2e140290bc5af242d523e0658635095552163f3887d08b9041600e80f48203040408287a69ceb142c73a545382e64c1e98386e4a80f0efc1e0835f052216829fac5b318d54f6e08393daa7e3041c3399452a7df1e6c336823d09c64d0c21e443b8f3610ea9a1d34310dd4d8e44087c726c654aa9efd48f11d94f0e0a984fca6df1fac0ba450388ae140a9b1c8790f5a22043e388770f5217546ca8df700ca17fc048866d04724fba94bc7950e3a4f0a6e9c6190b5e374a35ec6bd0e3e0d628fac1410d6e05cc94b83589d83116c75dd4070bfd3ade0ab92d49d6708749b74ea980da0a0a753c30911f53a862c084f69ce702b430c94f89ce30fcc9644e6585f6163c14d4e238b4a389c701d3d723b5038609180e09bff0c9c20282fe9bf702b406e40a9889e051c05487a69bdb02b46f64df78baa01942384ded8c32125a116c5d50459371e2eb94489b6b17543004da9a3ea1eaa688c03d006e3b32657c53125c931a6022948484fb09f471d4c678b6a1adc13482e586ae0b8e09c881084fb381c6c8827d1b7d09fe9e987c910d109f6719827d0b6e0114114827f05c60b9428985110a0a37ec7018df70b761b1437683850e761d746f68dff05460c1430d8647a6c609a2172c27d04fe0b8c1148431086610bc6f2850d0a2e0b9475d8eb31d5216ec36286ed083e0e14210875d1ce23adc1cb8305195e32c45fe8cb707d208dc3cc93f485cb145c0a0827f0b6e01142248229049e0b9413488110c8e3b041c98dc71b6a018c3d380b7096a3a82323c50d070a3964aa68e4c85cb08a415182e485c737940a085130a2e0b8c0ff8e5285c708a415385b7008a09a440a88f3102204e42188433085e0b8c212873b1cc20e143af875d1ce23adc1cb83050c36191c6578cb117fa1a4c1f48353846e4fd2171c5f50f161e0419286a505c60b9671b83851cc10b8e1148277086610bc1e2839705a20d4c6338bed18d20fa411b879b27e909f613e827f9c360c64a70427d9c66379413e8da91cc109f60a085b7008a1124114824f086210d435b93f111f609a41808d1104fa09fc13c8ce305c60b949504de983c21c4c48d87fc9b5336a46f485b7008a3a9c1148d11072e0e146f64da98b6e01141148431085e4f7c6d481411cca34441cb83851ce61d747114d11886210cc21a8d1119be0b746594e65864a39726d4c5b7008a08a41c28da91cc9477e0a491dea96316dc022826aa7bf0c149d5c5b726170114a7a51df8d7e13da75ed50511b53ac62db804508bd3a9e18094f49d4b186c3264ea390e6248a74ac3591d1321344044e858f323a0e3878e7d9246)))) (q (q (ReplayFast.packedGroup 6 0x372ba2c5af25215d0e87c830520ed5d0683483091f5d5cfe37585ccae7b41bc876830522dd5cee870830520c55ce6832830521c55376a6e8b86ae6f2174a3353438f364d0c9ac5735a4fa4f6ab99c1ad06a557fe12a826f005d344e1e88d12983f5374aff8b9296bb2d7460f573190c621049ed572f8f165cb60ab84fcae5708ec1eb86f10f5d2d761eb8b5c948b0b749ed499393262912812d03b0a164092b94c38105ad28ee7d9870b1f6d264e4c983d714750e9e37983a6ae4f050463357258f361a72920d24120115c8e0a8817cae431e6c34d571f8f361a6c4849356ae3b1db41f8540787c25a54a0354d586065352b8dc0ed09895c6638f81ad12695c5e38e81af0a9214b249ac9350e8d307e60f83c916cd5c560769584ae2708ec11b8b66948b29144d4428f8f1618bc17f828f018608bab88d4190ff15c3e2af84caae1b1984b77563380da0a12a3bc1872c6651da3fac54b0fe947a68f493ceae1709b41695709847608cc576570787ae2e6aaa1c6f307961eba591c5b72a852b5eb838ad707ae0f445915707966e2b8c1e48b26ae0b08742b957038f321e5c59a5253a4a6024ab80d26f043e0f026e2c61b1b895bfe1af86d28673041c19c4b5d96be0f2c5ae4ba7976e0f2c5d3499394760f2c4c94a4595020f245225355848e4d52b7ec79b08795bee1df82c107850a3e063828eadf3054c0be56f78bd211e2b7ac81d1b8d5bce08784da8f5f1e643d752578b5e5842691c03724ad2ec65d883cb178934666918d189d471e6475155ef8b5e57baaced59d29050a3e31782fe8103008400e8013051e47c404056f1ab3a0da2b51c21f2d455bbe12c8255064d5bb60768132add716bcaf456dd8f161e143bf96dcadd302f405d822eadcf014c07a56e58026005408d56e3897215cab70c62f05f55b7e063822eadbb4b6c14f56db86ea0ff2b6cc02502f94fee10e93faacab0f44b2a56d784b2096c539961314915b56b4a8a38ada717d4b2456a9843e5aa2b68c48d0d4d5b3e1eb9620a3d347a4a5756cd8cbe4112b65c4ef2d215b260d7821aa8b3043ca2c56c781060692b62c45729362b12b61c3e32be15b064608870a767007408a93b2aa6b54d438956558f2208cc0b586dd2ca95afe028864aad7b122426056bb86de0dd416c4a3b93360f4451d544784b2095c12d94469d2304cc9828e90ad73226c43846ad8d5a57aab5bc4bd0d4d5ad625f86a6ad6716442cb8688ad63087c2b9562182d608ec2a5892710da21c43f788012c4159560c286f32ca95abe0d687c8ad5b4a0413a804b02655aae1df83bd031e0a6a3efc1870fbd5aa61158134ad431e143c483672d420f0ab53c65f0ec559a62a59668ad4b197c35356a3845604daab2c2532ac95a8611283fcad3f13b4a46569d82d65952b4dc0910f8a212ab4cc6250cd15a5e05082d6ad2b095c12d83bcad2718bcab35621ac420682b48d48d0a3622cc45d568fa9761c7cb46c9290e895a2e2b493330e3a231c46e56898bc2184aac8c77f2b21495601b9255249156461ef95f08d071a0cac856878f221b7438756858ac24ceab41c1cb0849487690e89a2ad03028494a567d87c259f2b3fc3e3088959f6144953e8def1bdc404556f806a55bc406567b809e05f2a9fc35f07795376a9f94dcacf312fc099567787c649ba4c7c98d131e1682b3aca1114261682b39c35f077d59c62a985388e2b096412b95e48e231c543b38710accf599c67a566f8dba1d12b36c0c305f559ae38e81af2cd31d1449ac93503bd599e67986dd19d559960c39616acc751d40d6885f100d598613b82d0a3bf020c8ef56078de6581caf5565f828648a2b2ec60d2c9d4c6e9c0931aacb705ac0f156598382156c29f455d8aba4dcab2bc85d28e95956a9a870eaca71f6c4325651804a007c08d564f8cba1a9ab26c18b0a41592e3b09492ac93020c169564785120b429aec23f26b9591627785209a470f5c1e48d22ac87492c0d25641ab0a12fc99d55b7830a56da3d5c0910f7e1eaab1fc53f0a72071496a563d8de2148ab1dc5550a7d58e62ea93d8abe70194af99562ac6f0e4c1b08424ac6b1bcc1e887128fbf1f7c0d0521f8de6061490f5633a43a0692b18cca307ae2e0ab17c1cb03861402b16c1a5243a1c3a754c8e5103a3aa2b15c04504d1550e0229542a9cf539c40a4ea98bba3aa2b14c237124d589e463886aa9ab00f4a9094d523b558960d794252881529601b8063040b529404841e587e60e4a0f1c1e3040607920d3c71512421fcc0d1c1a7040a068ab11c3850889588610581deac3f145c9d5561da60a4a141a1561b8f32585ab0cc3d91789585e11d93a4ac1302f4b0456158ab21d8ab09c1cb07f9581603f829a80f701ecb02561180c657a2afcc1112bf152e63cc823b29713a8e11d87af887a3a8c38941b983721ebab07d2d50a7957de3de8090a08b1e143bf95f6a04f409c8209044ac1b1bcc0c2929aac1701cc03883c2820b004c08247bb8f76573ab04c1eb01e9581ea5d8916a4b71c7446b48899046222492d560587620a7290bc039242d580e0329546a97351fca5c843cac0333341eb8cbaabff0f2c5c255fd806a3bcaafdc3d107b2310aafcc0bf068557de2af8762abeb310c62983d116d557ce9688090abe3091493755ef80ca57a2af6c02501e94e5e119939690431f3441055eb8de6) (q (ReplayFast.packedGroup 6 0x1d42b585692ff2139c44f87a908de5fde74785bf1c15362608e85890ad6605c28b850b2fee5fe427388a110f24a746c485bf1bc24b6470757f7823a168c2b598152fee117ac0bc11d0b46376a992c461264a13d62b385690d6a13d2c0ac0451b1238562dc85bf1c29376e2b584e72fbe116a6c4c043007e00c42c6858b1b12376c6fe812f025a4844071802eb0270304017580b8ace15a428586b53016118ac08c0450b12168cc088dcd061252c49d58e730a22145c7438e8d195e37c2c08c567301a118c43b887d11062334c028e87096a3a34c07c7410a99603628885171d1a5d946f8580ba64a13d2c04c1232fe1601e05d80c109b960162b585670c32124ac01c0910f8e22a2236c56b0ad211b2c00c2b12ba15ffe0568494affb1a5427257fb82a600babfcc56b1d625fdebef84e6afcb15acbf257f58d7e0d5abf9c61909315fc60198090905f094441757ef8aaa524a910c23901164882bf6d1d7053d4ab63d1867d255a1aaaa22c3fb2889531e2da94c6a87f06b4a1f93cea55b19f43d186a90ca6524c33e87a30d521d84222842f07c60ffcbf6855325595fb6222867d07be10441ff97ed05fa0d14905811505395fb600e8111053a4862364c6cd0d921e32841c50721055fae28897e98a164282bf3d2072ac55f9675897df09c95f8e2f3829cafc313acbefc8a310f55f7636186c10f195f6e11a80d703c11cb639683fc8e871c742a28742a653041c994524b82d606849258520afb319b4271869cafaf0a24a07831705a14d4e11e9352afab1bc438952259bf648946f65353a6a604a2be9c7a10d555e8e0c386f10f3210f443687ef117a246c4d1948d0a1e1c3ab1ec1872c794cde99b96fc812f19cc216856710da21c443488bd2a0a235c2958520812b025c0008094af3f5e7cbd182b105564122be8c62909555f3e2f6878ca55b4ab4adc57cda25244b43a0912eaf971b3c01790d500e60d22be4c23d2efd5f1e11e843eaf8b1b749675379847a4de40924e678b82399c33457c388aa11442cc858b0cd21302be0c6c509f55efe89a91590a26401abdec66f11ad5eeebc8913922da145c80557b98a2644dabdbc5850b1e19a2bdac4e3296d5e7e895979f20c15ece89c91610a1a402abd8c23501ae5892bd7c6270cd15eb63c2877b0d495eae303860d24ed51863c2877b0d51080e16e879b0cde080c19a8207041a5182101c83d24fa217c43483f104064d5a913d3db27ba226c42141778b6e14340a1922682e305dc0028170aa035404131534ba6963ecabd4c33d2ee15e9e7d9830321d95e962d495d4a0b718bc82d50ad8b6e42b2bb2c1fb2ec95d1631c9744ae1308e4b84563b8e5658eab39c6fb2ce559f637d967cab6f0f44adb55d78c5e575a6c5c5b11b151576395855cac0b17c4b02542d8ad650b274ac2531d2906f60c281bc9ba7010c6e957a3a1920a8c83757a18eba0e4abcfc2a721795e761e983d517b14ea6896911f1f4e41842d7979d275248cabcec45f1d6200fc7c1579b8c8a479691b845aa3c7012cbc95105a3c65e1c8f283031f69427615390ca9faf3e248828fd706064272299c53303994166659827919493e767ce8309060e41627cecf9d060a3e12bccd069275644d2bcbd2c909855dc60399258aecf032429b81cc9b9f16dc6e74fc98a1e3f2299fd33f2ee23fba99fc50b0a2e3fa206dc1d902ea003c06d52ef8b66010c28b933ea4835d9c92092eeaf2b3ecc1538f94af27171413a5791af2240442889000af231454289913eaf1f0c0c94c578da0d2456c15390c49f3f3e7c7e151059f124412bc5c36f07855e062f58298ae4b5e04b7e482f8c4620bc42255e3ae4a5bf282dc5eb2bc5415e78a912b055a42f27cfd057060e3e0a7c4cf89060a3e7a7c4cf89060e416abc4c5ab00ca081287dcc4716d60f5c6294fc3a1023f0c18190faaf0f478c18291e4af0b45bcbc1cf25056641c2bc0c9092e415dfe9ab972592125c92a85c0b72a155df63c58eb6aef73dfc7f181d920d94cfe99f845ea54301b49504feba1423fac28790aaaef316cc857501ba026407c285901aaeef0abc781577586de0f0c1f2505382861434635504da7563c5a787c4bb0ec53c162da91729ddb41347828eff1dda0aac7784f059e0a0ac41518f0e9e0b3c1479b504da09a0ad415482af20a54136bba904d055a41fabbac2b3054a433a856c5af0b5242b2bb9c5ab0b6216dc8d752598bd60a6a8c9d1730a2e403a782c2a71e093d7601c92609e8b49642da85b7227d3bae77585170a1a464a775d1830a1e45ea76fcf451dbe3b9c2858eea9e8b3d1428b850d1eb93d167a2850f1e7d5dc628690a4a94b0a94a52576f8d2a3c92bb6c3051ff15d9602796f8a5f34be479197651ddd4be6bb592f920915dae15982a521915da679182b11ddd5d9e977850f0a2e44dabb2c2b3054e3c0abb1c6b50dc95d868418fe50a1e422abafc4ef02d640d2baecf251dde0c14788575b87aa1ebabacd0bd1e2a0a9483057579e063bbc1518f14aeab457418290e6aea70acc1025479a2764eac837509b8dd61ba497b4f0da1363c3286cc79728f1426e84d82ad0566414284dd09b054a4362ba8c3cb17555b8619e96e0ae9f18648724205806e0812ba6c0430a2e4982ba5c06500c64302a72c0ab06065392ba4c0411dbd5d1e2d88268a7c7186c18380ab27c6) (ReplayFast.packedGroup 6 0x379c0a9859709fa15643344caf9bae235474b40d39b1a36646d580b99b9239ec05c888f110a22846578d9f0906034a6d5cd991cc6169c22d88770f5211b46d38dc108b621e445088771106120c6d54da79b9a23547434d999b1a398c2d38da71b66116c43b87a908da39047318dc10b4e376c09184831b3136ce6c68e3c9b4f12cc71e85a70a22376401f845f10ee21e43d488a108da36e42418e8c9b2702940e780f49b1b397c25e84af1b66227c3d488831b2602e46c64d93891215a46c98da69b6712246d9888f110a3634657847b08da368a6c6c4890ad23634a65847b1b9936ce2448db29b7337646578dae9b6737046d5ccaf0172369a6c9d4cb08f63a1a657c56b195d363e2b585670ad25624ab3935b241a358a6c4c6270c5214e2657c12309cd23ee2d388fb06460c74657845f10ee220c4138e1c995f011470448fb8b4e370446ac03f0172223422f48b19b9a120c6c648579ba23a6474b97651be5209e2b58567016e188c24d480f8d2a15ac27288a90faf206ca8947b98afa191231ec56b300a13942d1c8a1111d13d62368887114615ac272414b803e05f2043c465010e38f2069c46d1ced021e73185890b46021c069814b0f72010c3eb851108b621dc31e88ab09e91f5e2c485a31d7237e423788a110f2116c28592d91d551ee60a585890b46385422f863d90f222842378eb91d5e144427d85df8ad615a4260849d1ab111be2b597fc829717142d1856b0ace086443b888110f21ea4441881b114211b4272814b092212542498003014a02dc2c0846f0bbe0c04a5845df8b46385472785890b0e13ec9ad82fd1c5614446e785fb24c111be2e28e0884333ac422d85111c21052e72085a30b8a39140a5846f2fd60864707446f808a3854727414b8b12161427d92d5003e127423c40d3810e398c2c485a30ad6034c0a5803f1c2a117c43b88791106228405c84e50d2a11bc2e28e0f2a5e3832237ceaf2a5e3a7a0a5ce630b46052c285821989ea22c443e845a8297398c04380d3043212fc0a54267910e1ea44488877092a000c22f414b9cc6021c06982190b1215ac0a5923110f222842728695265e3aba0a5c5890ad6052c27286951d5e4b64700414b8b12168c2b58567113e2284441887908be000c24a814b096a4b6474b42198b12168c2b58db90b8a377434a84e5114221e4918845b0a16379a069c0870bea09742e680d3097e3702069c5a3008a117c43b8883017212cc72240b98ad6159cbff40879cc616240698e5b0b7216fc3eb88771102099c441881b010e36cc6c99805008a602c6d38dab0a6212d49728d8d1d4e363a043c879114221dc441856b1cbe601427384e50246021c6dc84b51c19021e05c80871b9d052e25a8df28173220440d85430fd6168c3ba821104121dac05c88fb294e373c321808b25de37a46c440b98ad221dc3d4856b08de047444198050b4600e470a888110361f1c2c487b911aa52a404982a1054a02e435b8de11bc652c41808caf1bfa030405f8e24817321842b487a90ad611bc40d824d027211242d187770eea1dc41088215017252c4182863d07e2202c41385df10ae0eaa05cc5690f5215ac237881b110660142d18e15089252c412687770eea084410a8219060a18f405c880b0f4e052c40747b9823a1ee446ac08b1b9d1ee62b487a90ad611bc1268883300a168c01c8e1510361f1c22485890eee1dd410882152952024c15082a511aa52c4180863d10161adc3dc8011014a378c6fe8caf9bae32bc6e84de39be237bc6f592831bc537f60fd941a9bcf375c96c8db69bc3220440d8dfc9b13145c0b848278d6e0d523ebc5a3124a36cc6c980452539099e43e88cd04ce36cc6d785110571099e2c485a30072385413385110a2e3aac96c8df884cf21f44668e5f05723952069ce631cb6034c2c485a30ad615a43eb805d00ea209c22d887710fa1ea444188ab119a11bcc0284f505723a2c7438e8d195e099a413c7d700ea01742df80d30ad615a428885170a16209c43b87a908de5fdcc088e8a904f3ac494e8e111bc2383c01f97651b711f5e0698d89104e21dc94e80310fad209e6c4826700921f5e30780a284cf16fc1338e088573159cc07426781a65fe4bf280451d62220440d887d119a23843f5881d0106168c3bb85670422082410c8267024a1f5c3e987d5104e214493e87fb1bfa0cd470986431b9e379c28b92ef0a9a1b940f0857f0d6e05d40b895b7001a0f6414382b89c273ac4440881b11f6379a6fec3052961099e7538de681a7362404185a30eee15ac2b3820904321dac70980451c2a5fe475897e510ee220444187eb10361ea46fe85b91d5e38b41338e0111f60c0434d89070fb6049449f80d30606232424a8e311cda39c474f42678b1a162c2b585670092054c01780a5092a3a7c06080cb1bba38c413382a1014538b62b5856900ba01d42378e929bfb384c75888770f52220440d87eb1106020c2b585691c5a37f474d805d00ea11bc7474e9b8b46011470a8ead00923ac443e88cd10ee220c2b38ebf1d6a14442a781cf2df139a61508dce9c5b1ddc2b58567041208643b588fb06021a6c48387db024a24fc18180d3119238b424a8e6907e64b2474d4ebf8b1a162c2c4856b0ace01240a992e5005e14c405284951d35385628593249c27385475f85c51c25362608e8d8900ba))) (q (ReplayFast.packedGroup 6 0x10445c587d50ff60ccc56f841316c6524c2a185531bd137ae6f3833315be104c5b184111716035c11a9493255a50a42a18b9d17aa4c9c9e8471385520ab43894de997aa06bcbed4de788222e2c9b08bdb0f22379c5eb94931bd2154c5ea4de9888a0f14a49854308262d8c2088b8b0f220ccc56f80d7046a06bcbd881e10c721ff435383df123617d4af58bac9bcf0ccc56f841316c6190c2718bcb28522ee4bd88bd49bbb1bc492d4bb98a86524a199cddd25460ccc5ce82dd07fe2ee26f1d7b7253d20ee122937e866710445c5841517b620ec199841316c62f643c883df07fe2ee49e7885d125252bc3218bd71bc31e8caf84333866610545ed4333866637762088b8a907f0284b76483b8f4a3782199cbad107e2f5c6ee8b770c861e4c9518bd9173a17ec13c866f066620ec34d4de18a864cea6eec7a52d8520fe3d196c308222e2c3d195f1078a2eb45bb83ff25462f645dc8b9d0de609e441f4ddbaf0248243554dd9860e43f241fc71f05ba20fc106821307e2522c1d54dd785ee030cb6f483f85ba1c7c198883f107a214442f94430755374615182a51e293736bbb90bc88db16c42364dc99dd6406a0d1c1a304764fe26e0c1492fe936e60a482e32fe936de2d582649b6708ecbd14daf89865f442654dabae6e21a260fcc1f29b936a632192969b4f16bc2d485b323a5368e2d497789b3f0f54b0c4d9997c60f4c6a9446d807a0c242364d8f8b1e161c3094d8d8b2a16343094d83886a1e8433e878c9b030d741dd4d679f3a43fc84483031f990a0e6d482829acb16c46d28d8a983f10dc60f4d638bae0e5c155860111ca207409c8285001a0d5a6acc0552511345e12880ab0f4d32be12792a0987321ec4798df497bb502c4924baf8b6a55b4bb148fb8286143c35a84f6916316ac159924927ae36d23bac54512791dae2a394168ecf087c93742158ece1d9427785210a5a082646388ba810f4bdc35540038ad6000c04385670ad2358a001c08700061b543ba856b041208543b585690aa6524c6ac8d391ace2f341eb969d0e1e30b449195b510e65bf46b248a58aaa193a0e4c559286107160e481c490af011cc094771a84a1d12254c79d0dd9021ea1480870f4a000c36a84a88bdb17b41eb83cb175d17b65e183d11a2d12a63ba856704121dac2b48d491b0222947414211a77e10fa043c2112852021a108c2110ac623ec458821100061b5425487850ee215cca49821d0bda14ec29e86c525aa00ac34185c70b76215a2f6c7750ace082410a876b0ad22294b4e8bdc895308442af85ed11620844001857329260874110822309ba137cbee845508ea11ec2408857114a1cac254853d0b4200ac96a48a58ace15a46a483d717b9215e00185c910ad17b62f68211000617242dd85c710af1704b9f45ed84224d8410880030ace15a442b8d4914e229bc2aa872f114a12a42b986c10b4208842f684de90af1dd4458876b00061b54387892310e6082421e47718abe084695788fb2852000c36a87710ace0844104876b0ad2360c42b8bdc91f7159c2b494291871235636186c52b5522c62b3856928523602452c72b0aaa1e341118572913f16342cf86ec90af152ca0e87f4904f16ec37645df88aa177a0e2c1c5005d203e25185590cae1302399d3c10879177e24f85a08a83136426d8785282911b673992328573072c2a040038006398c2b38569057236040438bdd0dba360c2b18c3902d6177c1eb84151a910ae62368e630e5e50a42b5856905711cbe3cf85552e0a58ea237c72f0e661682236c56b0ad211bc24e8d6708da000c4078eb508de12742b4856b292634e473188571ab1203e237849d0ad215ac23694931a72000c7318d67090e35645e6880f104d215e2b4856b0a2a2f34413c3d70bbd203e28b85151cfd18f63ce96a688df11b423745df8eea082410a876b2a6913d625b81328927043c26f446f8ad2159ca498d490006398c6c080870ace15a43ba82150ed61b746c1856317ba30e40b583d7243a1c4a236ce630ace15a42a9855f1ada360c36e8d80857335646b386dd1ad1034e00a96d880070ae4731800301a638f215cc47b1cc6000c06986950ad60ae42498e768573000c34a846f1cc615ac24484e5113e22943d488cd08da3a346d182b90a2a203c6f8838b1c1511be731800301a61a5431e846f00061a5427a449388da086610c888688df39dc2568e868433228c27240d38d2a169c237863d113e22843d4887908da48c422d929d124a14442858031007e22c442b845b0a1614440698219096a3aaa10cc0c108aa116c2888925246212d410c8df91b5e09540a98075005d034e285980d1d15000e7318d8d00063a0406985110a2e142c75c8e011d5e054c133c55309f9034e04385530bbd021e2b385691ad9000e6c68003010e38f205cc05101e9021e25b84bf1c8a15ac73185a70172116c43c88a109ca1a2c43e88cd10ee220c043856711f6124c41386151b1e19a4715873b0a9902e62d385110a2e142c74c8df91d5623ec05c846d1d1a4b642cb84831b1e36bc7158925111a209a05cc56b0ace099a001cd8d1cc6169c2b585671b32130c06980b911aa369c23688870f52224443b845f000600fc24a8dd091ab398c2d3856b08d2235434584e5114221e422f8925007e22c246ace630b4e142c6578517010e391447d88d51b6e) (q (ReplayFast.packedGroup 6 0x26dc4ea89d923fe10b438e97bca4b74eac77e521d81f604928ffc6f113a13af63398ebca3a7114422a84c12f860c942614e0d8cda3832869d0611646447a856c2fb22093fd607e89729f3b15844ee4f53a9ee5f1a79ec2a51e25387611b81af03bd384638e87950e892a16a2e94949503035c1a94a798b6e58aa53ac81d1335223626795d5111a37b2058c0b129e929c600888950935299e126803d015a4f5247ac24d0b621864a44826a801316bc30c864911e223d4441887f0012117a525c0370b6236948ed4a1d8b6e476a501c5af060e192491b89249383579c049499b8bba58ca4b6c0cf12cb18e4bc3495188a61154b7944e192a213849da8a8492a31384542802908a2006c22a896d12ca266c4a880f4933713842b18a8492db1384542855f1f392596270855f1509138627089c10e76148e22884550ac242b426144e189c20a0c50e842d08a2115454085230f2229e44cd8a4b11ae2374494885f28ea280c4b2823512da03b4b8d84c30c72150c3a34965850628742168a810a461e442708a791496237c4cd81ad12c9292e2b3856b14ea50a4533499b9c3a138422b845514960ae453a81af15021e442918283143a10b453c856711be25964b287e114e2061c4cd44e188aa115c38f84e094f30a0c50e845308aa19ac33984d914cd25961418a1d08a6115407d810712da5bcc533495f88a611548cc42838506382c4b2828312be4a8c21289650506257c9518a851c2229e43c989c10b161664228845508ae0ae453a8549080a280c3348643098a033cb128e1d8466266a708c2831bf319f47084965a76a0a0a4afce1d05070a0c79e896512bd271607a910492bf4ab420a895f02323d4c20989c513c227643c9967f1bf226c27a9c4131309269e3cb89a69bf308e404589a7082627724d3c0fd09c619b42fd928692cb0a0c4b28411255a37e24cbc9a70572265a6fcc1cf0052006c07a858b0b3219a422884550989259620a828292bf4ab420889650ac2257a4b2cf530052006c0e780f512ca162c2cc873b0cd20ffc01485991bf20bf47fa91049f9b190ca574f53882a260279ec28308260a0c014801b1f3a104407a4a6b8f2e17ec91049eba1ba3e94181905e93272c8c80049518cce1302480c7a70bb31ef404945238de229c2141c28312da1e8427892510abe2a142a98a75279227042a186390cc2280cbd88791150113c69e4802908a2006c22a84c10986198407a4447835a1c7c21487930cda138c07e856b0a964d049c687710ff218fc42e889711ae1b649e793712b1a176441742839e7a25b47e6808313d604645338a790cda138c07e89510652111c22884531ea6123c2fa899b150229ac538808501121e5c0c386f10d3e240448388bd12361f6c44d8523291a5f54386812726e211ac27889930a1602b4141828921a53f3653c8fcd0f2e2a027e6c11914ce29e44b684e30b3a162c7e68a8515021bb453586dd22bd3f364b68a790232299c33684e301fa114422a8f530abe04a43ed89071f9a1a7279ec11914ce29e4336896d09c603f4228845323fe3cf4542879323a63d4c09487db120e527434f51d38542474a79ed1ff12da0a848e98a790232299c2718f3c9ea708e44cd4f3d8abe114422b8f3d1ea63d542828a6aa3ff0a8497141198d0e0462270ca4b0e3a0ae453a411988a6115408c84e0a3a725b44cd808b13d5466633d84d8a1ff070429d50fd88a61154335866d09c22a22856d3c901e65f0a844c1871535406e08c91fe9f9b18e42604f9d88a211542614eeb8e3a4ccc3c886dd118a5a32366c6cd09f53a8637883d7291a3a843874ebfafbe13a275cc6c90a0118ce31983fb05fd3ad631286270f193abe33286590b413ab619d93e92a993aae96185a10c56482a753c77b0da53a7e96483449d371b142804e99aee642b484485a5210d3a5e203864a9cf718ac73d4e938636515a747c5b32a593a36021845e9d170af413a4e87807e3a0e2d485d71d753a063ce86aa977f0ccc5df4e7f8efa1e243554e7baa9a0be406183489cef18ac18e86689ce752046e74e71ac0a4cac9824e6da56a05c2731c1872c8658f272fc67b2ded396e0868348913318ac18e958889a31bc40c384e30cda03f426888990a411a6e952869a9ac71adc6b14e55a62205c2727d1731f6e0c1c8784dd9a33237647e24e45853a482403b920a9c8354ec40c464d81fa08dc213856b2dfa4fbc43896c90c99067607e856b10da21c43f787db043606740e881248c9b21bc47c887111361f6c3cd823d2fb219b407e85a509a2049c30c80d701a219348fc97f29c7b0f24af14e318a925892716c30329e138ae01f85af299e48ca140c139049e1adc0a0880b0f4e0a04ac04e2590e2226c271866d01fa4edc07e84e310e221bc3ed88f9024e5f640678639098d1a963ce865f0d493876086935c9c2b1b2c1b64e138f4219843544e11821a5614707c7a1295612fc3544e0d89c65dfa705c10d2e291a9630886a49c03171416c4dfd8d6a050ca6c4df9ab8e11126f9cd1917c537c602497fa9bdf10ac0c287e09bd71e540d7854906a537a607e97b49bcf1bec1af83c297ab4d640d6945e8edb1db41f7433397b209246f38bd70f2e10445c5833315be104c5b1949326ea150c2a98bdb17aa190cbd84de79bce0ccc56f841316c610445c580d7046a37ac5e580fd024e) (ReplayFast.packedGroup 6 0x52924b9c0430b664ae24afc57d2ad525462eb85ab054e180249ac5b70b5241ba406c5dd195d1dd612d82590e6e0ff23a2c237046a25aa2ced5950871166611d93371345164e43784388b170c64a224541871a0b6229dc6f91425148e0be839289c3133c84a445781ae115616e8f9888a737446e6445184da0b3a13fc427035e09fa141c0fb272a5f6a10ac0391381006e549801a82331c6c38c880c805b13bc011c52104164c8200dc119042a008c49a802d0036115422b82830dba298c55d89ad0572148c562817d2ebe2782141c119042a16742c586ed005a114400d8457234a471c286850512fa47242b0817c82332ac422b84550046294c15c8a9f0ace046210ac2151562000c08cc523139a115c22a802314a60ae454f81af0e3a24d43c889dd08a2114c4cf90890466046454484e1144a0a0c1eb93110f5d13862168ebc823308cc844845308aa046426d8a2501ee10b45634215842a1d1429d8553004624d42a08a5b13aa2b1427089968a8316742c58023126a16642c984ef1576295c4e889a109c35b3c1ff84e08a7714ec2ce858b0dda150229dc215126a1b744f0845708aa008c53182b9158a06bc29d85170a1600b400d877502fa26a23bac9e10006114c22a8a9715760464b7984db146a260407b842d046a26b494395568e8b085429d859d0b161bb401684510036115c3a287750a0a05f486d4775805a006c22b91cd0a2605f481f4745805a006c22b85110a16145c0be903a842b14ec10a859d0b161bb4229845508ae15843a28243280615cc3bf84d90eea133c8db850523751dd60118a4f08165f0a3a2c023126a1b742038a628a83115c8b3453b8a76158429d90ff080e1dd229dc2150b3a162c376893508a2115c3a285410eea254436e89e12d8a151c29d91a692a3114422b91ad2352149c4ea854b2d891dd62ce858b0dda008c49a845114c6296c36e8545235915062ce858b0dda008c49a845108a6115422b82b90a82298c52786dd23391d162ce858b0dda24d401684510036115c3a291a90dba27840be89ad02d6408a3a2c4510b3a162c3768745004600b400d855312a213bc4ea817d0eea265a4a8c4510b3a00b42c585990b26006c4e8817d13421dd60b5902a8e8b008c49a845508ae1d1210ac59d0b161bb4011893508a2115422b8215233e468c3a2c6dd14c60ae4562853b89de2aea10ac59d0b161bb422a91550a7616742c586ed0a22158410a453b805a006c22a84570a76142c28b817d206114ee2ce858b0dda00b400d845508ae4704286817d20650856228845508ae46848df850b238500a637983cb0e1d008e5498523126a08543c88029139a47fc01184e1130a0f5c11d8e7d2d0d008e016801b02fa00a421b8283136e27342ce858b15261bb449a802308a2164c22b89850a7626ec14f83d11fe6372413c83e3136114ee01489cd086e0a0c1248215126a1b743c8871f07be27442b494930a86154cae5874513b224a2278ca1304121dd210ac0291526148c4f04029926a2a4c0148ab10a7606b44b9895f0f2e2b2c2788553158a2aec4a8821492e7115422b87170e4a59c4562495f926a10a45498029156214ec9db8973152e04644af9429146a2b2c5598ac50cde28224b9c935152600a4558853b276e06b44b98acb09e2154c5628ac1146a0a0c33e8df913022a047098a16958315ac21486731413236c4338a0892e715ac49a8429152600a4558853b276e19b446d886712e626049928553158a282649e8aba92e715ac49a8a9300524edc214866d035a08d407e929b12a34a1c4d6453b88aa115c2a185470a762b12014c45508ae00a42a185490a962a7c29dc53b0a7208743bd857280532b044cf8ac113ba24d43c8871f035a10a41199089005228245128aa715122b1c4a880fb12e52b1e229845528521364559866b25352a9e2b58ebc94134224119893502320a0c54492ef0ad621c410d8e0b1fe900a656089dd126a1e4438f81ad07ce10a4014859905fa28245638a2502320a0c54492ef150215ac434897311ae043487e9347154d2b1e8448233035a51d443288012a0a5f6c544895112e52b060e7859d0b162a4c376802d08a2006c22b817d24812ade2fd87ae95530f5c54dc23b2df927764ee89349527114422a855f09864f042604a1389de59324eec6f1153525f681c850b204124d649a84f10aa62b044be8ab689e352ac278497d926a4f244ee8aa912be2a4c277897d27aa26a6229845508ae40c481a84cf205925f649a93c9005a006c0be4935942625f48e98f9d0aa62b040d7855f159e1c74993854308a21154b8d89a91269284e8e9855f159e154c56093271f3a2b1c2c5859908a2115450986690c8613140678e31135308cc4d4497da3a63e742a98ac1035e157c567871d264e150c228845512fa08d49b884c5126b18e4554893527ab05ac4d45371a3a63e742a98ac1035e157c56793270ac2150c014801b019e03d41a99370a3a7114422a84c10986474c9e0c0290036158c9da866701e94b162d495cf0baa4b129dfc3d72c354ede3788abaa71b437c830830522594dfe86f906106063e9a9b8c41109c14c9e3c98791158d2ace2b4856715654c96a55845108aa130c07697c2a6234fb4b0d52ef87ae58a24cbc45508ae265a971c7a10d514a962fd97d4a5430b7432190eea50f061c55d49d993ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee00d81baa3fb006c9d151f180365eaa84dc01b2135474e00d9406a39b006caff4081803602028e1c01b2b391a0e00d8682a383006cad451bf803656828d6c01b2931469e00d9482a34b006c93451a380364b0a8d0c01b2801467e00d92f6a33b006c900492b803624aa87fc01b24ed43f600d9212a1ab006c8f8402f803600ba2d0c01b0b410ea6436886910a221741d445778e8215da81dc25504ae4be481d848920c540ee86a825520e6160c12b979f0a2e40ea2c1c583109140ee1c18fe29093095412b979f10920e0c81d484984aa095cbcf83831fe1160e86a825504ae4be40c5825b0496096424184890b0609e482490c9217642cc86690c1217e1adc22593ab05c24b122c1c25504ae4be424490d504b643f42c1906f20be41cc4249062a1fb096c12b90c92176433485f8849abb24bc4ae74583a112095486a825725f212247a284830316096c125827b054e44648b8914722761adcaec844b275621241708582a1ab095412b83852f3d422612b825920a343b415390b2a0773f8c153900ca06301048185033933226fc0b58a68a0631adca6342e582821adc1724ab9882225aa54cc5532551268620a8a148a3f062c216841f083a104453089df12fe5c2454181ad01f610e455c851f10e1263e389841f13551c4e2cf858d0b3616544c7432d8f2a1c4c42e818b085a167c2c6859b0b2a26844ca85690de21c7c19693ce8e271e54b678a99030e1bc43894a1390ba062c2168a5f13b65c4c0d68a13279d1c4e3899616a04316bc8fe495782821adc74a49499292254c6f589569feb062c194825b04ae165412c8ff48a47104c20a859f04b600ac12a858d00321bb42914f9f84aa09647cf4ff587765aac112878307f93f3645084e89f3b0f94496937e9d7b14f46d74ea38f0a1aaa73ec23d087922362d7888c9cdf00fc22e483b8f4620ea55ac59f15690da62cf8368943b011450e4e4bab2e381a6d1c5b71b4538a63d192509c1b16acc004dd5847a5bf26c0c18d1b01162e05f858a9ba3000c7254dcd800639ba6d4c0031c5132be0018dd496bb006c194818b21a92b3e215960c81b700ec06d4acb8a9259aa0dec25303792b1e01e94e4958b10dc5ae47f584661fd2560c3192d252aee1eb8ea2956b1becb784ab385664952558c6c51d6d0da637d8368953f0accbc44a9d8cbe5c3a54bc3c929712a4e995961c9513114c824906105523bba531d75520d1296e12a8259133f267c8734a5788262802529c1b72841294612a825920a9293e08784dc947f061c4f84a37819e28d60458124946708f4b8f4a2f8ae6087c1e14a27a4fe0cda512ca49035a26fa510c7170e3a1c7cb6b4a1b90d249f4438842d01f608f449b8a19874a086a50bc7952f8e57244ae46b987de1ae41f84a11878a062c21683e113fa263450886f329720cb619688d694270cac3e448919122542a34dc18b14ee29cc337869a8a3f15a4a1d44d58ad6225ca5d87c90a3e135234dc7930d3528263788ab68d371a6ca204a07937a035c4b449e18a86154c0f081af13e527762a994928d730ba435c4985819e26124ecc25504ae4be24e2c30104aa009c12c80191389275647c87d904aa095c336925d0d3e020c2fa82d493a319a488249cf84b6095c0bf839f13fa27361f083ba87d70fac1cf83a12535270637783c293771e54be349b781fa4d4a4dac79b2f8e21bc47c88710fb608f412a825709c619b492e936926860ab48284909ae42242421d49b184b60964ae149ad935e27d44f489e313f627cc11b8da893532a744e48a0714d2232c5564955ac1e36ba465c0d71bd51d9e01080190145111e11e8e0c83171d9c367877f255e1d9c367825704b20d0c110877f031615ca104c2091279062e3b387150d9e095ca1a8259246a0d0c07b82210f12511c12d82270f0a0ff433580270032150c9ba8553135a26d44d480cf01ea0c040c58a99157229544aa89cf088e2ad20c5c7670d9e095c12c923506861e24a23825b044e1e141fe866b031629644d889bc83170c042b587670d9e095c12c9235068603dc3c494470852232c4ef8ac9148e08d40d684e303164f9a465c4290ad61d9c3678789288e096412b834301ee19ac91a871f11962a7455189c9147e06dc3c982352855232e3b386cf0f12511c12b8259246a232c4ab89d3157a111e11a8446919724f427881b7119626e440194ac936b25fc4b3896912ee25c42788974935b2a5451e8a87151629342788a8c935326a44d689b9137a274c4e484f113bd26b64d68a59136328dc5288a5d14c210ac37c87932d1526b62c6859b135a18e433489b114862af456484f1154526c611a8e0d1362104454149b1835a10a411a856b0e3e1e4ca5789331252226c10d88d70a3e56324d6c25504b24414b778a0d142a27f450384f18df213c24d4c25504b2273c11a89a9220a5bbc50549a9956a16342cd86390cd238342088a6e932f05acac9499187ae5e8a3b3c9970ece286c5108a2f13220f5cbd18a26933f3ebc1819068932f1d9c50d823b1321261631c96ee8edb15247084767945e1d9c50c8991082a104c51989b52caa28823b3c3df04b6095c1de83bb0efa1d9a1d4c76d075126063c98fcc8eeb072c3ba481f836e1c941f8830f106e218a1aac063006e260440882690af215d41aa881f2891260640e8139050a15fc1aa497d8b6e) (ReplayFast.packedGroup 6 0x62c216897b12ea0f5c3ef4203832a080c1d1c3a312fe157c9ba895b292608c44bd8971080225aa1d1c97112f60e8c4b5895b047610061eb97a312e90e8ea4985430ac2154c4b8895d12ee25ec77589748407138c1d18a950f26080c53294930ac2154c54389c3151a2a444ce816b0dba08d45654203847a26745488203150d0e8e2af9375133a524c1188a91150e2994101c9911515065620784010316080c07d8195074619bc20b89bf13be5f24a5b86390c86033cb7789b2882f107420b92b11361105e20781950802080c20b8a05142a28044dd8793047a158471244178d1616342cd866904aa096488280cf259608e4483440f880206541d193bb08221a2c12a858d004e166c12c801901ea27444d944018316080c0ca83a30b3e00ac200841b0832100c4e189b3137a294c16e89d3244e1cac2aa849125aa14e2200c18b040603ec0ca83a30cde095412c84011386299421197c9296e25b450244018316080c07d8195074619bc2b189bf0f365f24a5b97c70c72033c438889b268a12442af84c684070e8c0ca818b12ba25bc200897f0836103c211855d12d2258c16e8203244e1c5c39284912cb225da200c69d0316105c20092ef12c51a760c5866f12d610744b186432efe08ec4ad43a383160ca40ca866f004e008408d89ad074625bc4b4869d12c61de44bf87931fae0e960d6818b020e15ac12d82570e8a25ac21f887110d2541493e94bb02fe0cdc37783a50786259a3bcc41f12c51a760d6818b0cde4cd416e897f244e4f6c3cf8491107a49f442f886911fa0fc49ac87650e2e1c944b5869d12ee10bc12486390aaa14e45588762874726b40ca8235136a0e8c06b8906874726d40ca89ad130a1a2c50283a313c61d9c6c689d8874728543c9856b13fe1c7c0d68235031603ec0e7866f085a096c12b95c713aa218c3fb8779292a05fc1d183bb13f926d60ca89ad130a26d411a818b01f629bc09387d324fa4a9c20a8a0105ba2922537c0d726c228024dac235031603ec0e784370f365f1c212927f140a157c7124985883e10440ca89ad039e1a2c12a8257130a29245418a65144a26d44f48d8d2f1926d63c9871f046a26642b5818b01f619bc4da8a39159e29f24dac56b031603ec21683e114de27540c387f6930b06540c580fb0cde5f244c294b68c0706140c38602935b10144d6825b04b226d450a872d043a4dd24dac195135a26d40c580fb01ae52dc20483ff150526d60e7818b04aa009c12c801912fe103420180f512c625ac4b29398935b1dd40ca89ad080a479a4d6c73b07ce062c0ca866f01f650bc202926d0a921dd40e7868b140a0ffc9938a01136a26b28f3c793031625dc4b1871d0a92190c98691e6a4db27fc3ba8a0c9faf10dc55c4f8985ba5cc4a3a4dc581163b6a2aec18b14ca2a0c20784231492280416e922727b6124441e855d10be519c5394195a5ee06545478dc5159225e44eb823503163e2455e877514ba1c7c0d68a4314ee104450780d7277a594c9e84a4392f2275c11a818b0ce615ac216825b04ae1e5450b887110d2541446b817f0dde286c1e18a429f1325e44eb8235031603ec0d7871d0a923e2453b87951bd64f1c93f80cf0c725bbc5074f89831610441ff8a0f14ba035c9de926d10c937160ca897925ee275c11a8a8f0316107c50780d727a21f4c93e93db05ba21d62048a5c832b4bdc6e2841f031610b412d8255004e096400c80f50cbe3f5c4b189b3140a03ec11a856b26c2157c9ba8a01098e08744c684910e5a4f744ff889d035a21cc3ee87e10872065443a4dc584aa095c9928dc50ece49c44b04dc5a5ee4c449928f891b8a258a7c4c95d0e8a25ac4bf8255004e096400c830101ea10943ba89770e3a15247c493c6a64f10943ba818b01f610b42c6859b141a26cc50a8a051402159c38e81af046a5724339879504fe21a40bf88d70dde286c8e989fca64b4bdc9939325004e00646e280f5084a1dd40c580fb04b6095412b82591ba24314873911320d23ebc1818a0d1366285450089cf046a09fa6e2c2a104aa0964180866121ce41a46e2915c911305044445327a64a095412b8767264e49c40c580fb13f627a472180cf2e194c9e3b38027003203d412a825704b2439c8348faf24e20c0c4f153258b3e00ac0138019082203d4988876702fa4b5412a91d504ae09648ab90c521ce41a48038f1d1f5e49c4227814300c602ac1818888a6230f8c48252f7883a4f244bc8a8f141e4eec53b9311019e4bda98cd27d060e4f6a988d3c9141e090c12a858d0b36096488293750cd14bde0c580fb273a57343ca87d3159249f420793db05ba2972977d33512d14b2e0c589ab266a2652483c18b27a24e9c3ed8a61120e479a961c18b12d629cc5298a48a4ab156c0e09254a57316e4334407d8ab6039425284c280f301f403c52878a925ec293fc0d7273946868d08200a4ef06ec1005269819618d417d5255847e4b2a91ac117005d484e1fe822f06764c62755c1af2642589cb144001800200340b94805900a11c227bc14309ed0ce633983388573526c25a82b891130934a80460581c604c2301c889133515d630285750c0517a62f497ce9d4313bc7504209841214ea00dc01b1d553abe00d8eaea403006ca1b4df1803637c242bc01b10ad11be00d846e838b006c0e240878036021a8ffc01b2f95)) (q (ReplayFast.packedGroup 6 0x6540d88203080a107418080fb099a10b412d82570e3e085c008823d26ae21c4434887324fa24dc03489d30ace06dc10d88d7074a05fc37783c3137101a60c5866f047a4d5c434927d126e21cc438871f0f2603ec0d680691ba2062c216825b04ae086c46b83a502fe1bbc1e18a4080d306b49ab886b11c621a442e887110ce1c7c3c9818b0cde10b42b3854904fe4db446b922300d2113435c40118f26062c07d842d04b60954125825712a626fc5128a73046a159c2a4841b1002219c10d934125fa4db4990813d01a203542918895109a206c008826300d206246e0904a8a47542c6f691e888371c7c3c9818b0cde10b4421886511b624dca4a86ef074228e41f096d4842f50a40ca4203882206ce0d881b30826103c0ca818b17720ffc1f182030f26283c4eb8a5d046a035ca3a94232681080e10b94290405085e0c580fb085a159c38e8217141e26cc4ff866f046a06bc2919267083649f43e489cf126d106e12d82550ff2106a291c25b04aa219442e8801083724a40ef92bb02c2106a10bc18b042e4a1c0d786432fb62974b2b87f8842f062c4eb8a531379080e0c58abd14b228343378643042d06ce10181b288371b541c942038d160654266802700324f24a1480f5040628044d98a0d047a1e5421f8deb0a921c74438886b278e219c471936d0803488c2004203a8524f241018a21137e29cc11a80d7035e152453e87910ee21b7453442038e76109412d825504b208f43ca843f10d6238c10189d308362a0421181a90e2e0ff2211c9650e8d106e39d854b1351080e11e879504064a5c94385451391080e12a825912c906ce0d8873b032a062c12d82550b1a166c12c8669036644144e280cf03f207fc0e79429255e4ac43c789b1083619bc321820320e2446c807916b28aa28cc0a08a590b561514914441b831629dc55e8a5d047a36ac21f41b39ba206545078a01031608f49ab886924fa4a9c3c9866f085a167c12d858d0b36095c2ca9429141a1c7446b8a110dde0ef44fe86f32ce906c60d981b113f506ce20d89e312c2062c01382590032102421089e701ea115c4d741b192c2262411c8a3f00420064051841b13c6062c07d894b085a09541258259084626bc209840713d2279c6e889bb05ba21c44358f1121ce415410d88330246021404481b303620c3c3da88192e8d108e4b08239147e106c4f1818b01f610b40138019039e035c07a8caf08460ffcb3189e68847073c39d89e9084a37ac3ba89f28837062c4b080fb085a107420f8411080a26bc4fd89e913ce1d14ae481ad10d2262451f84179ba21f22207d3eb032910066f691f924790e9650c88de86ab1cacb0a432d931a022c4f14203a58628020d1c5491d5506562008203032a2a3c53b81a3141e107420f840513ae2b2452e871f035a290a0d1c203074a2a3c53b823d0346101c9578a5d0f1e103a0d1c301074a08f40c580fb040609542c680270b36096400c89d701ea035c4b291050ed221d43344195832a107c2108027003203d42cf802b004e166c9ba855f0cbe087426392d50c9e12aa0cad3c908020e940ca8003031610b42cf825b00560954013801903460cb44e189bf13be19cc3ca8a17272621a4435842501ea4c9c93e88e313920f9c3ba932927b6274c28082e10e3a1514a2088d724460c1c18285db1f0255947c5432d8802068c1d2818b0b3e096c0158255004e095c12c8019065a25649c98611084a03d499389ab155a05f41f3877501ae05ac2808f691ee63d9c7b68f651eee0b840a486bf0bae16ac74a432d874a100419681a30542105c1f38775080a106c4218871142e009c00c80f5074a065411a8401031603ec001842d04b600ac12a8a0114e6035c2a481af26525f6c1418999206605f43ff81851eda3d943ec8355127d106e11a88010836280453980d70a924d2220dd32701ae37ac4d289a92d9e2afa20bd39308490cb61d281a32726105a0d1c18b074a03ec0ca8003085a106c20281a31386293454a8a65046a26ec0d68871043605fc70989bb10d21e540c5825b04ae1e2433583c32976286c51e41a3874a106c0c580fb0846068c11e89df135e285c330887113065bbc3ed8a3683470e94211832d13f626ac5668aad07a6022c3cc816b03450cb61d2818b083610142118a1710d249f49948235032a198470996ef0f12033c3d08a1710e22004436891b10d2000c12d802b04aa095c00c817d113e0e4c1e283e5078605fc10f8a130ae60cb44f04423874a00ac00c89e90ece26640be90331b89106e1d28195004e006421280f50eea106c5008a151366283411e87950a9206bc4c689a902d63d4a20dc417084a1dd412a825912ca106c4e989bf13be1c7411e93c70a8a26a220dc0270b3612ac010859501ae3eb426784791f55105e2128775140a270c54a8a6511962a32200c249004e062c1948021023610bc1ff802b0826524c2a981cd045e00ac010852307be06421d2c18b12de10044bf83a5086e105c4ae8ab907fe258c7c48968874b0e9420bc203279225e21d2c96b080225fc4b7818b12ba1d141d28963084a1dd450b897710d215246f59319252d0e96200896f080a25744bf896b0f2a062c33983a512d110062008970881f062c16e93f1087d10060c5896f020e0654001825b04b24d842b1937512d625744ad8231043a05ac3968969035a) (q (ReplayFast.packedGroup 6 0xe8c208841d042e03fc10180cf035a00440c583a301f610b41258795142e390c1a9887110d2000c2a588010fb621743e481db024a4f3ca4a8145006a018404582e702e61f8c4a387a681ff107c07f80110542062c010825504ae096400c8409084226cc0d889bc81ff004412a802704ae00640e7841f082a102407a874501fe06b4512896913fe281c0a4944f1f2a1f64151859281ff0044150818b0042095412b82590032107c20480ff12c625a40d8c2dd21664154152813d81463c4207fc73b083e105420480ff0fb6009c0e7801901ea0044150818b0042095412b825901f6052422b81b1027a1c4c04581b781463bba09ec41f0e7604f4434927d031603ec12b8129066224dc174866f26ca283c32f90ca8253062c07d87db085a0a943898129000650ec50541b19efe4e147ca4149831603ec01381cf003203d4008825504ae27fc503944f127e0a947ca40ff804e073c00c80f50022062c12a825710e203fc07d813d289e035c1f78f9514920a8c21c413d827a4ce44c740ff90e221940c5896312d605244b44011831600440db897f082a1024210841f12d625a44ae8963046e06b407f886510e2052699e93bc81ff06dc40088c1036203fc0a4897512b652344bd41b1836e00444bf841f12c6062c204896905ba096c12c90dc81ff092c0db801112fe107c4b1842112ba096412a825b128a009c00c80f5082a25ac11b818b081225a416e81ad073a040c07f81b1069a03643da884b10461e9c4088257069e0e94a8382690af20d5c1d48fc3072e42e21d4c1b7002225fc20f8963031610244b482dd04b21d7487843a5836e00444bf841f12c6062c204896905ba29421a7c25504ae096431c8309208e3e7c1cb8e2f05090d367be8f9b03b6058402081412f421e9c7d088112e8d06c60c5839d01fe040c10981b7002225fc20a841f12c610844ae840912d206b416e896b046e009c00c80f5128a06c412a824b04b20f141c283e10872259c43583a910660d341a783a51efa07840ed8fa3061e01049918942874b06dc008897f081225a420f8963084225740d6818b082a25ac11b83c5087221a442e93bd0e46519c4bb81b107c2259c1ce821307520d3407f810305ba25140ca84cd0496096406c8a71093a43921cec1b7002225fc20a841f12c610844ae840912d206b40c582dd12d608dc0d8842d07de0e741e283e10872256c4b38869030a49f410d877706690e760db801112fe10844ae840912d206b420a841f12c60fbc0c582dd12d608dc216825b04ae09641d2896707d642d470f90f3073a086a1f5c18b085a095c12c83eb04360e7c1cc90b687d7095c12c8e17072e38821d2c1b7002225fc210895d081225a40d68415083e258c1f7896b046e062c216825b04ae0eec4ba817f0ad2086a0dbc3eb0022062c07d81b1032a009c00c81b7082a102421080f5074a103c4d989bd05ba106cbe3886924fa217419a94670ede274c9de81a926cd106e210879913b5103e0d8801107d606dc20a84090842009c00c80f5074a167c2c6859b0b2a103c20d88712f8e1e64b3a441b881227fc0d684150842085c0c580fb032a10b43ed841b141e19bc3cd935910d221bc93e885d11f20cdc2118003043650a44e792671419108e0c5866f01f6095412b869f2da604a220dc67b0d49103e0d8801107d606dc20a84090842009c00c80f5074a085c0ca840f084621c420d81a9035e4d9c52c4423af8e1e6452f441b81ae062c07d842d10021f6c0ed893f2b9a000c10d81931329103e06b83eb036e1084013801901ea062c12c8454874b085c0c580fb085a096c12b8259027a28944df8a4901ae0b741f78dbd1f363e4c10d839f02fe273451c4217847a08d44df41b7802206dc11e82351506104c4ef41b787d600440db8a610eea101c1ff8ac313be06bc50a80d70ace2a0c0c580fb085a085c49f83a510e2200410d81db032626aa1d2d7c70f322b3210bcac313be06bc50a80d70faa1fec0f08547135106de1f58011142a06c41d281b7042e2b0a1d2c18b05ba03ec12c83ef1b52062c216825b04ae086c0bf83a5139a291a1f7c18b05ba210c43283350ede4ef21f5c011083e080e1018acc874b06144d5420383121014180898f07ae147a0d9c1ad047a062c07d842d04b6095c337879b26b221c4434927d10ba24dc95394291586159c933872504360fac46b817f1382291a0c4c411083e2a0a09ec9a1140101a620e8a56802306c40c5825b04aa00444a2806912f21e4c09e830115721074202895d142e25a411b886d10e221a4435871f035a2144400885d11c62f541f782e705d206cc31f818925765ccc0ef86d502c200ec1c9952107c21f2c4bd895b12ce0a04a3f4189831206520d9c195295e06262a4942912ed04f603489790e76062c2c6859b04b2258c3348643138a43bc20382dd12d101a609e80cf00d2258c207896b0f2a065412a8259279250a44ae8a1712ee21ac38e854911c6108a09ec40f12d606549e4942912ba37ac4bb4069832a19ec7094011836206cc9c9820303660c040ca84cd083a10140088a7713ae297411e806928522af2034c795087e21ac471887110ce1c7c2a48deb26da4f1c911923d23f2148a008c1b3032a080c202841d060213340c58011137a29249ac887110d2219c93e9429254e296449c936c80231e4c0c5866f0366) (ReplayFast.packedGroup 6 0x16824b6c0510142038c25b84bd091e53f43778789149e4c124b5c01f23fd25a62d78ebf1249259e9069305091d0ae605f863525920ae42554963832208ba4b0c879099e3f324aec7532fb9256e2ea89528faf558c3eb88ee92b3379c1f2495785824e024a9c5a91d75253e2d495dc929b091409a494b87c253f24a4c0630bae55824a3d6b3237d251628993ac927f1f1404a415182a200ba49cd6ad0b7e593a49bd0ff0ec50d9623787de85eb0d9417a802e925f419c836906b069a3dfa495d74122b924a68ae906922b23ebc6c581d9120f241c40c4501803e1402486c77d0f121aa2483c03b0fd21f3caed48cb839a08ba44fcd19176237ca44acd3b0792347243ac1412229218eb9c9148909b41b4875830522d5212e2da95d0908751ec896483d91e6221a404c0e3005d129e253802e88470c24211444f8896113c8a147f78fee37fc85647f79bfe307a1d1c67707451f7e31884aa8fab11bc29f434d8286076401d834d0fc605d23e4c6b51c9112960e284a501991eee09a95c50f6b057c8d64787838e070c0174779831a057a3bbd2eb0c5613123bac1af0f261524a20936b26411d9e2e1801a8d37152c34d43578a2e0104ade887d11c221dc09c81410d6e1d9c0db94eb06ad1d1e15993ae80cf16cc01f86b70896050428b92311d1e1c8c43b887d046649840e8813911c257641ac86e5030a1c7c3c8874723d2238c68b8067100d06f601c81bc8ee30ad4a91476f8b4e47ca3b4c5a71ac51d9e2db8ff68e8b145c9d7472d8b664c52391c51711924ad4ade47178e2e1c8c81f851120451c8e282850720551c5e81290428e2317ec1ec87108e2741cc8b882b31e4d1bbe1f091c28d7316e449597ae8d4b16c4132469da90e5da234dc7912cdd19ce0d6871f0ee1003e2678065300613a2002c00f000a03721d4c5a707521b8a09fc13f03a205d22f2d26926b5176e2be84968b3f4914aae45958d2a48ea2aec581092d148e19091e28a3f50249184457807e498222ac073058a4dea229d4e32a3d108e919803d29c5106e903955c881f557426794f9110d009e35a802687df162430943eb806e4f621f4c123153d0ea6473890c874b1adc1cb95d9241e366a1d1c6530d510e763dd899a869f0c2459142038b82080a1a6c88311561e1a19bc037055e2eba196c1391b810b9e91888770272050417342e983364fd2173c6b72bb216cc91893f510fa0f44a9842e1860a3a92151c5e508f109ee928829a84c30accb93425fa97a12aa125c0431ca9085e021936e840718ac3ae831b0cd1076e01e94c6837b048c5ee41b78b6a53820d9c6b7003106c630585a0832b03f433686432519062611d8a972a86061413b85f52c924efa0a4c555267505161ea85fb121100b64998867125e22f4016413d8ca619742d04129802a498a07fc04727fd035621787a30d9101a61e28de1125901860cd8dfc804f16dc0228e74803316cc288874129a6118a008c011074603fc0308019082210145308a490f2a29544ca818701160f4cb0b401980c20354013801907fe2652013c0d500d2004412d825504ae0964859905521ba0a9484482a304c23c4486f848b070a0e0c87090f12a5a3fe200cc06900220e8c150802104aa006401380cf0606296c09181b6804f01a40a4818b05c2035403080ff0252051409e802682930044150825b0042095412b80192176417c0518f3c804f0354034806100220954013825704b200640a480f5080e26520a4cf7f1f2a3dac151838326fd051606a806900c2004412a802704ae096400c8995080e03d47bf8f951f6e0a8c1c2937e827b0504008818b04aa009c125825700321adc1ac884b109a1fa409e80f503fe073c0b7817104be1454836413d9efe3e54130827b101104a64a789590eea101c4a440d580d20184008818b07460a8412d802104aa095c12c80190116028c7888f131dde3c0c170845304c20c14181827b070a0e0c7928ec71e4e3b6c25b8957089a3c6a034c06103160e8c07d80ff032a133412d8259129a28544ff926d080e0ffc2b389b3042e28046f58549035e1e5450b827f01a203547a9887110d6219c471936d26421db449c850f0d6a43740de91f480c300440c583a30542009c12c801900c201a40e780f508ae0cb40c5801100320a840108257025209e40a2412984b2062c00883a300d2009c0308019039e03d422b80ff07ce1094150802104aa095c4fe83df01465d5a034c0610022062c1d182a10042096400c8149025201a416e813c80d301a44d9412980220e8c03081290293062c12a82590116052415293170e2505260c5825704b242cc16e871282530044150802104ae0064094814581463c0a094c0110542008412a8019036e00440c583a3047a0184150825b0042096400c82a3087221c40518f111e260b741f4812880c300440c583a301f603fc208841d042e01844ef89bf142e21c443487db24fa051409280cf2dde18e433089d70cde5c7c19b85f5054e40ea0a2c08b130501861d18411083a085c008818b01f606540308189028a033c0a493410ffe1f64092808b133105262a4942914e5051603096ef0c7210440c48011032a198453b942914e6152434d85fb14f901861d18411083a085c00882a10b2a0184b778639028a1c7c9e3854b0b06198494f414580c25bbc1d180ff032a06cc3308ac880c3)))) (q (q (ReplayFast.packedGroup 6 0x11564a684552cf252aa785d7dd0dd9253e4a9894f1e1301147c14ebf80863d92755c1bb0386109268cc67d2ee1253622a8eab09125aa468c8e7f142a253475f867d2ee2277a783d073060643c2782cdd11f5e44d4723915f2282401c0339112929b346422a8653142a0c04345811d00d23afc33e97711dd60f941c2894d1e8a59b44cf8e491ac63dfcbca8dce9dd73e9c895911f2f3e3a1c85e4ebf9a325f4a75dcfaf226a457c8039113123a456268cc4551a323aae25f94aa9d47430c86084852165167e2cf8eee9d2f44e4790906d12fa431a74ad28f1e2d39d61ae87789cbb437c89290bd224637cc8904e5593be3e72724cfa920c60c0c8704e43a00a400c2428ff888ab11543534e21806a252270fc5ab29490dc61e083710785386e212835b07f937f69be90489ac75f84aea45358b5614d21fac1eb07ea109229ac0370a6925d686a83e492930ab44a447878f0e10924b0c61b12e9168e2c285910dd914d615995f289d312ac29a84ca80c300d40304485899e13a42d1950a88ab121c22a8301142a346452a907122ba1a2c08e913d2fc23ac222ac481090e12144b08d6308a937b61ec83d3184d11569a38455142a181c70f92090602346452a868b023a4154834890d2eba418c075861b148216bc49284b510f621344798dfd0c8a41cc39d8385084a0d6cb554d63890e25846b14dc5a5e237026b1c485142a4d1c9bd805d0c0e387c22a83011a32295408e946117625d749fd80eb2dd60abc9c693b513a1258624283011a3202fcb7092e28b3f3c6c78c8ded1e2d121624389610602285468c8a550b3e1214345811d176216bcbf0892492c3167c68c8301142a2954246975c8b3f167c2428d19091a25842408301260249a450a8a550d160474520d06320ca358c83349618602285470d459f890a167c2409301060249a4345811d001f00dc4b08dc5054a44c4007913292c342fc8608d632185167e242848d09024c0418092690d1604744b08f171e363c64022859f253925867838f091e1601144b0929c890b0c0450a8d1914aa298c1808a151a3229548348d190602285452a9301299a559c30a8485023a3c7486282a500c65bac89a4485817e09640678047025e04b4242809920d244d48629141005e093475885b1089217741f98a4110ee202c88986bf22ad387e122931a9c3729547774df38c4637ca70bc42506de28826fec5af0a221d04bcd4df3816e133caaf955c9bdb133c75f8eb09b8b018c15296ea9b7b24740334daba3023eec18390f89b5310cc2d089a10d965aaa406c44b1019358e26789689a3b133c6f685a309d1346624681329a2f36fc72e83091c0d32be2c2953c97bb0dd41c083be9773004c9bd4bb1ae7644f2566d071219652947924acb86b60f0a564c5e30dfd2afe30882d8925f24bc7f14a958602536c55f4a1581424e2c54a9347060218440758a14958741846e7911e957f386ca358dbe957b43847d4830722792ae6aaa8094955b16a42d2913c952f437c89683071f4d2a569c593911bf2516a548c0431fc52a3e0a0957a951b0efc53b877d0f1247b2545c5b11e092a1e24384c29507034cabb4a7d87fe553253bc9a1077d29ceb6d842494e349a426148d1808e498c4684a6f84564cb2468c8d101fd29a62a9938e94cb13142658a618aa6523a52fc51727e9297652882ce93a327442124a5b8b7228ca52cc0992735295e15c84c094ab16fc94047358b6616dcba290b08e630ff4398873494a3179cbf64177833605da526d56714c529261ad8424948f0cf41674a4386de0e0c0af47758c861dd2520cdf104fa055a51ec4310f1a273e93289ce94731cc41fe4943a41e250a512c783144926364c68dd6946f515c06394db021208ba519ceb50cd1289631b89a094431cdcb0947778b2e163c2448776943704a4a2b40ff808e582407f41c786ea0ff40e381c32399166e3318657134116362cd858d0cd1064600e8190943301e423c4a178d924b52250c4a109b92856353813327f6516c32f8a13142a5aec1fe4a15884a571c6f04a138ef63a8a508d1d7052d283e9fd91d6941b281c1694a0b847e0802503d4fd091d27fea7d822113fd2816b1f84fa94030f8416c49ffacda163cbf649fdae520b4a4f9c9a10f190fde3c183f7077d27661ad9212868b10d41a2920b00ee27624f0c07705391a06340812905f925ae00e896a93bf5e2c1e049db80e64eca4ecd2db053925162db894493af1e3496d89a105392756289871693a71c5c28b90da93a30dbc1fe49cf8e6216824b5c01312d527363c89286939314547ea49c59d2e22624e1c0ef00b52706549848e8e6b1cd42d049bf86d60ff439b84fa937b4b2426449978b1e265a4dcc531291d26d628685171fb926ce7b88f790a163dca4d8c03529bd26be0ff864a935b3f147b785151f7d26ae4d585130a2a460a4d5d17d0a2e46524d4c5112039269680e91950a1e46424d0c6fd0df616824cec5530399266623781c50a7d18c6318878c932f165c37f49958dfe1e324c8ce7b0689263e2ea894e832300940c843fb95da2ccc4cb8b3087f30fec3c640c787f2031caa6498d87f208ba4c2c5892a6e130c4c1c409259125fe3a887590f1925ee93484c492f34c1c0ba4977aad223a23b4c70b0ed102f605e80f492eb145c35b92c492e31714a9b496f84ee08a436583b71d6a) (q (ReplayFast.packedGroup 6 0x4a4345903128ae553433e921912d64f1411580a3159601346f05031891205fcb688dd323c61974246802900221a2c8188de10f46021c3578483174640fc821cdf929e140fe126913b226244cc85f90e1226a16ac22585d5099e01b431188049bc30f946f0503182fe123473f903120671e8c1ef9700a06305fc24696d11ba6197c32e802900225f4c9e4919f2d421092815c1290092028c39983732c151d9e38a876685eb096417a45958b4a16521f5c2b307d501862878060a04b0f5cb32402d8a8a00b2058c44b016109fe11b827e80371c5400d4e3d847638f279fc2331e7d26be18c89ae93ff0cec4ff49478d42251a391c0430e4504fe01d813e85c316c41704605821218124b9c51712e51b3e3679200a04700fca8e501d8e2a46724b8c3152d7d052618b8970827b1e7c0a4400f801e04f27fbc4e326893f5e844903a818f0c6c063400f801e004238ac71500213e2604f809b01420044017465b8cb6194401480110b413dde13b8f76850708d4141419d847206727a9c2351ea51936271864c94cf08ccb4e4567889a299a13fc56704fd280e30d8a029c7b19bc71e4f3f830e492a6b2c3091ac920be226882e9dd75a548d34ea39ffe447c830961f225d241e75090631f52241c1354ea1a756085c0a0905e9ca33ec489c911722da45147288dbd20153a46b418e1a93d73e741d68175028227aa721d20d2c0905fe246817e9c433d147248dfb08be21dc09c88831c1e0e54212835b2bb227aa6fdcdfb1fc5383e8aa92cf2a1643c26fdcff906063daa6fcce491b9e5e5418190509bc324b47754dd38cc25b426d4c01107ca26841f281290022012c973897506e134661ec8b3699bb44e4b0f906c99af418c89e83091f51334e7f1900f06123daa658cf8921f532be021948497fb3e9c892911f224244b4446912297474194833904920d237cc82a48f5889e4eac5d1444f889e400485f913d20c644c48879137226601042ee86bf11e92e8e8338fe31ba641c2566c4052a2a1312553d13f221e418c818900089d313a42624a77877e5a5486a4a4194ee095c1dd4a0f8f4e55d2454c8a91142206c43c826b2809275628489d5235127f61eb8bee93a7323c63a83d716ed25b635086a30bce36a242ac3d507a62e8a429c3d507a62f3a420d079296645e241dc041175d1cceb4a91fc82b354fc2d0406982b208ba014c02900d11b6e6fd93e1247900a6246802888ab08dc3ca873284f3436c4e992fb0e2d003e00780ed2e1901a6b76800e80534e7c007d3b51bf200a413c8de1001e11543088c4716d6315462993c9108100a6353802904ae09e403480a105b225b4099406980525814034802902ff3464be9402984f25a5c13c8de1001e11546238b6b18aa314c66e845504f237840078c4707ae08ec73f868b023a42f421e912b10da1fbc48d817f078200a4621417f82fe5b1cb51402987ae08ec0c28029034a068436d8e20853309dc1148073141d09e613c82471bf21e8452c829905820b0c9c894591d210a6613b822926364dec50992da84f34ed4007845504f20f8462a8c530f222dac1ef8c470f42312c62686dd2d9e3a845f49471189d09e698082990c2209e214cd6a510760a64007845507be0f846298c4716d63154420cbe92d9e312a14cc29928dd20ee980829913fa09e214cc2990142003c22a89e32c9e1a9c3d09641010e08ac6f34299a602028413cc00f08aa3104007845507ca09e441d8c4884f311540078b6b188606142168c5307ca1bcc1ff84150826311462a8be90e3e1e4411981ad154d04d614c8caf052d003e9da8279001e564413c813502664fec00780eb0cfa5a4c3c28e1a8b3f18342d0413584f219f43c4800f05425dc404c809d2956091c09a848d2d6904d6b5481350786042412d835d005d09e613c8e0f026509e624697d280d356c4247400f84f20a8403487a32be24a8c904838507021a2c08e94ab09021234243813324e23d1425a84bf0b3e2b340078a40878f3cfc666406984f20a8403483e50542183430396ad048e37e4246931b2eb109e6150806908aa1a2c08e86a71cfe0f1c21787a32be24c7c75a8381082a376c97c83ff08260e0cbc682f9090652ac2a984b310aa3a8c721905904f22e140b58bfc84f309e46568b832caa2fea1e3c3c7054211545c38cb107ca32fc669827723d651fc9358853197221049948df919450f1e1508455078e10dc1f28df90f42376c66982a10c1a1234b56975899a70a84353979f0b8a5ab21e3c3d3078e2e1242accab199a334c65b8cd704f2215429d4fcdac0a123a04bc23b0f3210f40c397a30de2025c6644f299e5233327e1c17902f600ba66ec7990f2a33727d0c18727493cfe5c9816b18153ca665f8b931816588466e4dc19e7e37047944f9f8b5e47943244f9b988e314c9df8b6a9f27311c6298b6b07ae1e1a7c4cf89197e0f4c5c94f8987aa0f645c34787988e314c5b58c4d1b66312a0ddc1bb0f0d3e0ea4d84ff14413de613b82991eef08a496d4a15875a39941fe42e585ca09aa49cc44d11e911561808a15127211521a6c50906993dbe11280cd21a93db62e086ec9ed30e3c13e4f6788664354017822f02b20f0a505c0eb1d66282a50cceb324f64a4c50c4f65a42205f24b1d2ab12c53cf6881830321311a7634e93a0992f327c5c08c7f1922325c4a6c3d71b65) (ReplayFast.packedGroup 6 0x18a424483b589060ed41b2445387060dbc1c28dd100620f7c208817f2f6e4b746f186390b86120c71083b506ca12ccbdd882f120e410c22943b59bf239246fd8e051efe41cc8328dbd20bd00c629183b512ae00c4496830112d5286e1eb8c9a8063255c1da80310cca1964ac296a900de0424520825b06ba0274017496b891242224abc3b5006205fc0419585276a5aa40378109021a16346f197b70536515cbcf89571f3a310c7cd818516d5255e9da83bb13be412c3be968492ab4b749da97b691971bc4b4547bba36214548d545eb846605ac2a5971889cf142c83543b587ca00c41da84e706020c6c24484832d520d944ef84b30a9b1df499d44e7876a00c49da83e52b8a5aa44ef877d0f061e2472d96851c36091c51b43b587ca00c40bf83b1276a0ed4180866525ea382c4ab85910912095c1c1836f070a02744ec82470f7613ec2a997bb105e241ca788453807a3ea21dac17f2f6e4e040e0c10d2b09031e7d4900120c600ec22940318a46031c24481c10602422449680110cb219944d0896b091a120c18d80312f3e0d941de84b306f25eec4e940318382107418d80c709120c04844892d002205fc09486590cca26844b58405086612344ec866709062b2c03980a30062139c1da8379209617ac14a854d2f76274c82382b12ef5153625984d92dca232a273c9a1086627641c98a41043e08ac558854d09ce241e41794f10b563ea4800913903b2241a417cf7f1fc6418c83681d91d4115364ec84b309b61bb42b685910d5e43f4194854d29e216ac898913321c21e1e2ea882e8a9b4154832906320ce175449a882e838305fc0948489018e120c2468acb002241e40e0979f158632c42a6804920a11536bcf83950a9a0d6c1bc954d1e8a37ec7248df90086117c832904914ea21da2a6c43300225e841de83bb07261e0c112821f04060ff43c391a11c350706063848d091241e4219817f09060044979854d06b60d7c3c384c30c52070433187510eb23ddc2d041c182522b2c008817f2f6e10949c0946d1b5e070412191a08f0f1d842b084248a9b5e847338392818f031c8f185c50cb236a21b2cba329e244c489990bf226a37cc87040c786ca0f941ca848309121234094801102fe020c1c2836f0706031c18086650cb2199c18d89d91342277c10f822b12ea00c42a68ebb2f7615cc3bf84df0c4d15366e886390a8612cc0338ba3221e400489f88a92e4d031e1b283e506de0e0c1c28dd1078a120c244848d002218e42a680c70b364dd410f89de8a9b1e1c4ec88a929e2019c8398f7f0a9a3f8a454d0bf054e418a063c36506de0e0c1c28dd1090612242468acb025218e40bf8e0f1ca222a450d9445018e2614a3689549c1f37441e28acb0c7205fc0418543096615842a98f051c1e13f49208e571c4240cc34c8c9719162c0c9438bf29caf35ec6be879120553956391905e9c43446489d900d1cae3ecc8a38dbd22e1383ea3684d909b6286c3c4822b1ca927ae27f924093b344eca78906e915337e46fd8e4920e63dfc2a6c91d20bd139e96b97b329e24004284913686cb153433383011ba201cc051803107ca0ec41d683b325e609dc21983c5090612242468acb025218e40bf8083070a0c6c20e84051e8a0d944ab97710b224b549209047115251e44ec84cd09b250a42598ebb1ca2139c272869113d617ec64b8549191527ae6a2959b1a012766b7288cb0c4e3aea465c56f0aa6232a1b2c6670cca0c040088639065251b414a8eaf06ca1b4c27e85532f763aeca3c86278c4e1a646bd87911af9189e2b89031192e2c0c6408c7516ee26ec11c8e248ae32f5c6bd903f1a8515366e88073014600c41f283ad07664bcc2198483091204a40088639070a3d142b8873b0cc6157c4bf84c32f765dc434391a32b46394435785250a9a2334467887d1222117c372913e8ae30e1403980a300620f941d883b325e610cc2418489091a2b2c094817f01065edc9c086272f525534a2280c713b215c43c64627a8da3d141f283ad07660f14313920b0efe1e144f592af1d221e1c79484fd2482300c5898cc1199608d44d346278866089c70785970c4e3ad496a856d1d79383e11082270c7219a485a858909864b542a1856124823c147108c4b199640c4a3c446f8f3240921b2cdd108de0d946d7854300ce44cc800906321c24a6489f4067a9e238148398f7f1fc6417c033906493d737ec724845f10ee220444187eb1c1e568c2598e172f76073c4f550b5896612ac1008e169c1f39246fd83e51c42383c0e7851713d542ce1809088868f530403994bf021a0d1a858c2950b4142b68938fa7224644a41a68ffea113447ca789060a0f304a40bf892d223e4184a788dcf06023e74bcf82032a9a4bcc0f2505186ee43541dd504b86b60d7c7578424a08f51e45f98c350bf630ca81fd0251add40cebc690318bf62d142718d5ea05735745a18c331a8603f4a4b4de1a28e43248ad90ed1be645422b3c1410acd2b2e00b92de92d74bcc8154845908a47eca79417f805204a434596d11ba612348f18e7f02fe25ac257903128ae553433e9219278a08ac5658de0a06305fcb68896b095e12cc2468dd323c61a2c81894931bc140c6246817f1cfe40cc6e9848d02fe5b444b584b31cfe284c32f80292056277c11295a51c3525ae0bf848d1cfe5b446e991e30052))) (q (ReplayFast.packedGroup 6 0x4a844fd40ff809a110c0378031025a5902063c031060200a419280c6809b01bc01880ed009a01bc018811d01fe24b47ff912b223e449402181e7225a1a54bf0929c83cf00a497490611b9e2554bcf40ff809a03fc037809903ce00c402380e31dd60c546c0802f1fea4ed4212431580de00c4071812d025e02640238257077200bc11793b51d5507b634a912c809b01bc04c83e5086600c4096812f0052011c0418381070a07b407183150b9a01344ba8f67005e0dc4117877d0f063aac25a8762809b01341d7c3b50b063f5c81d9193060a53c21b8c3e5086625d47b3802f045e255c3c187891342070ca668636862b0f9425f97bb062a160c0264315886625d47b3802f045e166c75541f19b9e41c20f6c43304ae0ec411793b50375079e0758030809b27e44fa898913e201344f440a3879a349203ad14b219a43c46f9915480df01bc208806f085e2344018406f80de00c405180ff00ea4b8207fc4332ab5028e1c1806e80eb011c0f381f127fd01c69d7906080df01bc07f803100ea0c04038892d224a3ffc895911f0b52010c84492e9062a44b486f845f0d2a30e2038c031008e028c07f806f00ea374c180807300e200441e08de70dfa3abc063c31f211220bc4ec80c70d2a286a03ac1ed006101be1c080ff06e215bc180882f13b20dbc0188acb008e028c038807307ca379c96a8dd300de01d4041960b0f12137c20f83852482189a1b8c03101fe07b611188d08253003c33c85f281ff00c402380a300de01cc0388acb025203fc0f6892d0062011c051807300ea020c89290bd1ffe44ac890911f008616a422f88770f52557489184b5096e44a42b996d1225a144c3c786950ae107b621983bb078208bc1ad877d0ae607b44ce40ff8062011c051807107ca01cc00880ff075e0dc49748273062a1df43c48a25096a15ca1d7c031008e028c03783e5086601c40398de700ea03fc75b8301002220bc4ec89d50efa1bf41d785731d5e12d4063844f0d2a53c422b88f493ab00c402380a300e20f9403989de81ff00c41f2843301fd1c5e9d8913484f309e438b851513a92926800850520110d1e1a395e490f716a4963803f27bd1eee813887b0f7528deb5997dc8c6318b431849f393e65eea340c3010d0127ce298924093b714c427e496b92d6010c01f8f6a92a325442d58e02851f136c26c946d044208ac14748a99e8a22a24abd2a312b228da483c04512ad21ee81390410a2647422cac43313e501363cd902480630134222803085e7379471982e78a2e0b9a0bfc2f321610276022890680630134018817f091a12242ca811d013a0264524892d143621ec12a93552b0a276c08691ad0b1e0a6c6c044a794821de42534a49a25a3e9c88f9125225616bc34a8d628b2b1224246804d006205fc00881290b2a24b450d887b00964b9c86a8a4890f7382c0e0869520e239cc89e45958252120c244848d225a3e9c88f912522562ff489093a9007e4a742ea804b10ee21ec05187a911e601742388595099a437c31a8e0e943729a45be8a1b18f529a66cf8d9892e742ec85f8ff112e64332524c3750775276e2659585021229a24dcd12d224a1a54895499794920e4a319c78d1cb618ca4bdc381064d258601f8ebe92af00f40208f7091532a9c9d5846120e654cc82f480da00e14548af4777a13a41c20e0c92b105d031e83894f122790136244804c80cf456c7d9846d22a10136026838306de0e141c080311e8a070421783df08220ffc22094bf0eee047424684832d5237446eb91051b5222a44ab80c72f22019a3bbc04d03820f7ca5f83ff08220e041c28f4507060dbc018812905ee44146d48957091a120c7058dd11562132c2a18067227a418c89883b51c45019ea7880671efe417c82a8fe320ca412435b81410156186c40641c1809a0e0c1b78385070200c41f28395091a120c70581c1159a25ea340d269220907068828da912ae070422494f120aa417c8388fe320ca09444b042e5898a26e426541c19e8a44fc831910f05ca4002026c1c10eee10441ff89db014601343bb841107fe50cc22183df025210d401894931c42511434082fd132e1e32710c4c50aa6568c3ef83449c17574c4ec477786de0f94705804d0eed382e5658129014647fc3c4960a8eef120ca368129070a0e040188777064e0bcc7074777a8da04a4705848d0b9a132c3bb8a689c1f29a426543ef8b220fba705d46d07ca04a426284cb0aa615842af95a30fbe386c113920a8a3f44bc7ff8517223d031ea3c851f1f52438405580c68a3f4eac7bf907320aa3f8c01f851f2a4137e688f8fff0a1a449a22bd06320d614347f141db83b63dfc839845720c5076ea788fa903b644fa563ca9512fd22a67d4906321c20ed456345898d6252d2291c5890cd10ed6454913a806300c42228523006210540bf83b50822378a229cc4b18aa2dac6298c432caa2fa21dac031082200c422992a307be52fc31c92a92b0a0e141ff836f070612e425981092a9a37441da44538062114c2224da9a0e643c47db8e2d227d2ac64cf882e88a7148c2294a7da93636ba53ac68309bd28de8d1834892af255c4b5cfa9007640024abd4f1120d20be83494f12269114e0188129105e114a483c03f1efd20be2088a7c88a700c420a838306de0e146e8803107be10440bf97b725ba378c31c84530cd2) (q (ReplayFast.packedGroup 6 0x3c5a809d3c31b4a2c8c7fcd137227e141c89c4ff5af663f5e28497b89f9f00e40218ed89f93252c1694fc1a0c644ec1598f169f3b316c63a8c8d28a22c0a7cdd0731f2f53c489f433d867a252e4a59604822f136c26c811724b13dbe59191309ecf41cc591913e9b8f39c480e859115252b367bf94b31f51208675d8ebc81bf037c7888ec7159a3c5a06fc0df227642fc8708fa91b8e00cc41094d681bf00e422e8877110220743e880df1f2a371c7d94f2997a22b945e4844717c9356e6ad8b411a82111c6ba4f05a0d2456c1598f1c9dbb5bb40084ebf96ba482a75ed06d164644e275dd06d22d20acc7904db38b6636ca26bc4d7091d1a26344878c9d57044c91a4ea180ee137a748d2f51f993a1e3bf85f29ce731d46408b0327de3232344cf770d1139be849850b212d396eadc929e9caf30cc6118aef088e30aa728d0d50785390e39586cc9c5b368c2da85ab236136ce05581bc987f351c6be8d61088e2d1a61dc4e31a7930a66148c3f16d236cc61d4da59c5a36947214e45ad8258f2721d083211538b685597e92109052e009814a9ba7056cbb34da58a2214148524d6389f65acc5fe4acd9cde00fca9349b587aa2d9a429c8531a760f6456646499ba619224d9c9b3136a3f247e74d21803a553265bd12d223e41841a78fa698ab0c7c52a4c459c76373c7034be1802e57b24c6c61926c91ce6b36898c82b3056416b873880c31c2c2d38060940708d40f181e1041a06bc09285ed03362f8239ccc45140600a4008865d088a24b46d28cb70e710dc61b895f4940731540ac8a0298ab31143308c549a33308c6a085491a8d34565778b410a922d1a62ac029279204140ac848f189b397cbe94c458d4e05663088c4502b211142dc86a10e7324b421987a10052004432f86531b4a16544d086cb06b61ce41e085532d6131163038159088a1a843d080290d164f2432f8661001e109421883632fba31144ce911f224a44bc7d385b31ac531169748a8307252e1627f8dc893ab2e144ea4159988a056430687a10d5219dc90d8029002213142658a651c1e0c9c01289db071a0dd48e04c45988a0c7c0ac4c45888a1e840148011059e3114496860d121a34643544c45a16605663088158879334841e48d4493570f441eb8d1482b326ac22287a1125a181c306802900220e8c486815893571e843458c452436299488f89ab22593116622939114a931163d08a890d524944b49911f20c24e345914c43988631546228c4b189e13c46264e219dde3c44705c3031d8d380e30d8c128e8f3c74834915b0e8e44d26fecf6b0246401a6f9cdcf1efd379e8078ff9060e3daa6f0cf17033640026ebd1351a4b373c8344a03a0ae1a2c6eb8d2493573c547d38a0321bd26a64d590131352407a6ebd11f217a3a1c8954c1d81ae2b165628c1d16be0f446134d259a4a3f026e9d23708bd36a61de83bb134208ac3148f6e9b4b00a4008892d0ca6255a6cfc22b1edd2fb65fc83d117d936665888b1707ae2b52692cecb1f7600e47cb85d71f82254c7dd41c7838e109268cc3bd196f0d7c8cf4cafac022e2a4afc45f12be254a61cc9170e19011e023911e982716c46d2826a93a7274cbce8bbf07b235125fec6c909f52e165c283d31a312e1656d83d515c52b364298bbc956303c402d4a4b8c32292a553d4e723b529a602a9792839b007c0e64a3f8f424c3a512d19f0d5127ee8348b23226927c68268eee93d3137c08b937a93cf41a478e82af22490dc61b88b93079e2e124f2c6950ae9278eadc85a093b316f497a49d595a62c2c1eb8afe934f4ebc777499da57e44924c4c5e71c8901c6038911e8a67007400f853300f1073600e81cd23ad255e4d083bc92ab003465748f5ad564822468cf251dde0c2476348a98072023a424c5c92501202601c80431db90db62dd861280d301a41b64777811608e44d346e7a42259ea370c6e70af21b823bace4326091bf63218793250d189e440800d2a81177e25884d88b071a0c5274571a3ae4dea291c10d2cd91296336971e87731a0c26c41c5838a12941dc447589de1dd222bd46d1b5d113e2cb8522834713bc0d14443a67e5d821dcc975045d0ed6337866d18250ec6483826a875f1d4c3a58594868f1a1cb7b41ed88ea177a0f3c1ed2255055625d8572825f12dc1b240ff954e22a49d58a908063123401840c79bfa432a04cc69522d501be34a900e80631224018404d8f122892023d4b320c100c603783b1006210440634031808e00c40378099009a079ca5f83b1025a04bc01480ff085e10548d2921107165e7c1a3858d02a90d1e1da803081ff24b407f41e7825a04bc21a91a5068d03fe0b08031025a04bc71b911f234a03fc12a884903ce055207fc031025e04b471b92110769011e018806f01320ec402380ff009a058404183af109227a44fc8989147e4efa1d7c03100de04bc09683af00990ed6023880887630e0c02643af8132011c219921110110dc6afd83cd196d0c56021931282ab278c4fc898913ca0f449c640ffabe21df40aa404d809a03fc222415581c63baa07fc06f006203b407f406982aa01a207fc06f009a4a8c1ef94bf082a00c41c0838507fe533407f831506e212d4a494371885e04bc096804701c6026401781572482120c1b28ba31bc22ec49d78777054e37f218ac02903160ebc4fa89e313ce) (ReplayFast.packedGroup 6 0x456235ec1410d7942d63c89476a07340e48ac50b395262832858d1610a1645b284ec66100b928be51783e4a037123cb0281589a2f2f2c5eb84e315bd344e6af8b4509c635ea44acd13112906563c981948edf0aac3b74077a03601da4dfc4ff137d2a5654a8d1693ff089c4ff462f81425bb219fc62f067d096e1f0803082a3096c0a84aa3802200a455149f5802200a44fa4929925624a204bc3d7012d135621484d4942b285414b498586362612402c44b10090a0e21682829d5b0094756496f84b625ba0cac4e30329271618c89c4937f056c4df50998b7206c2250d03309413cee305848f0be20b4a71ecb8b19662f346528cbb1c7a332a5e6ccc11626138c6654bab9e76141c79944f189e2424a5d3cb2f15762b7a278cad7113e17b42718d13174e2eac5e68bcb09e22f42689c3d71a25424e56b889f09c622545e7503388ee40ca845c4c308f613627efc48f23d64be25f6cbed16ad3f6e4d0904a9eeb3dd47ef850f1fb5421e8328dcf22610bae05594d725820baa00dd7b7089e006a842cce92e0e33e283cc48320f138fe71f82cea107041425b97b70c5602fca2d92b92896483495b421789864b24065926929365f44017847728d904be31492b881df073c07780e5005e04ec10b812ea0f3120416c5051a3ba460a6d9d11f1f4e437c78a912f1b664492013c02720d1412e6cf83bea08f3ea49d78f7ea06b40d45894eb588623ad281accc11976111c6654fcd806a548c28b928b2b790cfe19f966c8edf1c2c3b746fb8b221becb554fc99f9a3bb279fd2f507de407262bcb6d18c60f5c62b4d2d80621a72614c69d25ea2a22444c889281e5f5ca0887830f1218ac3078594960f121c4ecc48905b126664d091d29113503c14482f1062e0b3c1e0809f21a920365738b0715fa2c2c5698b0509de1bcc79f4787ae1208d45b3456789b2136c3bf8fc8851734b428a850720690986406915880bb004406f85c3095e12f432c805d07ca268418d826113be119c6cf426180ba00c41c180df06420dbc1f2841d095e045c4ec84bd23aa0e5425c83010c7211ec14588b1209a0a3428a8e57269607647638f7f04c23e921f4cd5b0a9230fa08bd20d2c0a045a15dc34d22ad082634184dc80ef136426d80772db9017613680df00ba121c24482d280bb0c6c06f82c10586411c1c184bd0576475423382a10cce12e425785c3060218e41e283e1083a10141b7820900ba5b7426c828b209a22c42b38e57051a07647638f991f563dfc7d68fa5016e112c0328888851b3ec48b4906d1e420fa48a2428b9e3a4504032828c80bb475402e807709b60a3482688b10ace395c14581d91f323eac7bf8fad1f4a02dc225888885173ec48b4914f222e0a2c83645678f0e159a458d17120e6452c79383e91f6d1e1e28a86dd1161159e794816b18510a368ad900722be45347d7906922260a2e2d385668413199c00883010c720ca4a36828d05163abc4cc86af20961e1c8268209187e395c6ad85491f6243ac8a7978f20d9082628a8fb11e42048c104504d9db63dac806900307d23f8a3c3d15b2282453487385a70f0d412e8b890f120e6452c8aa85ab0f0d411e23d80dea0871ad435b9114a0833c447cc812321cd40de69691c50a1e40da81fd1bd2132440c8e49299206d40e679081231f6134d68b0900b0a1e45b2696d039238e14248e44b2d9a5a34a469a8447165940ae57b8c27187a111c61748b1916245a23d8cda30f6138b67938f210a0e3c7a458cf2120da22c48a247b19e3a41a48a09159222645347d79157006e01943d84da3a2be4564283915683e740741a18227147107a60f981e9255507167168da32116169c843412fa452418a06fc0df00620b04163902b060204bc06f8667205600c416382c1070640fc1508665060218e482094ed2f760712820c0df205600c416382c1070640fc15083010c720e1413c81c5838a3af281fc30109660c6c1b2503b860227ea097c31d025d40ce75584dea06344eca59906ea057120c06f4f9b9fc6373c8004e918de60614b1644a1805e3aac2504e73a27e4eac8394dbda27640348b88e8f22312d3e89d8b4b964641ba050c0a100612ca63cf933a964f3f8c9d59000839b073414d436ba03a0dac5ae40dfadda037a417c48108ad037e19083250706037c240831b0cb200442dc85f5060218e41e28411070a20bc1f2925f07de3e6c4d089df096608acbdd8a751ce520be1c280df09020c6c19283010c720a846de882f1e8a43847d48e9120c508265948b27165a2d2c1048b4e96531b747948b2903122ce26b5cd8709c635aa69ecd3d09c6355280fd073219a0a947934fc9844215ca013d15f226a009c8ab4f9ba4be0d92147d515051d39ce6de8e951ce53b760918edd1ddd3d0671d8b231c0d3b76a598e91a03e535206fc41101bd382628b913496bb2d741a14a8fa1c252cc82a4975a4b63d02410d2850691037e1c283250266037a0e2cacd1e8a0dbc6de900120c62a3c88740df9c121964332831b064a0c843338edd060218e47cd8e9107ca0e0c97c83950866268402d8c9713be089410f822b031e25d46cf81c52e5a02949af84b304f2037c41085491ab53e6e24783211f913826332831b0642409a6dec38306de3e6ca788f7f1c0a382482f8fe31b7a4192813d32b091e4c141698dc6a04b53c47e0501f8246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ca19ec07905420cf41c0845508120e0c3b08f4506de5eec0ca821703b6046c79d84210e760f8400886570cc6375c2d08589096e56240828be10e5e12947cd847909fa0b0c01a8ba300ea4ebc32acbaf226d16264c285338caa0764272cdf31f51115619e81db089e3db427243f99cae356c61f8bcd0e3a11541fc44e5867a076cbdb807907c2113c37f838306de0e041f182a1078a00442998f451bae5eec10b81950236073c2c494291a2a3464091859d10d620cc27282a11bae18e4252896f096e0b6c187846e8b13076c03c81cf2b8e0cf4bdb844f0c7230fc2a48d5b2936385c96a862b003e4ae495b4533896615842b684a52b8e3ad484c44e5890242648df862909b11296506896705a511de26684e487f335146a38b2f1a822734611433d80f2184419e838105a50cf603c8611031d046e08d9138842f269c78b4195832a418c8009599221d06569d784a520e5046e9d7906c81df45548b6852722cd0356288850522cd01ee1c197ba80f30e14018807901aa01ec3bf87850f16396c24781db0f1210243b0841506de28bcaeb8e7081ab01ec0ed80792d321714227877f0f0a1e2c72d848f0f1218e41c1836f255e03541f280ef25f20f0c5178f93043e08ac2a9811b2efa4902077c33d1ce1035603d877f00f2076c3c2878b1cb65a642e28383255e113c1e2863907be524c7ef855308a613ec4069241111101ee018807b00221d6420a875107ca10cc2cd878c80f7076c03c8de3091e113cbdb807b25aa13ec00f942908f101ee0ed80791bc60e040e28383091e18e4008807b019e12fc13c80d525f232346488b0316ee312c11c819519023e6ca14847701de222206ac4b70ee901ee03c81db2f6e378c1b783830702123c1e2863923aa01ec97c8217072a0f7c7c98c97104249046eb81ef191a3e745818b7718ea373c3c982db01aa08e49a742178702378c97c83830c720f94209845324822c0ca498553111101ee1c1838100b60dbc0ed801100f647ac4a5807f29fe0f7c94281bb24161de4117856f00b6085a03cc38500f10c8678b81231f5101e632f803100f1046e4448b0281ab4104091946880f301e424080790d421a8c30385b903b6004406a83df0ca6268419040d582360e0c1c086a10d160f941ff8e7b001e0354a4984bf09662e8c1b28f45248239244cf833308b64ebc43c88a109d641040458e0a82371a8435185b90022046c1ef83b3064328f49e4842482370e041f2829d1bb6104c0828320817702ec08d41ef8b1244fa03cc0790a660dbc0c787a11cfe28ba0c7c48f00fe313203cc53307ca10cc24783830ade063c0f780791899063e25f838100b60f94219848f03b6004421287a10ca6197425989a10eea277c0c78d9f1cbe0fe2444c88917e514ce24781db002210bc32e85330882104c1ff836f278a470472f8079020a374c26145338cba10bc24780110882104c1ff836f278a47042998e5e901b20345814889991e32444e68c8a8ccb1704785465981ae411a32acdfb164d1626800910f2e4e418a252d3af1caa3f8a190c38307fe0f7c02d8991053a007400f954d1d7d076e33381da863756545af41db8642195486a84a528c6198425781db0b820c9418d801108220e3c1bc86590972119ca768fdb057642b444f8ad70ace138c849889509e35d445de42bb9f5e453480382bb22b1129618083210caa0a8486a90d313f6076c1c7841d0822170419294ed094a3af423792d71fae264a237cacd164e07645778c31186a308c5b1812308dd129632a866103b6170419090d520f210443768e3f04ee08a432c8405002212cc2b685530b1228dc44484f083b7315c18d84a52656107420284110642195486a8e3f20f22c1c33082a1064a0c04008908903b6196433285890966127480997ba8b1301dc26d822b1331076e7b38f4500062a3c5668ba71a0235fc61a8d311a8a35ec0ed842d0cde1c7c9ac87950b11129620e840508220c8432a90d51c7e2c1c33082a1060218e40088c5700063b748448f67157640ac8498b2d052206b432c86651d5e26844cc835f031a0e4c0b080d31f120b642fa84a51ad608d42a5871f03be2224a1c9710894b2b8c5a98b37167a5c242524abb8e161b743818f29157634f459c4edd88220c8432a90d5160e1984150832506360c046898a8f159a3d148448f67174f1c0c3859031174e123476e4c57a1aa0c8432a8b07054240ea5f8c4b9292525be79d90b3091d1e1e59f8b2f168a11bc56f46558cce2fc4008831b21aa195424684870b7217d41928321060218e479f8c29088a42e46d98f67192e286c4ea8c5713a61b7420e866f0f0e5c7c63e4655891a121c2dc86550c0e1a8c3508159131225b44b7932d04562a32863d15b20d20ac48924bf180622fc24f5c9eb07252fc620e832521aa0c8434e841f0822431c5f883790b820c6c49685a30dda59cc37d821f04562a4c905848f1b471dfcb714bf18822107c86a83210d3a1984192831b0022436c8638a1b13aa274c32c8665134243bc23d84af0972119c2b39039209613fc64b8da30a96138c5f850ef8022123c738895706ee27aa86dc411083e4354190869d064a24b4863c99d15a6431c58150d5870a1984208805ca18f2b9c586962115fd037e33080dea1873ddc14f50bb88f6136a85cc5a3253d3a1e3be8e8695e7151457950b7851a) (ReplayFast.packedGroup 6 0x2a4290482f8f9e491a0bfc25504e609c4178836902fd19564aa86548c9316bc324475b858e0b223aac61b0c3244023a6d1d72fc51c56014848700e91bfe0758b3c8da71a5452546cf8eaa1d34adc86128ccb290414e81588ca308f409246258dfe13ec73a44439dbe110c1528ff28a53018c15285288c1316c455344f984da24b206acff901aa42c21b5c03d006e3b1a1a4c2a11a590d0ea6b93e11d49047e106811f03c107960f2954c83e71d6c33241c38f3a16ec3a586510d4225744f1405d80ba5eba088c1af2661003e2e2800f132225e438a91a3276650d408a83810ec207cc1a1811106920dac25781c325650dae1c583810b8a1c541ba8761082a468c3748361068604442e2871523461e243c286d30c4a255c2e28715234624b48e682d709f220ba1b0d1291ffe3e9c88f910d123a44ba1a4c7890f0a1ba41ba86d30ec2478c8e684f909125f4426141f38b8a1c540078991234625e43b0867d0c4a045417e92c9002a5e4c0f98489130907ce3b0838103872a1c16b400f8b8a003c025805907020dd42048159029207ca007c5c5001e10244bc400f8b8a0dac21a86cf0692070c1b0822b081205241c5815f0c12003c3d086c88c1317141b59793081205241c0860905ae1aac2418e86822b045446c8409113104562e289792b66045401480b9097e500a08ac5c525d219a4bdb801b089e54dc25e8629241a045449e901c92f319f4b4c48d9a76a12f4974932b11b21a1421080b9020a57e449ec2bd057e4ada46cd5b3084202e2463c1fb0dcd09261248b588a5704345d344038d6e05044bc43ed84761bc41eb8e84849330146058c0315d22fec4a68c0104922364604866f187d09266028c031816253460087a504921bc42b9854307da301c277948d117622e44638917127a5a1c5ff840318190fb66028c03181625344ee8c0083730f5c3cb86f10cde03ec11c842d030e15a4554945110da21c443487ef117a086c46b81a5291a02cc295814707da021404481b895d330145748c01181625346014ae997d24a8c5744be9a55a30246058c050f4a0924535967717d1311630897d291b30f14482420f8de21c74277948d117622f446388d9041e4c8261fc6f10ad21e5c60094930a86300ca7783ff181a2ffc36e871f2976509a5e6d38b16792e9e0188136967b00c409942ed8c360bb24b0c90712c12a1654295c8949b29344954b2d804a3a4a566c2cd0061211e01e91da8a5300dc929449b8c3e14a427b884709352aee0148074951f53f4750829e941b373c89d4a0b843a14fa1fcc22707f124d67bf8ec705663eca442d19322790ece1d988848f0f02449688db48c671df475342c987060b221e1c04d07850b261f1862f141600a416485b927164fec07593b51cee5ebc4e842c9a7164ed45058247026e4a5452e93fb01d618bc1f080cf05860b241508029023a2a3c2a984bb0e6a12042b68d630c6628343c38934951f4cec3bd848713a249a42604a5d848e4e2251ec4bd1e1d28367f98edf00c6110c1028ede89c313848464731af6e170c2c695370e610a2e145903694174a541c083e10266282c25d8a0c94170e04b768b2905a6282c1f183e1147928e651c915a947b4fec123933b026e1dec4ff89d0947341a478e8a9f22810d8601283612a9928beb1d97b70fa927ee01a92d28f57112c03287aa939b16b42d291708a03140423c49c58bae0a124d3c61b2e9d264e1aa87df0ec525de8da8f5923962a7c850463382120bec19f858f0b2e1bfc319496fa92211e2179ce3705e63982406c61b1019258e52e82d89297169434a89771c4d24d66678cbb199237ac60147358e6a4a42447c7bf111d22a67b090a923722a7c8e7488986f21cc2442d05b0f1920866d38821236216b48d748218b4a169c8d9480d8b5a372a3c3cbb12eba580c4314659a71a011a32ac039294222a229bc3bb077e17bc98d425f8b66534a0adc15b019214dc12f4589951641c42d2906e8a671fbc45e937723be58f2237d13d275e41c21fcc22b02be3aaa1f4d1f12f590cf644287e4838b24d483185ab227506eebd3906e832b41bc9d7913a823744fc9d7907280eb0cf424181db0b1201d403cc75d1ccd01d603c833d059a0b1c04f82c103b6071408d85630ec20e0c39d82a106de1024bdd81950a66375c25b89c517c21cbc7cd8ba300ea13f49d780410ca9046e2c481db00f20cf416682c7038a027c04d808305420f1400883e306de0e0c0dd8c451bae0fa43bf8785255e2744841833f07f25eec08d878708de06521fcc44f0c72150c2b7855309663adc26d83f887d301e4150833d058e16240ed82cd07c60e0c6eb809f013600440dd836f038a020c31c83c5101a5eec08d8787032a073cae383e913a2420c237c65908dd0fa63bd87370ae6088426f83e8901b113c31c85430ac2154c25984fb09b20fe692083f88b13197c03c833d059a5f4c33c8677142639fc6c187a1013e026c0ed92af0b12003a3bccfab1f66256c7d445898f1600441f183e12b8e0dbc0dd8a390c9649a4b369457098600942b78962831b13fc96a818d2df514ce08d84c3259214ca252c28928691156ba59546867b115419e838100f21ba43a587530b82004432b90990b423ddc169433d80f20e0422a840907061d841b783e10542076c7a297bb0236065419e9433141a4f2c2408567096e)) (q (ReplayFast.packedGroup 6 0xb5c6cb927b2a122bf213ec229072e09f46f28229055617d41e2843084fb1224111c2291c76088c13e8e3705560a9c6c88dbf10ca38cc0aa8de510c20bca218c27708660b5c5b78d9685e70e3473042a7854e09f471b8223045210c473082f30ed20dec7194431871a0a9a179cde5054e09f471b82231c7608a47308517074a0dd471942a79c7600fc0678223045209f471b82ab1c0e2a54179955084fb38ec111838104fa36fc1148e07054e011446982f3903221fcbd2427d819e217a111c2231bca396413e80cf05e638ec218842f29d20de47268da11cc2050c2d9923110fa238418a9763039e1cec212830106ea587c70342f39bca38ec1798e07152a587c9d5930b1cc22db4aa58e5285e70bcc71d427d9c76364413e82f3871a0e0417942238716088c0aa8a951e81219611485d71c7636447b48e0704fa011446981551022377c6e1881d072e333a430c5170749217e0aa827c8de705040b746758bce23d2015c02b003e05e493b46178e160ad46da442b890e4be21f8cfb50246457212fc02916f907462248065141d017e28b84490d6e00d40a082530e463a3c918974d04be065c43b87910272017caec95df035a248a057c5ad0d6e00d412f92312e9a1cfc39e8877015e21e2053c5170086112435b81411a564af452f83150e7e1cf443b887d0466074409c88e12bb2577ca618185279e1bcc430886510be214410d88dd0756029c30b8280865f010c28b825e815f1c8c74782330272577c0d695d90d6e050412985170086112419783f10c36202c02f89230ba22b3a02fc05f015e1e9a197c6f3085606140a0825300861124430886510be214448d821b11ba55c4b1a81010ba21a3430b832f0ce9364e34a81230db51ee63dc8dba9acb0ab47414d3d807600d40218ecc924737bc49196349a6308dc73c425f84be56f2696d1710d6e44623c3c0650f0d34ae2d686e526124af25a8c2c700612be668a8af90a8e2d42693c48f0b0a11e268dc0352be53466b02937b091d301e6038fe7006a3be2667cc67001a0a12664c2a91fe12fee0328bfa985318644a54c0582821adca2943fb8a564c6a010c02107f52eae3cf835486471e8490d4115864604524b0c45912c11816050860492db095c4b64ac785423f7a4bbc2a11f91257e2d2895e91330a846144721ad2a412a307cac7220910d621a8eac87f7004c81943af8b820eba0d8c60f03610c365f08dae846308cc11a823715b5080e3a89375043a08c42af94930f3e333c33185630c5609642048c05189a11ec101954d004a13f406980a5259218ac17c920d1132198ca6d8c3f05b618e439083c506de0e048ea830d07f60a2c40f89a5024625dc15083e507665daa4bbc24d12ee2eac2838515205a2a7c81e4baba022447428481410f5646da4bbc977175646ec54f91d0975716d4287820500ca40ba4d2cf75134a40442848fdc934b141c28a8f72903f3d8c77490110a0e3b9a1fdcd5b1cae40d440f859d10d221ac42e8833270e0c3c06b8b2a861b0fec47f830d206923fe7f588ff1fde142485248ff8a0e14547f443fb903e0a2c1fd88ff02463e447c685071f1523fe7b18ed88e43553401284fd01a64b2431582f9241a2264a6d8c3f05b6096431c8cc90b2a3854bd0825d11fe3464390830d861a4d342ce4721849240d414589a517561c842a381231629346640f828b134a2eac390812307f70fec56d481f9ab6395c81a8d27165e035c40f48ff983e227c5628ad7061a035c41a8839106220dc41988bd10021f6c42e886f11fe280c9ab853b0bda1e5c2a393872fb234aa29dcd4d1aa2351429d8d1a999309643c491a319925bfc49690ac999f157c24384091899332682d82d6987f30fc636c0a12529315e25f8bcc989b2264bcb4c3fa8b62f32606cf171b9e3d1410280651817120489849958f3e2652604cf230246456a04bccc1171632ec6528ccd012e331a5bccf3d1fa9068e5bc8b7716f62e045ab81a316e5301e01b80411dc93016ac492c9145e131a601c5c103b619a212dc25b0725300600595e897ff02840ed4bfb815a00cc09185db2bed0d661ac911c97d302dc2ed4bb78b561a544128d64976b048cb084b6d9bca14347264b59844e088410045db91061ea403284cf0bb611c24f0c22b077e2782396d11f0e5a44ba4fec9fd20a246524fec9fd2322142c8be49fda3ba141c8bd47818b5e08521e7c9fd17f1028e0518b8118da0f4464f40a3879e028c5f343cf87b20f3c5da415582aa0e2c703415584ba088c0aa8dcf1c75088e15080311c9505563c0822302a92cf625e807494b741b47d8830922d51c867de85071f890d4639083512819232631781da8e5b56b478a80390b7e16cc22c844907163ffc28b872d10ee220409c87eb14b6184c15082bf217a093c0319547023a26740288375221a05044648d930f4d296ead6815925fe0dd41ca95d922191e2e3c5877f0f121a8452d4ae98f424c7a19fc4d9067e136a553c4b90d4d26fe27d89bf0b2e59b2525c2c905b10b765b882dd16d9278e4f183d307b234a24f1cbbb07aa2eda4c8c35f0df5067e35a95728223061c1198547022205ac0cf4989882a0f924c2d7e31a4226224aec2c1006105de157817692ab16d401b82af04d124f601a82b3175d13466da95631bee532c268952a923b048c4be48d980925be2054c8c10436) (q (ReplayFast.packedGroup 6 0xd42578485212e540c3e54485895e12e484b957d21550eae436886910a22174b8e83aa88671ba437585a088630c5c007442f83b64e421e5c1552b723ddc16b43c9870a226219fc741180908260f6820886630a8401892f9067e0cc415a82a921910cfe97c8f031e460aac198c38120ad0c6e4648de28617222421242f7a8da49a419f42f58cf651b44f442df976e4f5c6c542a3857e4bd212ac0371c45057e5e681da825b0284ad7410f82aa1ce2084c427085a33aa063cbf701ae314202fc38101d6014412a91ad07160dd402f82270456057c22293b5063e12c425d825500a246b4086842526b626fa048c803116d017e222822b06ea0c7c02f8a55057e0eec003812d057e0a8408e8c1f217a3c548969257223d017e18f8051021604b4087805f05ae349c13a405f80be04b40868a0680bf0dd412a8051235a042c096810f021a08ac1108d810a6e0a4495b4007821e031c982811d021a04b4180809104aa01448d680c702120e04115822106ba14dc1c582a1023a043409683010122095402891ad018e04241c080f706ba0e541c68007026a017c79185d51e3104d68ad85d52281017e08e805f22e240348a39119006a5764032969a80bf00a42ea91492242452c801869503361c2c5f1400781ee0e0402f8615026a094c2bd91112232444c0038f12826b0b7c09a8f251e3a3c647938f13139a389c2259412826b0a8c8ae9141224a457c80389cd02690b7e8b791711a5a40348a39119139a57642258e8885470a8c4e685a722e50a8e00391492242400c34a819b1571001e003912d22e6403c09ac19b0e1627ea003c6951b7657cc4728035027240440038ffc80bf559c09d805e821305541c680f7070204ec1108227026a27fcbf694fd0542173c1c5837500bf017c7928f231e3a3c647938f131e22273430d844b1c4e094ca09405f80be456c8ae9141224a444c8af90f521ce273430d844b2826185a02fcdd10212208402f82df0546400480795ef20050b7e8b9914b2bde44fa151c03505be145c15182e922190b7e88f91310e161e1a151c517015e0ba4896405fa2e24034876911900be44ea084c4b1097604248a8900d228e43b405b803504a21eaa084c1090d2a476404c912d22e6403c8a4851513610426151810921be44842429122854745cc80791490b4e346a084c9cd1b762ae4472819b0f524014116900281ef0afc52a40c781220e3404880510602042c096810f021209d4063848706020244028810f025a042c1c0810904ea031c305872d01ee0e2c04840f781ee02441c0825500a246b46c082270456057c0aa810f021a00a422282872f7615b42a98d62850f0a1c4d58bad07962efa143c3c917b104262c285cb0b7e4ada07bc3750121031e0aa875b05ad02460aa8029018e0c040488523025a363c2198029021a0c0404885230212031c6c782c3045627fc14383bf0efa0bdc07b82a10b2e04b408e84091b9e209c99d84bb18190a1e08683010122148c08489ff05ee042c14340f78052043408783010122148c08480c71b1e49a417b82db021608ac11080f720d2419c16f827713fe0b0c1f99061019e0efc3be82a3061649bc8328831099e49f4198908485bf055409680290602148c2198d8e850f03a417a40c7812204b406780c720d241c48378695021204340858301050e0b6c087802906360c2c169883118c25cd464240c7840a0424086812d02160c040488287023a031c7928f231e3a1a5418d8f030bfe23b445384ea840b16c42d5916e818f0c0404885230b1e04b41108205085e031c03182df2195031e0638204885f0c04096811d085e0c6ca5290c4885f00dc08e8695129214d408583010a46163c087831b08f2430218dc5230b1e088416fc3fb140227fa102c109021a04b4085830101220a1c291858f021e08140328479228d0a1e1508e6525f1081608e8204818f0474ba94091825a043408e80cf14c65d7421782872e7a031cb02886300ca0b7c01b82b30b5614d404886990d2a1ef49b187a9045a454c75884b117610b7e096842f021a031cb02886314c60a1cb9e811d20e2415434a8485240a419a063c12d2eba298c143973d085e00a408e92f9018e093c2eb806305be41c482a96eb0d2a16946dd861b176227dc4fa894911ca014c40591ad006a3f8c1bb815320be1afc83542df823a387a143c155085e04b4bae8a63021a0884113811d0ae2031c031828708fa218c2588ba3006e0a9404887bd0f525574872830522a50a1e0aa812d2eba10bc0868221044e15c40638063049e00a408e8bb1089200e4074831b12fa41c482a8481253a36344318ba310ee46b42ee84b5103a04ec3d382df050e0e5495483e486372a24240974b063510be0aa812d085e0b641c28a4a885f0554074812d2eba04742178bb1096216f42188433859e0e14164443182aa04340848221044e095c528804d0ddd10be150831b00ca1204431431badd657a42db907085e71c2c808419f902e23840cf42a781a21e9a13ec44d015a545a118c89509e22f3a114c44b2485088e1189709063505560aa8e370702088c244827d02aa38dc1148277086610bc16983e482ab055472c827d890e088a0aac1551c660de40aa8e3306ee3794a748e4d1cc2169c385819f1226206c7068e1882ab08a415585f5078a088c13b8433072e09f40aa8dbf0912) (ReplayFast.packedGroup 6 0x20434083c9216e09246258547189d095600884b1020a0954201804d077d095600882d51dda0f0c4968ba3225a44848958f15271a095489244039eee430c2d091a30c6d0a2e03b875d276a158c2af84092592119c32584c684530e3403bc55f00ee08a4145838b05290a2e23d84030abe107c25784092592561c2b193b5096208a43cf8573043a193c11080770912137c4c980a501a623fc145881f134a2374243812304922c5421185471151100e2af82290f3e15cc10e821f00ee1194244841f276a158c9b0840300ae2a0c243972302fa131c23d8a430cae29043d890b711620b64283892d224d100e2af822900ee0a5669a88c72012141c8084229845212bc39784fd0452157c20f879f0cbe01dc24484af0e5e15cc10f84bd0c72158c9b093b502a611ec4188789052a0974959838117ba0a8414b8403019a121429b8515231246345fd91848a6f405480c8bfb202d12168c7918b17f6461a201c9ad183e2b5c562889f062220d441c8837117a20043ed886f14064d642a385ed0a750a5e78a80cd1d8d0a563cf82290cbe01dc257872f0abe13ec2b98221217614dc19486af08f6121c0a98489097a0a5485b8f1d1162145476d429588f6121c14a8fe3097a01dc2af82971f1a14547c8429780ee157c24484bd0b3a42bc84f848521210a562af841f00ee12242b184af097a197c10193b508f6121c9b08295052e100c09185f303b22bc45688af7129a2bb22f9c55f216d100e201859d8a2a42da201c24d1fc23f449668fa31fa616ac2ea80650c46201214bc29713923f6214bc2970492076481f429786062de428a9106852b157c03b8489097a11ec243904d04c108a62af879f1c861d8a066cc1f183a2b5a03bc489276a1e7c9b0856308ca107c243807725660a841c08059019a004439d8229147a12f4258864b21fe0b5c2f88287225a44848959125139a183a114c0770702157c3cf8409083e4acc24380cd08ca4ed400893610e7608a43b1893706ea1ca448985cf05ae17c43448287152d08a69da879f26c2157c2b18487052a01dc1c085730812088406684af0e5e18e414390bb1b9a356c4ce828716762cfc5958b2f164a2d145a197030cda1be42148725296a167203bd3b526c2157c06684870f3e08a425784bd0e5e100c2f9873b0ac6119414a8573043a087c14b86570c72107c00887511312122410182d31eee1684357847b216e01dc72b9035133e37ec45881d90b4e1b947d68ec71f323eac5f4890a8be70e4c28190ad13b224b2201c229097a12bc31c879f0abe15cc1108487052a033420f9361276a122414390bb04060e0c9bf9034852f41bc8b891691f6645442da803d052e015cb7c828702fa290c89542979f6640349a5834d04a3100c8b18503223108a63cf855f0ae6088424380cd083e11949da80110ac61cec1aa876321ae561c49b84090e52244c342858904522f8408284b1091217cc2f8829705420b641c1878704a21d6c366900d20de45c441d91628d9b1b3430787548eb7301c5269069242a45323aad14320ca452c49e90028d9b3c743078f1884a345bc1288f248c1f389c4a588eb0b021ecc3aa4229a76a4d84243855f083e1e7c2328011126e15cc110876308121ca448986850e4e561c86b8355019a158c39d84c70c1e307c12482290fbe29d4a7e85f28453173c00e802509121d6c2f985f1052e42dc11482a107064754366934b209a07647da8fab1c463dfa2f9c47b0be5244e17e858b0196131a366c929200d1a2660f8228819b107c0668487052b5b3474040cda6ea10243cf855f08f6088410f9361019a12bc96484b106aa435cac3920b17ba137c3408096819b4d849da937508121e7c2af848708f6088410f8465091200442b1873b0e5e42ec066876321ae561c49b84c70e521b348e98bdd0be656245418295012e5d74b9e8a6304a21a545eb8c8d01162d0a128d00f22ca41c449e9172819b4dd4110879f0abe42ec9b093b5043a121c23d821f08ca122423383950ac6004431c8657097a166c101903513322f743a880cd1cae274c4ef899f216e4dfc34483ad11620e0c14991d51bf600bc0ec813b126a3dfc6338fa4845344bc89690df224244342d686b704a2186c11446858d0a482a46ec8ff134a0c0c18488dc91eb544c01b8e4091bb3fec88585092211231e69a85090a2a459a45bd0110e164032453cc81191a31d46f48b0282ab05544ca406982aa01a244ac1551ec922260aa88c683d305540f441f382aa07ca0e1c15503851b3e0aa86ce8e9b05543a642c982aa0b22373c1550dcd0ece0aa83b290cb05546b1486182aa258a42fc1551cb507360aa81cc8d130554344483182aa2ff2410c155142d200e0aa8a328c63055431847cb82aa28da3d5c15512fd1e360aa8a108bd305542f4478782aa3ae23adc1551c291ce60aa972c8e5b0554b7446cb82aa5f72364c1552fd91a660aa86ca82af05540ab461582aa24ea2ebc155245d16f60aa878c845f055411745b7854200c22c2c15513ad15ee0aa8eb68a83150424381550b7615ec3088e77104e1b0436194ed1cd602fc18c838d05f6291c2c2878c8b1f35d46be8d431bd630ca2c2c4810ada0bdc52b457b8b7602fc18c85a31cd6209c30982fb0d861b046c14571a5aa14de0aa96b30d9114d66648eda8a473c940cd900e89e31e0c4e744858246)))) (q (q (ReplayFast.packedGroup 6 0x61cb224691aab248fa344cc3f26a11a168ad82b51e3919ae6408c73190e2dd44a68c8282ef449478e9007226a05dc8ab464785920b3a31bc9e1265917ce6698a5b11a2210c28993af033641c47bf81d90be518b68b9830521e1188e40b85810f65188601b97488c1f010442588190fd220444558baf11f6152491645f9a23e418489787451ffd17ce73692bc8bdb41f49d5917c8b3b02fca2544938ff6124a2b5d23705c1127e24f83b88ad33ddc14d453b805200448cf418b8652062c8d141c38e961d4c0e1885e80e70b4416c8073218502be6e880ae814f3744053420f9ba2083a29ccdd1253514de6e893e48507374414145339ba25a3a263cdd127cd129e6e8941889273744403421b9ba2086a242cdd10fc111f66e888de88d7374446d442f9ba2235a211c7570e9e16f220cd125200e04d478e91412992222ca91440388062a448314403808a0104800432fa23e44bc1978ffe8793054453b43458d2a00e44af429d9ef217bc14e8d2106890f0e7fa8a492f650efe26492c922090e9e33e86fb2f0205621a9c9e1241619d219ac5bb0d961682188c1cf02e10bd62d995bd24c221e42bf88e68517210c4ce912d1e2a418465b85b108fa348c032912084533cac5918ef0828f5cbcb2884fc828b08f4bad412b874e1e4435640a99baa5ae4ac6400382622c6c00182391739000e5ce800319d6051c0a28131163633ec1148c5b011602a49bb87ed0fe2213c3ec828b1a06158c20c8c1502563292145c1311636316c6808791244217d401881311636022c0018ceb028e340479883df0702337c786827728fd08a6a498905272212e403a40a9828a33ec0a38d0102622c6c150808b1cc64ddc23487ed118a02a467b8229090e0bd4246815900ea0c8a114c1451a02051c67d81311636022c73193770fda23140548cf70cf6000c9e28cea815305140018ceb2926133c9b093c90aa6340c60a936d19f9000e0a38d0102622c6c11e8799173a000c62d843d011621b43f7937719f5000e1148003015108a60988b1b047a34043cc8147028a10f4436891b117a1fbc1508b9d0d1633ec1f6963d2faa4ddc2d397e71bed000e00182290c7204c40a2842f194a2c6c11e8d010f32051c21e886b106621a44368611173a109c07e93c90516305468180d7066a4a1c1878cfd05b63e0c67d8ce3030e5aba114c131028a10bc6528b1b047a34043cc8147087a21b445e8611173a5eb49e4828b182a340c06b8deb19fa154c9e6821d0a7a5a7c67d40a982622c6c11e8d010f32051c0a2843d10e2226c3ed886d12360a845ce84270d16287c114866b0cf633dc2b580fd136e049c2698089010a33ec378818707da5f54054846b0b4e3a72114cc450289051e5ce8145078a34040c583d707b20f446758c5b19be1e8cae583a32cba087c4cc41459a02051467581470622340467f8b9d028a33ac11485fb18b644941f083810312337a188cb9d02622c6c67f814519d608a42fa8dd510d221b411e81091a021e5c00184e30d2233dc14594291a0633ec6ee8cfc8517340403b853319f508a667f814519d604c458d8dd510da246c68087972faa33ea0a3c3d71739051667f8b9d02622c6c6808445028a33dc3bb83e318b505160988b1b1a0233ec5358c5b0f4a04c458d83e30482104460a8415194a340c37e942919f904c631780b3828e02cc6368c5a81670a2c1148147016604c209ec0a128dd02ce3cd80a1086e04cc4e980cf028a158c594813d0166150c9ac835310da06bc48d8d77254a35b214bc007026d051605084370266033c4e980eb016608dc0a28bd314122f620a2d35910d620cc436891b0fde08dc0a28d711afe4ddc3218deb062235dc15994292e4a19b46af41458f3617ecbea8ab71ae61dcc3218144826302840148229086e2f5c67f823b07a604341238439026235ec43680cf0f3222f448d93b526ba163c2a9933b0ef635bcbea948d0bea13b429984b10a710a2e0a38ca5048e14aa0a3d681051600a467f82a11a02051c2fc85f7107e3294114802919fe1e6c5ce823b07ae10f44368a1f144604749da8d030c860cd499d877f19f615a4299829708f619b42498cf6866b150c2a9929719f90a5e11d83d7087a21b445e87ef10d2109c37883ed030e4ddcb1e88d70dae268c032871b2add051e5ce82291a020f5c0148cff0f3608ec150843d10da246cbea814685174ed41148b9d1a060a2c0148cff0142297467b866d0bea5bb40148cff04523294321890885170f5c680422984522efc14592a32cfe316c1ec802919fe17ec3cb8031082a340c2228a5d07be0ffc67b8cdf19c615ac3369606851731b46754255870a0b22114cd45254634020a3cc892d0233ea059c0a1048e02cc52e8c2a816702cc9398c14816700a4619866d0ad62d8c611823b186a1e641eb84271396271c0838a9b10da21c443487ef117a246c93e9329066a30c437883ed030e5f54a4689a326ee235c2d386b32a0a051c01a86210166507a03bc41f00ed05562d8864680ef01dc9da801102aa121c84d8e8082ab01dc1c2822900ee11942b193610f3e4ed43a7875d0516119c9ba8487043e122423d86e906f209540aa82d5077624b414b910520c244ac4ce974b156505563ae855f098e0e3c1bc86e90f3e4dd4110821f043a1d3c9da80110ac63ddc2d0862d094620c40aa84a70526) (q (ReplayFast.packedGroup 6 0x1be2095c12b02eb21f440b815d1e3a41a40ba951304c105d66349134825721f43e1815d1e3a00d41c6915f025611ec1c09141224a1dc4130412bab7a44d2030cabb24bd009e8ab815d1e3a04ac8af86b500c241a401b85b502ee401c0a1850f004e204440c881711561fa443f88e109ee05d4bb1854922b256f489a84b9095a12ec23d848722ba453449581351271009e0bb900700c241a4095915f02ba212c0138f0482ef0e0c095806102ee456c8af90690b6a057478e912505d2255489a88130f5a185c0d5417780c204ac8ab915f090e44d4285815d02ed0dfe83489e7275d05de89a9069275e0e0c4f3406180c20e2c803406182560184013c487004d0186095815d02c20e04030412ba2ae057478e812b070a44940bb8391200e1434284913522b2121c25d84b9095a1a1423d8faf22ba453420c9141015a13bca91888f2fe505de1c2915702ba279c0bb900706fe121c6eb437f82ba3c74834803713ce44948ad82e9226a11ec8a0837f2226234cb1c83ad11e905de0ae8f1d20d200dc1c289e7224a05840cd8177090e456c70688190f8a54ac0d5412b82ba0e1c1cc8389200e0e04782848702550e661c3815d071a279a1c3d15702ba3c741c39007071244941cc848722b611ec8a0839120d20b6401b85ab06fe323c88988f504d20eb61e88db8873344d49d7839120d10e1e8ab814302ba3c7401a8385224a066c0b987e50f7e0e1c8ad8db12a5606ac89a438782ba12041cc8f1c84c3121c8ad415d8912057401882c70b6e375a0aec489224a05748039135091a456c1c3911304c2457c165c70b2bc109860ae9007070e123489a82e922b600c489a8043054209841654387891a44d4174838706fa457a1c3d13502ba401c246915b0086145c2db82ca82bb122489a848d02ba457c1c4839105d10576246915b070e00c442382c7218a44943b4815c870f1234244913507060ba68638d2482bb0dec889405580aa0e041744055a26a057480380550722457c288850b22b2455c0a984fd0aae05f20aecf1d226a145c286915f22ae0e1caa7912502ba1722174d1351e3a00e489285f50d0a0b2e89a82e9200e4ebc8348381224a0e748af837d222605046d88f1d0062211c16590c4873b1c2c17a42e9a26a16a423093af10fa41a4470837b0722444c8af86b70702366c89241d186de444a095c385004f44d48ab850d0286123478e85f50086457c2d986b505d20e04834824d004e161c2dc812b22825e649d78f5d03a20c04baa82a506ae029417e83f3222504ae8af838120d21ad489a850d091a3c742fa812b05420a9493892831eba0d5c889412ba26a143438b4027a2be455c2468f1d226a16cc174838120d20f1435a850d028617d49d780271eba31ac15082a5011649c41ab92f5222604ac01483ad16490ba689a91570a1a050c78e82e922490e6e8ad887f226a570478e41d7a462457a080c3c505423c7401a819b02020b6483481d7226a29e440c87c509020e66a95914083af0f14080848705b1040678e82cb218a444c15f915b0bb2040423d91410ee21ef409c95d9073906ae23d914082030b2c86282bf0bb2444c1cc839b0282094c150847b08b2456c78e819b006a0f14723816108324504225877100ca1ef43e187a70f521f9c42c8df702e605bc08081ab03ae14248ac84bb095a3ebc056914c83af148445d88c31166121411b81d707ba1c2c28c45d99e3a1726889913503363a3c1cec38d22bd0b2e889814105420e5c1658f1d006a066c031875b0bb10b2e8898277078a0a8416582d120d2122c1cb913514f2221c40842cb8596456c889839d0ed2457a1cec5f5078a09dc16b82d104c2444c1cb82a1091244d41ce884e84c317241308489226a1434aa49156910f20744cd884f89064502130c2c7224a0b2c8ad82bd218a444c1c6816122be09841d2484781424b9a41dd7bb25ca0352237c69508dd20e655a88608527296423c417f852605fa41ac04b1d151d7e3af854090672b7c5eb8bbf27de2f2a151c5bf05450cb6196907720f641d46e2845e865b09aca78881122ea0cb48bd482fa0c2447c6fc93ae8317062c905481f87ae2f5a403c0451f9d179602180412bf9102e2ad8a2108161792402c74120151fc6b188caa8fdb1e643ca8d86854f00ec0b382a68fc3544442547df8612419a3d9ca0b2799026604c916880c3401c892915b1e3a457c03091568f63402c8b6916920da45842d3965e8f0f2304235471b860a380a33cc3090e35011e9bf804686c716e470042bb9a2a2be42a58af2803701d425c9493095e076c25e85c30c72006c22795372f5e399c1c184251c2e27441c082272c5e0aec85d8295091211ec5438d5b1cae42dc2a48d151afa0be62718d60803701d425c9493003612bc2e181db0022121c50986530f424f34be98087043a19e43ea89d105f22cb427e8363070a470200dc0750b86076c4bc801b090e5f4a00dc0750b86076ca9b97af0036089c4e84773899e08c2147d46d051d1d6e40e81391c5e51223abc063055224023aac0d713651d4eaaf8df68e9f0acc16f474b845a133c44888868e2b1aac38a86a8882f105caa2472981f64de2392c03f00720114762471b824616c44238d231032002c41746fd998a2e241eb8cb88df7145c89d46f9a00e3c748af915b2282066c01a85a725a51b3624381588d5b) (ReplayFast.packedGroup 6 0xb2e7668ed71d920b2c76143dd8ee24b44ab143ad82820e5c3ad40bd87ba0eb402880290d4e4f1450986ab022a1e74a2d93c9017a29ca1d2d13b200244fc85f83a5221d0f7633e96930f0a0144014960907ba12fc32f93c9292629ca1eec6a7075b184452a439b8072011477743998c5a41ca1c3c5070c1d00ae3bd84f0802f005c015437f807235921bdc5a70c2d00ee4b0803a86af1e6c3f64355808a1882010c01f00410d0e1c5838d202107be20181ee841f25b490441e986ae57820bfc3d5156d05e62d48ec0829b1514107411b860e0d0a03ec38102fd012635d849a805f0044244804900620d541c5838f06ee2ffc0a68179080e07a40fe81f9005e120c24682a12b7601f462692af280613f4319802710760654689811b0e16011a0a6c04902fa053c1c5803106aa38fc24180d317fe2a0c0a588d900221224222814d0ec21d443ac864f1eee115c14f859b0ddd0536024817d029e05341c5803106aa38fc24180d317fe2a0c46c8489054210941bd945705ee10d42b78a7c86f71094541837707160ff41fb84e5019a4dfc869437381fa35721aac48900e90ba60ca870b023502ce13c80b285071754158950d1c19077651d8fa6823f13743c293728123047c174811f0f4a02445858c95191e00a464d81dd18a64abc54c8bf908ea3262048c2830122326a141c11f05060ba69b08c9e8507077408e8c530e76190c08f87a5088a4abc647838316fe2fe400d816b201d0776208811f804e024408f8c7d0122326c3cd856316fe327c647823b087e21ac471841d080e314c63889810a8a326409e83731615047e5fc811f16fe323c0b58c7d0122326c3cd93b51616138c6439429193206bc2a38f5281234f245fc8c8f005227e43d080910a86152c2a393cd193e326410e865f00ee0d54452880f070a1b140c992d5147e2b2c80d4091991e2fe45bf89f9012206a40d681af18e2326439b85530a7e4f34a4984a3043e31f42048c9f2c420f14496835b151902466478bf916fe05ac3d08029161608d40ee8c990aa64f34a49821d18fa0ba464f865f00ee0d5445284cb0daa13b406781e10122146a0eecc8f17f22dfc0b58029161608d41418c9f0cbe4d8403b855f18fa2a7426080cf092207743fc88c5121e4e0c3b28c7115021034629428397f22dfc0148b0b06f631f49568c630822314c141818719290dee0d782e9191d047e64f8bf91936047c01343738aa650a47128c86823f31f4ae4887110022dfc11b83731616138c6439429192a32640c38549023e09fa1b9c3730a96323a1b9cc7d2b920284438880116fe323c915965a85d357249f987f4852f0a5c099426198123eca108cfad1d8e3ecc7d58fb7126a169cab192070459075e05f96e683a3123436641c1847a08e45e241ab8cde232a0cfcc3d07ae2d920cbc28908a1064e303859e82ef18643a941758e4a344477980331f0905ce3628a048077241c7c2803b1fc9032618094f0818b0314064822e82bf120c16b415d8f321e5c65e412b8f2a0844708404d809a1c82080c3b909b61b1436383f881f3067c4254061870a0b6202ac04508c5009e0138487226a015407c8e6920d1009e08080f9004e01540ae82d907120dcc8af80612225040607c8055054211ec6eb40f98716009e0ae8027200e0154080900702e6057c1c0906902ba3c7401a80550542009c2768e470b6a212c40888130f521eb4243915b08f6450409580f911e905ce803838120d20154150913514f2206443f838503ad040689284ff0201057e1c2915e81f358e4a658df72ac61acc3588707291a19b43c340618d6e04aa02ac02700c20154243913501f2057c8ac85112a52457a0afc173097e015407c817302be0574243813300ea279c6eb417382e603e402a8487004e5d940e04173871603e602a8487226a018401390072f7e145caa5915e80ab03e402a815d1e3a456c8349513103211ec1cd405581f2456c0ae847b00a903e60b9806101f205d4803806122be05dc704417580c205cc1c680f9a00e456c83485ab049a05747828f1d228201942258035004e13b47239513147223d44088819102608e40b281930f521f143d687a709a203e405a80ad098d05ce8ad802702ba3c740a9838b20d23c1401b8383224a0ba489a847b228206ac09ac70b2c7104ae0ae8f1d22b641a4a8988130f5a20643e288110f5216ac01b824d1e0a009c2768e47228204d451c844b1b6a37dcab1880b09a21c0438386710c32187c29b406182ba0184803817522b605cc095838108f60e44892813522be0dec342870b07521adc889412b80c2401c0ba915b004e054c834812b224a065c0d5d54f22bd065e2d5802702ba3c744aa870b102e2384a6181aa82e7456c0ae817282eb04ac0309007090e0e2c89a815d06fd057e6ac92e902bd04ae0308383200d01860ae8f1d0256066c892838102ba3c74095819b224a05d40139069090e44d49d79271032e457c030815d1e3a457405781d0832f179c12b86c5104e0db42dd84a90cb628920bac15d1e3a04ac0cd9125032e064c01384ed1c8e456c1c0906902ea09843f39141026a544c51c83eb10221ea4a658df7291a03f445f88c30fb2121409f812684c3057423d874682e701543a3412b804e057478e803502561f9c0b98141035713fc8894177a2be057423d8381090e44948ad86850e16))) (q (ReplayFast.packedGroup 6 0x350c2c7865128520dca103c0fb14690806100967f1a850806103820d168603ec00180fd1aba0bbc697943504ee4cac16d80810756249c0dfc41f1af906ee4388b43047a109c13680970376347c0df821b03b7061c6b741bf81f603f400184a51ab906ee43688512cc251fa04bc1ad012d046620e8c32812f10146974081903e35ea03ac795084e5f54b1e83ed0de2169cab185d50dae23943d687a910160464481867108f901a6ac18b8a80bb1064b8b8527252d006e00d93c900b9006e034805d0052006a034c65f00bb02cc1c2807500ee12e4a49909d089e5edc2e196992a6e0e0402e84af097a004404b82a10c720e0c8458487091211ec2338a052c7e076c0e7824304022d6493b81bf0ece020403482951ab61ec40778e3d1bf606ec49783870b5621d491441db860601d204bc0b300ea126c03a80b30972524c0ed8027095e11ec2b384a3051a2cf401884870b860e0403b8383089e5a6433497af1cce006c8268a051b122d64463920b012d128e03a85c30166076c25180772a6d128e03a80b3093712e4a01830380ee006a146c28d17e201d2146c07509720a3403a93cd043a500c1f280b3090e076c50983850c7a386a146c0b3167a01d423d8031090e0e0425784b92926159c0138383070a22c4146904d0a2a0c0c49a88a6860738840dd830320ce41943a5905488df1cc421243038702388403a8027060612bc872846f090e43b2237c30305662fec23d90e288b3138c92e43f98d1e1cf423e417183f22a0a09dc7eb02e2010c37983f90a1a445402187eb0de605c40b7813b07f2145caa7911c87f30de41fc4437899e12521fcc7eb02e213fc0b0845924810f4630880b30022076c3058e670cae10ca12fcb5f136a2d5a063c25f0826031c5fb425f96fa323463d8091129a324a063cc8d0122073c12f8b090822031c11a9361193a1e442a586dd0ce60ffc637425f84be31ec208847504be31ec1228031077b02cc14b416982d2488c36d425f991a02441de8563193a1b7412f8437143608ec74286f119250ef60488437276a0ef21dcc23b1c8a39e21b4d76f1e4506560508287078a274c0ca8027058b0ed43458d1709c6344c1eb8d36832b026c04f82a101420044a1483b9057a0b1401383d1032a00bc83c95bb1f123bac1b4835d0f1213ec1fc84de87a30284008847f08ca56ec7758369093e26820cac46f03290ee66c08f89090656ea1dacb4515be0f5c597430b8b0e165c31483b8859316ec3678484856318542194075816601d2118cad7113e138c11842938d2a009a119c2b1006e4924294895110220f44b7a419f833e3092096cb61184230bc4a68c2c816718bc05940df8b8a5ebc53940b381be02841da8029179a12f424784b7025a163422780b305b217142c1930505ad04b61da80292f6e037c050812d2f5e170c2478233097e0a4a119c12d0ef64cea096c029076a113cbdb812d0b86315c11982c9096e58fa164c0df01420a4c247423398ae037c050812d0b86171405983b50052399c227863909ea08ca096c029076a113c334862905925ab409642c98aa658fa096c0df014204b401483b50cd218a40598e67089e18e4b3c8232852702841238a188467028401484c3019e03ac41d8131065225dc119809081674ed4050838505921bfc050838101be0c2c62b8ebb0c5e037c0508385179a12f424784b7019e0b241c08c5707060a4c185811d093602cc19496051d2d126e014858d089e5edc31c85830a02024413c8233991a2fcc6488b7719161e5c1198e30816718bc0148383089e0e142e184fb01650a4e317802901be02842c6849b0526123a24dc0290b8612f425784b91d6628ba149c62f00525edc123942905250c2e31780290a865edc05080df048e4cec5e6877f096e12f45278293091d037e18583850616028401482c901be0c2c01480a105921d643a8885e81bf378c07680df097212bc54343b598ae2ca2185d3b5014200a431797b70f1616345e680e901c64a7c34483b5071a0c2c12296c327f61df43778860861700a431780a10b720ed4bdb8bcd01d6163461f93fb06150ed65e684bf0a9a00a4317812f179a12fc07585b90f16293c25e80e901c65ebcbdb929f0d124aa4212935b089e16342fa863910061bbc3c78a05019e00a41da883b0262163c143866f093624241198bbe893727f4098866f1212351c7188d40876b00a456289fd0b1e308c1da8908890b168c1b643af8b820ebc334447599b2121466d8b9119a211d465e87a529264abc2a185531996092466a816b09de1b74b48447599a211d45c84485972233449b08cd9197a11d64a68cca8413082453a445787a23a42228c1130c52076c22b92b9091e00bc22b81db022618a495c848f006212cc25b86690b8a01d4228809b013e004426f822124ee56ec7c494932c6d114622b81db022618a495c848f2b7600c404f809b0cd21714a3680750f121dfc3c28eeb00e5044e0ed845700ea136c26c81130f121dfc33f84752572114424784851f1200bc26c877f09b60884957926f2c6d12163c2877f0062217c24744758ec2159a22bc4af09b613641108da288a31714401443fa566056480d8bb9251110d64a68bee88335724b13936c87fb45c437d900c877b00a412f8c7b17ee5b3c64e435f805200444cc821f279904a61de835f02510fde2cb8ac90c61) (q (ReplayFast.packedGroup 6 0x121c07884b9095e006c01e80f51e5a3cdc79a8f2f1e6202b426788d31022220c24a85250a4e4f0c79940f581e211ec24384b9095e3c9c01e85b504d2204440b888311c203d47a58f491e8e1c2c05693d90afa15fc24c8d9b0a8a1b7a07ac03d0b6a09a44088883026a3d447af8f57015a133c24a85250a4e4f0c7ad40f1895e12f400d8ed31dae3b147658ed10b6a121c76a847b0e163b3c26787b70269038e1aa826a81bb120417b40c58e56072203ad76d1fc5016e1c2838f00b5002e00580dc80b70e342dd80e30022041c2408075018a165cadd946d091a121c1e882a101e2016c55a828b088a1fda078c38d0b76038c0088107090201d406286e90d8656eca36860b091a04c4243854101e203d40098ab102020a7cb398225088a386a080c38d091a0b3c08340f5ab760a840088ab5020203d425a83010822434c1e1828681e3270c0f581f51071031624f81b080eb009c03a810704da05ec1e8832701ce0e1407885bb083e1bb455a838f018a04c424386110542038c118882e818b104403ad623090e041c30883d10b7603140c88075004d064607285610ac613043768e6b11aa12aa03ac5bb020e18441e88487018a038c541838d090e041c30883d101c616ec03a84c10abe15b437687cb2cfa08c40838131090e0a841c2882e80eb16ec083861107a204c424380c5071a182c15080e3002212d40c884330f3e0fdc1f083c315860b1403a41918b76041c30883d10262121c06280c1096a39ac255949b0849031626584c50abe154c2b6856f0dda39ac25580c50f9659f40c8419d818202e20bdc17b020e123424383d1033a13141c2875e833b29840bdc131090e041c24083d102f5040e47c8102830b08f411b8af4820719b408141318b7653b420f813082d317947f241318d8a16eca76810701c60044098848702d23a6c40781b082d310845f041318b7653b4be0810707a2156424384ca820f038c00885bb090e041c240813129da070c0b482f705ca061426085650ab22f8474d4185890e041c2dd813129da260c0b4c1310b76107ca7641318902121c0838131059205a40bdc4c109960c6417b82b882d3363c07180110386232495c413181c600443038131038623243c586a30ca60cd2098c131091a121c36383850d861b040ac8d830ce904c62dd853b09521aa2083c131091a16ec376958b090a1b0c36085d7070a041a098c0e30022070c09885e3121a0db2098c0e3002204c430382b0826316ecb448422820f16440ac83a7121a0d4a071c385020e4e2c071848707a2028401485bb27f64ed452e968129da1bb473587cb0d8615b429e95a6823f2e9cb5193fb0f69041e01482c91652123424385bb090a1bb4ac587a1074e1b2a081c7970d3d03661c68326812f49341354081812e041a03acbd7010211d40818d7b01b22d0c1508aa1154a59fc6a189bb07ae21b443988bd123601d406c8b431a8626ec43887db0e76047c61980d7041901d604280751add040e6be8097882a040c6a14081810210446a14081810235ec5eb8d6f084e047c61980d90f3204c443688711236025cbea85f50375025e06c8b43023e30cc11a809707c2347c0c28201043504c608f8d311865047e21081079afa041c5eb8d7b1ade350c1eb80d9033a1e545a1823d15422a9473e886d10e61fbc45e891b02330ee49bb806500e9041e083841301b22d0c61980d70822332a083c4151afa104c6bd879101b22d0c5eb8239088a10441e2801b07c60e041ef8475018e00c468f808b2eba487c76381d70bea2b1a081cd7b17ae0f5c01381031aea03645eb819d168608f46bd8e7910da246c45e87ef10e21e642138aa1154a35bca4681872c7a0fb49bb97d509e601942d380890242558c10d88e5036a1e9a081cd7b17ae14946b780d9033a2d0c11e8e7910da246c45e87ef0f3252340c3963d07da5f540d085a711f622b4ab140d983b603640df80d91a862f5c41f80c707a6350c06c811d17ae0c040818d750f2a08ec21e88711002219c43588e302321c743ca823b035e152420c8deb00ba05a40ef410397ae350c08183d71af5040e0818c331a86047c6be80d901da2f5c11d81312c52154ca14933b10e221a46ae877d10ba041c04b9505030a347c2028d2f279e1c7c16d84a7003625ea08fc41f01b1040e20e80d982061084081823f01d603642ad9255026211d45eb8d4304762a8c6be93d310d249f41038d2f148a005c0bd8d5d1d56127408f42078ab604c4194840b09fe526a081c0d908ea2f5c6a1823b02620ca461993b51afa4f4c434885d28ea34bc08192690aa64d6a081c0d9026211d461993b51afa350c5eb823b27a621a442e94751a5e072c39b886d10a2288470d834b1a3e56dc6bd40d9827a4ed46ba8c33035e350c23a813117ae08ec2168aa11afa163c9e984190a9203644388869252e200493e830703be4f6c0b1827d0306040c10d41db848a02cc05082970c5e332a0cec1db1866067410341db96860f4c11e85631afa1e5421e886d0fde022c9bb8d6e833b0f4c5a1823d01ae0a343ca962910e221ac43388e3033a3574a148d750832152438e840100b906761e996290116109c0ed819c840f0f4c5a1823d040e1f642c94207968608f410380030116194407e8d5d28da11a41e98d6f077235ea146cb431afa035c6658667019e157c03b84ca841b) (ReplayFast.packedGroup 6 0x12ec0ef873281470284099862f051a0a2c05080cf023a0b3c0508029018e02441b8892d25521e9493a8241082a0ffc2a18bed01461b743218749126624c44008837045e0b74187411d816618bc14582470142047424382d5276a03ac14b8452823b03ac9da862f023a016c146828b048e0a74373820f0aa626a214ec0b3000e38fc229420f8dce1ce46e4411d81660a2c050802905aa3a6406380b3004e028408e820f0d2a3cdc867961122fd0a36317828b01420b3c625824701420ef2145c0a115110a0e570816b15e907a61c293af05420e0400d917306de446c0188f252f060a940f442698a2606520eac0450e8214440ea4267872e01b44e2426382fa031a12fc695102a204c47987ad0f7109162be8dba847f157c009879d005200441f4924f21361aa211bd07f1b9e45fa08cc23b1cf221b448d88bd0fde21cc9bb808b023108be2a5965a844b45bc8b8874122d1086e89d8769217d08667f8900d0ed23ff2108d11f225644b41a28f1480bf02cc050813300be4fecb518247045d083e0509181232e434479c82ad0142047479c961121a10836256906c840f0ff4a3c4201a0de4124838906303d71a5474141df8efa15ca0edc219045907660cd8a5e83ab15ac23140bd802646046d580bd2e85072688d8fa5060e43720e2c5532861070e0099390837f5eec13392408377145c05741b79b3a23da0dac01324a106c612f8ded079d063e246817d80261a9a017c0b3005d05ce00986a8829f232400981b10b7203e4309412d802619a2094c71f0d350096012830c81a736a43158956807b28741318db7007a3f2a066c141263a15e418a40738062123a009c01b0cba194c33080730d421a8c0e88607005200440c98611041e033434c805b0726004c2eb85850b2a0a74203814a8027006c32e86530cc2021c03986110d42123435181d10c0e083c014801103261a6402d80cd00260e4c3c1802b130a51341e493c901a5004e0148011002600542c28665288a29ba066c6990c2200a4008928925fe00544d08595288a18da039c661003601cc06691e315d210fa066c0731cfe198432e801b025a120c41a8129019904b6043801b031e0562066c66100e602f404380290036120c0178445054200a4345896b029e4f24066877880e7021c00d807300622ba480d407380e6006c83c4073810e00a4345801b091e00c401782a1004e01cc25984b70076053c09690012006256c806414fa24244ac4ad911e825b421c096895b22d22514837412d838a44ec141906280e7021c2478031005219748cc82a1005e284c330865300361e8422292af15d201cc7cd835f097e421c56184e5029e133c096817301ae1bf20b9c3b502d62b72096c12d1855053e8998dcf20cd021e0138049897212bc059814f280602cc0a7865f0166053c2e184890036111425c93cd043e021c0b9817d0ca6232402481b5256505f646480b3003639acac58a4102f906d61af817d819a3c520b9c489097a3b1a043c4b90166021c059814f02e611ec0be86530576048c00d84452332122425e88c90b864acc1af899d1f561dcc7d6417d8166053c2438a130f6505ce059814f279a087c00d844508f612f446485c3010e4acc1ba838b0542194c5208173050e033456293b9029e23249598487154e0a8424484bd0d1640e404a87c1114613aa0b9d18523122fec7df408782e6021c024c14f08f6466424484bd090e1a2c00d8abf0d3a0244024821102462c0458197c5161905ce32f814f80ee12bc2e1801b11925a64bd7844f097212f4a49908b140a399c0a7829501020b14856414f87160ddc0a7408786f20e3c043414f810e02cc00884b900ae170c243814f28065be48e097d2829f021c25c84af08f6159c03b8489292612f446480570b86006cbd7844f2a6e58fc0b9817d029e11ba0b9c07700ae4abc203877d0e4208c4583889926fe310a043c01b0726021c00d97a11192399a043c487142612f400d8b0709121a7405980110b8612e425784450f424f3404381730122087cb398ba9215906863be8820832313fca1e92d4815b02b4169417b8dba51ca0aed00f1db65bac80041538f36057465f413f82a615c209ac5a5104a1822098c2d90121041e02b841d2df104062d8826a81f3178c2f087ab2f6d03d63a081b681e302ac41695be81634fec9398860815b028402d864680d7516c5384049891211ec79380f50972012476d85151e41012625e80f523aa04042da82691022220c07884b9095e041c09880ad00923ba47738ee51dc2149c21b4049815a11342da826910321fa44088883049a006c09f81351e6a36b47a48f551eb2133c0a1922d01f2012424b87a70162075438187090c3a01ac29c4135869a3c7a098cf4f1dc60e1c7a64107897a03d408080f1097212bc78d801b1e3202b427691d50b6a09a440b88e110321fa44088883020e3cd46d68ee91eaa04fc2678497092a160430e861f0a5a1b8c43387030e1211aa083cedb23aa16d41348819119e07641c985030a4a153a080c0f501e212bc77b8f01015a04042438efe820312e477e8ed90a2a12bc77b8ef90036169c778870b08f63bd42ea81012a721802080c5d5099e15741d440f581e212e4257801b090e11ec07a8ef11dfe3bd477c8ef71e023bf438585a70baa02b4267860111ca220c24a85250a4e4f0c77d40f588f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5246c187a10ad200740be8675036a05cc00983a3039a4f34260821d2b4614f43688192839b4f240e185e70aa615bc0e68367032511f624396b688df035c09342df85be466a0fec1fd0ade2252235c2a1058e2d3a22ed08108ba253c2be864888bb00fc78442a7854e23c2220c351223d0c763a0831c86a3122478a431d8a2a0cd2176c69504c70b6434e8262829b0c741018440805b1e4437886ad029a00b43a188b90d1a30e2055c61b015600cc04989010f7a20ac405835105d90aae55e8de70a2e393a119c5ab0465080e0098202827b35ac09e41b5836a376a133c2ab04cd054e345815287730f5c1dc43af80260eba177c01305dd0c6e009831a88a3004c6f1424b8026092a0d0c789034103e600980f88863171ca76412f802604ba1b1c01b06c501ae218806a889f004ca9b444380261ae2220c0131ced10fe00997ae886f004c94f43fb8026113a1f4c01312190c5e00997b68293004ca30406b8026052418b80770abe01aa053c5ad014d065e1f0819681a7006c069414d8f2205321f2c065294d0efe15988f481eb3e9407a8fb0866b16c4919862326c9093e127875685970ad416543238ada130a18ac0130406052217fcf4505fe0e6c22e887d11c24ebc372907285ff3d14831913f1e2e1b94a62895485d33dfc837906310f64192039c4b30eea01ca038c2e900e10bce0098e6685df10dc18583fa85c71084211875d2f750a6e06a97bb2786108c9fe4079802601e20d1c1a3300e02e416c42578d0e5b720f4c05b05b101be037900c838b0bcc7ff41a3b00e0cb20a3c1e905a60ee417740af80260c8a02fc997183d007e971861104ae0f941ca836f090e016c1c087350346123412586770cf619f414d8301080a2ac40a3937b003a007c17f84fd0aa65eec1c08169164e27c473980a100be1d0405741478f0a1e241f289df07d2087c0e2814685370b8c306853b0cfa19ec33b861104ae0f940d184870c0e0c5419a829b2d422b041724335803a0414707431580b6411421242e38efe4aba12bc1a30f4638a42208715243627740a341a38c1a016c971836f066903ae0d18091192e03ac12a8c7513da32244f781188483095c123822f08320902125c383049509eea78826b05c63702125d3c90c22123424381590c0e1e840a5827a82af1b140ab959e808b00fc0228f8e80530c54125814100510d5618083be80df01bc0134169900e0d540b442838806418c04b90e0829f49e474a8517203d02be4ba9139015e445a003c00705050046008814e804b001c0124185800e06120cec00703390c2e008830a82e3001c0b842c5800e0b12034c00700d108c600382308227001c08943af80220eba21bc00708a10136008804c832700440c941d7800e075a21ac007106510ce0038d168857001c2ce4423800e2a0a20ac0072afd102e00388a68177001c05d4147800e051a015c0110055082600882088447001c111440180223f0a069c01101a50fee0038c0287d3004472843d1802212821e7c01112ad0f260088998877b001c81a43b5800e395a1d5c00717c107b600881ec8753001c6cc4105800e04121d3c00713a90e5e0088594870f00443ea4373800e26ba05cc00701710dc6003897086db00444a3435f802237c21a9c01110ad0d3600886ee868b00443414339800e582219ac01123810cb6003944a861f001c976430d800e192a183c00715bd0c0e0038ae085df001c58242dd800e2bea16ac00715cd0b4e0038afe8593001c58942bb800e2b5215cc00716210ac60038b16855b001c56c429d8022168214cc00715d50a5e0038b0e851b001c590428b800e2c6212cc00715c9095e0038aee84ab001c5814247800e2d1a120c007168108be0038b2e8453001c59f4227800e2d22107c007166907a60038ad283c7001c58a41df800e2c7a0b1c00715c5050e0038b0c827b001c5aa4137800e2bb2099c00715a1047e0038b52823b001c58e410d800e2b6a085c007166103b60038b3681d3001c5a640ad800e2ce2051c007166500460088007827a001a050c01b20e207a489e405f80be025c8319073015e417a02fd0eb21ba017c8784097860a025c170405f8d6e250caec40298286058c8bb90f720463ee2003d3b5179a03b40508247015a001c09b801b052e297495483850706017c1f192750f4a00a41ef80a308a610ac074855310c903a600380a107c649d4014847508a6110c1998ccd20b2436465940ad81d24cec3bd877d048e001c050805f02665a8c94a81370e5a042c08680ad2ee90436050800704aa02849fd8133000e03b450a842481d7024464b86dd202205ac21a8bf481d32f3400380a104aa0f941c1836f00be091c00d96a314ba4a5414b8a590aa603a425a84bb1a3225bc4ac836509f6096408f40b3aa4a419a058d11f20c60abc78b40a3844e04343c6400780be028408e82d900b62f34243862f01661cd41238137000e02c41ca96a30e5a028c14c8a5d27f6033c2229273054209dc12b93b501d203ac4cb86ef04920584b7c81510efa1e0c70d933b05b6150c0f187f924fa077c3f883390df9077e050911f065a00e4114411d8146091c1fd85ef01424fec295878d0532091c05081332d461cb40748eea8147091c050862f014602cc22282cf052e32c2051c0b301460a2c12380a1052e434a051c0a10266028c12380530c0a) (q (ReplayFast.packedGroup 6 0x3e6009826d143503d612380fb01fa000c9958d6081c3032c0a840b3959a0012033c3271bfe0cec0fe4005871600140b880050142007c0138481090e016c180831900ce3bbc839906320ca415401c929d0c3621dc90b88830e8241b425a80b2800b028400f80270902121c02d805702ea3bbc83990631efe4194091929d00ca408443b88812dd604e43e8891520aa0384180800506ee417c1c19061079a5602070c0271efe418c00f9065111a419c31a80cb05ee383a050c013090e016c00d85b9088a2324240838b02e203e444c8437059e110c05083950512011c1b6837701c20fec96c844f09ca3d1401380f50246041c9bf8db2820f03ac1d48e491e0e373c27340f582ea3bbc710827a81d7004c162808081c316e43cf8761098618a41cb40478026006c464805b0b72226424082ef05ee0c2c39d84210ec2004414d86af05fe011a050c0a105de51b4210814b053d02860098027003611141188ac280cf0c047cb801f0b620c0405080310542099440987ad0906009ca7891311c4e123489d404f896a05c40798301009e0e3c20a801f0b620974b7c80d500ce39cc9d58031227243841508741036e0b82064c02704ba098c34a8a0c80cf097406a80a11ce5015e033805700ce007c06480e11f2e3c9c24391710e9e009a070c3890026097402d869d05b2031c00f80270cf20da2064c013003e09747db805b071224d47d982d90526031a033c06704ba016c24380a123c1019e013825d003e51f434a80c880af019c013801f0b5a0dac13588130f5a205447980a1090e097425680570d2a15dc6098ebb0489015e0508067095a009c00f85ad06d609ac40c87cf090e015c36a8f2322d23ecc11280e1066a073c28396f922c5019e01380a1090e097400f80c90d2a019a064c38304c502be050848704ba007c01380bd015e3c8475d91690da6453a05ec30102e102be009801f0e82009c05084870b5a1b540578369010211d40838e2c815f00dc1359215102645443d682b30d2a04d2050c01f00aa028489c87411e2e00dc2d6809721c2105426540a1803e015478b80a11f523c5c013825d0cf20e0c05840a1806e007c2d681fb096a009c2119133060218641358c1310221a54441913b082a4384a8584cf1815015602a80a103f6032421140a1803e38ac12e801f1d8e373ca7882af070651ea02ac25d0736007c2d68055014211849d584c910fa0c04184896511c24b241f980f48143015412e851114b653c202ac01f0b5a015428880a104ba0e6c135881910fe249479040a184ba02ba02ac01304ba0e6c00f8081014201549d580af882a213202ac05500321d049d5887d0d5e0c0446692e5084614940e78550814309741cd801f014200640ea86b5082a43a2050c01f22c23c849d583830c860cdc894401f805641c400f8f2500620a8424480ae80570e2c015401f80560e2c00f80832f0a02848a4847b012902860509071003e45bc1f88a9e814300ac1c1801f01065e1404a84b122a6009c838916f225a0b640508301249208cc40890cb0f52045c1169305229102860b8802a812b02bc838401f805612048a4838b090e17d400f802b20e20abc1c1912c80570254014802b22de016c8078381110a0282015c095227a02f4838802b2f06373a05ec381005102560148381005641c42439785040a45bc8078f25006a234c40888191026009c3d487c50f5a365423d91488053004c0158f25225a02f401482b5055245bc15190ca805302f489680eb00520524014900f00563c940cd803508f64524a9587c711de0dec0ac4029a01e00ac792819b006a44f401488810f8e024c04a800d03b245cc02d916f155a0fc4829813b22ca056e0e783ab2a9d03ae05e900f00563c94896819b006a0c04075913d005222043e38093001a07640acc38d22e503ae0758149890e45ba075d00f00563c940cd803508f64524a9587bd0f821ea43e68027045a454c25884ad1f6a0fc45d9916a817b44b483880bd22de403c0158f25033638341df9149103221fc23d8028817b00ac792900f0336016c8b994a900ca12048a4402b891200c40159071054202be6e7913c805744f4807848d22de00ac8b982c7057a44b48658483229202bc411887f005102be133837d223500ae918888110f2206c3d680310542212c83882c7057a44b43b790ca805344f48078043246245cc02d916f155a117a00fd16f00ca44f401c808300b645cc2d9821508be220440d801f225a148c4aa838b20e1007e89e838103e1004e009817c803b264449640138026007c0e884870f420524265856f003a02bc532823f098a092c24681730386056402d86070c1a4f24212802b1c36056c0148cb11e2a372403440298026052424384c5015e08fc53281590c0e18349e48173084a00ac00f81d10f42132c2b7801d1c36056c0d4824b0386016c4cb825d06b6154c13b848d044617d434580bd01d600a478a40bda79205240e181b1074e1d544e94029815e004c0a48a650996154c11f8543098a12449e480271ffe376415b8dc9017a20a412085b30052200409181e0803b004c0a484c5015e070cbf1874d07ee007427441738026007c22241598822004c00f848702b2004c0a48301015e063c532805b1b65056630681c3125a48e44c8853b1c2505260c7814902fa004c00f414988fa02bc0e1815907d2) (ReplayFast.packedGroup 6 0x23b447793050fd21f1442d809307b600341ca816f04ae073c0d140018236007c00e81470716009c0008f151c6a3ffc40482112b82254c43b88790ba6174409c87ad0aea1e440ad912f0e1e0df448b910d0d7a10ba0adc38b1ffe05260dd8375221900062d2838b071a0524ae0803910ee220443c895312be04e43f587ad0afe174c2e885750f221c2c0e2819b042a414c09d8001001a459c2a5853309fe0d620a4cedb1e4e010c385851705e9051e1c58f23227644ac80685af033608540068a5f071a45c200ec01f07160c7c08d802703ce0da40378695006a066c89d929d0b5e220410a800d14be45c4829813b02b6458a007c11b004e0b5c06381492566003c97488490716007c0f3836900de1a540cd913b21920ff4a51400f82360b5c0a492b3018e009c007801f0d2a44ec2d781bc801f046c16b814925661714534800f088a0074247846901220e9c0a3401d8236111416b80c7004e4afc271848f01222ea44e9801d0cd606440f6834524820f0c19181f28293046c16b80c7004e0c7c15b81490d2a232400f41498602031c89d88c902910ade08d825f871a025a112c57d12a506f67918fb3176a43220a4c01f0b5e009c34a83691f66302460081bc82370e0406dc11b0292009c00d801f01b6418c777906f0d2a0dfc824839b253a21e4106c8a108ee4c120a4c11b01b6006c00f838302d20524106929d1b9e21dc150833105662b1c09c92831db63c4c1ca95d9070a3c9a106c01b003e036c0a480270d2a3a6478b8fc12a26204c3d6825f0aea083436e8080841b0e1489f414981b6046c791913b0706403400d801f1b9e0a841989283223206ec1c291708237123c06dc385004e11ec00d801f006e036c7918ec71dde234478c8f2700ae1a4408d40db803611ec1c18589006e009c06d8f7f1f663eac49a81490fad036e00f80270246036c7f1906f20e641940a48d1d0102419c28a820c81b7009c00f874f01b5046e15b84ad1e35036e06d822508da046a15bcedb1e423bbc18e8ec6833f3c9c76d92311e2d004e009819e800f004c00340df8026037a0c2c013030904fe009813e8103004c04040c78026031a118c0130461044e0098112854f004c23a41c180260702151c01306ad0a5600984348527004c219427b8026102a13ac0130545099600983b284a3004c44c424b80263cfa122c013077904f6009813c8483004c1da423f8026286a119c01307dd08b6009889e844f004c6c7420f80260c0a102c01319e107f60098ba083f7004c68241f18026089a0edc013041d075e0098d5283ab004c5b241d18026342a08fc013023d0476009811c839b004c60c41c3802628aa0dbc013145106d60098bc48327004c6a5418f80262f920bec0131aa905d60098d8482e7004c686415982aa2c8c30c913282a33dbc832414b8702025a06dc0970702036a08dc4ad22a1036e83780371f6645c404b801b003e015c80680db063a054206dc98d22a100de25d84b1012e0e0400d801f139a122406d811b20de45c48a891691e460e0c01b900d242a1454180973d0b16075cb2c81cf2a32094208dc0130976009c04b801b003e1a5408d8f271e420e0c76d85150101046e0098027012e006c00f869501b612ec2588381139a11ec040811b02b2052c8a283830a2a400a0acd14f07061454802414b8d2a1864116883d0c89046e8aa87131852452a06dc013097612c401380970702006c00f82250d2a04d423d811b0102175406d92cf03b6455206dc7410dba0fac83640af85f2091a04bc48900b2052c8958097010e007a04bd1711e46255440c87e9006e16d431c80db1f66014c25884bb22a208948b48097015e4854876900d06020c3428a819b0621036e8b880270c723c8c4aa88190f9e1fa40678c0908da015c06d915102a312b48b4414b8026016412e869d05b2031c01381498092045e34a801e80b3045c0138049003e273434a814909120164793912f056a11ec8a583dd0716404202cc1490716004c0a48027022e012400f8695010211ec24489cd0296054402c8fff116e3b6c801837b11ca23ac27f87a911c23ff411686b7200a1b7c256880480b3004c024801f0d2a020423d84890a2a016489091451e321c2c15a819b097615d47d588ed024624fa02cc4890092007c34a85d500b20d44790870b095a12ec2fe8f1b1d8e2394267955280b312242e580590092007c01a815905420ad413a912906020c7c2568fa71b26448a0acc0350092007c34a83dd2be64afc25d912882a3449c78f914320120ad41ee414b804e012400f84ed0a1e0a5476d9003095a12ec6fe90051a3a3daa0a4c027022e012400f86950912098a098c69d026104d679387411e41046e8a587412289045e837847b228e045c04384891e46009c08d8225097612b47d98bfb22a1046e01384891e4644ac23d914700ca045c08d8fb318122fecbf891510f861f0425687e70f9a45a41c580dba2e2403428a80da8237021c00f89cd09123c8c8b884bb071645a48068515033600d460283752231045e2448f2300b2172c1508275063e3ecc0198301010e007c08b8225095a009c604915108f648942679146822f021c00f89cd09123c8c895838b201a066c02c85cb054209d418f8fb300660c04198917106ea0c4c88c8e7121da094c60291471d4a046c9f1844b00ca0a9a083c80d20a9))) (q (ReplayFast.packedGroup 6 0x23403182a906ea25ca046c3750345018e13a801f011a0dd4031408d84ea1204ba5819b0f01018e0cd8fa9221e42fc1d680630f7a1f8c04680d70de505860ae8059003e0f141c68097004205820d1c1c71e2d057602c83012b5a068a02cc05903920c0404195ad037101660e4801f078a0574806838d038a06f402c901082bb3b6c13a815c839307240e9827507163b6c0aec5351fe2018c76d8dfd090e05720e9c38d003e0f1404b80208393007c18095ad09120e3401041b9837207241c58de68393120c180848905ee29920dcc01f1db63c8c1c881bd1e4e1c2c02c4161837a05841ba81c682c305840dc81bd003e0f1404b8d3d02c20dd40e48fb31f6e0b2c1ce41c9a57a220409d80d70ca9071e78982e71e4d06f600f89cd078a025c66b8f1722763ea489f803306ea1c2c88794c312220e2c3f49001033653420dcc19b0092068c78b83751e260b9c1c68f26834701244b5801f071a00c415e80210542009c1ba83a5028e0b9c0c7c39d2231051e8b881eb219904fe09f80d7028d052e243814a80b316b402c891110fe4af423080391d8d016602c86e0831702043218d2a82b71234002410f8676043a0a6c38d00b618e402483850692139202ac63900923ea41c7838b1f6e3dfc02a803105421392010c639029a00841c58cd68043063c31c814d02b6062c1c5838311a2210c1a4848309ca1c2c010418f8c7205340c58083004e046c34a838b04c5062e1c595d2829b056c31c830124820aac0a6818b0a2e3b6c31c82e5004e01bc6fe84cd12d1062e31c924105560c040a683fd20023c5c013811b0642447c34a819b041d05d676d884716a208647ff416f99a6145c66b415b8c7247840ad8381225d056e7db913f0c72393c8f089cd00220c041c5834324820534793819b124a04fc44080d70275053624182f705c9051e5b4864303a904fe12c8643041d04f682f83091f4903a61c18cd2809303a402481318702045624380da81d301241c0801f0062122c23f895d0542574c01380e9022a1a04194813d061241940989048827b3eac7ca81319d52389a08ac7df1f5903a601380e906123eac7ca841b1c4d03a60138f7f20ca103c8244049804e007c02480e900b6122417695d281d3121c04b404984ba0122062cbdb00b3190c0404049871a121c02c401180ee157c0088049022a0e2c008855f00920c040628409137903161c0838d06ea03a2024c0c5071a108418083ab020a157c008804906a61302024c0c50dd60e1412881e9018a016c02440c580220c042af840927ee0312077c2510bf103162af80110602108421183ab003e04c41ba80b9033a031427e813d2f76459c80880ef227e455488e86bf115e13da09ec30108420eac008855f084604c405c80c509fa06741ba801f2f760204320873b20861b944858911115621fc22d9139226640043e491368263007c201973b109a0e6400c86af0d6a4b54835830521d1045620483548213121c01b40e99bce072455e8a9705ce393a072c05b00e10046008830100f1004601380870842006c22282230f3e18e439d830108121d843a88573043e088405097bb0cae198c62680bd0412004414e818b052603ac120800f0bd23ddc00181091ffe44a489090df010642f419881d30c060cac20b40bd810e006c22286af2ce60a1c19740a1805e02840074021819e0d3c174401780424eec12184210ac24abc233878f0efe11ec01380bd07a2177c00b4021a77610840e78561255e1e3c3bf8027017a50a4a32802101d203940408d47155e2aac1238d7f1ae60ee40dc846928da000a074c42117b6039620080df87865f04bdd40bd827a037c05780bd031e09642718bd0815f02bc04040df82fa30ec05640bd84760f5c73c894d01d205d47128d6881273f042898eba80e301cc03884bb096a123c03f8775066101fe039804880e301cc007801f0236009c03884b108f64acc131869d03ce0da434a906f228e45442d883e5099e01bc05e8567189101c6039800f091e01c4260407382360a8400082d880e3046c02483490662067403f85f12c0a101ca1984788093003c00f811b004e00040638695019241ba007c01b1192009c024800f0d3a0b640988073097e024c17981712f7601c2049c4b7097e009c024801b088a1084171872f0756108c4e984fd105d01ce4648079003611144648027001e1a7416c809300e604c4024848f03ba037c36e8c9708421e7c33187610406035414d97bb1b8e04fa06fd073227e433448e8f26812709544e992be80e7006c007813105b21a7446480270092123c03f93052c0a39c43ba91eb068e18ac1d78073096e0774101942907f620ec10b812304a9003e0138049091e003c07280df0125039603f85c51192006c222856d255e157c18a843f038e39c206fc11b004e0124150836305b20b5c00088c9091e4c142f884c3062a18a426b81ed152604b454787270f3e0e5a049c0270092003c464848f062a39c2007c331001d007608d911f1e2a00e48958027003e079c94e837f10f2123c10690bc8003003c08d8001088a17140a692e9022a014418f8339003a0c5c06f81f501ca4abc364877d0699007625f84210ea21d6408283cb0ae60a7c32b821f0791000608d825f003e0e2c18f800f0236009c00e80c7091e01fc0a38001223e3c5c800803503360e3489f870b13ca) (q (ReplayFast.packedGroup 6 0x9b4246803b004e12244648483007a00fe08b913a807b0c0489d90631d3200f440987ad2ac60b7c7e3403b9192122426284cb060200c404d809f0072120c2468b2300923a6402a906f06022c8c22e803f008a0c9c065863500ce00ec4ad8041211d0116827898f1ef500fe5918e830bfe00ec022803f11ca23a47c3881d11e6099c6fa8f8101c23df202ac8c9004e045c246830100922d2a029c7a9103a01b42ee951b050a13341ca8230809309b401840398062009c00682c7058216dc00d84830912123400f815108d6389c477881b00720e0c2014041844a192201cce99001a476c10040378a6254bc4ed85972af100860108026806b1d0402087e10b020552010c487006e00d40738021096212ec02984bd019e016c2e3848908f60de403b94930ace0e1421886ed071e1a7458382630d8201bc13d809914ee14241189126806b121c244807080430e340844019854e078c2718cc280230a9c16484e31981003600680110032006c0438445004200d425f802701425eec024800f090216e417780eb01dd00d6008801900420c0400d83fb010e003401a802f0071012e00d81e4809300640088021060200341fd8087005e006c01cc031054217e4018802f0036111404384831c7e009c17780eb0462490412d83b7031900d6008801900420c0400d8445010e003401380a1001e16e40978a87008e03bc2b0899704610086008830105e600660108035003200e201ac301004201240b8801f001a012c0ff83ab00aa00d47cd80bf0b1610ac0388edb00b649e492096e1034215b42de40558602008402581ff075601240b8800d00aa2ec4215807100b606fa02ac3010042012c0ff8105009205c40068403003e4a7428b88790f5a01541cc90730b1610ac6e780711e4e053c15082af01ba5f8c897856d04c901561808021004e07fc00f800d00b60e1403883490856120c4318e272e79012e1808021009205c40068403003e5eec02d804b253a220440d80550a2641b46e782a10062024a02acfe3201a373ca8982a100623b6a025c01f0096008405f8049060205c4bdd805b001a004483183851cd60d2406482fd080e10aa025c301004201240b8801f001a00d44268513176101260138021003e004406280810c861a5434b80af048e005ca148c371af235cc0d780490a8612d4540920d1a8e000c1ff8a531a650126a498d7f2e56351a01cc109004300440068301220a00e401088430092016c061822b044239ac1bc810f05fa0eec16883ff12590126006801f00b201548f0804919ae0ddc09e86b7031602940254059801a478401088430092007c0b780cc804300340248cd7003e0dbc09e802111a20e148f081bb01d10086024801f159a01641c2802080b3003456695d30b6e257400f804919ae027423188811036016403a91e080b300340248cd7013a541c02c4039801a012466b910505b6007c01c8031054202348f080b9078a0dbc1c1813d19a61d147bf8e05014d02e60068843003e02e4066c011018a02043218d7f07ae11146a340b9811a00e4024801f014b1234010408d807200340248cd7003e0e3c669838510860234286851314b60534184906b0d8a15bc2bd408d801a016cae98011071e334c36a80830092335c04e801f018a02040cc86430d260de40a682471afe115c09e80d7019901d6469805b00620a8402cc201004d00e60068039009647841c2800d003e00e4008804b23c20534184804919ae0e3c669850d20d6016c46888430d3a066c2f9813f03ee055a025c00d0092007c36a816f000a008201cc01f001a012466b85af0072334c1c7805523c24af443e88e106ee020409e864329c100e600688d1003e00e40cd947b06de003400f813d0072066ca3d804919ae0e140dd91e08073007c00880c48033122400c4035801a01d200cc30101c900361c5800d071a052c1c0911f071a00341c0912f1ffe48c443b813900220c041ba910d0e46577c0e783e7088a1092006c00d003200d402d800e806b0dd400c83c5001a11140438035097e12dc013800f2f76120408980ea806b00341e284450b8a0c0401a8011025a04bc113848104ea044c137802701a608c201ac00d001e00661e2800d088a171404383012b5a012c8f1883502be004417782f3004e03ac11897bb097e0dd4069400d8602007c02c838d02120034ad6802701060dd401888470542006401c81750a2e00d4021818e80730d0c0218146806b0b9c0ba4019a27e086c887400d80b20e34084800d1bc2003402c838d06ea007c1808035033600e400c81ff096a02e40139005014a4a7443b80710bb612048014035838e3b6a00cc19b007240447fe81b32015003602c8375071a042400c801f001a44fc8878f170b5a00d404697bb067e44e2046c05906ea0e340848019001a3c5c01a910f02820c040ff84b5017244cc052844d049e42fc07b8dbd056a0002006c05906ea0e340848019003e00346de8001056a071a006c301008616bc22f88810276073c05c80a50892295407b82a1001a145c0b38f27049e433200cc38d00a2007c1808edb200240447fe8039089216bc12986b70032402c0ff84b506e6041405c8027134e4014052929d10ee220c2ed880b092e400c2e784cd08f100362d78c6b001a050410a8f1280c73b6c15a900c80b30584243816104ea016c0ae805912d6) (ReplayFast.packedGroup 6 0x1b742fd87930de229ac3868bc3122e151401140778216028c016805280b308bc6a28bbf00d629ac69f400980d600241178d371a8a1ddc5df4009800e01b40358077001234e46a687771781002602c8d3b001235445e384e30e3a15140458f550222158461340598f2617ec53586f10dba2ef438684e300b101de006806d0f26042c15c80ed00a60e9c37886dd030e299c20e813680db01ac0128d57004a01b2016c6dd005901d60ed817d03ae070404086dd00d6076c11f81b502fa064c04590b480db2f240568a6b1a9d01ae035841d17de01d463c806d004a31fc0488b7318ea1b740b596cb18ed01d606382d3285231cc037c4e3004d01b60128c7f00da2fbc2a58c7480db1074035c00d188d019e49684f905b1017e00382d8805f097439a8dcf005e460202cc103123d01560128be680a7014c208805f083e096402a8133021a572402c816280bf1014156405990d6238c02a813302520c1a02ac00d083a0aea029c00d0575013e380842e809708f421e886d123622f43f7818726ee5f541f683b9291a166403280890bee11c419e922c808b03f4336879b047a109c438886910de1f6c44d88f908b2134cbec80850baa18fc31d950f0c021c64472842f0f521bd42394043800e0b5a011c4ef004500ce6ea887111363fdc30c803327de02a42ea80650b4a03f4434885d01e20bac42280ab030209fc3264041800e3c52011c8b9118a008a01cc00d06c900be8cd902907ca3d0a012c0390cce009c00693750442087c01c875d0abe01dc01785630082009400884fd01a9010600d964b000e080c3ae866300ee1cec1049673183e010421189a90179010600d80771b6500e620f936126ea08842af80770982132c01c856301820cb40ce8423005e1e7c07290450ec6264c1b7872709be003441d80ff08d232ec66383b9171500e603b855f0982132c06093750442087c3cf856308460eac0ce832d1306039482290d70ec6264c1c9930309be0f0483c8e70805f1e7c2b185550e5e15cc10e88a5005e107c1d584b72a9e2eaa017c55500ee132c397841f0eba00e4017403f823e083c0f8894d03b500e605089f2805f5fbc31c9429001a0912004c0091a5203b40eb94290aa634ec271866d005e355c01c803f035206b429f8c2709223fdc44b88fd2b1e107465f403f81da2f1c11c80091a52075ca148d3b0cda03f42718429007e50b40c38d4c807f00e40768bc7005e355ca148d3b001234a42928a7f14f6075c2489659184e351407e84e30cda08e438f87930a9605ac2f596690fea50fc31d863f0db21fe43ff80b7112e23e4449869e80732f1c0178d57285234ec0048d291a9a1dec07680fd030e03b411c8429255e3514613854b02d606b424992fc805f107c2b18c2701da08d40eb94291a7603f42718cbf01ae049c3e988971fee1244397400981da075c39b81cb2852154c69d853f09c603f42488ff7113a1f740048563081a309c65f823508dd00260eb94291a7603b40e587370aa614fc2488ff7112e23f433684e31aae563c2028cbe800f16dc2468489000e00c4004803f005e0034153838b00de010c01c89b9057a120c01580270d2a4a7422290c9228e014c43b403f800e00c4004800d057a027c01c8483091217141c5806b088a0e341ba803f096e12cc0698c1f06c100fe0138445001a0a9c72e811300271bf427183a88013001c01c8489010600240208013098613143b082f30ac2373c220800d0142111402f402f807e009a009c007091212340138013008a00bc01fc00d007d01166e78008802700246e780450082122401c8007004e123404184410026359c01fc03f054d004e2448039000e12cc0098079072613fc13c81950101011624480070082120c17b80cb14ca01e40254041804e001c0228041096e0122022c00702e201040228027097e001c024c00d022e0a9a022c009000e00e4241848901065af4a49856700f20e4c6e784ff004e110413c80ea8083001c01c84830912123402084b7097e524c2b3807902e208dc3dd80eb004d0106244848d0012001c01d800d164600f601f80268013001c004803b801a0a9a004c0270012045c01c90610076120c0038079022600e4244800d02a2419c22284cf0df900ee004803909120034831811721a612cc050801320da09a47f140138966524a004c48d20dd001e244848d0602232401d831f000e2c8c013809500121a548374009891a1224241803101360c04464803b01ce0c7c0038b23004e0254009803d214e12d42708009212900f61808b23063e00f47cf861b0632417201ec5130a0a3fb41af90a28027122418088c900760c7c0038b23012a01040218fe30602001c01d8b2309060c7c832803b01ce00c404d835f0602001c24488c9063e2c8c0138095008217549018179002612d41c78e6e802700c401d80e701360d7c180800716460c7c244838f1b49001e4648489091a009c01f8039091a020c2208489006200ec0738f8901e60c7c06788c90136027c24180072d7a00f4b2384110026107c0408045036a07f410782a30e51011618f816b20c6013c80040078882001c01ec4110459001e25a8543063e0b4422080f301ce033cb238291156a1044009822306ba0d343c484d9017615bc2a98081111218941c981a903c21b543fe87ff116a1f6428e816b000e48740fe403b8062)))) (q (q (ReplayFast.packedGroup 6 0xa60068b6a80470244063802517021e4c029802900460024be3886b11c6009c2718b75005b2ddca14817b16f500a62088009012200945c08053018e1e4cbe3886f11f221a421383290602262c4c38405083a2dc45ab871f17aa0b6c9958b7509c6111c6f4804b0cda00cc382842e8047003400187a5004a27749578333082210b41538b95171e2e4c1248b8d0f2e06aa001c02d0006008c0338037004608141458b99005233bca14806f19d100a6011802519ea152c01480231732000c011806702d600de20e8c10805b0ffc016402380060144011803b00d9008e01d8053047a008c3cd8b5b2b9200dc0224051804a2e9401dc03b004a343c001894d1a0d00ee01180570476014400180612b925b3c01b886f145a28c468488f9285233e4271803a80c3000c038894d182e101c20e806080e30034655841d1835015e006829703be000cb678072808b2e7ca1485531c4a2e6a01dc0450095008e01d8023083e05ca011c0570046073202bc1d100ae07f2030c02d001a019c038806100062534653402d805a00342088b82805b00b4012800d082232b2016c02d082200ea016c02d001a1044655402d80ea190c2088003194e00b44ee8ca880eb1044001879300ee17ac9dd807480ef01dc03c841d181d01e65cb802519ce01e4670805719c901e62088077801a328203ac00d049101ce20e829880e30034655406d883a0182033c00d194501860068b8280a30a84030841100a2019c006829701162e0a033c00d195601840288025088a32b400183850dba16dc793406180c2002402881d107aa07ec08e802502e6070c0db811903f90186004800d00a2018414b8ca7195617ec378814480c300c40308381022a046c119805b0032000c920932f2f750186004805110aa00c403588c9004e00340f3848700c20c7c8444061804a267402981df05320a3402bd6cf0005014602b8beb00a201aa02bc05700a2002202bc027004a3194ae4887110ce0b7406384e318b250a462e8c5f2666000a028c411001a3102025c66d23ed00fe5e38b6717ce2a145dd4039864e10141474037ab9221c443388010a961c740958e1d0a1e1daa014c00319da599cb658cf280330e2c00380290032056c16c869d018e004c013402982b60076003811a8033001c1c580a102b6046c34e906f00ae008403f40138bea003c08b4005803200144648013000e009400e846508ce1044013811b00521bb4ac586c101b20bc453b8067257e26e401f8080803b009c00e811b088a08fc1d3811704c100a608d8096803300144648013090e1204a368a65049616fc1934011802232bc42040058026001c012800d004e005c02d848709020014a3680112f76490401b855309f60fec2624017804e0a9c007811b009211144dc8fb318120ea2009c0132c46004c0108007001a1e949578017088a59fc208838100d227c200bc445070610441d581be8027004c18c8021004a006400380210072005c009804b00c20c9418f831900520e4c002805080c30e1403d40518b9a409a025c01306320c9418f80170072008400380250ade15b400c804b0706154c25a80510b9a123c4b3970b1b8d014600c800d09024904418873906820d92025c31f0042001c025801d000a2e141c9404b863e008400389eb000a12d4b3d806712ce360200cc00700b6168c4e04013802e088c01c8021019e00341d58423054e09240a9804b00a2150c25a8553241a13f40138019035e07843fd886b00c2004c6e44061878a10f40048b8707c205ac65a939680a3012c00b842300720084bdd404b800e039200bc00701e6005c025838d00b60182025c00d004200e4079801703fe07e413c804b1352307cb3e82890321012e0ff8021080e03cc00b8007255e1dfc02582c300e1012e00d8e9f098100e6067800d0072073c20e804a807300840038039063e01441b8819d07562d7407b89668073001c11180810042033c00689f10072002403489d3061e0c64995827b02fe17ec3788295011608a201cc021001a00e46578ccd19762e2c844818907c232ca01cc2a1000e008418c8325032e0a1c32c8385070601b403984b509020b0c01c406d819e003403681cf01e6012e0408caf199a331c65d8b8b0592054c6f4804a80db0084003800d044601b46578ccd198e32ec5c586f10772527c3d7406d86020c6418f83251e8a007c7398b2719ba1d04141930b020d00a6010837706de009403a842506020c6418f832500da5eec06780251ce600a45938cdd0e82091c5ed80f51a8e066c151937880eb00841bb840506ea0d6c0068c1f00db26a47ff85ed20c24c2c88f406b883a005e035801b003e0e04018800d002e01b402d85610166121c09a97bb00d101b601880da80d700c42108059001a01ac228800e80d7005c15385611372016cbe64059801a10746584023801a107415340098012009403a400980b20024a1484cd00da01ac01180ed00d601b400484cd285201640118bc700ee01ac0368009099a50a402c80230116354402c806b00da0024266942900461c742a284ef0222309c1218561001a001c65f8f5901e64f0c5ac873880ef01ac0368009099a50a402c8d4d00471e4c2fd86dd00ee008c5368bc11a9208e404583d90e221c742a281a7124224640b681650fe61f6c43388e3034a1d0c109820b0306049413e852e8047) (q (ReplayFast.packedGroup 5 0x409401a800d000e097401b802d00b600bc812402d801a001c12e91d5005a007c01b8101103221fc3e2881102720a9c00780390bea121c0cf82a5090200f40139131221e3ea4800913f0d2e048c03295d905622504047403b801a001c12e8e95029e4eaa01cc00d000e09748ea801f006e040440c887f005e00ec159819e805b0e0c01980370822002420f841d070a0f14006800704ba2a2c016887300720c6408480e3103221fc0cf82b30076001c545800d01c6206443f88110272206c12e8169003e109c007824d09020a8c01e8027226240048708283221e44fc22595d90e36186c1fc86b70ded00e6017825d064e00dc0068a8b000e4754135881910fe067c159803b0902132c262803914c100ee0068206806f00cc011400b8246002cc044033803200cc12e8007001e07a41c94033806e006400382a104ba00bc0b49747103221fc758802f007600cc150825d000e00bc0b49747103221fc2d889248067011400e805b058600fc150825d000e00bc0b49747102a23cc40883e3004e003412e800702d216c4007910f227e38e40f78033217e0e7c1d081ff096a47bc111913302b204842268619247a1cf439f82810d1e02d429c4033801a00ca022c045008e0a8412e8007005e05a4ba3881910fe16c4746404785420d3c7b54045800e00bc78b8045054219e40134045805e3ea201fc02f200100de00d801e806b0e14084400f86f2003c2438097001e00be003813080230f4c1ea803e801f0ddc1bc836f005e001c12e8035001a009419284bf062e524c25b83f5001e12042dc82ef070e094412e80df002100d601a800d29e200da01ac023001a2c8c01a403da53a007a01ac25d000e05a439a800d23b620643e29079001a001c12e8ea320023c5ca919130806744fc01a9138805f0dbc019800d000e097401b802f1192111427f800f008e49040084037800e0974058402f806e1204013800d04ba1cd41d888190f8a001c01d803d005d00de003825d05b200da01ec6791f763dc4a918fc68077001c78b4037807a031a019c00d29e100b621c843b030900a619880238046104c2088023004a11141ef800d08a5008e01480250286008c004809100d60b54b678254805301ac0488023001200a45f9894d17e900a604880230012031c554887110ce21b448d83d704761e6c01696cf00523204a148c8b191237ac20c805d07723e84bea80d102ed00a643788f9018e1e6c271866d009638940148553191500b60128c96805321ac4718869084e1c74027876c8047024401480c7004a2e043c98053004600cc004823d2f8e21c443587db11c611645ba8025170200b406340338822) (ReplayFast.packedGroup 4 0x3ffc886911f037644ba004c009083e101420e802907260d2c0118011004100a6002848d0032001402d84870702232400fc36f003b007c0198013005e00b40dd8024800b10440028029078a007413b803704da017a01bc023001201640d8823f074e0f4c1ea80550cde03ec51395c8805300141e2801d119200a41e2831f09f203e41398271007209b4202841d006e008c00481b1074e088c20f837507a60f5442989e30f364d640d6804d17ce19b407e886917be124426a40298692017c011401d808600a2002c019003a0084464801f00820e347ff8021225e025c0a4911e80070014001403980fa000a01bd32b000500d619482fa8017002c83740338016418a017c00b1fc500b6005905e804b002c777402180164182009c00b20e5003e832800b8066002c012831b0016006c019800704ba1a74011400b803200b4007800704ba0e4c02d869d002601fc0038033005a0974007839300b61a74063801f001a1a9440c87c50f9e05a40054013806600b4007825d003e001c1c9805b0d3a003435288190f9e1f14063802123aa002e006802700260da40058fb2805b006400f85b1001a001c01b802d090e016c0718811103204e443f819f00760974003848702d2016c019800f007a443c800913f2bb20e540029208805b00dc006800704ba))) (q (ReplayFast.packedGroup 3 0x5e0028cb0802300141e3400f800a4a22005c00500690006002800100360e0400c80270092002c243805b059a007a000c001001e001400c8fff00b6121c00682a705420084897911f0a3e001c15f84811e2a16cc85e91212e96115491885dd10ee1ea40378470801f00140068c1f0002016c00c84870542001c240800f195e0afc6c081be8003001c16c82a1000a00340008016801f00bc01980210026003c7e680248013018c7ff40058822001c00c800500b60014243800904da05a41508029004200940198013005e066c0ec862724610026002805b000a00a4113848711920024139802b04ea0dd41e784f90082) (q (ReplayFast.packedGroup 2 0x4c400e40058036000e222800180020024001838100b6004c2438033001a0064018802f004a145c00240038012121c000800d0022001c62a800f00b600541138003002e002c6d940118002003400b80208013001c08d800700020064006801f004600240358017225617ec0084005800a01a200fc005054d) (ReplayFast.packedGroup 0 0x2001400183e307020e141b783830062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37553 : (runProg 6 (evenMask 217) (s37553,get4 s37553 0) p37553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h88 h90 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7085 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z719,Z4270,Z719,Z719⟩,⟨(R u94 Z1529 94),Z5077,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2671 u36 36),Z6163,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z139,Z3641,Z7236,Z139⟩,⟨Z937,(R Z4548 u124 124),Z937,Z937⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5285 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,Z7467,(R u15 Z315 15)⟩,⟨Z1076,Z4776,Z1076,Z1076⟩,⟨(R Z2134 u106 106),(R (R Z5492 u106 106) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,Z6763,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z513 15),Z4048,Z7650,(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4936 u76 76),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u49 Z2518 49),(R (R Z5855 u107 107) u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6904,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R Z7130 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z744 79),(R Z4342 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5140,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2718 49),Z6303,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3690,Z7279,(R u100 Z186 100)⟩,⟨Z970,(R Z4661 u106 106),Z970,Z970⟩,⟨(R u102 Z1901 102),Z5315,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2886,Z6626,Z2886,Z2886⟩⟩,⟨⟨Z360,Z3863,(R (R Z7503 u24 24) u88 88),Z360⟩,⟨(R u94 Z1120 94),Z4812,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2212 u44 44),(R (R Z5636 u106 106) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4098 u76 76) u107 107),Z7744,(R Z588 u44 44)⟩,⟨Z1356,(R Z4963 u76 76),Z1356,Z1356⟩,⟨(R u113 Z2540 113),Z5994,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6944,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7167,(R u1 Z43 1)⟩,⟨(R u79 Z787 79),Z4450,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u94 Z1644 94),Z5193,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2766,(R (R Z6367 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R (R Z7311 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1004,(R Z4704 u124 124),Z1004,Z1004⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5390 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨Z1174,(R Z4884 u106 106),Z1174,Z1174⟩,⟨(R Z2347 u111 111),(R Z5733 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4148,Z7807,(R u79 Z648 79)⟩,⟨Z1392,(R (R Z5006 u76 76) u107 107),Z1392,Z1392⟩,⟨(R u113 Z2572 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,Z6979,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R (R Z7203 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z877,Z4510,Z877,Z877⟩,⟨(R Z1736 u36 36),Z5219,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2795 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3791,(R (R Z7401 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1027,(R Z4748 u76 76),Z1027,Z1027⟩,⟨(R Z2029 u111 111),Z5443,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2988 u26 26),Z6739,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z459,Z3982,(R (R Z7553 u24 24) u88 88),Z459⟩,⟨(R u90 Z1267 90),(R Z4913 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z5822 u106 106),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u94 Z3223 94),Z6879,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4188,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u90 Z1422 90),(R (R Z5049 u76 76) u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2621 113),Z6103,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3408,Z7035,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R (R Z7089 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z730 15),(R Z4288 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5085,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2680,(R (R Z6179 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z152,Z3649,Z7255,Z152⟩,⟨Z948,(R Z4624 u106 106),Z948,Z948⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5292 u106 106) u107 107),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2855,(R Z6574 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3832,Z7477,(R u79 Z328 79)⟩,⟨Z1095,Z4781,Z1095,Z1095⟩,⟨Z2143,(R Z5501 u124 124),Z2143,Z2143⟩,⟨Z3084,Z6770,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z529 15),(R Z4054 u76 76),Z7663,(R u15 Z529 15)⟩,⟨(R u90 Z1330 90),(R Z4944 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2527 113),Z5943,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6910 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3514,Z7135,(R u65 Z30 65)⟩,⟨(R u79 Z749 79),Z4357,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5147,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R Z6323 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3696,Z7288,(R u1 Z199 1)⟩,⟨Z978,(R (R Z4668 u106 106) u124 124),Z978,Z978⟩,⟨Z1911,Z5322,Z1911,Z1911⟩,⟨(R (R Z2909 u88 88) u104 104),Z6658,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z3873,(R (R Z7508 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1129,Z4837,Z1129,Z1129⟩,⟨Z2312,(R Z5661 u124 124),Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z6808,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z4116 u76 76) u124 124),Z7758,Z618⟩,⟨Z1364,(R Z4980 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2544 49),(R Z6002 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z6949 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R (R Z7174 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4470,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u38 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R (R Z7317 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1011,Z4726,Z1011,Z1011⟩,⟨(R u102 Z1975 102),(R Z5398 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2952 113),Z6718,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3903,(R (R Z7537 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),(R Z4891 u107 107),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z5738 u107 107),Z2358,Z2358⟩,⟨(R Z3203 u30 30),Z6852,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4162 u106 106),(R Z7829 u104 104),(R u79 Z659 79)⟩,⟨Z1400,(R Z5011 u76 76),Z1400,Z1400⟩,⟨(R u113 Z2576 113),Z6063,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3365,Z6995,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R Z888 u26 26),(R Z4526 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨Z2801,Z6439,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z286 102),Z3795,(R (R Z7405 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1038,Z4752,Z1038,Z1038⟩,⟨(R (R Z2053 u36 36) u38 38),Z5456,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u90 Z2998 90),Z6744,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z470,Z4002,(R (R Z7561 u24 24) u88 88),Z470⟩,⟨Z1277,(R Z4920 u76 76),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5827 u107 107),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6886,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4210,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1464,Z5057,Z1464,Z1464⟩,⟨(R u113 Z2632 113),Z6118,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7047,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7094 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z734 15),(R Z4306 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5091,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u100 Z2692 100),Z6219,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3665,Z7264,(R Z164 u36 36)⟩,⟨Z952,(R Z4642 u124 124),Z952,Z952⟩,⟨Z1871,(R Z5297 u106 106),Z1871,Z1871⟩,⟨Z2865,Z6594,Z2865,Z2865⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R (R Z7492 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4788,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2153,(R Z5591 u106 106),Z2153,Z2153⟩,⟨(R Z3095 u44 44),(R (R Z6779 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4062 u76 76),Z7674,(R (R Z562 u76 76) u107 107)⟩,⟨(R u90 Z1334 90),(R Z4949 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2531 113),Z5962,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6916,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z7146,Z35⟩,⟨Z758,(R Z4363 u124 124),Z758,Z758⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5172 u106 106) u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),Z6343,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3703,Z7292,(R u1 Z207 1)⟩,⟨Z985,(R Z4672 u106 106),Z985,Z985⟩,⟨(R u102 Z1957 102),Z5341,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2914 49),Z6670,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3877,(R (R Z7522 u24 24) u88 88),(R Z401 u104 104)⟩,⟨(R Z1150 u24 24),(R Z4853 u107 107),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2326,(R (R Z5691 u106 106) u124 124),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4124,Z7767,(R u15 Z630 15)⟩,⟨Z1375,(R Z4988 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2548 49),Z6022,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,(R (R Z6955 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R Z7181 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4486 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,(R (R Z6385 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z249,Z3756,Z7341,Z249⟩,⟨(R Z1018 u88 88),(R Z4733 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2001,(R Z5405 u107 107),Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3930,(R (R Z7543 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1254,Z4897,Z1254,Z1254⟩,⟨(R Z2373 u38 38),(R Z5745 u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3212 94),Z6860,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z676,(R Z4168 u107 107),Z7850,Z676⟩,⟨Z1404,(R Z5035 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2595 49),Z6071,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7008,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7213 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u90 Z907 90),(R Z4532 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1788 u36 36),(R Z5256 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2820 63),Z6478,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3810,(R (R Z7410 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1052,(R Z4762 u107 107),Z1052,Z1052⟩,⟨Z2087,Z5461,Z2087,Z2087⟩,⟨(R u63 Z3024 63),Z6752,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4022 u106 106),(R (R Z7565 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1316 90),(R Z4925 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R (R (R Z5841 u106 106) u107 107) u124 124),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3239 63),Z6891,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R Z4230 u107 107),Z708,Z708⟩,⟨(R Z1471 u30 30),Z5065,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R (R Z7054 u24 24) u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7111 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z739 15),Z4318,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u94 Z1541 94),Z5099,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2706 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3684,(R Z7274 u104 104),(R u100 Z174 100)⟩,⟨Z965,(R (R Z4650 u106 106) u107 107),Z965,Z965⟩,⟨(R Z1896 u38 38),(R Z5305 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2876,Z6615,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z346 79),Z3859,(R (R Z7498 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u94 Z1110 94),Z4802,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2157 u44 44),Z5605,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z577,(R Z4078 u76 76),Z7687,Z577⟩,⟨Z1344,(R Z4955 u76 76),Z1344,Z1344⟩,⟨(R u113 Z2535 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R Z7157 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4426,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5178 u107 107),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2753,(R (R Z6361 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z218,Z3716,Z7305,Z218⟩,⟨(R Z995 u24 24),(R Z4690 u107 107),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1967 102),Z5365,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2927 49),Z6695,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3881,(R (R Z7527 u24 24) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1155,Z4858,Z1155,Z1155⟩,⟨(R Z2342 u111 111),(R Z5726 u107 107),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3175,Z6827,Z3175,Z3175⟩⟩,⟨⟨Z643,Z4138,Z7792,Z643⟩,⟨Z1387,(R (R Z4995 u76 76) u106 106),Z1387,Z1387⟩,⟨(R u113 Z2568 113),Z6035,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z6965,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7192,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4494,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨(R u102 Z2789 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z264,Z3771,(R Z7380 u104 104),Z264⟩,⟨(R Z1022 u88 88),(R Z4739 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5415 u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2971,Z6731,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z449 65),Z3971,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),(R Z4905 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2382 102),(R (R Z5817 u106 106) u107 107),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3218 94),Z6870,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z689,Z4180,Z689,Z689⟩,⟨Z1414,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1414,Z1414⟩,⟨(R u49 Z2608 49),Z6087,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7021 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7231 u104 104),(R u65 Z127 65)⟩,⟨Z922,Z4544,Z922,Z922⟩,⟨(R Z1817 u107 107),Z5263,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2837 127),Z6538,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3820,Z7424,(R u15 Z302 15)⟩,⟨Z1071,Z4767,Z1071,Z1071⟩,⟨Z2128,(R Z5486 u124 124),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z6757 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4038,(R Z7645 u104 104),(R u90 Z491 90)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4931 u76 76) u107 107),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2511 49),(R Z5846 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4246 u124 124),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1481 94),(R Z5071 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2658,Z6155,Z2658,Z2658⟩,⟨Z3451,(R (R Z7068 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7086 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4272,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 Z1530 94),(R Z5081 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2672 u36 36),Z6166,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z141,Z3642,Z7251,Z141⟩,⟨Z940,Z4550,Z940,Z940⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5286 u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,(R Z7470 u104 104),(R u15 Z317 15)⟩,⟨Z1082,(R Z4777 u106 106),Z1082,Z1082⟩,⟨(R Z2135 u107 107),(R Z5493 u106 106),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3075,(R (R Z6765 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z517 15),(R Z4050 u76 76),Z7651,(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4937 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2524 49),(R Z5856 u107 107),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6905,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z7131,(R u65 Z27 65)⟩,⟨(R u79 Z745 79),(R Z4343 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u94 Z1546 94),(R Z5141 u106 106),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2719 49),Z6314,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3691,Z7280,(R Z188 u76 76)⟩,⟨Z972,(R Z4662 u106 106),Z972,Z972⟩,⟨(R u102 Z1905 102),Z5316,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2896,(R Z6630 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z366,Z3864,(R (R Z7504 u24 24) u88 88),Z366⟩,⟨Z1121,Z4827,Z1121,Z1121⟩,⟨(R Z2214 u44 44),(R Z5650 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3139 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4100 u76 76) u107 107),Z7747,(R Z589 u44 44)⟩,⟨Z1357,(R (R Z4964 u76 76) u124 124),Z1357,Z1357⟩,⟨Z2541,Z5995,Z2541,Z2541⟩,⟨(R u127 Z3299 127),Z6945,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,Z7169,(R u1 Z44 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4458,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u94 Z1645 94),Z5195,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2768,(R (R Z6370 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R (R Z7312 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1005,Z4706,Z1005,Z1005⟩,⟨(R (R u102 Z1972 102) u104 104),Z5392,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R (R Z7533 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1176 u88 88),(R Z4886 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2348,(R Z5735 u106 106),Z2348,Z2348⟩,⟨Z3198,Z6846,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4158,Z7814,(R u79 Z656 79)⟩,⟨Z1393,(R Z5007 u76 76),Z1393,Z1393⟩,⟨(R u113 Z2573 113),Z6050,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R (R Z7205 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z885 u26 26),Z4512,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1737 u38 38),(R Z5220 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3792,(R (R Z7402 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1031,(R (R Z4749 u76 76) u124 124),Z1031,Z1031⟩,⟨Z2040,(R Z5447 u106 106),Z2040,Z2040⟩,⟨(R Z2989 u26 26),Z6740,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z460,Z3986,(R (R Z7554 u24 24) u88 88),Z460⟩,⟨(R u90 Z1268 90),(R (R Z4914 u76 76) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 Z2390 112),(R Z5823 u107 107),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3224,Z6880,Z3224,Z3224⟩⟩,⟨⟨(R Z696 u30 30),Z4190,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u90 Z1431 90),(R (R Z5054 u76 76) u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2622 113),Z6107,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R Z7039 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R (R Z7091 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R Z4290 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 Z1534 94),(R Z5086 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u100 Z2683 100),Z6199,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z158,Z3651,Z7256,Z158⟩,⟨Z949,(R Z4626 u107 107),Z949,Z949⟩,⟨(R u100 Z1860 100),(R Z5293 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2859,Z6579,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3842,Z7484,(R u79 Z331 79)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4782 u124 124),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2144,(R Z5506 u124 124),Z2144,Z2144⟩,⟨Z3086,Z6771,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R Z4055 u76 76),Z7666,(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4945 u76 76) u106 106),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2528 113),Z5954,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z6911,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7136,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4359,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),Z6335,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,Z7289,(R u1 Z200 1)⟩,⟨Z979,(R Z4669 u106 106),Z979,Z979⟩,⟨Z1923,(R Z5325 u124 124),Z1923,Z1923⟩,⟨(R (R Z2910 u88 88) u104 104),Z6659,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z379 u24 24),Z3874,(R (R Z7509 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1141,(R Z4842 u106 106),Z1141,Z1141⟩,⟨Z2314,(R Z5680 u106 106),Z2314,Z2314⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4118 u76 76),Z7763,(R u15 Z620 15)⟩,⟨Z1366,(R Z4983 u76 76),Z1366,Z1366⟩,⟨(R u49 Z2545 49),Z6007,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R (R Z6950 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,Z7175,(R u65 Z64 65)⟩,⟨Z811,Z4472,Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u38 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R (R Z7318 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1012,Z4728,Z1012,Z1012⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5400 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,Z3907,(R (R Z7538 u24 24) u88 88),Z429⟩,⟨Z1235,(R (R Z4892 u107 107) u124 124),Z1235,Z1235⟩,⟨Z2367,(R Z5740 u107 107),Z2367,Z2367⟩,⟨Z3208,Z6853,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R Z4163 u106 106),Z7837,(R u79 Z660 79)⟩,⟨Z1401,(R (R Z5029 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2577 113),Z6066,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3372,Z6998,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R (R Z7209 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z889 u26 26),(R Z4528 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1782,(R Z5245 u124 124),Z1782,Z1782⟩,⟨Z2806,Z6442,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z288 102),Z3797,(R (R Z7407 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1046,Z4753,Z1046,Z1046⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5457 u106 106),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u90 Z3009 90),Z6747,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,Z4006,(R (R Z7562 u24 24) u88 88),Z472⟩,⟨Z1280,(R Z4921 u76 76),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5837 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4212,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1465,Z5058,Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6119,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7049,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7108,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4308 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5094,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2695 u124 124),Z6223,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z165 u36 36),Z3668,Z7266,(R Z165 u36 36)⟩,⟨Z960,(R Z4644 u124 124),Z960,Z960⟩,⟨(R Z1892 u38 38),(R Z5300 u107 107),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2870,Z6595,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R u94 Z1107 94),(R Z4792 u106 106),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2154,Z5600,Z2154,Z2154⟩,⟨(R Z3096 u44 44),(R (R Z6793 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,(R Z4072 u76 76),Z7677,Z567⟩,⟨(R u90 Z1338 90),(R (R Z4950 u76 76) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2532 113),Z5963,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z6917,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7151,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4366,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3708,(R (R Z7293 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z986,(R Z4676 u107 107),Z986,Z986⟩,⟨(R u102 Z1958 102),(R Z5345 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2917 49),Z6690,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3878,(R (R Z7523 u24 24) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1151 u24 24),Z4854,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2328,(R Z5692 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6823,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4126,Z7768,(R u15 Z632 15)⟩,⟨Z1376,(R (R Z4989 u76 76) u124 124),Z1376,Z1376⟩,⟨(R u49 Z2549 49),Z6023,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z6956 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z7185,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4488 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5206 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2782 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z250,Z3763,(R Z7355 u104 104),Z250⟩,⟨(R Z1019 u88 88),(R Z4734 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2002,(R (R Z5406 u107 107) u124 124),Z2002,Z2002⟩,⟨Z2961,(R Z6724 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z3931,(R (R Z7544 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1256 u26 26),(R Z4901 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z5750 u124 124),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3214,(R Z6863 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z678,Z4170,Z7852,Z678⟩,⟨Z1411,(R (R (R Z5036 u76 76) u106 106) u107 107),Z1411,Z1411⟩,⟨(R u49 Z2596 49),(R Z6074 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z7015,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7214 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u90 Z908 90),Z4534,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1789 u36 36),Z5260,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z6486,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3813,Z7411,(R u102 Z293 102)⟩,⟨Z1053,Z4763,Z1053,Z1053⟩,⟨Z2096,(R Z5462 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z6754,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4024 u106 106),(R (R Z7566 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1317 90),(R Z4926 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z5842 u106 106) u107 107),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3241 63),Z6895,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4234,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1478 94),(R Z5066 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2645,Z6139,Z2645,Z2645⟩,⟨Z3437,Z7058,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7112,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z4326,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u94 Z1542 94),(R Z5100 u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2707 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3686,(R Z7275 u104 104),(R u100 Z177 100)⟩,⟨Z966,(R (R Z4652 u106 106) u107 107),Z966,Z966⟩,⟨Z1897,(R Z5310 u124 124),Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6619,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3860,(R (R Z7499 u24 24) u88 88),Z349⟩,⟨(R u94 Z1111 94),(R Z4806 u106 106),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2159 u44 44),(R Z5606 u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z579,(R Z4080 u76 76),Z7739,Z579⟩,⟨Z1345,(R Z4958 u76 76),Z1345,Z1345⟩,⟨(R u113 Z2536 113),Z5978,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),Z6933,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7159,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4428,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5182 u107 107),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2755,(R (R Z6362 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R (R Z7307 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z998,(R Z4692 u107 107),Z998,Z998⟩,⟨(R u102 Z1968 102),(R Z5366 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2929 49),Z6698,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z3882,(R (R Z7528 u24 24) u88 88),Z406⟩,⟨Z1167,(R Z4876 u106 106),Z1167,Z1167⟩,⟨(R Z2343 u111 111),(R Z5730 u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3177,Z6828,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4140,Z7793,(R u79 Z645 79)⟩,⟨Z1388,(R (R Z5000 u76 76) u124 124),Z1388,Z1388⟩,⟨(R u113 Z2569 113),Z6042,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z6972,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3587,(R Z7195 u104 104),Z87⟩,⟨(R u113 (R u65 Z857 65) 113),Z4496,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5215 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2790,(R (R Z6391 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z269 u38 38),Z3773,Z7387,(R Z269 u38 38)⟩,⟨Z1023,(R Z4740 u76 76),Z1023,Z1023⟩,⟨(R (R Z2025 u104 104) u111 111),Z5416,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2976,(R (R Z6734 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z3974 u76 76),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),(R Z4906 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2383 102),(R Z5818 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,Z6871,Z3220,Z3220⟩⟩,⟨⟨(R Z692 u30 30),(R Z4182 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1418 u26 26),(R (R Z5041 u76 76) u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2609 49),Z6091,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z7023,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7232,(R u65 Z128 65)⟩,⟨Z924,(R Z4545 u124 124),Z924,Z924⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5265,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2840 127),Z6539,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7432,(R u15 Z308 15)⟩,⟨Z1072,Z4769,Z1072,Z1072⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5488 u106 106) u107 107),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3057 127),Z6758,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4042 u124 124),Z7646,(R u90 Z502 90)⟩,⟨(R u90 Z1322 90),(R Z4932 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2513 49),(R (R Z5850 u106 106) u124 124),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3248 127),Z6901,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,Z4250,Z715,Z715⟩,⟨(R u94 Z1482 94),Z5073,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2665,Z6158,Z2665,Z2665⟩,⟨Z3452,Z7080,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7087 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),Z4282,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5082 u107 107),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R Z2673 u36 36),(R (R Z6177 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z146,Z3644,Z7253,Z146⟩,⟨Z941,Z4552,Z941,Z941⟩,⟨(R u100 Z1854 100),Z5289,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2850 127),Z6570,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7472 u104 104),(R u15 Z318 15)⟩,⟨Z1083,(R Z4778 u107 107),Z1083,Z1083⟩,⟨Z2141,(R Z5496 u107 107),Z2141,Z2141⟩,⟨Z3080,Z6767,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),(R Z4052 u76 76),Z7656,(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z4939 u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2525 113),(R Z5861 u107 107),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6907,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7133,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z4344 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u94 Z1550 94),Z5145,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2727 113),Z6319,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3692,Z7282,Z194⟩,⟨Z973,(R Z4663 u106 106),Z973,Z973⟩,⟨(R u102 Z1906 102),(R Z5320 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2907 u88 88),(R Z6638 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3866,(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z374 u24 24)⟩,⟨(R u94 Z1122 94),(R Z4831 u106 106),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2295,(R Z5652 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4102 u76 76),(R Z7753 u104 104),(R Z590 u44 44)⟩,⟨Z1361,(R Z4965 u76 76),Z1361,Z1361⟩,⟨(R u49 Z2542 49),Z5998,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,Z7171,(R u1 Z45 1)⟩,⟨(R u79 Z792 79),(R Z4464 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1657 u88 88),Z5196,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2774 u38 38),(R (R Z6371 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1006,Z4708,Z1006,Z1006⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5395 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2946 113),Z6714,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3895,(R (R Z7535 u24 24) u88 88),(R u1 Z420 1)⟩,⟨(R Z1177 u88 88),(R (R Z4887 u106 106) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R (R Z5736 u106 106) u124 124),Z2354,Z2354⟩,⟨(R Z3200 u30 30),Z6847,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7819 u104 104),(R u79 Z657 79)⟩,⟨Z1394,(R Z5009 u76 76),Z1394,Z1394⟩,⟨(R u113 Z2574 113),Z6054,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3357,Z6981,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7206 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z886 u26 26),Z4522,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5221,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2798 102),Z6402,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3793,(R (R Z7403 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1032,(R Z4750 u76 76),Z1032,Z1032⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5452 u124 124),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R Z2990 u26 26),(R Z6741 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z463,Z3988,(R (R Z7555 u24 24) u88 88),Z463⟩,⟨Z1273,(R Z4918 u76 76),Z1273,Z1273⟩,⟨(R u102 Z2394 102),(R Z5825 u107 107),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z6884,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4202,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5055 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2623 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,Z7043,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7092 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),Z4294,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 Z1535 94),Z5087,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u100 Z2685 100),Z6203,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z162,Z3661,Z7262,Z162⟩,⟨Z950,Z4630,Z950,Z950⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5295 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2860,Z6587,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3843,(R (R Z7489 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4783,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2145,Z5507,Z2145,Z2145⟩,⟨(R Z3092 u44 44),(R Z6772 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4058 u76 76),(R Z7669 u104 104),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z4946 u76 76) u107 107),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2529 113),Z5955,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6913,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7139,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),(R Z4361 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5166 u107 107),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6339,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3699,Z7290,(R u1 Z201 1)⟩,⟨Z980,(R Z4670 u106 106),Z980,Z980⟩,⟨(R u102 Z1955 102),Z5326,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6663,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z3875,(R (R Z7510 u24 24) u88 88),Z380⟩,⟨Z1142,(R Z4847 u124 124),Z1142,Z1142⟩,⟨Z2318,(R Z5685 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6820,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4120 u76 76),Z7765,(R u15 Z621 15)⟩,⟨Z1369,(R (R Z4984 u76 76) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2546 49),Z6013,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z6951 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,Z7176,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5202 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u38 38),(R (R Z6378 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3746,(R (R Z7319 u24 24) u88 88),Z244⟩,⟨Z1016,(R Z4730 u124 124),Z1016,Z1016⟩,⟨Z1977,(R (R Z5401 u106 106) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6721,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3911,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1247,(R Z4893 u107 107),Z1247,Z1247⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z5741 u107 107) u124 124),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3209,Z6857,Z3209,Z3209⟩⟩,⟨⟨Z669,(R Z4164 u106 106),Z7839,Z669⟩,⟨Z1402,(R (R Z5030 u76 76) u107 107),Z1402,Z1402⟩,⟨Z2593,Z6067,Z2593,Z2593⟩,⟨Z3375,Z6999,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R (R Z7211 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u90 Z901 90),(R Z4529 u107 107),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1786 u36 36),Z5246,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),Z6443,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3799,(R (R Z7408 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1048,Z4757,Z1048,Z1048⟩,⟨Z2083,(R Z5458 u107 107),Z2083,Z2083⟩,⟨(R (R Z3012 u106 106) u124 124),Z6748,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z474,Z4008,(R (R Z7563 u24 24) u88 88),Z474⟩,⟨Z1287,(R Z4922 u76 76),Z1287,Z1287⟩,⟨(R u112 (R u108 Z2492 108) 112),(R (R Z5838 u106 106) u107 107),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3237 63),Z6888,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R Z4225 u106 106),Z706,Z706⟩,⟨Z1467,Z5060,Z1467,Z1467⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7050,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7109,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z4310,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5095 u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2700,Z6227,Z2700,Z2700⟩⟩,⟨⟨(R Z166 u36 36),Z3670,Z7269,(R Z166 u36 36)⟩,⟨Z961,Z4646,Z961,Z961⟩,⟨(R Z1893 u38 38),(R (R Z5301 u107 107) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2871,(R Z6602 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R (R Z7495 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1108,Z4794,Z1108,Z1108⟩,⟨Z2155,(R Z5601 u106 106),Z2155,Z2155⟩,⟨(R Z3097 u44 44),(R (R Z6794 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z573,(R Z4074 u76 76),Z7684,Z573⟩,⟨Z1341,(R Z4951 u76 76),Z1341,Z1341⟩,⟨(R u113 Z2533 113),Z5970,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,(R Z7152 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4368,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5176 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3710,Z7294,(R u1 Z212 1)⟩,⟨Z990,(R Z4682 u107 107),Z990,Z990⟩,⟨(R u102 Z1959 102),(R Z5346 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2920 49),Z6691,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3879,(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1153 u24 24),Z4856,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z5705 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z6825,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4130,Z7783,(R u15 Z633 15)⟩,⟨Z1381,(R Z4990 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2550 49),Z6026,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R (R Z6957 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R (R Z7188 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4490 u107 107),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5207,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2783,(R (R Z6387 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z258,Z3765,Z7356,Z258⟩,⟨Z1020,(R Z4735 u76 76),Z1020,Z1020⟩,⟨Z2003,Z5409,Z2003,Z2003⟩,⟨Z2965,Z6728,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z3951 u107 107),(R (R Z7545 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1257 u26 26),(R Z4903 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u112 Z2377 112),Z5751,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3215,(R Z6865 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z682,Z4172,Z682,Z682⟩,⟨Z1412,(R (R Z5037 u76 76) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2597 49),(R Z6075 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7018 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7215,(R u65 Z118 65)⟩,⟨Z913,Z4536,Z913,Z913⟩,⟨(R u100 Z1797 100),(R Z5261 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2829,Z6534,Z2829,Z2829⟩⟩,⟨⟨Z294,Z3816,(R Z7416 u104 104),Z294⟩,⟨Z1069,Z4765,Z1069,Z1069⟩,⟨Z2104,Z5463,Z2104,Z2104⟩,⟨(R u63 Z3030 63),Z6755,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4026 u107 107),Z7568,(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4929 u76 76),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2509 49),(R Z5844 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),Z6897,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4242,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1479 94),(R Z5067 u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2647,(R Z6142 u104 104),Z2647,Z2647⟩,⟨Z3439,Z7062,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7114,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z4328,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5116,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2712 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3688,(R Z7276 u104 104),(R u100 Z180 100)⟩,⟨Z967,(R Z4654 u106 106),Z967,Z967⟩,⟨(R u102 Z1899 102),Z5311,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2883 u24 24),Z6622,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z353,Z3861,(R (R Z7500 u24 24) u88 88),Z353⟩,⟨Z1112,Z4810,Z1112,Z1112⟩,⟨(R Z2162 u44 44),(R Z5630 u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3127 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4090 u76 76),Z7740,Z586⟩,⟨Z1349,(R (R Z4959 u76 76) u106 106),Z1349,Z1349⟩,⟨(R u113 Z2537 113),Z5990,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),Z6936,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7160,(R u1 Z41 1)⟩,⟨(R u15 Z766 15),Z4438,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1629 u30 30),(R Z5190 u124 124),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2757,(R (R Z6363 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R (R Z7308 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z999,Z4698,Z999,Z999⟩,⟨(R u102 Z1969 102),Z5370,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2930 49),Z6702,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R (R Z7529 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1168,(R Z4881 u124 124),Z1168,Z1168⟩,⟨(R Z2344 u111 111),Z5731,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3182,(R Z6841 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R Z7799 u104 104),(R u79 Z646 79)⟩,⟨Z1389,(R Z5004 u76 76),Z1389,Z1389⟩,⟨(R u113 Z2570 113),Z6043,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7199,Z88⟩,⟨Z864,Z4502,Z864,Z864⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5216 u107 107),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3774,(R (R Z7398 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1025,(R Z4743 u76 76),Z1025,Z1025⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5417 u124 124),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2977,Z6736,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),(R Z4908 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2384,(R Z5820 u106 106),Z2384,Z2384⟩,⟨(R u94 Z3221 94),Z6873,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z693,(R Z4184 u124 124),Z693,Z693⟩,⟨(R Z1420 u26 26),(R (R Z5042 u76 76) u107 107),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7026,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,Z7234,(R u65 Z129 65)⟩,⟨Z925,(R Z4546 u124 124),Z925,Z925⟩,⟨(R u100 Z1847 100),(R Z5266 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2841 127),(R Z6542 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7433,(R u15 Z309 15)⟩,⟨Z1074,Z4771,Z1074,Z1074⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5489 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3062 127),Z6760,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4044 u124 124),Z7648,(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1323 90),(R Z4934 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2514 49),(R Z5851 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6902,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4262,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1499,Z5075,Z1499,Z1499⟩,⟨(R Z2668 u36 36),Z6159,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,(R (R Z7082 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R Z4286 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5083,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u100 Z2679 100),(R (R Z6178 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z147,Z3645,Z7254,Z147⟩,⟨Z943,(R Z4622 u106 106),Z943,Z943⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5290 u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R Z7473 u104 104),(R u15 Z320 15)⟩,⟨Z1086,Z4779,Z1086,Z1086⟩,⟨Z2142,(R Z5498 u107 107),Z2142,Z2142⟩,⟨Z3082,Z6769,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4053 u76 76),Z7659,(R u15 Z519 15)⟩,⟨(R u90 Z1329 90),(R Z4941 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2526 113),(R Z5872 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6908,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,Z7134,(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R Z4346 u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5146 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6322 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3694,Z7287,(R u1 Z195 1)⟩,⟨Z974,(R Z4664 u106 106),Z974,Z974⟩,⟨(R u102 Z1907 102),(R Z5321 u107 107),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6646 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z3868,(R (R Z7506 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1125 u88 88),(R Z4836 u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2300,(R Z5656 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4104 u76 76),Z7755,(R Z591 u44 44)⟩,⟨Z1363,(R Z4979 u76 76),Z1363,Z1363⟩,⟨(R u49 Z2543 49),Z5999,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R (R Z6947 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,Z7173,(R u65 Z62 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4466,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1659,Z5197,Z1659,Z1659⟩,⟨Z2775,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7316 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1010,(R Z4724 u124 124),Z1010,Z1010⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5397 u106 106) u107 107),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3899 u76 76),(R (R Z7536 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R Z1179 u88 88),(R Z4888 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z5737 u106 106),Z2355,Z2355⟩,⟨(R Z3201 u30 30),Z6848,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4161 u106 106),(R Z7822 u104 104),(R u79 Z658 79)⟩,⟨Z1399,(R (R Z5010 u76 76) u124 124),Z1399,Z1399⟩,⟨(R u113 Z2575 113),Z6062,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R (R Z7207 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z887,Z4524,Z887,Z887⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5236,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2799 102),(R Z6422 u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u102 Z283 102)⟩,⟨Z1037,Z4751,Z1037,Z1037⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5453,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R Z2991 u26 26),Z6742,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z466,Z3998,(R (R Z7556 u24 24) u88 88),Z466⟩,⟨Z1274,(R (R Z4919 u76 76) u124 124),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5826 u107 107) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6885,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,Z4206,Z702,Z702⟩,⟨Z1447,(R (R Z5056 u76 76) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7046 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R Z7093 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z733 15),Z4302,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u94 Z1536 94),Z5090,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u100 Z2689 100),Z6211,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3663,Z7263,(R Z163 u36 36)⟩,⟨Z951,Z4638,Z951,Z951⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5296 u106 106) u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2862,Z6591,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R (R Z7491 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4784,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2146,(R Z5508 u124 124),Z2146,Z2146⟩,⟨(R Z3094 u44 44),Z6776,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4060 u76 76),(R Z7672 u104 104),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4947 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2530 113),Z5959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z6915,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,Z7141,(R u65 Z34 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4362 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5170 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),Z6342,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3701,Z7291,(R u1 Z206 1)⟩,⟨Z984,(R Z4671 u106 106),Z984,Z984⟩,⟨(R u102 Z1956 102),Z5340,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨Z390,Z3876,(R (R Z7511 u24 24) u88 88),Z390⟩,⟨Z1148,(R Z4852 u106 106),Z1148,Z1148⟩,⟨Z2319,(R Z5690 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6821,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4122,Z7766,(R u15 Z622 15)⟩,⟨Z1371,(R Z4986 u76 76),Z1371,Z1371⟩,⟨(R u49 Z2547 49),Z6015,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7179,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u38 38),(R (R Z6379 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3747,Z7340,Z247⟩,⟨(R Z1017 u88 88),(R Z4732 u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1978,(R Z5402 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z6722,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3927,(R (R Z7542 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1248,(R Z4896 u124 124),Z1248,Z1248⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5742 u107 107),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u94 Z3210 94),Z6859,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z671,(R Z4166 u107 107),Z7849,Z671⟩,⟨Z1403,(R (R Z5034 u76 76) u124 124),Z1403,Z1403⟩,⟨Z2594,Z6070,Z2594,Z2594⟩,⟨Z3378,Z7000,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7212 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u90 Z904 90),(R Z4530 u107 107),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1787 u36 36),Z5255,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),(R Z6467 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3800,(R (R Z7409 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1051,(R Z4761 u106 106),Z1051,Z1051⟩,⟨Z2084,Z5459,Z2084,Z2084⟩,⟨Z3018,(R (R Z6750 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u26 26),Z4018,(R (R Z7564 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4924 u76 76),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R Z5840 u106 106) u107 107),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3238 63),Z6889,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4227 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1470 u30 30),Z5062,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2635 113),Z6123,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z7052,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7110,(R u65 Z21 65)⟩,⟨(R u15 Z738 15),Z4312,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u94 Z1540 94),(R Z5096 u107 107),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2701 49),Z6235,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3680,Z7271,(R Z167 u36 36)⟩,⟨Z964,Z4648,Z964,Z964⟩,⟨(R Z1894 u38 38),(R Z5302 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2873,Z6607,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R (R Z7497 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1109,(R Z4797 u124 124),Z1109,Z1109⟩,⟨Z2156,Z5603,Z2156,Z2156⟩,⟨Z3124,(R (R Z6796 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z576,(R Z4076 u76 76),Z7685,Z576⟩,⟨Z1343,(R Z4954 u76 76),Z1343,Z1343⟩,⟨(R u113 Z2534 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6920,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7154 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4422,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1606,(R Z5177 u106 106),Z1606,Z1606⟩,⟨Z2750,(R (R Z6354 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3715,Z7295,(R u1 Z213 1)⟩,⟨(R Z992 u24 24),(R (R Z4688 u107 107) u124 124),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1960 102),(R Z5350 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2921 49),Z6694,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3880,(R (R Z7525 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1154 u24 24),(R Z4857 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,(R Z5725 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z6826,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4132,Z7786,(R u15 Z634 15)⟩,⟨Z1382,(R Z4991 u76 76),Z1382,Z1382⟩,⟨(R u49 Z2551 49),Z6031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R (R Z6958 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7190,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4492 u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2787 102),(R (R Z6389 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z261,Z3767,Z7361,Z261⟩,⟨(R Z1021 u88 88),(R Z4738 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,(R Z5410 u124 124),Z2015,Z2015⟩,⟨Z2966,Z6730,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3955,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),(R Z4904 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2378 112),(R Z5752 u124 124),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u94 Z3216 94),(R Z6866 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z684,Z4178,Z684,Z684⟩,⟨Z1413,(R (R Z5039 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R Z7020 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7228,(R u65 Z126 65)⟩,⟨Z917,Z4542,Z917,Z917⟩,⟨(R u100 Z1798 100),(R Z5262 u107 107),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),Z6535,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3817,Z7417,Z300⟩,⟨Z1070,(R Z4766 u124 124),Z1070,Z1070⟩,⟨Z2108,(R Z5481 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3036 63),Z6756,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4030,Z7621,(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4930 u76 76) u106 106),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2510 49),(R (R Z5845 u106 106) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z6898,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4243,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1480 94),Z5070,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2652,Z6146,Z2652,Z2652⟩,⟨Z3445,Z7067,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7117,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R Z4341 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5125 u124 124),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2717 49),Z6299,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3689,(R Z7277 u104 104),(R u100 Z183 100)⟩,⟨Z969,(R Z4656 u106 106),Z969,Z969⟩,⟨(R u102 Z1900 102),(R Z5312 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2884 u24 24),Z6623,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z357,Z3862,(R (R Z7502 u24 24) u88 88),Z357⟩,⟨(R u94 Z1119 94),(R Z4811 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2209,(R Z5635 u106 106),Z2209,Z2209⟩,⟨(R u63 Z3128 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4096 u76 76) u106 106),Z7742,(R Z587 u44 44)⟩,⟨Z1355,(R Z4961 u76 76),Z1355,Z1355⟩,⟨(R u113 Z2538 113),Z5991,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6939 u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,Z7162,(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R Z4442 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5192 u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2764,(R (R Z6366 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R (R Z7310 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1000,(R Z4702 u124 124),Z1000,Z1000⟩,⟨(R u102 Z1970 102),(R Z5371 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2932 49),Z6703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R (R Z7530 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1171,(R (R Z4883 u106 106) u107 107),Z1171,Z1171⟩,⟨(R Z2345 u111 111),(R (R Z5732 u106 106) u107 107),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3188,Z6842,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),Z4146,Z7804,(R u79 Z647 79)⟩,⟨Z1390,(R (R Z5005 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2571 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7202 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z876,(R Z4506 u124 124),Z876,Z876⟩,⟨(R (R Z1735 u36 36) u38 38),Z5217,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3787,(R (R Z7399 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1026,(R (R Z4744 u76 76) u106 106),Z1026,Z1026⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5436 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2987 u26 26),Z6738,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z455,Z3980,(R (R (R Z7551 u24 24) u88 88) u104 104),Z455⟩,⟨(R u90 Z1265 90),(R Z4910 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z5821 u106 106) u124 124),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u94 Z3222 94),Z6878,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4186,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u90 Z1421 90),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2619,Z6098,Z2619,Z2619⟩,⟨Z3405,Z7033,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7235,(R u65 Z130 65)⟩,⟨Z926,(R Z4547 u124 124),Z926,Z926⟩,⟨(R u100 Z1848 100),Z5267,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2846 127),Z6555,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,Z7451,(R u15 Z314 15)⟩,⟨Z1075,Z4773,Z1075,Z1075⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5491 u106 106),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6761,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z512,Z4046,Z7649,Z512⟩,⟨(R u90 Z1324 90),(R (R Z4935 u76 76) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2515 49),(R (R Z5852 u106 106) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4266,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5076,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R Z2670 u36 36),Z6162,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3455,(R (R Z7083 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37553 ok37553)
