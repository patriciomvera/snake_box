import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s22590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255644) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 105014501081126) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191345281055680184474) (lf 8117396131735627300876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034785)) (node (node (lf 7453250302387237781643) (lf 8265096203806836424750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515699) (lf 122607895085112) (lf 1515699) (lf 1515699)) (node (lf 1925283) (lf 990873288862040084) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 5838675991) (lf 101161445556232) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1004423677276291154) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 8707691956389057855526) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 1826967) (lf 860278798225293332) (lf 1826967) (lf 1826967)) (node (lf 8043744303020015894674) (lf 6979715080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 909828286778523704) (lf 16712130791) (lf 16712130791)) (lf 16644595832))) (node (node (node (lf 1597579) (lf 783718698031890472) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 122606955561002) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321693) (lf 8707773006888699510796) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 5301985295) (lf 136353267253326) (lf 5301985295) (lf 5301985295)) (node (lf 2007205) (lf 14965850180) (lf 2007205) (lf 2007205)) (node (lf 134156258156708) (lf 945846087204601892) (lf 134156258156708) (lf 134156258156708)) (lf 3178821)) (node (node (lf 10330320810210796666888) (lf 122610311200776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1053955576127045770) (lf 129749620686943) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 97863514603568) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 352291) (lf 945837291984273428) (lf 352291) (lf 352291)) (node (lf 16443416787) (lf 120952453627912) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125199416) (lf 1098989367538040900) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 9150341744470226436112))) (node (node (node (lf 11074183301) (lf 1116985074618155048) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 14965833776) (lf 26941189349415) (lf 26941189349415)) (node (lf 778319) (lf 9002776801278559600660) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 10805715085) (lf 16107143280) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 134148203995204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282160193960349040680) (lf 8707691955289546227748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457359)) (node (node (lf 14698111115) (lf 105012756086796) (lf 14698111115) (lf 14698111115)) (node (lf 1695823) (lf 1062926485121237000) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 115454224416816) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 88859811120685952419553314) (lf 1004400584444756004) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430134423) (lf 1099008059235991560) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366109) (lf 9003002010946742485066) (lf 68727329366109) (lf 68727329366109)) (lf 10200776728))) (node (node (node (lf 9740061028098481635332) (lf 1008898683830009896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688745) (lf 860288695843356722) (lf 62125695688745) (lf 62125695688745)) (node (lf 876645) (lf 8707691946493453205524) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 12818645087) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424628641944) (lf 134153237332038) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16846250187) (lf 8117513238520078680100) (lf 16846250187) (lf 16846250187)) (lf 3440993)) (node (node (lf 221207) (lf 945832893937762316) (lf 221207) (lf 221207)) (node (lf 131956429406352) (lf 90164651393032) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724918087124272316500) (lf 97863514751026) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 13087719478)) (node (node (lf 1384489) (lf 990896932388569124) (lf 1384489) (lf 1384489)) (node (lf 1843353) (lf 8707601870102859120652) (lf 1843353) (lf 1843353)) (lf 2105567) (lf 131951596797976)))) (node (node (node (node (lf 155655) (lf 14362001436) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 909832139229970470) (lf 57728185999369) (lf 57728185999369)) (node (lf 1810525) (lf 909804095509397516) (lf 1810525) (lf 1810525)) (lf 17248952545)) (node (node (lf 1140957189) (lf 131953610063926) (lf 1140957189) (lf 1140957189)) (node (lf 1466517) (lf 1004413779926663224) (lf 1466517) (lf 1466517)) (node (lf 7315726437) (lf 1098959680724336660) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 10268893319) (lf 14965833736) (lf 10268893319) (lf 10268893319)) (node (lf 12027664488512300269574) (lf 1062964968028889170) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 93463052156970) (lf 16175194347) (lf 16175194347)) (lf 3457393)) (node (node (lf 2214830105) (lf 860285395295158292) (lf 2214830105) (lf 2214830105)) (node (lf 1744981) (lf 945853783786012680) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 990893080071340088) (lf 16577781975) (lf 16577781975)) (lf 1597564))) (node (node (node (lf 872488965) (lf 8855220874082240544808) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 990896932791222314) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725718556701) (lf 8707854071681992327180) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 13892722831) (lf 131955623329876) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 115461539381316) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 1098968476816900132) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 10330428900450345582600) (lf 129749620613128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7315480645) (lf 1099008064269221996) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132188991536) (lf 909828284765110320) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3219847)) (node (node (lf 1400995) (lf 105013293416468) (lf 1400995) (lf 1400995)) (node (lf 134704470319253) (lf 129749620408328) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 120953259130948) (lf 16712114361) (lf 16712114361)) (lf 9664151568))) (node (node (node (lf 2617319431) (lf 119858042454056) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 122609103093808) (lf 61026184060967) (lf 61026184060967)) (node (lf 1827023) (lf 909808493555744788) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 3422724115) (lf 8265123242996786741326) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 122609103093830) (lf 31339772715033) (lf 31339772715033)) (node (lf 7449976939) (lf 945846087204765732) (lf 7449976939) (lf 7449976939)) (lf 3277139)) (node (node (lf 18143888187405) (lf 860288693293219852) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893197967) (lf 828743699054886920) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 990902974870536240) (lf 16577880275) (lf 16577880275)) (lf 13087473688)) (node (node (lf 96218610196615) (lf 105014366863396) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430150809) (lf 666609715228344332) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025498824900700) (lf 990907373722501202) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 92369177608216))) (node (node (node (lf 2885787659) (lf 100067235512366) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862660497448) (lf 122607492448306) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 942187) (lf 990873288056537108) (lf 942187) (lf 942187)) (lf 3326247)) (node (node (lf 46731190542357) (lf 105013292728328) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 990902975072010314) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584194667) (lf 8707854084876131860516) (lf 7584194667) (lf 7584194667)) (lf 3539297)) (node (node (lf 86441664369572614215221262) (lf 105012756545548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834460741651) (lf 1062939679260966920) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662549) (lf 1098976173398753330) (lf 16443662549) (lf 16443662549)) (lf 13826023502)) (node (node (lf 57727112241189) (lf 90166933577764) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398278219) (lf 765688907030675468) (lf 51133398278219) (lf 51133398278219)) (lf 2056383) (lf 8855446045267516456984)))) (node (node (node (node (lf 1138821) (lf 1015836) (lf 1138821) (lf 1138821)) (node (lf 11342758052) (lf 1062954526560845862) (lf 11342758052) (lf 11342758052)) (node (lf 51133398294557) (lf 1062926485121695756) (lf 51133398294557) (lf 51133398294557)) (lf 3195139)) (node (node (lf 9731940485) (lf 14630469690) (lf 9731940485) (lf 9731940485)) (node (lf 16443138197) (lf 990893079467360312) (lf 16443138197) (lf 16443138197)) (node (lf 7852630117) (lf 8117315080136474017828) (lf 7852630117) (lf 7852630117)) (lf 3277113)) (node (node (lf 12282159239) (lf 111063492804616) (lf 12282159239) (lf 12282159239)) (node (lf 6107553867) (lf 120953259155548) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 8707691958588081111082) (lf 16040943791) (lf 16040943791)) (lf 3178869)) (node (node (lf 6509830169) (lf 122605479165972) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158341) (lf 909828284765110280) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 115454224416836) (lf 2039929) (lf 2039929)) (lf 756683904920027152))) (node (node (node (lf 1409392645) (lf 7822239234749645635624) (lf 1409392645) (lf 1409392645)) (node (lf 1941675) (lf 1062972119015325738) (lf 1941675) (lf 1941675)) (node (lf 123160135155924) (lf 9003074034455920082956) (lf 123160135155924) (lf 123160135155924)) (lf 3522833)) (node (node (lf 7600842263877932630150) (lf 131955757547606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 122610311200836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781927) (lf 801730900605157412) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 12416393365) (lf 860268902083624972) (lf 12416393365) (lf 12416393365)) (node (lf 7315480589) (lf 738667307118723080) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 1098979471933243440) (lf 1990771) (lf 1990771)) (lf 3473789)) (node (node (lf 1315106069458231330) (lf 1098983322371915796) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 134705007206549) (lf 1098989367538040840) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615731) (lf 134148204068932) (lf 8389615731) (lf 8389615731)) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 11275305000) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 120959097602096) (lf 96218744414351) (lf 96218744414351)) (node (lf 12987084341976450695200) (lf 1062930883168043028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490079)) (node (node (lf 10403094675) (lf 8265123247394833252438) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262794264) (lf 120959097602118) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8255266859) (lf 1098968476817063972) (lf 8255266859) (lf 8255266859)) (lf 3473751)) (node (node (lf 10478164982626875818004) (lf 76972189843468) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695889) (lf 81370839941128) (lf 1695889) (lf 1695889)) (node (lf 16309182643) (lf 120953259130928) (lf 16309182643) (lf 16309182643)) (lf 548892)) (node (node (lf 127004935774343) (lf 90166329393188) (lf 127004935774343) (lf 127004935774343)) (node (lf 2040023) (lf 666609717644263436) (lf 2040023) (lf 2040023)) (node (lf 1056863) (lf 9003074078436385194076) (lf 1056863) (lf 1056863)) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 113261375242286) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 990889780932476978) (lf 32439284424723) (lf 32439284424723)) (node (lf 1990885) (lf 990873288056553492) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 14295408787) (lf 122606552645640) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 122609103339594) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 9003074047650059616292) (lf 8389533805) (lf 8389533805)) (lf 3309923)) (node (node (lf 1564833) (lf 1062926485121916940) (lf 1564833) (lf 1564833)) (node (lf 102158438002440724053245970) (lf 91264028819464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 945857082321043512) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 14631329882)) (node (node (lf 31338833174537) (lf 1062972118612672548) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733439179) (lf 990868890009862156) (lf 121510733439179) (lf 121510733439179)) (lf 1958111) (lf 819747494782369820)))) (node (node (node (node (lf 1138823) (lf 1008926169741606940) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 860285396771553322) (lf 1400875) (lf 1400875)) (node (lf 6510321749) (lf 1062926485121712140) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 3154255887) (lf 1015866) (lf 3154255887) (lf 3154255887)) (node (lf 12416491669) (lf 1062950674377728056) (lf 12416491669) (lf 12416491669)) (node (lf 7852564517) (lf 828752495148138532) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 1253401) (lf 115455096930312) (lf 1253401) (lf 1253401)) (node (lf 58829174300683) (lf 1062972122370768988) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 1062942977796112426) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 15100813457) (lf 909832138022010900) (lf 15100813457) (lf 15100813457)) (node (lf 51132995510293) (lf 1098979471933243400) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 134148203790404) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 9150404808059149271080) (lf 4630683653) (lf 4630683653)) (node (lf 15906152589) (lf 101161445556272) (lf 15906152589) (lf 15906152589)) (node (lf 1826911) (lf 8117306064141126238228) (lf 1826911) (lf 1826911)) (lf 3375385)) (node (node (lf 10035244966473436872716) (lf 131956428636256) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669479) (lf 129755190755396) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642341) (lf 828752496087728164) (lf 66528037642341) (lf 66528037642341)) (lf 3391821)) (node (node (lf 3959660571) (lf 738667311078342668) (lf 3959660571) (lf 3959660571)) (node (lf 7315628045) (lf 76970377445384) (lf 7315628045) (lf 7315628045)) (node (lf 7986896947) (lf 120952453627952) (lf 7986896947) (lf 7986896947)) (lf 3383707)) (node (node (lf 1384613) (lf 105014366699556) (lf 1384613) (lf 1384613)) (node (lf 65426780905495) (lf 1062970465587003400) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846250203) (lf 1062970465587003462) (lf 16846250203) (lf 16846250203)) (lf 9664692240))) (node (node (node (lf 22541666164743) (lf 954855488301465640) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071961176664260750) (lf 129755190755376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 17248821469) (lf 7453313349478921994260) (lf 17248821469) (lf 17248821469)) (lf 3227941)) (node (node (lf 14161207443) (lf 105014367084580) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 6980100166) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906726091) (lf 7748542328248197529636) (lf 15906726091) (lf 15906726091)) (lf 3539291)) (node (node (lf 270363) (lf 909832137485139980) (lf 270363) (lf 270363)) (node (lf 1974497) (lf 90163174998024) (lf 1974497) (lf 1974497)) (node (lf 68727329415253) (lf 134148204068912) (lf 68727329415253) (lf 68727329415253)) (lf 981877088682983464)) (node (node (lf 8486322024707362447522) (lf 1004413778584485924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101239449) (lf 6789140486433576091660) (lf 15101239449) (lf 15101239449)) (lf 115457138689183988937637950) (lf 10201022488))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1062972119552196658) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 8707773011286746021908) (lf 1990887) (lf 1990887)) (lf 3244337)) (node (node (lf 954846693886673028) (lf 14965669896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 581699) (lf 1098989372571549770) (lf 581699) (lf 581699)) (node (lf 131957302051044) (lf 828753595465138214) (lf 131957302051044) (lf 131957302051044)) (lf 3309929)) (node (node (lf 1564827) (lf 1099000914021089292) (lf 1564827) (lf 1564827)) (node (lf 133605361361107) (lf 828755793682972680) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 1098979471933341752) (lf 8121147447) (lf 8121147447)) (lf 16107044899)) (node (node (lf 26940786647049) (lf 860280998456541222) (lf 26940786647049) (lf 26940786647049)) (node (lf 138003407855819) (lf 9002812825677532119052) (lf 138003407855819) (lf 138003407855819)) (lf 8658067577) (lf 1080956277062172700))))) (node (node (node (node (node (lf 155653) (lf 475164) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 91265841004582) (lf 31339370061833) (lf 31339370061833)) (node (lf 9224371956933029675162) (lf 828739304229896204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969249)) (node (node (lf 1155085) (lf 12214288438) (lf 1155085) (lf 1155085)) (node (lf 12416606373) (lf 105015709057080) (lf 12416606373) (lf 12416606373)) (node (lf 1990819) (lf 8707854076080038838292) (lf 1990819) (lf 1990819)) (lf 3195187)) (node (node (lf 5838659603) (lf 122607894986760) (lf 5838659603) (lf 5838659603)) (node (lf 6778691653) (lf 115461539561554) (lf 6778691653) (lf 6778691653)) (node (lf 7584210991) (lf 990883183661203494) (lf 7584210991) (lf 7584210991)) (lf 3375473)) (node (node (lf 1564815) (lf 860280997248581652) (lf 1564815) (lf 1564815)) (node (lf 8929188018558074372242) (lf 129749620228104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 8707773031077955321912) (lf 16712130743) (lf 16712130743)) (lf 1015843))) (node (node (node (lf 1335443) (lf 95668786282536) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 105014769532970) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725987057693) (lf 9002920912068589207564) (lf 68725987057693) (lf 68725987057693)) (lf 3260681)) (node (node (lf 9731956875) (lf 13825441870) (lf 9731956875) (lf 9731956875)) (node (lf 2007189) (lf 111063492804676) (lf 2007189) (lf 2007189)) (node (lf 1892455) (lf 990882084149395492) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 10330428900450345598996) (lf 12818645000) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1053962173196812426) (lf 129757338239080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312605488510992432) (lf 1098976173398310960) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506553)) (node (node (lf 417827) (lf 990896931314827284) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 6979878920) (lf 14295916693) (lf 14295916693)) (node (lf 16712130805) (lf 990907372917112900) (lf 16712130805) (lf 16712130805)) (lf 756683910557270032))) (node (node (node (lf 90169886736517) (lf 113260972589096) (lf 90169886736517) (lf 90169886736517)) (node (lf 26941189349391) (lf 12818366512) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843423) (lf 828743699055116308) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 87970662170764) (lf 16644014200) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651826838) (lf 134155384815684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282196222757368004648) (lf 9002839860469435924516) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490127)) (node (node (lf 119857170497674) (lf 76972189679628) (lf 119857170497674) (lf 119857170497674)) (node (lf 12322920488879339945998) (lf 1098955282677071880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 120952453644336) (lf 16846332147) (lf 16846332147)) (lf 10939924496)) (node (node (lf 88859811084653856798556166) (lf 860288694903832612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1108007568553951382) (lf 6051198665889813790732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 1062960569982451786) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 83571205439512))) (node (node (node (lf 9740061028098951421958) (lf 9150666016837537234984) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688721) (lf 105015306387506) (lf 62125695688721) (lf 62125695688721)) (node (lf 942181) (lf 9002839851673342902292) (lf 942181) (lf 942181)) (lf 3211559)) (node (node (lf 1220629) (lf 134153237332063) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 134148203995206) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772246187) (lf 945846088681275428) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 221199) (lf 1004418175020449804) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 909817289648668680) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1062947375842623538) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1335354)) (node (node (lf 26940786663461) (lf 990882084351082532) (lf 26940786663461) (lf 26940786663461)) (node (lf 2039961) (lf 6789149493632830849036) (lf 2039961) (lf 2039961)) (lf 2105535) (lf 136349643374616)))) (node (node (node (node (lf 155659) (lf 15033171996) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 945860936248999974) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510321755) (lf 945832893065232396) (lf 6510321755) (lf 6510321755)) (lf 141303889133792)) (node (node (lf 1946296333) (lf 136351656640566) (lf 1946296333) (lf 1946296333)) (node (lf 2007219) (lf 945860937456959544) (lf 2007219) (lf 2007219)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 12282175639) (lf 12818366472) (lf 12282175639) (lf 12282175639)) (node (lf 12027736546106338197510) (lf 1062972121699680338) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 828755794488393770) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 2214830097) (lf 860288693830090772) (lf 2214830097) (lf 2214830097)) (node (lf 51132995625029) (lf 1098976173398310920) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 8707854095871248138296) (lf 16577781943) (lf 16577781943)) (lf 6198790635077291409424))) (node (node (node (lf 1409359877) (lf 783718702461075496) (lf 1409359877) (lf 1409359877)) (node (lf 1400997) (lf 1004423674591936554) (lf 1400997) (lf 1400997)) (node (lf 8389369885) (lf 9003001976861882023948) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 11745222795) (lf 136353669906516) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 115455096930372) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274535) (lf 801730898189238308) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 10268893333) (lf 134153237331976) (lf 10268893333) (lf 10268893333)) (node (lf 5033730061) (lf 1099008059235991647) (lf 5033730061) (lf 5033730061)) (node (lf 16175194349) (lf 990893079265738800) (lf 16175194349) (lf 16175194349)) (lf 3375485)) (node (node (lf 1466531) (lf 1062954525352886292) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 990902974870536200) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 1062970465587003460) (lf 17249018041) (lf 17249018041)) (lf 1080943082922786832))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 115461539381296) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843297) (lf 945837291111579668) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 5570207763) (lf 8265123246295321624660) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 115461539381318) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315742795) (lf 990882084149559332) (lf 7315742795) (lf 7315742795)) (lf 3342675)) (node (node (lf 51129505521685) (lf 828739303625916428) (lf 51129505521685) (lf 51129505521685)) (node (lf 1071978770998050958) (lf 81368424022024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1062960569982206000) (lf 16577880243) (lf 16577880243)) (lf 92369915805724)) (node (node (lf 127005338443943) (lf 90166329376804) (lf 127005338443943) (lf 127005338443943)) (node (lf 1843415) (lf 666609715362562060) (lf 1843415) (lf 1843415)) (node (lf 1056891) (lf 9003002015344788996178) (lf 1056891) (lf 1056891)) (lf 8264898033328603856920))) (node (node (node (lf 5033271307) (lf 7822239238048180518958) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914795094032) (lf 909832140035276850) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 106994141370981130044981282) (lf 81370840334356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 10182981044251920580612) (lf 81370235961352) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1004423676739420234) (lf 1564735) (lf 1564735)) (node (lf 8389501035) (lf 9003001990056021557284) (lf 8389501035) (lf 8389501035)) (lf 3162467)) (node (node (lf 1319067) (lf 76972794044428) (lf 1319067) (lf 1319067)) (node (lf 63227757748243) (lf 1098968476816801800) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114405) (lf 9003074055346641010738) (lf 16712114405) (lf 16712114405)) (lf 14227767331)) (node (node (lf 31339370061863) (lf 1062939679261188132) (lf 31339370061863) (lf 31339370061863)) (node (lf 67626072694811) (lf 828739301008605196) (lf 67626072694811) (lf 67626072694811)) (lf 2023663) (lf 9150593950447406153752)))) (node (node (node (node (lf 1204357) (lf 1008919572671741980) (lf 1204357) (lf 1204357)) (node (lf 101166412513444) (lf 1098983323579875366) (lf 101166412513444) (lf 101166412513444)) (node (lf 8389369947) (lf 1098955282677530636) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 79174300680324) (lf 15033172026) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515685) (lf 105015709335608) (lf 1515685) (lf 1515685)) (node (lf 7315693637) (lf 747687705076613156) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 14429642887) (lf 111057050353672) (lf 14429642887) (lf 14429642887)) (node (lf 7181295691) (lf 122610311299164) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 909820588183814186) (lf 16040911023) (lf 16040911023)) (lf 3195253)) (node (node (lf 6509830161) (lf 105013293137940) (lf 6509830161) (lf 6509830161)) (node (lf 46734814781461) (lf 990893079265738760) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 120952453644356) (lf 66528440393833) (lf 66528440393833)) (lf 9663905808))) (node (node (node (lf 2483134469) (lf 7896026211044618059816) (lf 2483134469) (lf 2483134469)) (node (lf 15906201741) (lf 1098983323848310826) (lf 15906201741) (lf 15906201741)) (node (lf 15034196186) (lf 738671705970737172) (lf 15034196186) (lf 15034196186)) (lf 3277077)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 12818645060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135255904018598) (lf 8707664933691781955620) (lf 135255904018598) (lf 135255904018598)) (lf 3342663)) (node (node (lf 12416458905) (lf 666609717040283660) (lf 12416458905) (lf 12416458905)) (node (lf 7315628101) (lf 747674506507681800) (lf 7315628101) (lf 7315628101)) (node (lf 8255348851) (lf 4698177584) (lf 8255348851) (lf 8255348851)) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 1099000914557960212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1098999269653364884) (lf 990907372917112840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 1099008059235991620) (lf 8389615707) (lf 8389615707)) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 8265096200508301541416) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 122610311200816) (lf 131403384938639) (lf 131403384938639)) (node (lf 12987084341976450695200) (lf 1098959680723877908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522847)) (node (node (lf 12013707411) (lf 1008926171620704346) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 120952655151174) (lf 12416639145) (lf 12416639145)) (node (lf 7181262891) (lf 909817289648947236) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 10478164982626875817996) (lf 122604942295052) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16175079631) (lf 1062930883167813640) (lf 16175079631) (lf 16175079631)) (node (lf 9224480056519836713138) (lf 1062970465587003440) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597468)) (node (node (lf 100617059360903) (lf 122606552924196) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761433) (lf 8707529812508821061644) (lf 1761433) (lf 1761433)) (lf 1007727) (lf 7822203197156533583896))) (node (node (node (lf 9597722763) (lf 116559910174766) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 1004423675128807474) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876163) (lf 1098959680724058132) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 10268876933) (lf 105014500835336) (lf 10268876933) (lf 10268876933)) (node (lf 1564855) (lf 1062960575552520266) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 828753594659766310) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342691)) (node (node (lf 1826977) (lf 1062972117002059788) (lf 1826977) (lf 1826977)) (node (lf 102158438020455122562727954) (lf 990883183660941320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 990893079265837112) (lf 8121147507) (lf 8121147507)) (lf 15033172003)) (node (node (lf 57728185999399) (lf 1098983323445657636) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139091) (lf 1062926485121531916) (lf 138003542139091) (lf 138003542139091)) (lf 1958079) (lf 11274616860)))) (node (node (node (node (lf 1204359) (lf 119855089664028) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 860288695306485802) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725987057749) (lf 1098955282677547020) (lf 68725987057749) (lf 68725987057749)) (lf 3326211)) (node (node (lf 5301739535) (lf 116562057658446) (lf 5301739535) (lf 5301739535)) (node (lf 16443187365) (lf 1098983324787834936) (lf 16443187365) (lf 16443187365)) (node (lf 6778560549) (lf 90164517273636) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 13745439023113) (lf 122609640030216) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291233317385788735498) (lf 1098999268176199772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 828760191729549360) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 123156108083344) (lf 909808494965243924) (lf 123156108083344) (lf 123156108083344)) (node (lf 64327672045589) (lf 4698177544) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 990902974870536260) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 7822176171160722800656))) (node (node (node (lf 4630814725) (lf 11274764328) (lf 4630814725) (lf 4630814725)) (node (lf 1941645) (lf 122607894986800) (lf 1941645) (lf 1941645)) (node (lf 794719) (lf 738671709728833556) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 10035244966473436872712) (lf 136354475212896) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 135801968418983) (lf 129749620613188) (lf 135801968418983) (lf 135801968418983)) (node (lf 62129454227497) (lf 7453313358275015016484) (lf 62129454227497) (lf 62129454227497)) (lf 3440973)) (node (node (lf 6107144219) (lf 1004392886252634124) (lf 6107144219) (lf 6107144219)) (node (lf 1495254456089526340) (lf 909804095508938760) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8255332435) (lf 6979878960) (lf 8255332435) (lf 8255332435)) (lf 3408255)) (node (node (lf 1351813) (lf 90166329212964) (lf 1351813) (lf 1351813)) (node (lf 12618104422856248672278) (lf 1098999263142838280) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 138004951548122) (lf 1098999263142838342) (lf 138004951548122) (lf 138004951548122)) (lf 8855446040869469945872))) (node (node (node (lf 22541666230281) (lf 8855401018067335692328) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 129757338239024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2105569) (lf 7748461254658811691028) (lf 2105569) (lf 2105569)) (lf 3260709)) (node (node (lf 12013756563) (lf 105014501302310) (lf 12013756563) (lf 12013756563)) (node (lf 12416524441) (lf 129755190755398) (lf 12416524441) (lf 12416524441)) (node (lf 15906726059) (lf 8117477209723059650596) (lf 15906726059) (lf 15906726059)) (lf 3318163)) (node (node (lf 270359) (lf 909804096918732812) (lf 270359) (lf 270359)) (node (lf 1843345) (lf 801730896981164040) (lf 1843345) (lf 1843345)) (node (lf 68727597867093) (lf 1099008059235991600) (lf 68727597867093) (lf 68727597867093)) (lf 11678277678)) (node (node (lf 8486285992611741450374) (lf 945860936114782244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 2040021) (lf 738667309266403340) (lf 2040021) (lf 2040021)) (lf 2105595) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 1098983324385181746) (lf 16308953267) (lf 16308953267)) (node (lf 1892515) (lf 9002920916466635718676) (lf 1892515) (lf 1892515)) (lf 3260721)) (node (node (lf 1237015) (lf 105015306240008) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1098989367538212938) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 828753595599355942) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 1826971) (lf 860277698713649172) (lf 1826971) (lf 1826971)) (node (lf 133604958691475) (lf 101158828245000) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986798647) (lf 990893079265853496) (lf 7986798647) (lf 7986798647)) (lf 16107462768)) (node (node (lf 57727649128485) (lf 105014500917286) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410684874907) (lf 828739301813977100) (lf 120410684874907) (lf 120410684874907)) (lf 8658067569) (lf 1116985074618007580))))) (node (node (node (node (node (lf 548869) (lf 13825064988) (lf 548869) (lf 548869)) (node (lf 57728186064937) (lf 122606687125542) (lf 57728186064937) (lf 57728186064937)) (node (lf 9224371956933029609626) (lf 8707691942095406694412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018097)) (node (node (lf 1140957195) (lf 116560447045686) (lf 1140957195) (lf 1140957195)) (node (lf 16443187379) (lf 101161445670968) (lf 16443187379) (lf 16443187379)) (node (lf 8929278100447367282850) (lf 9003001981259928535060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 5838921751) (lf 12818350088) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 115455701016658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 990883184466690086) (lf 7449731119) (lf 7449731119)) (lf 3408241)) (node (node (lf 8191210140627507527822) (lf 105013292957716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206032956583854226) (lf 134148203610120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 8117513249515194957880) (lf 16577880279) (lf 16577880279)) (lf 1335420))) (node (node (node (lf 7158066364012550996100) (lf 7600842277067709333544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 93464864276522) (lf 11745452171) (lf 11745452171)) (node (lf 8389369941) (lf 8117513225325939146764) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 9731956871) (lf 117661971955796) (lf 9731956871) (lf 9731956871)) (node (lf 16443023509) (lf 111057050353732) (lf 16443023509) (lf 16443023509)) (node (lf 7449944167) (lf 90166933192740) (lf 7449944167) (lf 7449944167)) (lf 3260741)) (node (node (lf 10330428896601853558792) (lf 6980100104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8634058124478159274122) (lf 134153237332072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242032) (lf 101159633616944) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539321)) (node (node (lf 1351843) (lf 990873288258060308) (lf 1351843) (lf 1351843)) (node (lf 134705007206611) (lf 129749620391944) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130745) (lf 115455700910148) (lf 16712130745) (lf 16712130745)) (lf 95667175669776))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (node (lf 61026184060971) (lf 6375915568) (lf 61026184060971) (lf 61026184060971)) (node (lf 1827035) (lf 81368424251412) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 1204243) (lf 8265096221399022469198) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 111063492804678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196226605860028456) (lf 90164651655204) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162451)) (node (node (lf 15944730714125) (lf 122604942131212) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920488879339913230) (lf 738671705165299720) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 129749620408368) (lf 16443662547) (lf 16443662547)) (lf 13087408144)) (node (node (lf 88859811120682653817520134) (lf 828752497765449764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101255893) (lf 666609713886167052) (lf 15101255893) (lf 15101255893)) (node (lf 14020102025499227619420) (lf 1098989367538286666) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 6420223625954293252120))) (node (node (node (lf 9740061028098951421956) (lf 1080956277868068904) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 62125695639569) (lf 97862910771250) (lf 62125695639569) (lf 62125695639569)) (node (lf 876647) (lf 909808493555908628) (lf 876647) (lf 876647)) (lf 3227943)) (node (node (lf 15944596496403) (lf 105012755791880) (lf 15944596496403) (lf 15944596496403)) (node (lf 67623924949035) (lf 134155384815686) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224444023324234301610) (lf 9002956954059747770404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 778267) (lf 990868890211549196) (lf 778267) (lf 778267)) (node (lf 50033618231379) (lf 990882084149297160) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 1098976173398458418) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1597498)) (node (node (lf 31338833174565) (lf 1004423674189283364) (lf 31338833174565) (lf 31338833174565)) (node (lf 1117015867253227672) (lf 747674510937079820) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2056439) (lf 10201563160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166412513444) (lf 990896932522786854) (lf 101166412513444) (lf 101166412513444)) (node (lf 68725987057755) (lf 990868890010025996) (lf 68725987057755) (lf 68725987057755)) (lf 3162371)) (node (node (lf 9887580933094851559428) (lf 12214829110) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12013838485) (lf 1004418177973239864) (lf 12013838485) (lf 12013838485)) (node (lf 7047258181) (lf 747687701318516772) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 12282159251) (lf 6375915528) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504384708614) (lf 1098993770618060882) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 7453313361573549899818) (lf 16175194319) (lf 16175194319)) (lf 3506545)) (node (node (lf 6509830173) (lf 105013293121556) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045651) (lf 101159633616904) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 9003002001051137835064) (lf 16577650871) (lf 16577650871)) (lf 83572547584016))) (node (node (node (lf 2483101701) (lf 819747495050919976) (lf 2483101701) (lf 2483101701)) (node (lf 15906201765) (lf 105014769811498) (lf 15906201765) (lf 15906201765)) (node (lf 123160135155924) (lf 1062926485121990668) (lf 123160135155924) (lf 123160135155924)) (lf 3457297)) (node (node (lf 11745222791) (lf 14228095060) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 122609640030276) (lf 30239992635415) (lf 30239992635415)) (node (lf 6912794663) (lf 7453286336677250744356) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 12416393367) (lf 134148203995144) (lf 12416393367) (lf 12416393367)) (node (lf 7315628107) (lf 1099008066416705644) (lf 7315628107) (lf 7315628107)) (node (lf 17248952557) (lf 101162049536048) (lf 17248952557) (lf 17248952557)) (lf 3391869)) (node (node (lf 1351717) (lf 1062930883168428052) (lf 1351717) (lf 1351717)) (node (lf 14832803989) (lf 111057654333448) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284664) (lf 1098999263142838340) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 113259361976336))) (node (node (node (lf 2617368583) (lf 131952670539816) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 115455096930352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1585337444088922204) (lf 990873288056373268) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3408159)) (node (node (lf 5570453523) (lf 981901275321548884) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 115455096930374) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742763) (lf 90166933356580) (lf 7315742763) (lf 7315742763)) (lf 3359063)) (node (node (lf 51129237020685) (lf 1004403881369075724) (lf 51129237020685) (lf 51129237020685)) (node (lf 1843407) (lf 945837291111350280) (lf 1843407) (lf 1843407)) (node (lf 16846315731) (lf 1098989367538040880) (lf 16846315731) (lf 16846315731)) (lf 286748)) (node (node (lf 100616656707719) (lf 122606552907812) (lf 100616656707719) (lf 100616656707719)) (node (lf 16711950551) (lf 7453151215494289850380) (lf 16711950551) (lf 16711950551)) (node (lf 1056887) (lf 1062970465587101788) (lf 1056887) (lf 1056887)) (lf 8855193843688383250456))) (node (node (node (lf 2885804043) (lf 8855256906177794457646) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660448272) (lf 945860937054306354) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1892581) (lf 1062930883168206868) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 105014366601224) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516155) (lf 111063493050442) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 1062939679261524004) (lf 68727060930661) (lf 68727060930661)) (lf 3195235)) (node (node (lf 1319063) (lf 122604942589964) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222141603906) (lf 91262686642184) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114389) (lf 101159767932984) (lf 16712114389) (lf 16712114389)) (lf 14227767363)) (node (node (lf 26940786663433) (lf 1062954526426628132) (lf 26940786663433) (lf 26940786663433)) (node (lf 104576584825608357357961242) (lf 76970377740300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023647) (lf 1008889887736987672)))) (node (node (node (node (lf 1335429) (lf 1008922871206674460) (lf 1335429) (lf 1335429)) (node (lf 12349415590) (lf 1099000915765919782) (lf 12349415590) (lf 12349415590)) (node (lf 6241869853) (lf 909804095509413900) (lf 6241869853) (lf 6241869853)) (lf 3285391)) (node (node (lf 1171471) (lf 16107044922) (lf 1171471) (lf 1171471)) (node (lf 1515669) (lf 101162049855544) (lf 1515669) (lf 1515669)) (node (lf 7315693605) (lf 765702099828031524) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 14429905047) (lf 122609103093768) (lf 14429905047) (lf 14429905047)) (node (lf 5302214667) (lf 1062970471157170268) (lf 5302214667) (lf 5302214667)) (node (lf 16040714415) (lf 990885382684442666) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 10805780625) (lf 81370236370964) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158293) (lf 101162049536008) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 6979895364) (lf 70926621122665) (lf 70926621122665)) (lf 1080943082922541072))) (node (node (node (lf 4630618117) (lf 8264961092519480180776) (lf 4630618117) (lf 4630618117)) (node (lf 1351821) (lf 105015306240048) (lf 1351821) (lf 1351821)) (node (lf 14832845012) (lf 738671707312914452) (lf 14832845012) (lf 14832845012)) (lf 3293461)) (node (node (lf 26939175837705) (lf 14362312790) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 6980100164) (lf 101717107957927) (lf 101717107957927)) (node (lf 62129454243881) (lf 9002812838871671652388) (lf 62129454243881) (lf 62129454243881)) (lf 3162443)) (node (node (lf 828750302635278484) (lf 1004384090159480844) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6241689613) (lf 76969035268104) (lf 6241689613) (lf 6241689613)) (node (lf 7852679251) (lf 111055641018416) (lf 7852679251) (lf 7852679251)) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 860278799299035172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1761367) (lf 1098993765584617480) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 990902974870536262) (lf 8389615675) (lf 8389615675)) (lf 131951059927056))) (node (node (node (lf 91269532598407) (lf 8855392010868080934952) (lf 91269532598407) (lf 91269532598407)) (node (lf 855780147877691534) (lf 12818645040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1585337444088922144) (lf 828743699860488212) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178789)) (node (node (lf 14161191059) (lf 105012756471820) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 122610311200838) (lf 12416639129) (lf 12416639129)) (node (lf 16040960235) (lf 990882084149575716) (lf 16040960235) (lf 16040960235)) (lf 3440987)) (node (node (lf 10478164980977407000588) (lf 76972189859852) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15101190289) (lf 1098959680723648520) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 1098999263142838320) (lf 2007157) (lf 2007157)) (lf 954855490918711336)) (node (node (lf 127005875364007) (lf 909832139095752740) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843413) (lf 9002677717688710758412) (lf 1843413) (lf 1843413)) (lf 1007711) (lf 8264925054926368129048))) (node (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 105015306682418) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 8117477200926966628372) (lf 1876131) (lf 1876131)) (lf 3178801)) (node (node (lf 14295441557) (lf 105014769303560) (lf 14295441557) (lf 14295441557)) (node (lf 1564847) (lf 1062960569982378058) (lf 1564847) (lf 1564847)) (node (lf 16175177963) (lf 91264028901414) (lf 16175177963) (lf 16175177963)) (lf 3178857)) (node (node (lf 1269911) (lf 1098983321835044876) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222074355730) (lf 91266444738568) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 101162049634360) (lf 8121147495) (lf 8121147495)) (lf 15033720928)) (node (node (lf 57727112241161) (lf 1098968476817285156) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003542139083) (lf 1098955282677366796) (lf 138003542139083) (lf 138003542139083)) (lf 9445859000902036996286) (lf 954855485616750620)))) (node (node (node (node (lf 1204363) (lf 123153624596508) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 105014769516586) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332555767837) (lf 8117477196528920117260) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 5301723147) (lf 123159127523406) (lf 5301723147) (lf 5301723147)) (node (lf 16443187349) (lf 12818366532) (lf 16443187349) (lf 16443187349)) (node (lf 16443613413) (lf 90164651491364) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 18143619751945) (lf 120959097602056) (lf 18143619751945) (lf 18143619751945)) (node (lf 1053962173398212802) (lf 1099000919389798492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856913457) (lf 97861098684464) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)) (node (node (lf 303139) (lf 1004413777510744084) (lf 303139) (lf 303139)) (node (lf 64327135043605) (lf 111055641018376) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 111057654333508) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 8264898028930557345808))) (node (node (node (lf 10000375941) (lf 954855485616898088) (lf 10000375941) (lf 10000375941)) (node (lf 129753781928076) (lf 12818350128) (lf 129753781928076) (lf 129753781928076)) (node (lf 778331) (lf 8707601874500905631764) (lf 778331) (lf 778331)) (lf 3473689)) (node (node (lf 10035244966473436856328) (lf 15033401440) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 7010591510958326464662) (lf 129757338239044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66528037642281) (lf 8117396144929766834212) (lf 66528037642281) (lf 66528037642281)) (lf 3457357)) (node (node (lf 3959644171) (lf 860278797688422412) (lf 3959644171) (lf 3959644171)) (node (lf 1495245658788495372) (lf 990868890009567240) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 8255332403) (lf 129749620391984) (lf 8255332403) (lf 8255332403)) (lf 3441023)) (node (node (lf 1876133) (lf 122606552743972) (lf 1876133) (lf 1876133)) (node (lf 12618104422856248573974) (lf 129749620686856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 990902975675990090) (lf 68727732084845) (lf 68727732084845)) (lf 1080943083728535568))) (node (node (node (lf 9739988966106397196292) (lf 8855446054063609479208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959233624260750) (lf 134153237332016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843361) (lf 8117396136133673811988) (lf 1843361) (lf 1843361)) (lf 3309861)) (node (node (lf 14161240211) (lf 12818571332) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 129749620613190) (lf 16711622825) (lf 16711622825)) (node (lf 16040943819) (lf 909817291662245924) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 270351) (lf 1004413776973873164) (lf 270351) (lf 270351)) (node (lf 1974417) (lf 828752495148040200) (lf 1974417) (lf 1974417)) (node (lf 13724936103172250681444) (lf 97861233049650) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 11677491246)) (node (node (lf 8486322021408760414342) (lf 945846088077295652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1745049) (lf 7453223273088327909388) (lf 1745049) (lf 1745049)) (lf 2105591) (lf 116558433779736))) (node (node (node (lf 13624369291) (lf 11677958190) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 105015709040696) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990891) (lf 8117513229723985657876) (lf 1990891) (lf 1990891)) (lf 3309873)) (node (node (lf 1677910035) (lf 122607492284424) (lf 1677910035) (lf 1677910035)) (node (lf 680003) (lf 1099000918181838922) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 7453313359374526644262) (lf 7584211051) (lf 7584211051)) (lf 3244397)) (node (node (lf 1237135) (lf 738671709124853780) (lf 1237135) (lf 1237135)) (node (lf 133605092909203) (lf 4563795976) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 101162049650744) (lf 7986667575) (lf 7986667575)) (lf 16107044931)) (node (node (lf 31338833158153) (lf 860285396503117862) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003407855771) (lf 828739301948194828) (lf 138003407855771) (lf 138003407855771)) (lf 8658067553) (lf 92367298560028))))) (node (node (node (node (node (lf 90119) (lf 14227767324) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 122606687141926) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224371956382669815962) (lf 76970512121868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081)) (node (node (lf 1946263563) (lf 123157516910646) (lf 1946263563) (lf 1946263563)) (node (lf 1466533) (lf 122607895101496) (lf 1466533) (lf 1466533)) (node (lf 1876069) (lf 1062930883168501780) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 10268893331) (lf 6375899144) (lf 10268893331) (lf 10268893331)) (node (lf 12027736550504854511682) (lf 1062964973599031378) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110620845065368920025317422) (lf 1062940778773151782) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441009)) (node (node (lf 1318945) (lf 122605479002132) (lf 1318945) (lf 1318945)) (node (lf 8929206034056095482002) (lf 97861098684424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 9002956965054864048184) (lf 16577880247) (lf 16577880247)) (lf 1015875))) (node (node (node (lf 1089541) (lf 8264925063722461151272) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 1004413778987139114) (lf 15772016811) (lf 15772016811)) (node (lf 6241820701) (lf 990868890815528972) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476094877844) (lf 122609103093828) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7986815079) (lf 1062939679261065252) (lf 7986815079) (lf 7986815079)) (lf 3293509)) (node (node (lf 10330428900450345598984) (lf 129755190755336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6241738821) (lf 134148204068959) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323209264) (lf 101159767834672) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3187075)) (node (node (lf 1368227) (lf 1004423673115541524) (lf 1368227) (lf 1368227)) (node (lf 121510330785941) (lf 134148203773960) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018101) (lf 1098993765584617540) (lf 17249018101) (lf 17249018101)) (lf 100065222246416))) (node (node (node (lf 1006706695) (lf 117659019165736) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 14965850160) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827031) (lf 81368558469140) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 1812111379) (lf 8265105228598277226574) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 111057050353734) (lf 1515577) (lf 1515577)) (node (lf 1925227) (lf 909817289648930852) (lf 1925227) (lf 1925227)) (lf 3195219)) (node (node (lf 51129237069845) (lf 860285394758287372) (lf 51129237069845) (lf 51129237069845)) (node (lf 16040714443) (lf 81367081844744) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 134148203790384) (lf 16443662515) (lf 16443662515)) (lf 756694357796782104)) (node (node (lf 100617059377319) (lf 1004403882979688484) (lf 100617059377319) (lf 100617059377319)) (node (lf 1761493) (lf 6789068428839538032652) (lf 1761493) (lf 1761493)) (node (lf 14020102025499227553884) (lf 9003074068540780544074) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 756688304174596120))) (node (node (node (lf 1138699) (lf 1116985074887098408) (lf 1138699) (lf 1138699)) (node (lf 1369121227842846736) (lf 105015306403890) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 942183) (lf 945837291111743508) (lf 942183) (lf 942183)) (lf 3309863)) (node (node (lf 15944596496389) (lf 76972189384712) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 1004418179181199434) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941613) (lf 990882084955062308) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 188431) (lf 1004423672578670604) (lf 188431) (lf 188431)) (node (lf 63227757764691) (lf 90166933094408) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 1098976173398474802) (lf 16712114419) (lf 16712114419)) (lf 13825761358)) (node (node (lf 22542605918217) (lf 105014367158308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794139) (lf 6789167508031340363788) (lf 1794139) (lf 1794139)) (lf 2056431) (lf 8265069170114444247064)))) (node (node (node (node (lf 1106053) (lf 16643981340) (lf 1106053) (lf 1106053)) (node (lf 101166412513444) (lf 105014501376038) (lf 101166412513444) (lf 101166412513444)) (node (lf 53332555816989) (lf 76972793823244) (lf 53332555816989) (lf 53332555816989)) (lf 3187075)) (node (node (lf 9731940491) (lf 14227767354) (lf 9731940491) (lf 9731940491)) (node (lf 16443138213) (lf 990896933730746424) (lf 16443138213) (lf 16443138213)) (node (lf 7047258149) (lf 6789149506826970382372) (lf 7047258149) (lf 7047258149)) (lf 3522871)) (node (node (lf 14429642899) (lf 14965850120) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 1099000918718709842) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 828755796904312874) (lf 16175194287) (lf 16175194287)) (lf 3539313)) (node (node (lf 2214797329) (lf 81370236354580) (lf 2214797329) (lf 2214797329)) (node (lf 51132995624981) (lf 101159767834632) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 1062950674377801784) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 8264825971336519286800))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (node (lf 1400973) (lf 1062954526829281322) (lf 1400973) (lf 1400973)) (node (lf 123160135155924) (lf 1098955282677825548) (lf 123160135155924) (lf 123160135155924)) (lf 3490065)) (node (node (lf 13892968591) (lf 123159664394326) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 120952655151172) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040911015) (lf 8117369123332002562084) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 10805780629) (lf 134155384815624) (lf 10805780629) (lf 10805780629)) (node (lf 6241738765) (lf 666609712007053320) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 1062950674377408560) (lf 140753663541484) (lf 140753663541484)) (lf 3416479)) (node (node (lf 1315073083908046852) (lf 1062972117538930708) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16443416725) (lf 1062960569982205960) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 129749620686916) (lf 2056315) (lf 2056315)) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 122609640030256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1585320401457348640) (lf 81370840170516) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440927)) (node (node (lf 10134659219) (lf 1008922873085821012) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 122609640030278) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449960491) (lf 1062939679261229092) (lf 7449960491) (lf 7449960491)) (lf 3424599)) (node (node (lf 85837127537679366701088780) (lf 105012756250636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1974479) (lf 990873288056143880) (lf 1974479) (lf 1974479)) (node (lf 16846315699) (lf 990907372917112880) (lf 16846315699) (lf 16846315699)) (lf 1335324)) (node (node (lf 127005875314855) (lf 105014366879780) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101255833) (lf 8117234002149041668108) (lf 15101255833) (lf 15101255833)) (node (lf 1056879) (lf 1098999263142936668) (lf 1056879) (lf 1056879)) (lf 756688308603781144))) (node (node (node (lf 5033287691) (lf 11677417518) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 990896933328093234) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 1098959680724041748) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 10268876947) (lf 90166329114632) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 111057654505546) (lf 516151) (lf 516151)) (node (lf 7584194661) (lf 1098968476817358884) (lf 7584194661) (lf 7584194661)) (lf 3260771)) (node (node (lf 1319055) (lf 1062954524816015372) (lf 1319055) (lf 1319055)) (node (lf 102157552558725185994768402) (lf 828753594659684360) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443547861) (lf 909828284765208632) (lf 16443547861) (lf 16443547861)) (lf 14362894422)) (node (node (lf 57727649128487) (lf 1062939679261450276) (lf 57727649128487) (lf 57727649128487)) (node (lf 104576584825608357357895706) (lf 909804095509233676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023615) (lf 783718697226534940)))) (node (node (node (node (lf 1597573) (lf 116556554731548) (lf 1597573) (lf 1597573)) (node (lf 12349415588) (lf 105014769352746) (lf 12349415588) (lf 12349415588)) (node (lf 68725718605853) (lf 990868890010042380) (lf 68725718605853) (lf 68725718605853)) (lf 3293443)) (node (node (lf 1140973575) (lf 16643981370) (lf 1140973575) (lf 1140973575)) (node (lf 2007225) (lf 1062954527768805432) (lf 2007225) (lf 2007225)) (node (lf 7852564549) (lf 801730896981262372) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 7896026202252887867526) (lf 115461539381256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 58829979639883) (lf 1062970465587028060) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 93465468239914) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 15100813465) (lf 122605479182356) (lf 15100813465) (lf 15100813465)) (node (lf 64327672045637) (lf 1062950674377408520) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 129749620408388) (lf 66528306077753) (lf 66528306077753)) (lf 756683906128085008))) (node (node (node (lf 2483200005) (lf 8855256902879259574312) (lf 2483200005) (lf 2483200005)) (node (lf 1941669) (lf 105015708942384) (lf 1941669) (lf 1941669)) (node (lf 15034196180) (lf 7748371182666264117268) (lf 15034196180) (lf 15034196180)) (lf 3326229)) (node (node (lf 10035244958226898321416) (lf 14630748250) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 14966128708) (lf 101717107859607) (lf 101717107859607)) (node (lf 66527500754985) (lf 828752495953510436) (lf 66527500754985) (lf 66527500754985)) (lf 3244363)) (node (node (lf 1269787) (lf 860277698176778252) (lf 1269787) (lf 1269787)) (node (lf 7315431437) (lf 828739301008310280) (lf 7315431437) (lf 7315431437)) (node (lf 7852679219) (lf 115454224400432) (lf 7852679219) (lf 7852679219)) (lf 3359103)) (node (node (lf 1315106069256880132) (lf 860280998322323492) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 65426781003847) (lf 120953259130888) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 990907372917112902) (lf 16846315739) (lf 16846315739)) (lf 136349106503696))) (node (node (node (lf 22541129293831) (lf 9150539916047970631720) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260774) (lf 6980100144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843421) (lf 828743699994705940) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 12013723795) (lf 122606552866852) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 12818645062) (lf 16711622839) (lf 16711622839)) (node (lf 16846266603) (lf 1062939679261245476) (lf 16846266603) (lf 16846266603)) (lf 3490139)) (node (node (lf 10478164982626875768844) (lf 122604942311436) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16174932113) (lf 747687700647411720) (lf 16174932113) (lf 16174932113)) (node (lf 66528306159701) (lf 129749620686896) (lf 66528306159701) (lf 66528306159701)) (lf 963862690173468712)) (node (node (lf 6715398561535624495238) (lf 909817291058266148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16711950549) (lf 738667307924226060) (lf 16711950549) (lf 16711950549)) (lf 974959) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 123156980039726) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 1062954527366152242) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 909808495569223700) (lf 1925351) (lf 1925351)) (lf 3211569)) (node (node (lf 14295408773) (lf 12818186248) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 1062972121162809418) (lf 565315) (lf 565315)) (node (lf 16175177957) (lf 91266444820518) (lf 16175177957) (lf 16175177957)) (lf 3211625)) (node (node (lf 1269903) (lf 1098955282677751820) (lf 1269903) (lf 1269903)) (node (lf 120410953392339) (lf 1062940778772611080) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 1062950674377506872) (lf 8121147479) (lf 8121147479)) (lf 15033983072)) (node (node (lf 31339370061861) (lf 1099000915631702052) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510733373595) (lf 801717704049704972) (lf 121510733373595) (lf 121510733373595)) (lf 2105473) (lf 1008898681950502940)))) (node (node (node (node (lf 1335435) (lf 6715398561528040243240) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601250) (lf 93464864260138) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8389402717) (lf 909804097522712588) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 5301723143) (lf 131955220676686) (lf 5301723143) (lf 5301723143)) (node (lf 1351829) (lf 6375915588) (lf 1351829) (lf 1351829)) (node (lf 15906676901) (lf 909817289648767012) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 31337759285257) (lf 120952655151112) (lf 31337759285257) (lf 31337759285257)) (node (lf 981897982089117834) (lf 129755190755432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695729) (lf 990889780730806320) (lf 62129722695729) (lf 62129722695729)) (lf 3424633)) (node (node (lf 319523) (lf 945860935041040404) (lf 319523) (lf 319523)) (node (lf 14832804051) (lf 115454224400392) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259417144) (lf 1062960569982206020) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 8855193839290336739344))) (node (node (node (lf 11074117765) (lf 1080956277062320168) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 6375899184) (lf 1433647) (lf 1433647)) (node (lf 778327) (lf 9002749779680795328532) (lf 778327) (lf 778327)) (lf 3490073)) (node (node (lf 9731956877) (lf 136355548954736) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 134153237332036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108807751488355205487820840) (lf 828752498369429540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055)) (node (node (lf 14698111123) (lf 860280996711710732) (lf 14698111123) (lf 14698111123)) (node (lf 1495254456089526284) (lf 76972793364488) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7718199347) (lf 134148203774000) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 1368103) (lf 860285396368900132) (lf 1368103) (lf 1368103)) (node (lf 16577650899) (lf 134148204068872) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558125) (lf 8707854105766852788298) (lf 70926889558125) (lf 70926889558125)) (lf 756688302966538264))) (node (node (node (lf 9740061023700435124228) (lf 9150593959243499175976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189333009) (lf 134148203995184) (lf 26941189333009) (lf 26941189333009)) (node (lf 843877) (lf 828743702276407316) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 14161436819) (lf 14965850175) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 129757338239046) (lf 16711622809) (lf 16711622809)) (node (lf 16040943787) (lf 8707773020082839044132) (lf 16040943787) (lf 16040943787)) (lf 3408225)) (node (node (lf 778273) (lf 945860934504169484) (lf 778273) (lf 778273)) (node (lf 16175079569) (lf 90164517175304) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681428) (lf 945853783786160178) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 13087653934)) (node (node (lf 8486322024707295297670) (lf 1004418176631062564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2040033) (lf 8117306059743079727116) (lf 2040033) (lf 2040033)) (lf 2105583) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 8265069182209072152622) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 101161445654584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925315) (lf 9002956945263654748180) (lf 1925315) (lf 1925315)) (lf 3326257)) (node (node (lf 3691192343) (lf 105015708942344) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 990907373118521426) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 828753597881057318) (lf 7584211047) (lf 7584211047)) (lf 3211631)) (node (node (lf 1564823) (lf 1004392886789505044) (lf 1564823) (lf 1564823)) (node (lf 8929206034056162730178) (lf 120952453464072) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 8117477220718175928376) (lf 16712130803) (lf 16712130803)) (lf 16107724912)) (node (node (lf 57728185999397) (lf 860288695038050342) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029675210) (lf 7453313345080875483148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034801) (lf 11677319196))))))
set_option maxRecDepth 524288 in
private def p22590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x936178824c8e433944445471b84ca38b2385c4d31c5d1bde17c86f68dcf00dc6fd41b5833a06d236dc2ff1c391b5e01c8e168d3f123c70141af833a06ba10fc1a1043d08860d0822086370bec18d430785f20c1a186c2f906190ace17782b2838b067c0e241c1833e07020e1c19f0385093e178824e836306740d841b7833a06da13bc1a304ed0dc617e837086130be4184430b85f20c2a1b6c2fd06d90dd617e837486df0bf41b743ef887a0fba1a1c4410685193e34f864e8d371a7c34d468f8d3e1a3a318c69f0c6105a637381688c8f1b9c32346c38dce1b0a34ec6e70dad18be373862e801b1a74006467f8d3a19fa32fc69d0cbd189e34e86268d0f1a7434346178db6185a384c70b0e111b0638586c08d9f1c8436747158e5e1cb235cc72f0d711a5639786948ddf1ce4377461b8e72186a366c7390d991afe39c86be8d271ce434946898e721a22380c7010e291a4638086908d6f1c6c35b46798e3619e2314c71b0c51141e39485068cef1ca433b46eb8e4e1baa306c7270c191b1639386c48bb31d042ec46ff8e761762379c73f0bb11bc639e85d88ddf1cdc2ec45078dfe141a235c6ef08d51bb6376846a8dd71bac23546538de611aa328c6f108d505a632881688c9f194c0b4464b8c9e05a230dc64b02d1003630d800c8c2f185c00646118c220032306c60d00190b9e17682e685d30bb417443ed887a0fb21ddc43f07750ef621f83bc868b11041a2437385fa0dca73bc43b08a1113621d844c889f10ec2274e4f8602393a73ac19308a5389617f8e249c5315447144e1985fe386270fc2ff1c3d385617c8e149be30bd46f8425785ea095a12ec2f504b90d2e224834a87ff11141ff432585fe0c9218fc2ff063d0c7617f831c857f0bcc15f42c385e60b0a162c2f305890dfe180837e83bb069c0ee41d9834e07620efc1a703bd0e1e180838687030c041c041d7834e075a1e1c44707850af617982bc85830bcc160427f835609fa114c1a904510c8617f832086470bfc191438586020e12203c445080d100e2228402880311142004405888a1012725c3011c9537fe1798dfe9ce7048c738c6e10c771c8431d425983ae077425782588c9b19340b44e6f80720c12736c68d0da71b9c369468b8e421a2a735c50f0a5d39a62b08e67860a1a9c38b4e6581922c3a731c6350e2d398605680ab00490c1617b830487070c041c14e5f827205426d1c3951b4539760a080a30309396e300841d1ca639660c686e902a2192634f864888ab10ec22a4e578a1614242424e558dc21c7e390871e9ca710ec0c6841d08a1394672887c9059a20ba728c2cf05961f5a611c329066e308a6e5c6810d4136b66428dad0726372a587c2f7007203ac71b8304870715441c1488b91161f8a4d9c9b3161e0e4c561438381be0e0a338c69d0ce1222e42782c9111505ce0b981810269393e06a83849c9b111c22183e49c971114223837e9c9312c425785f484eb068c13a4e4784c621ea722c30101aa0e0a61bce45186e0e2c61c4e4587320e4c6704e4386020e0a71fc4a90096130c03086b58df2189636d86248ce71ad4339424d8132093212dc2f504b530a624684c28a27095c288c5130a221212111c1a100d2088a610cc211c7e30341948c289c7f308471f83271821390624683049c7f0cb4610cc21183a0ccc6044e3d8bf6171271dc32f065636aa353c6db0d4d18d636d86349c730b3c2b04e378d5218de34e863697672ecc5dd8391174138d61998335168138ce23b84790b75114e21d860308a538c633586549c5f01c411046818e4e1a02716c2610f4938ae7158499092a36ca715cccf09223342714c0df070d0ac617782b09c4f18843514e2580f20c7a711c7390ce5053e21d8453029e388636f86438e5e190a0edc1a703b5387e03c83209c3b1384190831d003e16dc2424e1b8a0609842934e1980f20c8a372c6e70dc9385e1ce80c901d906d624781b49c2b12b4027830c9c27079c708c1b31c1f017c706c6570c431ca43104e0b809604640304e09833a19540da46398d9a1ce431c4e07840206ca702c60f0d41380e0fd81b29c0317041cd85628dfb1c6c37e46158c2a1c542b14dff8b1a04541604dfd872a032c0764dfb893206da6fcc18d02d2114432587390db937de0768df58cb618ce38086329be704042bb81270b3e18fe31f86e70e4537c6287825a8e270bbc07f85790566167c34487390e39186617f84e300fe0c82309c48b0c42189430986190e261be42b08467098537be06880cf030937ae34087270e2119866f586608e070bd412c4669889214541a5461d8c3a19a2358c6db0d611ad639c87028d571c9c35a460f8c1e1aaa6f6c6ab1bd71c9c37a46bd8e161af2335c7270cd537a61968d389a2713342658d128d9318543644005800a000437bc4a906151ab630986f68d07184c35646638cc61ca4341425585ea0952336c6630e5219b26f3c7270cc1379625584c29bc702f46f0c6e30c5b1c2c316410f821e044c01241098222043401241078212041c0124ddf8d261ce43954ddd980202d45c94ddb9bb635cc1958d7e9bb70cbc19a8d6e9bb337646c183371add3766198832b1aed375e1cb838b1b0d06ce0ce81b29bab1dfc3a282630ebd374e028805303092f0e6e98dd5005200b45e14dd59ba62d140198b2e9ba700ac01880371661) (ReplayFast.packedGroup 6 0x183c37586250d5a1bdc186853f0a7a14e403084c10986140478e85ff0da61bca71cc02d0369386625482f90c1e1bac37b84d3099a0d041908af29beb3aec2604a13899a1baa508c47904fd283e1a084c70626387c4884a0d891e3af40da4a0b888202840b44a09819237d2500c53f0dd527fe30b865c93fb00dc08f8df493f70bcc17a831d063e11dc00c81de93f3136470c49b58032024a4c0cea1036d24f6254830691e70fc470c48db88ae0f923c5c9810f16284c14b88f28f17236c506878b136a283c2478981006e06dc32d87010cba18d450589fd0e5e0e6c50889f901d9236e50089fb1426282449e84090f1626d4507848f130200dc0db865d0c6a282c7a6839d11b603aa4fdc93d141e1e2c4da85f30bc60a5c4ff81ff0476284429789fb041e147c4264a098f1626d4507848f130200dc0db865d0d4e0e247a3493d940224f43c58e39047a3d34507878b136a27ec0fd848f130200dc0db86590cf21974353832b14121364045826d0a3213e424e8a131e9f0e741824f4d941e1e2c4da89fb03f6123c4c08037036e197431a8a0b01da1fcc1ce820f052e284a71cc231066e28424c0c981052a38e22aec65b0e02157271cc2a31c713d1617982f510d20b343e84e398f1626d450789ff03fe178c2f78a130b5a165c107884e91e7283c3c589b511e60804071817f02e227fc10981351c7127e60a6823b1279236e041818911b60bac17982f5111e21cc442813901fe054c117864113f227ec121861a93fb14dc7a289fc9417032c0648a0b01be27f27a5c5f90e25037e17980df0aa209fa7a4c4d909f13d1e1828a009e8b0bcc298853504fe037c50546fd81063a3a279c6fd09e5398e15085ac9c73047c3e4478b846a06e40bf818302e224f414f898113f60a4c4ff88f3018604d405a811f04061e2a165c53701920b2c13a86850d0218d43888e3901d50b2e16482cb01d6398c2b04f4388ae10da314c6290cb13d0627182289beb03ac6fa81b49e7f12a4025830c9e7b00dc79dc0eb1bea06ca79cc4a918513cde0db85611e6b1c0432d4e6d9cda0ef277ac5031de93cce17685b50ddd3cc60d481a704ad153e302852e8a97153c2a54f2f8b6a171a76ec0251cc23b72796c08b0316054a795c1b910753b060508ec09dd317742f5852e9bf717f40c68ee91bf53bbe0c9809b1dde1152794c02d03fa1264793c0611c1a06ca792c191024618ec37084549dd717f47754f23827216d41734f218afa04141594f1f8846054a78ec1010aee0eea78dc1891e3310ac39a4f179aae2ef40fc8cec9e2b07f46524e2d9c5a1722789cca71aae08045c14f119e223c4c65f81f91a593c4e103820119313c465bd8b9503f62d72787c1910d1d3c2e37086e30e3e1c24785859e9e1b107c27885b51c753c2e2eb85208d1f1154783868f0dd13c26084802504f20b0277fc2cd1dfd1cf609c818d1bf616d439e4f07859a03fc2bc82b29cfb12f473e4f05822a0f0a781c5b31c753c062bb859a9dff03fc77e4dbf98421ca46cd83371b7d036606e80d90309206e20f84210816206a3e1c41f08421f0a40bc41f0842106440b4efd8c023ab60c88eac8e8310ac27885fb031a37ec3a08e3a9d9b062c2fd808b1d993bee05681d304b53be60c98de10175382621d81011c121152201c5e708053bde0c68dfa9deb098c2924ef38b6a04e41738ef19dc20542777c3431ddb1b043714eeb9cee3ba671685c48bb31a3c2ec4e3b8bfa38ea773ce6104b53b9618082ff08013b8e32481529dc3191c34c4735827216d439a81528e831b8c2e987409dbf19242e24edd844a1c0a76dc2ed0d26186c17380fb04de0b0276cc6ad0dd939e60578e789daf185c3374ed59c5a39da769c64302a53b4636786e08c5718ac1a14ecf813602e2750cea106093b362788eb28d9b1b3436e84549d9706fc10a4ec98a8a3912763cbf117da0c9c5f74ec5865634f2761c5850be93b0628283428a97152c2fa4ebf83663aec6144ebd89863aee35686569d7303fc1594eb79d6e0cd41978d349d6f34e41958d489d6b183432a81b69d670264281870e8c5718ac05c4eb183163a5c6fd4eaf827216d41744ead88aa39c40934eab837e0842754c1391d4f054c752c6430dbe113a751c1b31d43197c3544de19bc2115274fc17d02693a7608482c29d3713dc2424e998122023c0124377880e10141bb84369d2f04e4211818d0dbe190c04581529d2b06540614e9382160b022bdc6810dd609d42bd84ff0ddd3a4601e80928e6b171c324c6490e693a3e10c823c9cff191c34645cf9cfe1492294c0e902a1148e29485cf0a453a3637284549d17029c3814e89814e39ea743c13902a53a160a98e839c4239da740c60d0d4139fe38684549cfb1404293470d8dca1c32315c6bf0c5539ee28787029cf314543814e5d96fa2e141ce8b469c831b243524e3b9cee38be2e38e2d8e2a1b7a70ec1f51949385e35386509c271bbc36e4e098c361b726f1cde31ce9380e0b486f28e1f02e429286318c621c3a700c4971cd111ae380846a9bf717f46fcc4231ced222e34c85fd08461b9473b47418e12149239fc50f04ad1cf6174869b0dd11cee24b8e088e7310ec6fc4259834e0962289c2f50a25053e0c6814e8e6f00b470944518c021142397c4911c011c4e16687128e5b111472e4729866238ea393c02f1c81)) (q (ReplayFast.packedGroup 6 0xa8c4f9839713aa2c1e14a89c293ab165c4554005939e279c37a86f90c1e1a9c568897b160e278415189f3072e0c1401a8005064e24dc1a089d51e8f136470f4b0793ce1be43538ad112f61bd45838e4f93e62bce24e8af2960f273c25482f7160e1c9c4764b078c1e0bdc1c889db01be26fc0d185370dd6273c17982f5160e077c23c8e451c9e0ed41f8830706262752583c4c7008a0064185834106260c844ea4af385e60bd414e857108f22b6e10b81d895a300e41828393073a276c4f98545144712742b84a11939e288c0f08a1111d92aa61798b0f018a032413f89be94470e2439d8a01137e046407a8e6512f52846254804b07120bdc39386a10c1e0c2c1a086a30d5a1aa4313802f00be1304059851907aa0d82500c2f30e420b844e1456d939e279c17982f50b220f8c50882dd11da075c0ec873b005e003c00c801b08ee11e44df8a01071215b418289f30d4a14dc380856094030bd411489b70346012c25482f714461a84307830b061a0d041da83211c8627544ed84d31401288e17b8727144616a44f94a23873a03e44bd4a118b22273c4f385e30bde270c2d688ed005e082471f811f054625ea4fdc39d1cc9244601d89fb03651bb602580608a8f24ac2cb88fe8a7300dc08f81fd1e4d13ae05a805e874b0e9454e8ab313922ae42548905040200b47b181b2898b3aec25f43a5874a13ac29b8ad10a72273c56d8547040213122a3cadb06521bb448884cd1e9a288a29ccad10a7227b42a3892693f7195c3568f388a8f00ec254853703460bdc02582011ea23d1c30786eb060a0c2c1cb839106820c4c58a8b0715e60fc44fd453995a212a429b81a305ee0bcc17a854711da012c50881e103ae076400c8477045226dc26683290ca2275435885390641284625481a305ee0ca44ea8f4d136e133455486508a8f14dc17982f50a8e078410081d703b21bb400c8477099a08a447a44eb874a13ac4f38a750076037c39d8b0303c23d4a275c2f71422273c5338adb033a00ec06f873b1596078429a83910366195432e865b0d4e1c04393856311c613ac3754a119eb6037c39d81e1142227b4583803b1ea70e44562cea10365284639d81e101be12a417b82f305ea151c4ed8535072228440ef847708f209fc00e80d3045225ec4db80390342133470b830494230bdc17982f5008a006400d827f11da11f439382290d4226dc0d08e188e770bcc17a81d703b2006c50845478076067425482f703661cec32e86570d4e1ab41828f390982155c27486ea874b0bcc17a83a51eae3d6c562801b04fe11e42a381d9157e2b8449589f3165207840178f52958b3d6c5628f589ec7195c35684c11ec3147c51e4f5f8096047c0304ac585e60bd40ef847904fe034c0eb81e101be3d8456289cf15963d7c4c94f6193da2c1c4d58f5f807606d47aec3931d412b1617982f503be11e413f80d3003a128c23b81d703c2037c56289db12f60e4c01c83050d461ab4260851f13712b1617b819d007606d432a865d0cae18ac30786a70d5a0ca418284c1122213a41908ac50dd60d041b383069eb7298c53389bf14ee00ec47d82011ea53d6655f828b14c53d5e592828b14e90e961d28ab315a32b444914f5580ee08a2568cad70096279c01d8b1f05e60bd452a81f90366195432e860f0c4a017c05980b5065225a4576807915a2077c007809295a311dc2518e1f0a730d0418543a5874a14e44828927065224447a68ad1099a23d2568c32912221bb4298853f15a13b2635684c095a30bcc17a8ac503c2075c0ec801908ee245c19183f106662472562c03b05e60bd448b81b30cba1a9c1828333066e0e2448e8ec911c91bb6194803b05ee238c0d186ed0ca61a0c32f8a4303c206d2521c2f305ea075c0ec8045003211dc485891106420d0437b48e38952242a29cc8ed074b068c17982f50a72078410081d703b227244e789f313da011400c847708f2128c17b8229136e133419489d506420d0437b8683074a1bb229cc8e30a722a744e78adb098b13141948ac4898b00ec0d9865d0cae189435386ad060a0ccc56884c50a3e290a262c38902fe0bcc2f782f509821314251859103be0114030811908ae0f9421683f1078514e629c89c913da0ca44ea84a905f2068c7a689b7099a2aa43288531074b14fc4ed82f305ea0ccc19b89e1126e0e94764c3f100f20e14191801b08ee077a554cf4d136e133401784a900960be40d186b10c4a1a9c37b830d00c20c141a083b502320e2419989fb13c20fc422b89db07ca14fc2c886eb0dea3ce2315c02f066e0ca431545398952012c17c81a30bd217cc0c182eb02f200b476488dd157206d429c86550cba195c50e860f0c4a1ab47a6830d00be13041a58aa3076a02cc28c84cb0dd60d84298853f07aa115c554840506fd3d1e0168f469d9300b417c8ec91d461c9a764c02d1d923d4e19b8329036a18ae254804b0caa197432b860f0c4a1ab437b806100be13040c7809b0a3e146c3154ec9871200b4254804b1ea2183c18683b5036a197432b86250d5a018426181190b220f9422b8b1507320e2c4d58ec9160d3d46016865503693d3617a8f4189c601fc1144af98a3e1302471c2eb05ea2afc57088e313e62ca417b803b0a7228cc19b832912ea2be403c8f409e8f1aa432f81b48a7312a402581a3099a06cc32a865d0cae) (q (ReplayFast.packedGroup 6 0xd447246c1927e3d344ac4651895213022f4c2630fa10e962a28e4284e3389c182421b805e0c14713805e810f00ec56240058f1600140dc80870c2e0e9417982f503ae076439d8045003211dc10d890511fe23ec14c829b11d224ac01c82708437021c10d836b852629f210dc2f505e6076423b81d7003201140438617074a00bc10d827105260a8454d43138d621942138c29f034614dc14982f504522a0c50d898b073a08dc1828e190d41086e01782f705ea0bcc0ec847703ae006411484a308f2006c022873b010e0e942f4817914ce298450c8299053606844c48a7b073a0c14350860f06160c341a083b5064229ac26980710dd618341b58a6d1c860e1c1cf8404810f185c1d285e305e617bc17a82c7062606e40eb81d90e76011400c84770946021c53388fb005e082410d8e3f0232047c39086c11311086e163817f02e20bcc2cb8e5111c629ea043c2f504520b1c0bf817105e6068c368802f04121fc4043821b00c2187c31386fb1852165c728813510760a94139897515c228cc11c8e188437082401781a305ee0b1c2f182f30bde0bd408c811f059a1c846148823107616b437a8271054a183410d89828fe30b1c2f182f30bde1fc473187208fe30bcc416817f02e204d407a83e307c2038c3f88831107220d409c8e5a810f082401781a305ee23d4030861f10761fcc13880870c1923d6104802f03460bdc16385e305e617bc08c811f059a1c84614883b0b5a1bd413882a50c1a01a44c146d1846a239411b8337124d0c4e30b8a9d120a012c10486d1062628f437c8625046a253c01484ea8da3185c4828209153a012c25483a505e60bd40eb81d90e76006423b8a630452068c50e86d111ea130c71f86f5005600a44c6894f054a08e455f85371c3123d6163817f02e20bcc2cb8e51157e238e15281348da30b1c2f182f30bde046408f8721131a1b0615285ac86272a74254820b14fa07841d284c30b2e0c4a30bc617046e2c7a30bcab3066e08d44b443a5874a2acc24b82a11649151e31286ec874b1234245831385422afa002c005060f0c1c247848d13910c1e559849b13cd00163c583a5000a0c1c5598ad70076248c025831303661974312805f14aa248c05a823b12d10c4e49181f914a90c1e3c58005074a178c2f783070b220c4c2d6849d0a8e27542a382f305ea185c2518ada8a8f07fc10088fe86271e2c189859105e60bd416e81d90946151c30b82010b5224aa30bc03b1d7d151e17a878b05e60b740ec846d14210c4e2c885e305e617bc17a85550b5a0b740ec84a3062624141008ebd1c710c4e01d88f51d7d0c1e3c58005033a0e9430b8a0105ee00ec47a81b30caa197432b860f0c4a1a9c35683070e4e0e241ce83970722151c4718c290982155c37584fd1216012c376830b061a017c189809b1e3a0d0c36086d092170a544c948e385e60bd425184a903b2077c4c982db11b7003c00d80f88a8f00ec17982f50a8e128c25481df1506264c007804500363ca408c80f88a8f30a42cb8a83151e012c376830d02320ed446d4307800a23d4471803b0366195c356865d0d4e195430782f70aaa06740c181711216244418284c10aae151c1c4839d072e146437588e9123a3d4c1da83070682283c061845706c123d601d82f7033a0bcc17a81e10402075c0ec873b11c6006423b88fb045214dc47a81b70caa183c37584d31485280650081b10cba189454e8905005a012c02f8a3d016a08ec4a746178f1600141d2861707122aa4568c03b13012b2e32f81b695532afc24e8a1193aa2806100890493ab1e2c54e84a9033a139c17982f513aa195432e86570cd6189435684c3098214642ff84f908ee136426d81df15462874022870b120a140c016824d00bd27560d9802d1209185e3c5800513aa185c37d865f036600ec01b8abf054626324eac2f305ea078410081d9125611b423c85708c2f185c54e84a909821e2c1d28abf0a3219ce24e857108fa13e230bc78b000a0e9401d81b30cba1a9c182861715c219cc15189928ce712741c98acb0a8a15c230bc78b000a00ec1d281b30cba1a9c18286550c1e0bdc0ce82f305ea12a448884c10a3219cc1c989d5058e185c02289e103bd185e2ff830b061a14042bb8f010e461b4c36183bb02ce040c1a183150c2d275628c878b074a0bcc17a89e115b519ce3c583a5000a2444254803b0366197431286550c1e139c33989d511d12786236847709f1034e17980d304fd2756579892a8ce717fc02586ed00be0c2c1868119031e14041268f450c7f0404780856d8c7e048a126c2631dea19cc1264005874a27244f3856d142200144ea86b30c1e189c3508ad112f6393c4bd89cf13c228044768119005e1bb41048131138527864bd89cf03c23ce42cb8b0693ab0e944e4856d13ce284400289cf09520bd47a8897b00722b44354862713aa27841cc8aa903c2130447689b90096017c7abc26310e527561d289c90ada279c5088005139e12a417982f513aa27cc24e857108f211f40ec84f903c2146426049d59ea225ec4e4856d13ce28444e784a9073a27544e188ed00960c341da8aa905b6236a554c2f305ea0764500847902322aa27a8c3a5139215b44f38a11000a273c7a889e11eae270c57989f30b2e3ce410488ec9eaf273c4f384a911da012c18683b51ea704c446d4f519422) (ReplayFast.packedGroup 6 0x13c0e142e589b20c82171c4e306450abe1038ca8845308a411e42ad8952012c18542738952130a123c58d1e09087e019802d167108360e1826b0cf21992069c1e30365001e09e80d3041a001a10ec1e303d22952106c49b00760e244c040d3800e0e2409e806f000a298c4a7898d01a60aac15682af14fa087411d8ab904e600dc0378a630192253c1178a1d036e197431a80ed01d6062432c86790cb61c0432a8681099a2374002819f05d60bd429b82770ac61cbc17182e50b7e054c51e820d0eba19040f1857b04d1087624c827281a700141f780370192001410f80d2800f04f40378005043a298c4a7898d045e00dc0648a1d000e091c41680d28c8b126429b81b304ea1a0432a424787de0012069c0d30caa06cc231845f04ea198c0e040d39bce1a040694007827a253c0378a63000a0aac53e8247000e09ce14b8abe800f00141178a1d033e08ec3738ab9147a195426681e30cd6379c1108007038612b454e4247800a253c10fc22f1061087609e806f043e24c40378947043a24fc3608231065225ba10ec0c9093600ec17b8005033e0bd4123868712920a5c4ba85370c8a07a425581b30caa1a043758277043a21ca123c0c9093600ec1ce8975048e0a5c4a44247800a0aac0f281b30caa379c340827508ce071402488e4843f00140df85f30bc60bd4117867b043e262450c839d14f60a5c11d8a6114ee28d40f28a750a5e1c5a10fc67b0d3a087c4d4839d0d3a091c5928005037e0bcc17a829714aa0904549820f0556207a123c00503c6079452e8297146d087e00281e9095609cc12389a3043e262c379829713611bce24d803b05ee00140cf8537072206cc4cf86550dd6131c26988f31331087e00284ab03d2126c01d82ab036619546f38681038a002413a8537043d091e00284ab03d2126c01d839713620a5c4c582ab036619546f38247038109ce1ce821f800a07a424d803b036619546f3866b0cbe0bdc00284ab033e08ec3798719052e2ca452e84cd0482194c10f827303811c662f985e30a5e00140df82f5152e28dc38bc20f0482147c41446f3800a06fc17982c70556083c417469d845e00140df85f30bc60bcc4c1839d14660a5c11d8a1b145a28bc50b852f041e0aac0f2851f106d1a1e00282f305562212322c49b007600140cf86e70a6e032432a865d0cb61a0431a870104ea09dc36b80eb0ac6158415582af05c6062421585f902a6167c38f86448cf7126c568427f819a09fa338c49b007606da13fc53f06e5092650586f2848f09044c2420d800a0bac12382491c0504f603789c9041a270c4df827f052a0a5c4bd89f30a6e125c01c82f7126e2364002819f047608bc4f689b713721334120813d0e5e19c432984ad139d19c6064800505d618dc33886870a6603b4075821f04ea04e40c480ff0cf504f6266803901920bdc00282eb0e221c5c38c866b0d0218d42998221043e09d407680eb027a03fc0c483330cf7186c32081528a67067c036804d001909fe14a829712f60e744f9420d926e26fc00282ab058e06fc17982f5045e26dc4dc81eb0419084e237847d0ae108361078241103d034e0e0846704e901be037828701a60a2c4f940d380de0a1c49b80d3045e26da069c06f050e24dc069823b13d9034e03780df050e276c29a8213126e27241c8820d01a625ec179827f0026031400e87c50ac6158401c80050502270c04989b903d602cc120867b0c6603b429980ea8cf719ec34e4435886a0f5421947c580720e44733420d841a0a244bd420d81c611f447189b7000a06fc0bf817105ea0a044e189b903d609044768135041a047c3e247f19bce070a2d9c11f161d084e0378213092e0a1c4e4421380de0a2c14389f280df01bc24d84990fe101be06f800504260a242d9803b11ea257c498839300de25d414288e9129101be2d98289042623d449880df12be0e4c06588d5007614d448581b300de197432d86350e0203ac07685610a670624299490b800a078c4a048f581be001447a8b031216078c52a490b8726021a47dc013003a024a47ac8f50502262a47ac0df051600140f2899f007626c41c885350366196c32c87010cf2158c4c2800503ca0014117823b130626ac12084f104d11a76278826a8a67155406f826f05e60b34441888502720ecc20481530c821a4c1738f230a66158a037c06f036516ce1098ab287df078c51e406f8a6a0e5406582fd000a067c17586550cba196c36286350e020dc41b98dfd01d615842b18577020216cc20b813b031217e42cf8df30e46012434e81690c1a01bc1f748e983ca2b12471c2f51ea91c3e278870e90730e4454542138512084a25fc5970ac1084e25f803b000a07a40d680df1072267c471839113620a140da898b0cae1ab400284ab037e05fc0b882f3026a084c7288c2891c700ec00281e91d4206d241cc4bf007600140f481b50cba1a9c7a7803b000a07a40da80df1eba2c341428a8b122e012429c44bf800a07a425f81b5006e0a244c644bf897e24123f8c28b157d12fe32a8de7129e001425581e90092070c25f8ab90fe220c650e882d848228f23f8c2f509b63d5225fc00503d212ac32b86ad0fe23d8425f47f1835a00140df817f02e20bcc3f88abf05220a1410981351ca229f23f8c597050229f23c5c05f0d6a1302368c6d1005e00a44a746d1920a)))) (q (q (ReplayFast.packedGroup 6 0x16b410b859710ad158629a802d11aa0e540d98f3b0cb6046438085610b2239322cac90f005a123c70383890a7a2b3c17e890f0cba1a9c3938aa08b2700b424783ef0df6197c4854285894e14f4567828507262a82142c8d50a7a2b3c487802d0402123c4fe828514d228240d9811b0caa1a043628370850b243c10088d513fa0a14543453d8a7a1f14572453d888e11141808e2914d223d429e839d154114f648782011c72196c380802d11aa191432b86ad0caa1a0429b848f11be060421c85610ac628242ca85931e0e14f43458a470de2147426048f5903e24d2379c935088611141c486f3159e2a841c5842f15a90dc629f827506e23c842be8e6c91ab032c06488d5159e154453448e58402123c4fe80090a7123666fa81b291ab111c22280c501960e1c567468d888e111429a8537159e38a453446138d420c12253c2a3126906060c088d48753077416a82d707c9060625483a903020e24168c39d07262b9438b8ace83030ea422f8181095212ac1688ae50b520b1c2538467121e184c1428a688c2700e418286a10d8a1a04221844701922c3c13a811902360acc1f2868d07421b4c56783bd06e10b461d4803905a223d41498180896f00e418286a10d02032413a8f07161d0b4622f846705a10ea6254818108be119c493893511ea207c418803b159e2b941c882d19cd20c1425b8ea2830312a4543845f03021a1c48782d1159e235406583930b650b46168895f03010b462548a87121e08240c0868708be2b941d4892711ea00b40d9865b0e020b4446a8391159d0ea62548a8715ca165c2f085ed0b5a243c1048443088e038c015811f02e60f941c483a90012184c030469183fe06ca168c45f08ce12fa0c0c4a903022364168802b121d0b460c088d909522a1c53480c9121e0b441d4c45f071216cc46a42d183020b4447a81730bc217b47318e4c85a312a454381ff08be06cc32d8691030205cc46c8a690192243c4fe811f071239342c882d0830306042f682c1095612a4543845f0946038c4ac88f503fe0ea408c890f005a06cc32e8625140e0184022821703b90ea625480e312b223d4271895712fe0ea449b88d5088a11241948e2511c925fe071895911ea12a4543845f08ce178422184470bda2b942d6859707ca0e2446a803b1cd125ee1008e3892f30a5449a496d9bce187a1d8c935124e138c22283a9127627e41d889d9139a0c9c4f2495f852224d2418c5a912bd199631386b287531a6c1d486650b22123c46a8a4103f6130c37d865f036119961d48591126a138c34d84450cca27e441881fb03fe0ec4529844513f216a41938a88906300ec24781b30cae1ab426188e507620c9c418495f826225e21d4c3a912be25b449a4979875e39324b6caa10d362424016848f0366197431283af1c9a382c48443a992be1a6c24789350752138c222803b0cca06cc4fc865d0c4a1a9c1828389076225b41c58ad51c9a0464376892092db2c041938ae687530ea4379495f926a1a6c0fd81ff053a28ea49ac92709c61a6c49a897f12be26bc2478991007625b4354865f0d3e261a4b6c44513f22674182832707121a744d3495f89c624d4222844912be25b24b7c445089201e4192496d9c4a2672493c533124d257e194899092b3249c2218445085e0eb449349498326378a4a2c66512a524c60d084891425249e14f892709c611142248935135e269c712832d1339249e271829f047224d23e2c3a10e2d138e3e286c109c6249c19b8990924f138c4938443088a0eb421648e981660d82271c69b09c6123455e44e38d361f144d784e31616027c5188937088a112418e84c7157a00d449886a1060a0cd41c888e9163124c60d08930927f0904106493789522b7a498c2fd0dd614fc29a8a7905222cb239bc0490e6d249e19b83391561248e019869e91d30ec459647c591d21a743e248e98f8a0eb44744917895601240fa81c29217123c70348f58952274a474c99d0656264246cc4a9132d1f163e2833511b123962548ac891c7123410084c291bb026c77c48d9865e2a9a46ac4a9154123460fd8a409193207c58048378886112410d84c1016614641b047c58f8a2baa418c4a915a91f161958ab08a4b1c3429246d983fe06d21f4c3e904fd1b56720827e8d372adc3e28af1064e2c4c299c443088a10ca20bce550b3d0fb629b8637092e0bdc36b80c90ac615840c4813b0a7a09dc13a841707da03fc36a86d90d161a6c3278f070a663aba325c443088e10e4222844911a223240828f1d013a1b3c325482d8a6e158a414c2cf1be5207e1d186f28c2b185435243b1888611141d8842c89c7111c2228449063e0c7400e847d070d027e222844900fe138c192409d813a027c3064687888e111434347c5888a112471286c112da0cdc591475d8c0639d438685268e3309040e146658cca25b2379c447088a1bca38bc5451c951bce06a83808d0f0c0471446658cca1a1c4a68293127607ec4a24687840a2512332c6f3091a199435486a30cbe1ab43438719129a0a4c38b47198b2e25e41508717836624ea379c03b007224ec14f89348ccb1b0433289670d3a0e241d68305007224d2360c4450892136418e469d8886111421646879e72255a332c327066a25722e4c5fd0b91198e75b8ec68af72f14624832b188914f629e85b504ed0fbe1038af885d7) (q (ReplayFast.packedGroup 6 0x2f841958cde8de71bcc66f8ccf064e33a247ccb5703de2d9a47ac33317b5198625589170cc2130230fc61f00bd23c663583a919111ac62bc80ff1c0519b6300819108a9070e33681c28ccf199c3588e1491bf0ca45b148d7998a0ca466948d580562d7a468c5f91d2e37e242bcd75066e300a41bc4ab098120c60be80c2903f1ad402f47c5972e02d460247278a2a0d8238ec32919b91c2e2bc859e8de71bcc665832d198d1bce194833319b51bc6290859f0e3e1c1a376c0a704a91b9e37187090a411b363668cc706622f6a366c33706522f7234ec16b02ee030a348cdb31b8e0cac618468d805e012448b896d00bd192e1a38e1e8c6f00e41ce85371c0118ce0808eac8c5714dc06482768c47032410545ed9e623b722d9c1911c1116561318eb2897f122c25f43ef89120fba2c9c4930c5510362068f02849b140c1264561891a244229ec18d1e3d14ee01981b28a6300dc0d944e3891a39ba228c43b08a1087e01d821e89970bdc39344a783421c2a21cc19d0dcd10c678881f7040a2d9a208c069099a08821f6c3f106450fae246803b0d210ac62bc82b080ef01dc039870287d3180c2788e2d1ded004e00e80130182024a1dbcf110763080c1048f1487530e5c1ce8c8086e30b5c16e81d886cb032419243459b2e36642e08d92843b087400240a9889202a40c2431986ca104463e4315813614041a2430d80fa0fdc19142d18a021d720a9c18d02a5082e29b8274829718040c886cd1e39047608e830d157a0ec408e82d1139a123c3e28aad0416052c065831512a60c64192c0371bee06ca18cc443088a053455883ab08610c5608e82d1139a1f14556830d157a00dc065819d12120c5432a890a862b051c025844513f22a9c17c860f055a0c54306430d823a0b444e681811212164c52042d1924e052c105811d0f8a051c55680cb121200ac14d8a81023e3d7c311863301d5082e150811d11a2273208ec4a705420474168820b091a052c01c80cb060a1aa431b865f03660c3208ec2a1023a07fc168820b091a24ec27180310296032c18286a90c6e0c360768443088a10cc186411d852e0472186c93b029a279208ec30d023a07ec51d411d8416123408e803b06322534271814b060a1aa432f892314750c6608e803b091a20c449a814b15890476105811d12760a6c4a6411d823a0c3615089c6823b051c0c0848d09c600c40a583050d461ab426184c10bfe1aa431386a10d8a183c16880cb0aaa10e414d88d711e2012c15686ed061a086c280811b023a0edc780809b0e3a1c9432786ef07d614ec1b942d1841612343e2896309c600c40a583050d52197c1688a8d06320a6c4ef43199246293a168c4e3006212340a583050d52197c18c81ff05a10c6601881b305a30a844ef420b828e082c168803902961f1418c891b091a0c1435186ad0302012c103883686331f1452742d1891a249c49a83b1103e20c458589df151a00ec0ff81b30c56246a105c4a70542082c2468445029600e418286a10d521b1432f82d113f214cc18c81b313b227941f4828b13810c6618c89bd040a0a5c4e3431983f607fc14b8a3a85a327c40d981fb14b5082e14b820b05a2082410288f885a328ec10389028417051c24681810416249c0a58039060a1aa435186270d5a130428f8a3b1ebe23e2105c147091a060410582d1126a00e418286a90d46197c35684c10a3e06cc4de42d1891a021c1d782d1091a060418286a90d46189c35684c30b22393408c86ed11e1082e0a3814b126a082c168c02f007623c2105c38b0712123417c818104160b4430783190dd606740d1829113810c660c083670a7e0c34025829111f90b4622184450caa06cc21789e48417123426384cb12de27640d9862b122905ce0ce86e71c621c2a0a5c38904161c5c0a5814702e60dc4556417387121c5c01b848f0886111c1c9891b02e6080470385a90cba0f943128e0a8417052c01b8389028e0604223844508920b445618395155a0e0472580c5003a14c423e8325154e082c48442d1829600dc1c480e3028e0604223844508920e744d983811c96031400e853108fa0c9457e892f0417123c0ce82f90096381c32a860f0c1a1bac18c82ac82970fb4168814b139a0e744fb414b8712038c2218447088a052c1d4839d1366082c50a43a98712110c2238445140a2ab4105c20b0702392c00d84790751052e1c480e302950b461f68389028e1c5c55689df091a00e414d8173951a038c48d817305a10fb61c4839306e30e3c34e8ab085a33934104811f0b2238fa142c6b10cb90a0e0158f5e8297178422184470bda05cc2d683e4828f051c2468aa0828f2a8417b82d10712243c39386a50e021aa4350828513a6249c46a802b0a7a051c56a839f159e052c5348b0f121e0a144e98927023e0a0c543414b85ee1c9c35086c50d0216cc587811b06e1051e57286370d022a8417b838911aa038c46f84470872111420483b306020d8c714868d14d2068c36b8e69161e158c13a814702960fb4211864a8a7b2a841688389121e0a144e989270a7a047c14d8a868a7b235458742d1850a274c493853d05a22a8229ecaa105ee243c39386a30d5a060422184470a7a0f942c88c29040e291a29ec28513a6249c071829302e50a1648785e10bda06b424782010a7a2b3c1428ae50b2a15843798979150e) (ReplayFast.packedGroup 6 0x13ec2f588a31132204443e809b139e0bb409c85b30dba22d4711861b01f603fc44683c305a637fc08a8551037e13dc26f40fd839a1ecc12181110a1a0734378878d0c0214640f087b90f261e9413687ad0f52054421182f10cea028409c85b50dba1ce43408eeb0d261a2407e820b1e45090e45d8243101e230c77b8e97112d090e0e687b6822307342f4856905620b4c0888a1b1462090c44a4529885214a2121c1cd140e063c2fc887913b6090a0e7c42b0add05462fc8df882230b4c0c781cd140e13ec2ff8263143628c443781511eae10a4074811082a3073450385ff031e0b4c131886f09f6073c215811182723bcc0a8826f0c8237fc0888874839f21bc0e68dd51302038c0e789db8d3210ac323856f82723cb22b4c1cd0bd20ac43dc81cd0f6a07343c981cd05a61ea45238a07142204e43d2856904861a643238a5b02a1090e09c85b505da13ec2f58f231d5e09bc1218dff058221d407d843f0aee380a2b4c1cd1302281c0dc8a110f52375407180e90f5e073c349872b0ad208f42738a5b1e5d15a60e68a07142208644ed41cf8bd60b4c4e381b91e463abc1378219057e0a9c11e81cf0ade15a426a8484942f13c479742b18562073450385e9142a285c50d8a31112a21e409c86890c82286250bc18f0bfe28c450d808b142d1a2634486931e0e090475749db89e21e4c3d48a5b1327264c75742b1839a13ec15889b50bd2281c50a82cd13b50ac63dc85e9140e285416681e10f6a3bfc1588792942b28543d34a678372084243fc09b013221fa4e9c9d3046a0842530c42b117923362158415084e233252dc42b0f25293e7ab88a8948f06243c94a4389aa13e251dc37b06fa0f922e1c7150b8528ce3008eab1e1d26060e68980882f180420b4a15942a2222518c80d145f098c3ff4a1784c6285c78c886e94372304131887c93b70f544ed4a1988563cb250bc263141d05661208158942b098c43449db8f4e1ee43d789db0f2528462ff87b4941f13c443e487590ea1ec24dac9b50f6521d643a8263116126d64da88b8940f1edc72388be8bd31f842f4878c936b098c43b4981940e25be00789b490af17e445e47d7864e0cd460f420d809e0832389c49d09f11a3e42b8d8e89bf3a3c12741cd839a14ac26f45b181aa03e226fc1cd09aa0d4428b84af046e0842159c32b18d907361ae89fd0372281c1088217014a014c0e681bf05660d6c4b742b3858e177c2f985f10bce39240df85f30be213ec1a8835b0a2e137c11e80830182061409b8a0f0bfe16c428f868f0fbe1f5c3e182b30f811a3e34788bd10163c6c449468f8de21a3c446853d100116c638987df0de216c2389c5ff0e2628444c08886941f22ec37888bb101e180c4618a0f112d284e30088b8942313c44464a0f827214f2505c4a907dd28260168e108e1700b470781ae8b631f8c2d887d68de306340c887c08b6317fc2bc870b0de21c8c74684f11179044621f85b080ab0294088805493e711b44f94a078372084410b82d313a528163ef8189101528060d481a5047927f616d89f78372085a4f9c46f0a2d274e2f985e70be2177c4e949f189ba0c824f6c07500e606124e9ce4903bd0ace2bc82b2820f041c4e980249217063448549df859a276a4c9cddf1e5d103e20e89928277103c09d87388a7b108c741853c8b9b18042e649db8bf2062407489d58ab615b2459c633116526665b4820719d90ace0c682b28b9b17340b080e91cb5105e4cc8577082d274e0778134939f064c22a49b388f211f428b456d81fe15e42b6483182da20c2342c601136518ee07f85cc8b6315dc79942b1832210ec2bc80ff05de17fc2118e770dc21b7431d868b1e661bbc09182b11e0e16c4072802b04ee012402f86250d09271e0d381ab057d167672a859c93873ccc2da872b0b89270614f8216937f00b4707897a82431074074844f1ce204824dec03d01f126de01786668aa306ac1808551090926ce7658f0e8b9b06440748e731ca516860d481a70dd916762d085cd0b3910c621882031e2126ae2fe89aa9363156c2e249af831a1e4a4d5c41f089919263248150934707ec0f18b74933f107c0c885c8933b081c0f681f9192504a607481288b373b64328456d8ada166a4ccc60108a9265e00e801b0161264e739844e9323101c1cf8436931b07e461d498b895637d433845c99daa1722082c10507752626074855b0c7d049e07f863b0e3e049c103870a930f396473b483381fe040441948638c02218a333c04b1e7e199402f41598cce05622ecc2ef0afa176479049838aee1bc24c0c191126d053e0b0814e92ff33340fc8ba28c23017c310861092f310141ff813f1c8525be44488bf0fc222e44b6c6011e1d258e301845492bf180c226495988423a12378c5ff0de10ace73b86e10dbe1a2c32182b302c2054a235c46b0ac5044e08981de92af012c02f490f921e19424a6c04b103f207c328493b8af20b342cf49378c061b9c22a493581b60612497cdd9180a2fec1948bfe92372ef45d68331167d2446016897b0096383a487c6f51bce056208ac11505851fc601d81b289e71fc432a42eb89e619620acc4ad05d5055e6e18c2d065636ba0aac6770cae06ca094c15502b2055a092c12902b60492485c4231dee38840ab4903859e1f820f7c903172a07bc5b74903840e07b467f48fd999e))) (q (ReplayFast.packedGroup 6 0x1a1e24d848f1ae919be2468a8688ff120423a84f888e711fc23984f884bb06a412e45c985ea182428785f489e70bcc086893509d7160c16044c384f20af21b5ce570a5d067e22b8110813f0dac0378a63129e28f4261809f033e2ae400285f30bc60bcc17a8ab30a5e147c43682ab14fa08d414a800686d7130c0cf8a3d000a020c11e84eb03d60daa275c4c3143a067c55c8a3d013e104433786250106001448286d1009213aa261c22f129e0bd47a08aa3033e0cc455c419f947a00141188a1d013e241402481ed047608dc4a786d10386272204fc00504822872033c4ab055607cc26186f51bce1a040e2800904e9013e0cf8ab10d0e279449380390d36060424682f7060a1a840278ad1163a17240338aeb013e1b0451589311631019e34389e506560ca44b382391631013e55884450892013c033831f15d60cac194807112ce2c641198a2a833f1a1c4f2892715620e2446483930e2e2c72027cab10d0e2794493803909e60bdc0cf860d009e2b524d3c1a100d2183238bc7171601248605a881e8d0f2ac44d385191242126c34d8687030237d44bd49a7924229cc24d803b088611241b080b314a607e470848c9873a0e4446489a694e7012c56a44f38196032427946878d3607ec52945c98a6e14d4279ca730d0e2c02230c5fd0b910e56065839508bf14d41b941c380d213cc230845f03860882279c1b309e61954232866b04413206247820112f63aec13944f389e606ca63ec4231bf531b61458dfe8b7305042dc45c59dc6171262dc4291dbe14a2269c2ff093a134a2dcc13f004916de2db85b9090931260178c21892e3082618c015004603e2462c44108760f1c4624a65851229921f7c3ef147d30b626b84d907fd134e26c84848637110421e807109a60c6a614c441087e10ec1ea88c698430e441828e41178b10f421f853506d924f6220843f12792eb67208b89887a10fc065836e96f7183c79f4b7780960c225b9c65f12f52d9e29f827481a7126c0694b578052017a5a6c02d012602cc7084b3f92c63b441de4b3385e6160c2fa482989ea3a6a171c18f00b620a203fc07f05c52cb66e981de965304e47578ee11e592c8e24c8f36962704e47788eae961f320c636832718f12c2e30c8639064115262a685490be916162c285f50a9a0f0a583c38d19912c0e1c88ce095f30e5c1ce8c3895e737b4328492385ca186431cc0ab0e05150e49181fb0cb219e4134415582aa09a22a0c5430a8217d2091c0e9024618e41dd457f8b0215fc2424af185ba27da4e7c603139d01962ff89cf0dc21b8c38f87090b32175c293406380ca00040314ae795ca2132527ca4f0f5d2b9641182630f3109760d3825c8217042c09a4ae18ab636ea4afc95f1a7235541ce8c4c95bf0e6469b4adb9a72353c1c98c4c95af179c2ed852e95a3047434d481f8096147c2448207103d2b3e06580c91abd2b2630185fd11812b161ce867a9587098c7664a79893629e239cc4e70e71215e3008856948f063c5234a138bfe284a08ac58d0229192e26e864a953b2a74697401f8a2a0bfc00f89f0957f137418e401f803e14421fdc07d07f6050a4afc95f18a60e5c622495f87360e6469f45258c0614944af499d814e030a0f4c1e9133a08040f38d049433221c16487de9113222416487e08aa3180c2a848f991f2286255bc8231d82210a373c6030dce39da556cb7b1a5a07d46794aa980962822550cb3f03e62cca54ecbeb066e349254bca97177a07cc5bb4a97841207c46834a8d866e2df2207c18d01d2103a545cb830402329a4d1c9a316c92a261cb838b176907a65b98b6503d22eda4d1cb5f066a2cc24cecce703ea3242346c2410d1923e64ce89a311f12a1e24b8cee95073154631839118b52a060388e8094f700b402e8e0d036d29a624c8d5a83cb29ec0f28b6716ae07cc5ae41e594d207fc0f28b7494d329a45ca4a7b94f608240f881fd192529ee53d8c8f03ea32fa53dc20103ce33fa53cc493091a33b253bc48f092a126c6d744af895e076a535cd5b073a3142534c1e916dd0e8e1d185b08d1b07d43464a6194c20e741c98d8694c335e41ca8d7094b714d429b8b88946728cc5a58b4d07222d52519ca33073a0e4c5da4a33974e0e545cf4a1994662e0450c8b58946728cc70e8c8c946708040f38cf694632e040ff8b58943308040f48b6c942314d42b14a05831a3a9a4c1c4bd130527ce13087d093b70b141704981892a28224acc039073a3802314c629035d234601b8b4a90ff12540d94739892638aa394c18d1d511c367768ec08de303a431f456d859a15b2344c6f1140919d663e839118d1192678388868c37032432245cf92be15be38685228ad3180c2e745518a4a113a26fc5b5027219242e343478d721b7a106c4ad04190ac64f98a4284db0de421b40fb93fa03ea121c4dd068e0c7207ec19301f907361988f2e822330846df872906720cd46cf40fd8116256207dc11106b203ec3ef80fd01f622f4088850d10fe090c42b84fb0bd6063c449880b113a0bb409c85b508821ac444382d31db619045308f2c81f703f407d87e50f823ac43ec40fb8de2090c3008981022203f407d86f1039a06e427d826d05a6085a136c2f10c0210ec1368803100216d42bc8e13139d09b60a88a3304173a5c44141cd8ffe234443740fb887606e4286850b0a12) (q (ReplayFast.packedGroup 6 0x249c1cd821a830317c42f0852f0ef611242228481063a2a9c3bd8449088a120418e833512ba1a6c2468449088a0c7452481810a3208e44ec81fb0076130437d865f0d3d1dd6016869f122219543ba81468ef71dec193832d15791e165b986fa8ef70cbc4a282390d3606041938519148224244e681f9005a123c46c44818ece11dc23e84810e351dd66f389168ecf1d6c3b18af7064e2af23b1c333065a2a9a3adc445089238943ad8abd0672254a3adc333066a25ca1fac3f514e51d5614b8c6c820b15f408247438ad6159c242453d9e7e082429e415d8f0a05741a7834d0e861dd400f85fd0326107c73b86e30e121d543bd47598a060daa3abc3391a791d562fd84f11de91d3e0c980b882bb1d3c3a1801f0eaa098c0ae47558ec61d543a787750e863ac43c2475586b21dea189c30f08d903ae24c81ff097e3cd40d8400180020024075430b86260c2a1b9c0cb06e519263aa87df0c9222ea3aac421089d177e2f585df0b590dae20f8ab0802f005c1b5474b802e3b9a2dbc0170b6d16e600b85b88aff005c2bf4747802e3a7238dc0171051041e00b81068bdb005c2f6470f802e3c22288c0170a211b0e00b8e988c73005c72b4513802e144a084c0170211043e00b810e804b005c0124485802e121203fc61900fe2afc31c46b1806e19be29b8b2285ff06ac0d382d705fd05ee0bc817a833f06340cf45d9800a1c3a069c03b01a5172638d8ae4843b08744764529893619ba293c4430b91130e08684c28a2b005c11f801f1cc1120e17786b0824f0b240934475831a261a090c18902410fa62fe899e877306242944319840226fa18ac43f0bb1097620f83e882a306240a841a99ac624845fb41a5865a2e8200fc75b034e06a4376801e815f12f4293401f8eb602bc00f8361034e06a439f415d8116062c3b38501013605743c240af815e145412e402382720bb40c584410b6a17ec79787330e561b0c0b486ef07720c5200fc4750eb6069c0d48f310bce09540bb8483003e115c2418023034a069c20283d507c20f2c1c28c3111f208443ac87550eae1d1c3a580e90631049602d8124911706244458f22963f168c2d385f4963b01e4748493f809612b40f6893e95cf14ac29685409587126c2468ca48b0316042594a5b94b62e2c29f8bb494f306340c587b294c327945734401886e100250ecbef1a6a0cdc6a54a11915228743d7493194c21f823f8c49706091e2602588c88f031814735477f8c0a16b23bbc13918b51da62c182c28ecb0e446db475f9bb630023a9cd53126a35223a2cda9181e0cbc6ce46918d22308c6d08331182515b60c7856c8cd3110412445c3981a30941c88c2a8a7b37b41394473891a138c2548e168817272429743758d8a1c44508435f852608f2124c50504910d5e2e186de86ab349469483291a5d0c4628086e682f705ec2fa430189361fc217fc583057d073621f843d06e901ae0ce803300d63ad20e1c0330385067e2fe853c8043125c10d40178f121d4c010801708e6067c1af8744833f008400b876509ce10ac0c5808b0e6a17e43c04021802e11cc1a781cc802f005c0cf81cd00420d5c3bf41cd8eee06342fe842b06221d7c3b48e770dba1b7c35f86430e2a3b043b281cd1d0d067e00b8777031a17f421587451cee1b7c321840b0ec90086188875f15860d443a2401786021dfc010801705fe0d7c049819e86030c443af8ac30e8a0c041aa876886030c443af85030bf610ac220876512621cac1808f32862319a43b487530f121104188877f0a0217ec3b285b5085613c4498872b14f23ccc3bb830186021e02188c3110ea60d7c3bb8e8904321e2439e8764963318b43718e7685730ae40ee4b0181063a1a575c5eb04ad2b5602d8b348ee31804226476f832615a2171c5ff097a0b8a3b0c5b514f11d2628085688a8730ac5dd80b51aa90c46188877706b21d22188c74503260c4420487650f1217f473b86df0c861d4c205c08b1d0d0c0618085790aee1d84123876e86231d240108017012619a43b48519047e0bfc088866315aa1dc42058311183a36f42a1823719b52b5677287650ea605dc73d878904321cf23a4c66906c21d143a4877f0f1217ec27887450ea610ac04587350ec91d260c783e10e911e061ef87808207040c1b483ba95a3064c05d8ab98c5a1b8c4e74ab381162522334c51505fe02bc1a5446d815e19a21b5c46d08f20daa558c4f10aa123f636688fc95470b3c3f24a878bea0fe4541c549070929f658f833712d129e6211818d1c7529de655827f199129ce1fc83b294c7135426b85f494c31f24132878c89b7135426d8e8a94a710ac5944a3d94ee29e46678489199928ae42788bf04ca1eda50ec265108902ae17a80ab00fa061250bc87304c222a2500c87304be1eba4f2c71b10f2097c3da49c98a1e03ea043c49b010d1d76132875c80cf14dc0334921866e34746b083371aba2e1c191c02912410c7e27083f5064501fe03f8e79063d0d2603d8349063d151e2a3865c92cf183c15645958316022c2ca4911840224424a7c85104ca1ee248bc241122d1c3e5688540888f111c761415d8bf61c3a05ec47109f102de05b815d0179193e17780ff0c9d23b600288ed03da26e249ac3291bd124c62fd8a16920b0124464c48d043515be2b78e7490db29845414717819a2d9a368c47f1401) (ReplayFast.packedGroup 6 0x18dc6544d879b0e20326d0cdcb0c4516562ff8594998f0cc45f6470f8b061c3a481c84d120622fa50bc2650f65219e50b884490cb00cc01b8bc88b4f12a466343ff86f20ffa164c845110a0b243ee45a38b46169c3b38712907f37b479c47f98ff2219442e8761107d21063fd885f10ce1cf442044db89b613e26cbcefb0bd9361e3f982610ffd35366d8839b1b51336e3b08894824715dc0914cd98fe61d8441d40bd88fa02f2663c1fb14190ad615a854b1abd2fd669f8d4d06562fd2656cd9d0cf6337236accc719b232b424686d50609334e24781fb02a932ee5ee867b0e892f765ee8cbb19960cbc5ed4cbb864e0cac5ef4bdd97ba331c19a8cda97b332ec5ec832b196d27562fc89d48247062409146a580721a9236bc0390dad031e01880c68e973cc43a545138b42144a47fccd311fd245e17a89169aff180472945a18b420572346c1bf0d19008e04d802298b7062462d406b85f601aa334c2f10cd1275616689d49ac717fc78541238202048a4e3c5ff1cf919860fa86608e1f271c3874d5f89ee0d740ae871b0c7212ca430c817176a2182649c8171926109440e4815902e324c40a4d4f859e1eda6a4ca0110891ac669f8d1d19361ac4622419f90a621640cf87f4849322f445d85f90491350645e8425114d3416682884a9a5334a4428434786760d1c73b42498d121f7c45788771176224c44e880b117a15dc08082f104912a9e1c78aa71b4d34a65da884b10761ca43f94d078032076a682c7df059e22ea670c60111851d1e4e38746841b342c6b6820d19f1337e1948d7e81b7036c0c24cd3800a07c40f588f691ff001451b81ed11fd332652c8337128132f65c98d2b040e3622556cb8d066e2e5a0f7c1ef15592fbe5f787e49927109c21588ce99230cbc07642498b6a09225d7c5b70aa52d063f287d90bfa3cba502ca050fe52cee5d78b3b06522d025d7c33706562eba2c4cdad0b12368c33a4991932210ca646c0d90eb531f61038c7983f2339a636c41f08422042633c5fd1c5e26aa1abc5fd06ae39da618c26f1e450836120820c888f111c2f840178c0a005a216c05303b50fce1f9842c849304e41244c2b81e603bc0124c2585d606da611c5090a161d0c2ef468d800a1a32084c175010204225dac41f17693076151800697ef00741724bef90a20b244464bd3972636241008cbc979b109c3fb4bbf87623c425dac42b0fed10162028407073e390a5d5c399130d1e2e0fa878a970b0b3c4074b6785ae0bfc5994b35906229a2599c605002e3ba429785ad0a121d0a534c28705260b02524c0391865150624a8a6882ff161c74941718a82292209ac17102fe04d2136c26d0865041e05280a3020e251239cc49709361ce46784b2d80f20d2a083c0f3020d22de140829501c103c60788024912322dc7978890870f03641c349278032249a594c5491c85060e0b8818301852c8e02981d6963f030405f818495fb161c2f84af785ea095c3818051157d2b9e02881dc95cb0d3c30c892e957f1a340ee4abd9562332c1cd8cd095630e641ce8cea930f261c6e84aa7873219d22c4c675073a36b2223c4470b121212543c45d06ba066a541c55b0d2129ce3d987a70f6e25b43c64a6383221e32524c549076514f62cb853c8b3712a42cd4a418a9228c606c8e4285670acc63c4a2797922f4c1948bcc94430f6c21b49fb8c3204424f6c54901c127664ec8399073635e24eccd73073a36322c5c39718b9161e2c585870909273627085f0937f11f42c749b1974a267e4888d96930f0e741cd8daa924f007408b416f82de05f44938134929b178c2f9852e8f7b00bc246894c8f7715fc2d640678b2e122c03347ab8272067a3cac7950f561eec3b087bc857312c415c42bb837e00142a582bb0ece12122edc5e50bb616b24b9c0cb1c82117a4aece7906c11e1624787850ca1243e120890e8f170124255878a92a71a340ef45058a0a3bba1ffc5b707fd0ff624c853085fb0be417e8d4082f70ff40bd470d8e1a3bda4a2c16f1d3d249e07780f30a29245e0ca80a7030923b60d6877b03f207ec5df45c588521712029c05300a20612352c48b1e9d09d61ce80370fe21a9438086a10d02032429b88ed088a3d2c13a49158402021a141c209050524262458de491db126c73248d9873a021a416c4971cdd1b5e1ce86d71c6e1fc233ac675105a31fc1cb8c66905b0e2c1c68c6e8ceb19d464248298b6a31f23bdcca91ab208045c2404f809e2b9a3bac04f163d02ae02780aa8ecf013c5314763809e2a1a3adc04f150513ce02784f28b0b013c2c246c1809e27b22a4c04f0a91150602785408d3f013c596469b809e2cca2a5c04f0a95036602780d88d1b013c72445f5809e37ba2f8c04f0be90616027818487630b1c1d88431146117162fc89b08a6704e42da85c4828b097c3d840ed97562e7419a8b3a818f031c0a280ec823b195c3568650809f0474299804e897f14dc15586231bd612fa2f0c49713f512061558716889300cc5914445893220b2221c3db07ba0b820c0c6e30c5a1d3a0a3c1011e4904760a381810886112408e832f064e1d9c4a2836101662424520844504662882222c69b0eea08e44e641478d821d6a08ec181088611243b18aa715ee0cd44ae836101662454524811d0466289a08ec69b040e12343468775028e04744ec804b15fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e843528b4e849b364c4888ba081bb0fdc1d44051852e08dc14a805109ce3d0c126857b05b6084416e82d3033606fc3ce89b50bd20374503457b94220ea41fb87f9129e336442543f783f6081c4d1424d80a23d0c11b829509ce257c45487af0b720fdc42282db04220b74169819b037e22ac126879d0fa622044b6886a87ef257c40a851284eb09d46904051852e08dc028434b88aa1fcc40687a3101d01461ee819b07b60a54140879d00a226d453085e9140e084416981bf01bb25b450a405193c20f740cd83db17860e2427387d5037e001406e839f08660f9c02881e105a61a7c0ef82fd07ee01145fa857b061a0d2c21c80870caa342456789a68697179464d430d97ae021c5f64051837e00144f0819b0d12139c0ed805100a60c3409b834b09f61e3c405856910191e3e34487950b2a1e3c3d9808b15a91e56564856901fa1e5206ec0dd07651f5634488f904221fe42ca8aa7104503760cd81bf000a1f5416980dd0d3d1f560df80050336076c02980dd81ba198a1a5c34b06c109f6575827c8a2b14543814513994635441008b7e80f701ec172427d8a2609540be827d0a291e764ce895c8f1f1fb43f587d50fd217e4126878e8b2b1fdc3ce885d104e165442f437f86fe390c5fb8978904b140c2808824944f022c3d749d58a5212642478db0932f1cdc4888d02927f1a243ef88bb13aa221a487c8bd0ad223022f7c90f0bde24fa338cbdd043e19c40db848f0e89262e2a48e4493130f2c1a680bd1c86265c51847fd884e10943fe493f960e3342487cceb1606332a450cdcf1b520e446e4485395122e7c1c68ba6907b12f429148299b52309c1958dbc8f8b12f470d4315917a227444388b9062a22ba3d1c4bd1ac51dbe6d4867b19cd07a640a81e887f7140c3b740dd81ba0fea2f7c3970716339205bc08b016d179619580350daa3372223c5e50bd617bc223479b86560cdc6e144e189c2387a3cbc8a1059e1f6a3c5ce35174a0ce459c41fd83fa0824673419786ba1fd43cd885310b23ac441e415982b20f8c0cb45f58fe6022c3cc41978bea08540cb81588beb1e2c0f285f503de2dc411b8337152d1e463dc84230f251e2e11a8159042a07940cbc3e107ba065c422476381161ca22c0c6010b31065e3f98851109620ec427855b1051042e0cb810a82b30d640ac44058bf226221c3cd4d0f310b36166888485870efc3b142bf816a2e8213dce1f19bd05661ae815d02b2181413d84f709ea1eec1ae815d184616043a1427b82b205d61ae815d166505661ae815d02b20854390817509ea13dc2c382bf04f6357a0bac159042a1c8408a8ee9058605f46f8834f057e09ec0b6817507ca2b5c26182f31a0a1a241438289051631b45df8387089e101436e830f0d7e2ada330c337174108360398b2c82b3056428c81ef0f2e1e443d187c50cc22e341068bfa8cc312343308b6f171e243c5bc4661891a1e2c05a8be30cc22f9a3c5c02f091a1ef43c58cfa8f8b2e5467f8c031afa343c05a893e8f4705643cb8791045a1e8c6ba8b8d17f6301465b80b506311e8e3cb8159069e186411681ef0ebe2f640438389086d1e460f78519046e1e423cbc23b02b11e466928cf31a5a3264561898a86ab1e743c887a30ec21e5a0acc21503de0d7428c879906aa1a3c6008ae5153a1f140ac83b507ca0e241d68cc71ba62e341918d6c86ab0d7410a81ef069e08bc39f851906aa1416187850486ab0d545138d8f1aee34045cb8d1117d21982513ca27166e35d467c8d0b0912198259bcbe90652360467e8d0d0cc309043304a27971a27661948b9082b3289c19b8be317fa05645f3420d816a352c106458b93b231542c58c62955b2ab459b450590a2212c2fe879910461414421410982fa0422602cb8d009233e2415c761105530066df8c01066a0cdc6c54c01980a0ccc6004d6f875a10da66fcd831ade0ccc66f4d839aee362c1938d829ba71a3c6638bfa9adf35cc1968d6e9b97066c6e3c6c1012536fe6bb8d7306722fea6dbc1bd0941331e5f48abf060a1a8c35684c10956331c5f14d4f908a1f7416788aa9a9b353c3c64cf58a1e365a5b8ccf503d6080c5b84cf596fa07c467a4d4b9a4a2e340f68cf885d70bac0d94d1580362fc2663c3371a0132362fd84de98970c9c6a54bff96b22f9633d8b7c954305ec0c245f58bea2a8410481f117c92fce0438b5897e300640a1805291d30d04474405d805e01725f4c48d0926363a55fc02f00722d222facc03166e07d45f145658bea26f22afc56508c6157a010c04b004103c607b80f0954f140c2b448cf875610da1c3c433070e0eca253c4a717d20cbc68a45b98c0617ec467430d89b20c32203c5b9080d27ce0438c448ceb1f244f987e081b7162443340d781ae036a2c4c5890cea0e6c5534a279ada342c0ac8cf88ebf376c3af8db7064e2ffa159ca2705660cc419b8c64943b07ec043431d858a0c724e6cc450716312a0bdc17b19190c562fd850106291d5e4e68bed0eae34e24e6c9cd06660cd45f949cd9aa623c619b8bf089bb331c50e43a991e20ea46a642c589ba273213ec27d05891b6e4f886da87030fc41c0469b8d362afa6dbcddb17f536b65da8850875323c41d483991b9d2bf61798afc998f331c7628bf29b4f3d041af48658ce221940d746db8db617c2663c329198d368e33d8c33192e) (q (ReplayFast.packedGroup 6 0xb840ea871b0a9a0df429383e484db05c414b8295004609b411d823709ce0d641bcc27d0752257c1fb835484fb20546a48513108909b61ac843682e308ec11b82950086008c27b823102ba0f6c170817104fa39ec67a81d5056e05dc38d837b116d05c614b82950046057417082f304da0ecc1ea819b0b0e11e41bc856f02e1161e13682e1004614b4011815d0e36128c27b8639052e0a541d9838909ea146411d823715fa16ec1fc86630a5219c465d865707ee3b22136c15d004613dc27a82e10b0e0a5c14087ef08f20f5413647ef8812008c1a783c7004613dc1ac82e109ea139c2968c2902ba18e457e85af0fdb1fb43b1c8110f7222643b188bc8fdb1a2471d82488fd72fbc43083571095105621b8785197a1dfa209c41510362074209881886ab10dc1aa81970fd31ff44af8543029a0e7415f478599262052076c0ed0967198c5ee81fb10510ad61958db482e313dc27a858707aa14b429582b50966357c13681708eff1dfc69542b585e614b429582b484db10cc1368bae8eff2e4c6bd8d731b1237743de476587a6262a387c1fb040e2d122bfc4f709ea15fc3bf41ff8c06051a0fec1fd176e07fc5b240618c4a002403045a38b4619ca2f7c5ef0c7622846408d930eca36ea2eec1f30bb91056210841488f70b5c387401788f6005a185c2f906150aee1008784835706ac15d447385f211ca3eac4fd09fe1baa3e9c597114104961678124857f0afc60647a39bfe07723d0cdd71af1042608482c08f2b071c08a45dd8b2e24222cac2630f5111364b386a0888f177422343fb8b2a0d543fc83fb08991e3e2108ab28d4b156c515467d832626ba33bc5ef043e06bc32e862500c218ee4298bb289b7089426d405194c221146988beb10a2156c02845ed982e309c5ef8c81167914862ff8520882b10ac20a406b809601aa2f2c94f1181170e2e18d508b9f07242f645c396fe328c6408d4288b7116c305452993aa14a4668848b199916e62c483c187820efc55045a7993a021c69945859a76021c652457b89ce1024633884a8adf34540ed45698bf2120a2a8ca1b0f71105620a88d281db15440768c91064e2ce22a8c66303f22f7206ec09f010e04f2054c0dd0152326a157c8ed19de0abc5b5452595f230fa281c5d30aa1136e0e48024829b053462644a7840e07ec5b2448784ca15ba091c123089d1136410859510561fba0c0c1810899048e05a8122889f2e8433d8b6482472f7c6138a1d181901463fd808b0f41008e02883e1052e01441ad8231046e014401188f904220a54140812314c20f54422840d88ae257a091c25504ae05f42f583df13b5008e09189e1047601440118a6103b600641a68457061b0b94331402380a2048c14a823b046e008c1ea845712be211409985130cf60cd45eb4023824608c473c823b046e0144273829507960f54508845707520fdc3fe884d0f3220ec42887f31086211c28e802284cf081c0fd8b5e829b2d3c05a8bce824708ec11b805102460f5422b81e1052a257c1868a27100d048e09181bf000a01441ea8a4f08ae11744c482950b11048e0f08231047608dc02881c71cf20a5409183cb08ae11744af830d01563ada091c2311cf2071c0f0823b046e014416382dd052a0f2c1ea845708ba048c055c2e5124e02aa091cbc3047e048c46188ab07522f742128a0d0b4e119c6dd8d9312b231c2091c67117ba195432c866b0cf2048c33d84a7100e31946cd814d1811048e2c4836304ce048c212855b0a85048e3f288b5024620421a5cadb071e2b7a18ac02f00722d12028c23100a10ac61268da884eb2ecc05a85c28267326c69d820116f9044e0df800508f2044c2c240dd94122f92028c23b00a102a610d8b5880a308dc054805102663d0c14a82970d3a139c4f082b101ba0d4413a42b18d12202c45e8d410fbe229c44988b901d2323213ac4e70d120b1c5648817089e1b7c38a8b4104ea084416e82d307ca077c00c82e50562103471d88910b5e0dda158c8ad111a18ec40842758696144c1fb83a910cd037634480b3047e3a2c27d80dd03c20b7416983e5076a09d440588bd0fbe229c074893e84eb2f0c40b827504ce19dc32b81af134633543338ce684eb140c48740dd84ea212c6a088a701ba144a13acac9102e113c36f86e30e2a1c241a5851307ee0ea429088a8826702a4028829517861a24140818309ce0b1c1ed8351078e182c05e89e118520c541588249159231b422a86df0e2a2d04099821105a606fc2c785f10b5e319c446896d118504ce3448ac908aa1b7c38a8c6d069623e40df82750ba6319c460857b02650c561c486890166139c163823f09b61bb47458487037e13ec13a81e105a60c54133867d0cee18943538657060a06bc5af895719890c564878503112616d418a45038ad231b471d85b5112909d634482750a06212c45d88af130622e2281cac908aa1b7c38a8c6d16820d2c28188c11e5e2252281c455126e1e8c10388b286972144797883a84eb243c1a5880b109622ec4578893117210ac50984bd0aee137c4e18ca504ea34ea1a5cac90ad2336c1a540a980a208dc05441338a4a173c28181328af709843d1887a826721ec25e882281533a54051818302661a74418891713fa0b5459180a9026202cc47c829707ba0b944228f430ce22f741d487fd0cba27544cb86a71776) (ReplayFast.packedGroup 6 0x2aa031c437033e1ff41248063073a2d3a06dc43702660ac43fe819e80bb06541f089fd06ba008c1a8829305aa0f7421b837b045e04b458f80bf07c6116c14b813107a6017406d825912be07a21bdc9fb047904ce0a6813280c700bc03186270c421aa432b830503662af429242b18562332a17dcd391b52147c6d542a990521f5c3a240db8552036a0f4c1e910890aa60bc817705f50176294817902ee0f740ca811906ba02cc022801b05521624433805c86f32dfc6a8831919450d561c182a6867b10645e642fd8e7238aa17dc0d905510b86124849119ce28245db42b9977233a46dc89111b990ade41c8a9a80fb01f419041fd83fa2f4a154ca3113662ca2138c987190501765ff805d17fe29ec64d405d80ba00bc138427d8f360cc46ce4275889a132a134c4970c29099e24c8a0882e3129c0b84249977633ac4c08dd083ab15046538489194906be3618830834b21440cec4f1109905fe36180c281e703cc0c787b282ab34f40438ca68287354c4788d3881e703cc3ef41419d2e054209acc87066e2f42038c519071204d40f081b90a52050c1ee83db07aa04d41698a67037e013c56b8ee9129a27242f885f702820f1c14a8281069e06e429481e10a320e240ae817f010608bc47d896f022e372c0138071061e387c71284c708ee0f9c0ef823f033a06940d78155199906be0438ced0666339a0d2c38908120e7c19e8087060a30ec677897319c506760f08389033a334c6558cc519a2068c29b82f90b3506760f083050d5219fc134417f8712010c5e1835f0c3223f408882b30d22021c0d7839f086a2b3c084865507ce101c362804508be282405a8c0a82831a2435d86bd0d161b8c22a8649101501c629484a1071213940a08cad05f605fc6668d611746345c6358d95033a06bc0648071009627fa0bfc087065233b20a0c519071205043798087035e196c32b87010d5a19446cc8d5d068a11120a0c51907120e7c21a855307ce121425184c10dea1be437d86c50d4e197c18281b314ed04d61ed83dd0a320e2409a8141052614a40a1c58501de169c32886f90df61a9c32f84cb12f6326a0a0c38905260a0414a82e10ef604cc154867b194a2d6464b8c331b42132a09ac3d5026a013c1498389029a19ec0a080ab066626620a0c389009e0f741ed834f0526053433d82e111f20adc1548a870a520a54140894d073e10d41f381411b8e009c18286a10d02050c70f84c702fe32c438b8ce282ff081c5b08b5b14b62d140d184728287050c0a6c26712fd050e33d81430e3a3c5a0a1c2070daa0ca45b4414186be186447e81fb03f2246a09ac5f51a51048e5d281a51739044e199832918e904265d28b9d06622ce207acd3f010e32a2079c19314c503be5f98b7c81db0bf40438b59194a30cc64e8c9f1942325401784cb0096032c0d08a80816301cc058405180a234fa055cc7d089d01466228d1d0c36326a027c04f15e2014402782370046085a03fc11d03650146027823700a2085a03dc43b087e110446340518a5614b41408295009e08ec118823702ba084402181bf000a014473d8515039605dc0be89ed0e3501460278237042206fc002829705b60d640cd852b0a5a0d3c169829509ea13dc28c823b09ce0574028871b03be1a7c0898019003604dc0a183e506420ffc61484090fda29cc2e5807b0b6a1d8a03dc24901fa200a028c2110d12078434685af00a210dc3c282b9029a150c03d8d5112be169c5bf82bb194501ee15f839d024501462d783c718521fb46368248809f01441f1805101da08dc5df804f0462139c1f080ee80a301440768237177e013c11d823100fe16441ed83df108a3d0c0cd807a80ff013c07983d50ce5014602883df033603b411b8bbf009e0f6c4228591047608c47a1807b8f3a1ff453085c280a302ac17980ed046e2efc027823b01e6115c1a6845d07aa0f2c05e80f508de01441c38d4f0fd21ff472285430fa617ba028c0bd00a21d7c03f807b0642248c5188141080503d605e84f91e92135c331875f12f20dfc50883870fe6233413a40f3809e08c427380ee815703b411b8bbf009e08ec11884e70e4203bc22b834d08ba0f541e5805101561d7a077c3611cf229841fd404f81da03bc27b80f3054604d402783dd07c615c2079c359069e14ac29680ed046e2efc07782a30516155428c823b0462139c0ae88cf008605640df85d90e361a3425885af01e604240ea850481e71a2407983db0fd61052079cdad0e421dfa077c37906aa03cc11880ef0a56145429683e101ea10dc07684f509ee0574144817f023208ec11b8bbf02b209f40df81d7000a01143b2867686ab08dc07683790476139c1f08bbf07ba0d521bcc15d01da15fc1bc80ed046e2efc27a84f70a3208ec273815d0a5a14ac1ac8851176a1a246b7877f0e42341457e85af1c750de611b80ed177e0574076857f06b221445da86890a5614b411b82a70476139c0ac83550e76152c38d868d0b5e38cc71d83f51a0a15ec3af40ed80460a5c076417198f22eda076c171052a03b215cc7b91c761eca076c34f0a560f8427a823b046e139c1ee8f4306aa0de458580ec84db143c2574171804608ec118823709ce057414a8281052e010c0b8826d0a1e39ec73c851502ee05f403d80e105720f7c21b83550f0a12ca15cc23100461cfc73d80ad0572))) (q (ReplayFast.packedGroup 6 0x1cd44c98733134e011c0b44031806200ac01c8b3885ab193c392893a858721f4428825f0f7109a613487f080a7012c02942b3925e02ac08f82b2815f17fc05741c58c8a00240e242b794221a942f24179892a2b2c36540d181a20ca41988c0f019f034419482b7019e00f463582c302f236c2067c0d10652033c6d882c3856e09f622b88ce819f034419482b7019e31ac0bcc457086e09f40688329056e115c1cf8da502f20f9c21940f987123d0a067c0d10652027c15b80cf075a027c09580f880c300dc1fe8f3d00c2197215cc0cf13790ade0688329065a36a213ec0d1065233340688329066208d460740d181a2307c273827c84b3116421b40d19b3a0ccc6de845701a231dc11a8cdd119e2b146e240d195da00f415b8259019f034406788fa856f00f4576812a82f30e54365865f087105ae0bc816a8563112c344805d0cf905ee1618b2882d705ac0bd429986b6013a13ac423045b3bdc3b0873d0dbe139c10c8643160208f20fac2dd184506860c4818b0f1904c64608423101903ce26a8516818b064c6f080f2802723cc1f8847d06920e1400980d880c731bc0318c8b0666321422b8b5518e632240318c8b18de04c4629802f0a3e207c474818e80c732240318c3f009e02cc0fa8b5480c70a4c5aa8c5318c6080c637802f191208e41168bd5188202d40d0806906560cd463d8c8518e6012c333806311920ed4062836907120e0463f41f5922231ca098cb550146322c629813117aa32241918c72826304c411a8c3e82632d546448519026101fe01d848f03f601fa0c7c48d040e2bcc1564131857631ca054c201009600b405481b31412320415d818f0caa17fc31f8b7a80bf07d42558049005a06d432a8de7038a195c356865d0c4a123c471805f106e04c42ff856c848713641f883ed048600741c2875b08e214b47a442738c12102a135c9850726292a0d5cdff0356045210ec333189506760ce87a11b1906760ce8d85072235ca0cecdd7071a35c2076c80d145e1e4a005c08300160a7c09e400b835a002c041806f013e0a8c01e821d0602195434083e1010e00141c485b101f20a5415b80c501da06742408b0c81db00ec002839101da29b2005cd6f001509661d680f88017027c0058a51066608ec52c400b81060a7c09e806f013e0954151800505e60bd401e800b052a09641c483970716067454d8b0d055616c402e8a1484b3020c14f813d04b2021c04f400b845e001404f80d30caa19ac01d8259010601bc1518b1b14de28a4120823b162a0a542668a8f04420aac005864484b3087414c88fe84ab17cc2f18249814614ba010c08716ba32e40108cc2845308a45ae8cbf196e241464742298d0e021c5c6873719f104be02e835d025e1f2210dc01b042d07a63ec82cf112d04be426884b108606443a4412b80ba04bc0958dc683cf0e7441641d181661b0c0228a08833b348c6b4819d0a3e35ac0e880b3009d06760ce8cb51a4635a40fd848f1aca0c0432b86ad0ca2359a0e8cb8b033a32d46b489111acd06c60258b56823b123c08e8530833f0b5c275419d846e35ac11a892117f106660518022832b355c5c182751a8904fe2ce866c81e702e43a780f2826301240f380a8825b1254175411983721c82089cb0f022631a41968c64819f033c58f4109893215740d940cb819600ac254860f0d8a1f5437582ad06e60c5c04e834280e30d74038410782ce3be2077c0ef0c06218a077c85d0bfe217a076c2ab0c89023601986290119035e1ae8798815300b479340a386ba013a03ec15514d634f2029c05f0d6a09ca00dc29500360d74011401b86b6028c06080bf052608440d3801b03921b0c06c80d7045e041c74585eb0aa61284288401b8526028c16e82d3045e0a041ae860b06a2030405f8211034e078405984a10a5203b4022801b00a607445f883e70b6e03bc1c483c701520e24047809103c202cc07d85f10b1e11f42a4807d025a042408c813109522e8c5048ccc826333145a68b9a825b021c10d88df025903be1ae860b03c2017405983e5086e1e1415c82e106f2147c07d85b9115103b629481a701661b0c0ef895301b2128c71984e107ce04fc2008389032a04c407780f50b4e03b40258267193506560598119010e04b446b832919ba1ef45b14119832a130408c41958dea1bec362865f036229da098c5290212021c096851f065232b2096cced19ae1e245b441098212147c08ccd9517462aa466641099b5e26c466741078bce08bc74540c38a3e09aa051c0a3052608441af899d033220c434e805d044e072c16e81a70086128426d8485147622da051c29304220a04169869d06be3d04083819901861a7c05184770451041e0f080b30a5204440558691056623f421b8433073e2b144328a0907120f9c32a804b0d8a357413f8d9081bb147c5db406385f2012c308405d80ba00140df83e10166018c08382150306020c47f8235000a0c1c09e80dd0e6e0cf448e410780ba04c40c1808301b708d400340ab9676042202ec0ab047608d402e89fd07c20f745df80da8157017405540db886e0d740598851176a067415c40ab832a0d7406186d1020d018e1f083dd086d01761a8835d004604b409889fd07c20f7408c80b3052628f416a8297086e0dec04180bf163e08bc09b805d04aa096402280db00c61e141bc84a70752) (q (ReplayFast.packedGroup 6 0x241c1918a3e806700cc10a8497006a008c21f833715ba24a4166853d073a2a6414a89ac8067008c19b8b20804708dc019819900460ae404689c5143a2a52046c03301f20ae41958335046e008c10a808d16222bbc4f481b10caa1b145e282a51609023601980f9057208c411b802309ce0854102859701aa2744102859701aa0cd401a85d502ca17440d880eb0cde195432d84690cd61c042af85c70e561a4c1738223144900ce07c819900460ae4273821502be174455a8a7f091608142cb82370462272c50f8033036203ac03486550cb611a4233866b0e02088411181470abe098c046842b00cd03e611d81991296254415c821512d608142cb895501ab20fc49e402383320ae410a823b01f2008c4a8838914fe102427385d50ba208dc11889cb143e00cc0fb81b10caa1aac18d8aa50676090c35e8aab0e622ad429a85c70211008e11d8215057203e44a88389155e0e6c1c6898f15560354213832f154a05ec0118a7f046e272c0fb8231143e01a404680b5120d06c624c81f70a7503e61cb80f912ca0e5c1c88aff055603541c4832b15d206c40bdc52b0a5a05ea0d8cad300462a4448f8203016a06c414542b98572013a166c7f1058b381449e42b9842a0d7411b89bb004628fc51c8bbf14ae165c2b08a4485570e5c1ce89a4854f212c12f8876854b0e7c1214215925a2b8c593821513ea24f4142cb730d65085610a82371655085614289f5054a25dc5608329042a2bea152c33715810a161428a5e8517110421f8b76850b2b04496849515c609ae01d8441087e07e402581b3050a0c2212ac51f00fd08564968a5f007e01e404980b315c600bc40f8b26838f0d44027419196622d7c19b8b68829701741ae8888828f165c26286d881bb219c508823f0055032e5dc80dd16fd01362fd8f18805700ac45583df114e21cc403804d1cf20864447873d1159013601588ab11360d744548501115a01743ee88a703221e1402f836b06222bc44228437094e081c1028293172500ae439859100ba0954452802b1a9e2114026835b114d013602e87dd06ba22a425e8191082d00ae1ae88a90eda1dac2c8805d0fba02cc0f0835b114e01340c881010aee17fc4b18b3f1d5a1b8436e804b0e3e1afc015404d858e01340e38214805704042bb8191167e052c2ff8f01082e051c7568535097200ac065861e84ab164402e835104aa09ac145828d852e006a145c84507960d7445484bd113614042ff876d0ed601743ee88a7032224dc4b1813f09221b8438f859f0ae615d427884e908d509ae02e835d11520d4444d85010fba09ac42284bd06b6229c0c8805f126d09ae02e87dd06b61e544538685110909561638d4f0f2a0132084c5970211004e4bd802d0a8d0006000801280db000403642438002090a10dc001043504ae000812a8037000400d424180021592107c001085907ce00083c082f700040bd41f180021b6a0f7c001058907ae000831c83c7000434d41c580021dd20e1c0010ecd070600086c081b3000406c41b580021cb20c4c0010be10616000818481530004520406f873201ba024cc33188e313c5a380490151060e1ef8a20827b000415c40df8022007406f40d38dbe190c36e869301a63a1a06fc5cf0e95036e080866881a71bf475740c7931a2d4204fc0d3018e23e406d8205013d036e06388f916ea07ac04f40d3818e23e4101809e818f23e4063809f041207c467b40c791f22db45c081f3013f0a4c0f7406f872e018a033cf2f09be1cac071869318620a9a02fc8ad09e222a2026c8ab059a1f72024c495091e355a005c50f0e4d00260688dae800f00042d140058342291c3e04001800a027c0008009009a28dc0f9804900de25040038a350016261417c82a114b90126024800900ce2974152800900be2612033c049013e00d4004804d146e0004246800500ce177451a86f901be0a34353826b0609017e0248009009a28dc000809f000a0a841438a5d05f228d2024c09f006a00040028009009a28dc0f989b9036a195c3568009009a28dc04f8001091a001447b85dd009214e402f404d8012027c149804d0306013c664404d81060baa004c0090106036a004c009000a06fc17a8183052609541088a60801300140df82f5042a05640c18a6080030004004829f13cd0026000828914ea295400281bf05e606b40f1829503890006002809f14aa185c4f380d30cb61c0432e86350caa379c33581e3060e26a409e808311c2083c592839d018e29f41188a2d00d209040e1822100120134000846508d2133c26883250312070422485690ac5083e0028a5513ce078c0df82f305160a5c53a81c5841e2a4c155882e827b25a406dc00b01b5001e00284ab013e01bc60e813d000e00ec0da800b0caa25d44a38de70556071217cc39d097d0bae0058006836319940d842d586ba01743e6426981ae1e7a023c4910a6e00ac13481e712b216fc2de86a1008e1a8a0f6cba7066e2d0c1c481ed1465092e01c839d04d107b6495832900262ec20d1c04b095a07b438c409d80e20d82036c39f0025011e36b85e103121a0431581390c4614dc06481a3073a00e417b809d05d21334375804705aa12942414047808e01b4306409d8af20bbc07f80c9034600e417b86970d321a54345871f02d21bfc25b893b013a129428d84c90496141a170c1391e5e) (ReplayFast.packedGroup 6 0x192c0e28c571692317c621851f031e0d040b240018aaa0e2462a886d0b160cdc1948bc7000231620fbc3db0055008e074841d004507360ec809e836300d4017803b1661031e38780c683470e7469d4189954621420c2c5fd19c105ee50c884a82f30eac03840cd9da603320bacd3d126a34d20b4c2a70f65045e1188e8a80c3122c10080608163022c3e040a3822e02c411a80a305b2085a08bc35d12dd028e051878113a6153a058c0b1014605d2058c3db06ba0b7c16b80a302121814297850d0f0225bc05888fb07a2045c0c28137002e0dc404f808306b2212c3c28a0482bf074c23d414f90ae167a016c02d11a1041e132860100b60b3c0838efc828f0794114410988ba066a023c0990189007e11f801f0a21000e001804681d7000c17040d58006193a066c0030c990236001816880f7000c377406d80da292464d406d807600dc62240338696273456d40238c06053c207400380062a7c001802300da00cc14e8994806701ec00189d115b203540668acd00662b4c1cc89148067000c01183a10a8a01b42d48033144603aa036c00315b20354019802300da2b4c1d580cf132a0334566808d01d70004075406d80062a1456c80d500f62744036899507322392036c003004604241d0803300da0ccc0278adc8213000c56c80d500f62744566838b122903ae563832915b90356001890c819b0e4c5d684ca80db00f402e85b08007000c0368aab149a03344ee849b04d62462066c00300da29340668b0912320a2c30786f514162c12066c239006501b6036890705161acc30e86af0d6e033455d860f0dea28fc5058ab4819b008c2a28033147e08cc50f81a30636280c55281a713f2136426983f902121a32036c06d01d60354359865f019903ae0368023124a03ac54a829b13d207e452b40eb924a080c52b40cd80660c040af406d80f624f4359865f0046033403688ef053a0fac48040cd80f624f430786a10d66197c01183a10066132c4bd80cd12fa0e644f18001011a275c19489ee819b24f4359865f12f601ec01980cf13c60ccc19389ef13ae071c7a3407b8542008a036c023074200cc475806d0732247c000808d12260ca44944003800601ec066898e80f703ac5c486c70d06000c03d40eb8006008c066898f071e09f455740cd8006299406686c70d0601ee14589068007000c1c5839301d601ec06640eb81d6269422b817881d700cc0678023052229c2001c0030d42183c06a4003887a10fc03d836f06da000c231830480f71b1c34180d4806701ec22b803301d60cd40a389a502f603ac588806d15a505ee075802302f60e645698b11127a1acc313865f123e0a0c548829b12f6278a0bdc14701d600cc19a89a480f701ec0bcc8cf004503e61df818880f703e402e8351028e03ac0198441087601ec40987e7118a0cd407489a481f3013c07c416584260c820a3c2a30045042624e852d09f103e60758033066e0cd458b40eb953e03ac4c78023120e2ad406a86b30c4e0a0c14b8a7e81d72a7c55a893d0c1e1bd4254890701d60fbc55d40eb80460ebc051800681ab24f41458924819b14fc06681cc8067008c01982a3126500ce0198389004603543648b890742258206ac95101aa259419989710cb603ac4a18951093614c40fd896a81d708dc49c40d580660eac011403392d600cc4b2895512a20e64036403392a200cc1c9896108ae008c0468971065203544ad408d88ae15140038a2307e614ac0e240338066239a036c2c509c500ce4aa89510516183c35084e312d5008e046806d004600cc07580f902120ccc58e832715e90426036803301d6023407c802302f22c5a07cc06d0066042410a8147004605944d24033811a01b40198023042a254455d8aaf065a2a9403c817b0caa2c74049898f007e03e20bdc60f02120a2c54f417986522c745744165866626b20afc23513d10236036808d02be01b4019802302ca254455d8aaf131e00f40bc81b102f62aaa0d8c2150b8212441ba8bc482f701741d1417980da057c0b2803312a2263c05f80c100ba0e24120416580ba00cc10a816502f20e5c1c882ab12ca2bfc01e83a282f300bc10a833315a60a2c70287f082cb008c4d68023006625c401e805d02ca0e8c5844165989208520afc06d042a04240a3810902be0854163835d00da008c55d8aaf073628fc55a89f702c9057e084835d00da008c10a815f15762abc53f839b003628fc55a8165887e10ec28f820710ba21541e2885a82bf08540a3c14702be0ccc569415f80462b720a3c28b1c0a079a084c06d011b008c046890681d700cc011897106662592046c91f066624a2036c06d011a033c4c78215087a3d0c1cf8aab072a1b2c32f80ea81f310e44e540eb887208d44e5406d811a01b4067c03d075a04ac09e406d811a085407c8c210212085407c8c2108ae033c075806d134103ae1ce81e701d6057c35040cf842a03e40118147073a033a0afc60f051624620a3c9ad0652266a067c023042a0b340678b208213115c0118215132a2b3456e839d01d60ca456340f9805e00e4475408d806625440468933006600e410a839d12aa0b344b540eb887a10ec1cf83f111950236019802312e20a7c49c808d12c2115c075832912b503ae1d380d587e210ba046c03b0066008c4b88215072205e45e24033804600cc55d8a9f156a)))) (q (q (ReplayFast.packedGroup 6 0x1741bd80bf018204f4279802b03a230da07cc58305ae2efc059c2351669014e1ad83db0f0a10dc1a8800715e2164402e80f900a6051c65e811517dd014e1ad8785086e0174344835d0166213442580cb05f6045c0178bef10860b2427883110606014c6dc40f986b60f6c3c2843707a20d440038af10b2201741ae82930b5216ac2d2804d0b862134422837b05f6030409e80f902260ea428f8baa829333a45ef83371995051e003835b03061e146c58dcd04122ee2097c12f1aae08245c1412f840a080c5de411b9b1e2e5c1038d2e822f3624695851f1b15038e0718f16822b13c40a5410d99d22f8419a8cce81f301740f581ef0642249c0da40f381a2055a034c0691dae1042077cbed181e147c60840eb831a08b2066c86f0b2a2252062c02d036d02f63cb8842814f125461240a5806e30d2050c7f304be1e4a04dc09b018902062a8842b01d9019e09c808d0dfa033202ac03b06bd013e6d186b0809b05c428940458032387c3ab40198ea608740ba400f801e00640e987468077001c027402b874a0d52010cb45073a2daa003c23b06ba2784010849d1486045c0cc800713ee00ac0ed80450e2603ac1d08c2d1e920e241ad8413046e02cc0fe844f0e162f72015c35d13c2066400383c7017a0f6c010871308b6070c2c789f7093a290c08b80eb074230b47a4847f07120d6c1a8805d0166139c26180550d861a24209802b03ca051c41487f9109e34140b28851025e14740b6402b83320a3c41882bc800f00841ae8006804308dc14c803b07b63d0c1ae8199038e008410b802b053200ec1ed8bbf10c208ec2c884f909ae3d2405e80b306fe17b45ee82a9108a18ec48882b5049900ee0cc821706ba071c0108a43022e139c5df812b06ba03bc02e812f02d62142015c3d1046e0d740cc821707960084521811713c200ac0ec81e5076a01740598721028e04ac1c48437029100ae1e581ab07a2182a010c19900ba02cc273849f042e0d6c01083b5078e0f4401d823f00562efc34484370f0a213c0a481891a0a156c230403b833200841e883c706b6127c10b81c706ba278427380f3014207640ed82470b1a006405282e50c16013401d808101821e145df80670cc502861ad819900420f1c24f821703ca218408a83d1076a017405987211e860522040c3f301f100860cc835b093e085c0e3835d017a278402e8081004207640f280a707ca176c08680a11e860dfc0ce40a180ba0282086c05d01660b240a340a7842e0f6c0ad40218332085c118805d0166045c2ef8bbf0dda0f9439081dd071200840bf80451aea0c6465b4081823606641ad849f042e0d744f0805d04762efc418812b01020f942ef84eb022e0e0c0ed843711b61624422408183320d6c1ed849f177e071c10b84e7025e0d74077884f071208ec0c7847f13c208c40598067022e029c4ce810d03a613ec0c387f910a209e41448043004a0204187884b126e11841a385970041019e1ae80ef041e061c0338850823706641ad849f042e071c1ae847f0462017405984e703ca046c37683e5109e03bc1c4814703123414097841f02d71a24033415b80ba02cc1f287210712051a0a4cd89172635ec4db8d72827734bc69283331a5502de31680b682532c6405b4121824202d4752812881f7062c04580408017002c07d412b82561ff43fa842b10b104ae1ea8dac81ef35640d18c4e81e31b4c31783bb02ce056c05c40e39516081c0fd8b6881531e2c59e8661177101b62ff87c4807705dc0b5402d807600b2028c06d00a101360f980a8807b00f4095404189e2013200ac0f7002a00f40088041038e0a6421b830c8083005401e8041086e1d5a020c03d008208f41a6861909ba00560208295042e00f402082a305120a540078015002203c461580e3029204ec1ae883106b60d4421b837b09ce08c44f082e50ebe05cc2ef84eb022e02820b9c8610d120d74077885100ce0f943d186ec8277013c11e821902762ccc1ac834f1082065c30c8a8310a1052614a8041086104ee00280dd0bca20ec3f98429162504de6cf8db302e63462014c1b1043e2d7c0148bda81ab143c285850d1a0e27c2050c35d109a2094421872107be0f6c1e8814902f61a2433a8d870c06258c4198823105e211c37086dd0dd20bc405080d50afa1b3c35f8343027604dc1dd830f10920d8c20041498e420f7c0bd868906d62fba08dc2150ed103ae1d58006806b14dc01a82f7066a032412581e70dae18dc2f086a1029217e408d868101d618aa119c5d70a4108a64d584f11ac5088e1998b82834f0ac453c880a82db13c4373859707d1043612985eb034e074c160816d021905fe5ae808717190436086817e807300ec18a4037807200dc46a422181a23732033c83b00ce361a10ac055035f04340d7418f84761a720b2c05d06ba0b543e787bf0cea1d043e5408d8272023434c82e880c70bbc17688828003315462f8c43031e00046308b4902ca2f1c05a82070656316426c871300c623240258c5680c7018c0008c610712090c436418f82ca2f1c5a48519188602d410387bd18ad0596000823b18c1000655f8b4918be000435186ad1886282c62b406380c62f1c62e833518a9018e62e8c5500c6315462e81c71e8e0c9c62c406386663182000c493060a00041c4806318aa0cdc1948333178e316462e8079063e) (q (ReplayFast.packedGroup 6 0x282c28f8d13068a029a039c1f1137e387a038c6f3022619ec562806f17560ca46e040698082006c11a822f052e0b7416d806900e1010600d8295046a08bc1408297079607840208e79069e02fa020c03b0182027428c84370f0a04b40208c69187201fc638404180822d946758ce9199632bc5588002808304746c98ac51b75002e049801b00160b6c16989270212070201bc063000a05b4020808101da071c066816b020221e408d85b50132019a005c09300160a5c14a802d0036078411a803b05fa06cc32b86ad046a00ec17e801b05ba01e403a8073045e05c416980370135010607681c70082033204dc3cb00e3030473c80be806f078428c8e7b15ae09cc108837703be10cc20984a309820882005c01b05ba024c03c8075046a00ec379800b15ae09cc4c8400b812601e401d82350de6006c16e84570182002c106401b806e006c038822f02f639e422b80c080e30d640bc8436806f006c11a8037052e115c01d8437071201c40d28154806f08d401b809b052e32a204dc295046a00dc6198b590076329c64d839d00060a0464b4037846a0a5414b80371cba080407b40378cf604ca00dc23500760a0414b82950136006c054803702560ccc0a64037809a00ec05481e7109e00ec096851f006e2134379807106b204740cb8d93073a36ea096c3a90edd00de01b851f109a01c41ac834f032e387c55e84c7023a2b8409641e783ce30e45a78c6903f2021c1d4825518e1079e0958333169607e461a40a983d202a46418b5303ce30f20f4cdd119e22f040f3c1f9025502a60548ce9158a36aa054c0e30255006e00d80a91ab634f46288ac5194d02a64af81e5015231341998c4483cb34fc1998d54815302a409583330265026e051829700760a5411a809b03a20f6c06e83a9084a129c42684f104e1026e2c88295052e0a0411a895f009d001e003809a8143001c05040cd800e0332040c0070101002e003800a834f001c0d34109800e04220b4c00702d1011e0038046800b001c00241dd800e0b0a0ecc00704d102ce05981f48343001c0d041d3800e0ada04ec007013903b600380ec83a3001c2f241c7800e15420e1c0b3088d06de00385f4836b001c3c841b1800e0e1a0d7c007142d06ae0038d48834702cc3dd419f800e29ca0a2c0070289067605987428337001c58e4199800e3a420c7c00714f1063600389e4830f001c5004183800e24c20bfc0070b9105ee0038a6082eb001c50a4173800e293a0b8c00712dd05b6003887482d7001c2f44165800e26d20aec007140d056e00388fa821f02cc0874093800e024a0abc007033500960598024829f001c3cc414b800e1ea20a3c0070f4904c600387ac825f001c3d7411b800e1ed208bc0070f4d0456003879281f3001c3c640e7800e1ec2072c0070f65034600387b68197001c3dc40c1800e0d8205fc00701da02042a889b501d60332059c00702b902a669c80031a3d02462ad8c5a811f283c43c406d8076153a034c07107c9017601d8ee880b30e7400140538f822e143f9403181163b3a017c5b50b8900860108b5e8047140c1ab401b96fe088c5be400f805e0c12003c0690046003c01880071006226441d825d0aaa086a003c031001e01a402e805310a21f944088c6d0e52020c0038351047a186400d405380ba0d6c34480691e1a008a018c05d06b61a240348023001e06e47958f0d10a1008e034835d001e213402e835b0d1206e4460880d026208b444a400f80d20d6c02e835d006208fc344802311821f8440687790efa04c477b86dd0d26003c44a8ef70dbe190c3b0873d0f56397c2738058801f16840f0805d06ba0b1c0a589030b06003c0d7819f04de3c8c44a40238046001c047806d00a613c4461408f9e2604bc05940238046081428f800702360a4c0714023806202fc02e806d118601a41ad868903c231b41a888a3062202a4048808f0046030430c80d0818301743f2835d15921bb40af8bef0c660f4445a4023806201b405f88c306a201741ad868900d231b445183110152020c40887e5047e080c01181f68153001c054820303f21a3c149835f0c321b32054c35b000e288405440bf80ba0d6c344806918da13c437385d31c7501b6034805d00da02fc16787c109e21d843ec40bf80d212f4114806d897a01a41ad805d15461f943c18787102219b409f8d630dc2124438f814f0ae615d427486eb0e2217342b1403180d202fc02980310c060d6c02e868918da39dc37086e30e3e1c2403680c104c221ec25e8228818301b41ad80c10eb221ea060c4bd029e175c057406d918601b443e403180d231b402e8069017e014c1ad86890c0639dc371870901822e1416788c3006207a2060c7d100da1f8a018cef70dbe1c5432184230ec21eac2da81391116397c71e84ed01060ee401882ca817f014c1a8806906ba078402e8903118221e4406889f0e1a0c3c05f80071bb21eac44a40bf80d20d744068423052603ac44a406980a601a2059c2931a5d01a603480b3017e17ec1ad884b101622ec25e8351113a1404278842b0a421c1438a8f2f112502fe1ad88bc81670a344fb406986b60d7445c40598432039c072808300d20cdc1af80591719006e1ad81111ade233c00d82b280a70d6c1ae8af1000e0d441ed83d1086e1e14029858301f2213406582fb108a0c0c05982d705fe) (ReplayFast.packedGroup 6 0x115c11a8756802b0d041568d44801f005400780290076146405584dd01e6081c0ec80b5003a23f415d8066803b0a4c00a801d001e00ec497401d802a003c014803b003a0d6401582090222137400b884f0b2e233c348402b802a003c030401d801e005401d80aa802b0d3c007803b0c3208f41498619005600a40ac80d500520d6402e82490c0a00cc08c81b114d2014c0be808b0e06007400a403386b20f74007802900761e1421b8143003a05bc73d402b82b200a406a803b001e186402e8a9d003a2c2c73d847702fa29a4573401b884204a200cc0970175003e00180a3001d00560d88d05030a001c0178870801f00541ee800f046a017401b8029003a149c5df812b10a220ec42580eb0fe5003e1ac8159002a0e2401d8519069e00640278d251a5e34b46938493001e1a8c3568651046a2efa00cc083005205c400c82490bee34140d8800701790066014826c802b3d0c00d813d02b60054014803b02760064028803f0e42353c019895f0eaa00aa00dc029003600f40ac8015007605c40eb81db021611dc21b834f0089006e0b78062802b00a400e850f002a08bc0b78702802b00a400e80390bee0d640d3803b002a014c11a8d050362353c3c283b11cee03f442880d302c204843e340158052007400a8039042600ec1a7825904f50056014801d0a1e01dc049801500d200a400e850f00ee011c0498015046a0d641d88861086e213c0418d051a9e014c0c487290036242c08f87c6808f00a400e850f00ee011c0278029003a143c03b8359076e21140cc84370b1501a64a28063845e39ea014c063042e08d40144063800600a60dc834f0052018c287803b01be08f4113832109b900a6014803b00c608fc0388519047a0d3c30c8cd311f9018e03189f7069e01a2031c03b09ba018c059806c80cf00ec60a8c0706523062031c03b13ee369c01d8111081227dc16389c9049217dc1ac829305b60b4c1088689037e015410c807300c61f7c22a819f0f821f9474b87d880c7272412485f7007601d40cf80630d120264443880b112622f407f85b500cd01d634484550dc21b740cf868b1c46026412785d71d722004105888c80e721dc3e8887b12da21a2038c9f7000600ec1a789f701e601a630c805480c300ec079405180f2024a027cb8d009e00ec5cb404f809e01440cd89d880a3013c11a8b8d000201441998b9280a32d745c6827d158a2e62027c4e71559007e2bb8b3f02ce007a023c03f012500c60c58030808300ec6594039807639aa01bc03b15ad00be2258046805b005c0e940138402004a013c4f10fc1007e55c874e803b007c4118027005a00740ee402d803e1fca013c01f10750076013801d1d6205a200ec01f004e00740c58017109e17e409581b707b214cc2ad81aa803b04e42da8027002e007c42787c9007206ac0a08169003a19040e7401d802e213c2fc802d0aee0072013c01f02fe076200fc18d003e009c3ff81dd10de3ac41ac8168804f051c00fc01704be0774050814b01a217e42da8139003e05142bb802d0dba1cac0178187004e063c0b481b508a1009e12f818d06a604c41ec81a101b6009a00fc0a104be052c09c81dd0b6a005c0688037004e00e40c3801f0342005c06885f9029606d40a880eb0dc20a4c14381271bfe045a01cc5f9012100de00b825f01a207740a580a1079206ac01787330dca35fc1e78168805b16d4178869300f60914757401f878a05a200ec3c5108d005e00b817b003a0a4c00b801f0fe6007416f8183002e213400e82c707b6037407483df07a2212c0ff8846803f007414a801d05ae007c0a68017018e0e7422180dc803f16a4157401d805a00742b3856b003e0712016c3db003a0f8c00b85af054203740e881830aaa2efc426883b0bf600143bb87f2803b0f8c01b829f0bbe013c381817d02ee025401b81bb0a2a06f4016801d0082181c00b80390012018c34485f703060a1c070836308aa0f4437080210d9e04142d9888302722002027c22b006d01062ef85db15ee089c0d14039807220ea00ec15f003a365a01cc0170fe604e41ed884d0fe607442fd818301ba218442580e908e900de00b8bbf005a060c0e885df0bb620ec3f98005027200dc38182191d5e1cf434c8647077203741eb884a806f02b40f1860704ea212a016c017030607442ef809f04ae096c10c809502fa20ec3b482ed0b6a1fcc002808d0e7a03fc41983cd1069008607382651161005e01d8ee90c0a005c2d6802101ae1e040518b6706be0b7c41187c903ba20bc00287f304320bc404c80ff107616d40464017807618142978509002e0672010c03b16ce0082013c0f904be1f42010c03b002e1e040e6401b80422eec5a78ac51741004601c802d014900260d788b88007002400d81e1052a08d4140829705b6000c07b85848007078401d807d03aa000c6548d3f03ca03d406281ed0b26351a001c1e1007601f400281d500060e247a1895e800707840278011004e326c64b800316b1009e0f0801101060314043821116fa195432d8d1d00a206fc03086810e02032429b83651e0e09dc3978e7f1d0d00464f98c32801733a46418ac51ba1002603480410016009c008801b052a08d4117808300760a5c16d82dd05a60bf41398037047e39e45338db70396116c22b80730de6044c03880c50246195c3568009026e))) (q (ReplayFast.packedGroup 6 0xe4014803f01d600da000c01d001a00ec00f804f002a0004150801f1a6201fc692401d801a0a4c015803b002a0a4c011802f004e0a5c00e40278526016414080268043013c00f802d00820edc10b8020808b27f40034019847e0062005c00b032101060058cbe80270724009403d84a2004a01ac227002500ce11280128063002c4f5402f8016326a016c00b198100ae0058c32804f002c64b402380162d6200fc00b193100760058ca88037002c5b4401780160234086401180162f8461e8cf1008200d4667400f80160a4c67680571999002e003801f001a0a5c007803b03c200440d68087071201bc7a1800a8023000c007803b002a2e9460880b5133e36ba007c00d000600440078027066e0a5c015400f80222e8c0088297181e36c469d80b51b2a012c0074011852e078400b801100360cdc46c8b4280370cdc5974011802e06b414b81e1002221fc32a8681007600745be8b4b00362e1c5d3851f081218ac014803f01d6115c01c4017852e07840d6801110fe005c2c983371796236460d4017835a0784008887f0cb219e432a86c50d02125401d801d005a06a4017833900aa00c422b84370866005c1c4839f07ce08fc13f80231a6d00c601d808105f60afc022402f852e00ec0778c130c560154014803f0432294c0224017803a06b400b8f411a3a34cc69a80c900d500b66228bc90a3e02d4022402b958a30ba013c03b026a31aa011c0b50185008628f8076803f06b410b401d850206b4004401b96722e9419c8ba080330174031805100ea01cc4ef8060802f069c029807300ea08b403d40138ffe21f40a3804701f621ba007c1f904cd003614a89c1000d001622b800d069a00ec1bd81b90009003611a80030013085c003c0190012005c01d801f000e01142788012800f006c00c800d00ce002400b803b0326001c00984550dc618b400e874e800f0064048805b001a007c00d80670012005c002800f000e00cc3ed89cf0dbe1ae420f84f10105007e00c80910196016c00787e4803b026403e401b80120f8c00c80910036016c05840198012005c006801b0122006400f806711ba064c01d803f100a20443a689cf15a21b8c04b8c6d0e120074278836b1292008c25d84b509fa0224236830f068e2ea437b830b0c1e1564309401f8012005c006801b0076005403383e300fa2a3401740198032006e06580450012005c01d8020803300340338009002e006a007c3e30011003600280390012005c01d802111790026002800d01ca00240c5880a80130014006880b001a001400780911176009c453877301ca002400f88af0aee00ac1a08031015e20f427e84ff005a1c8c369862f003213bc04580f101720d9c0b3808e805b00140068091001e22ec01388a7003e22bc2bb8857097a00b2018c57710ae12f4383871f005b16642ad88bc8057039400480311139007e0068005003e0f4c3ef401f804e001400688a711760394048800900b603a409280b70c790036013800f0122003401e84bd059e041c09f812f0ab6032a006c03d001e009c04884bd001a04bc00f87710dc21b8c38f87090196156c27882330b01007e20d80ca801b009c00287850326003c0488265097a00ac0138453090e1d7437086df0dc613bc27485d709fe1b3c321862d0032007c044808b010a0194403874d0ea2155c1e986531012040c006401f801e02440158027097a09940328603005a12f43ae84ff04ca0b440c9874d100e155c1e9830b003e2022016c18102c6054a015c00f004e02443f180f900d21f7425e80650ab61f92013c03d07ba003c0028091004e03943ef82e3078e22ba013c03d000a0f74344800f0122009c25e82cf020e105c1e380e6804f00f40078091097a0f7407c802b004e121a015c3dd0f85009e1ee8026803b148c27880cb0f1e204200dc1930035003e01f8005007201140148eb1006d001604883df07c20f2c1ea803d000a00ac2ff804904ca0074016800f00d201b40d886f08057001403c8071006600fc0148405005501261ef803d07aa0f8401d8015004e017c1678093046a056c4de8457081a01342aa804881273d0c3ab409190a201dc0a787f301f620ea02bc297052a0a046778c3b00b232c2018c0310c62271a00cc0570031023e18583bc811b052419c88f481070c4c19f403d81a200f444b880f01f6230a040c03b0ead01360998399009901fe02c82871a3500862788014801f003c010407d801e023a03dc00f019901e600788a880ef003c426405f801e017a016c00f005901d600780ec8013003c0044073801e071a038c00f120501b600780dc80d3003c0c14067801e2b22031c00f02e90186007817280bb003c0b54053801e0592028c00f02b9011e0078878808b003c08d403f801e203201ec00f117d00e600788b8806f003c44a4033801e1f82015c00f116100a600788c0804f003c01387e4803b003c4068265022900565c18013803a003c6538d5700261d5c22b80c11a8a0d0414282ac8027038c0098295019e085c0958d528027355c0098b830052000c00a40138026007600e8b82802731445c18d2f023e329c6ab80131a89005600786550c1e1d5c22b8015018100a600e8ca712f6355a00ecd57001e007469e82350eae115c6a280c100960d0437b86b30c4e0a7c6288a6b05060a6c697401d801e34f40ca83410182) (q (ReplayFast.packedGroup 2 0x2bc4003400180020b1c00180088003000401d8021000706e40034001801a0a5c00582930002011401d800705a6006400281571b6e000c1088013000a0f9401d823d008600d4019803d004a043c0e180d90785002e14b800300760a4c140800b0062004400d400b87aa0a4c01d8001002e002c204800f0a3e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22590 : (runProg 6 (evenMask 217) (s22590,get4 s22590 0) p22590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5116 u32 32) u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R Z6254 u98 98),Z986,Z986⟩,⟨Z2343,Z6978,Z2343,Z2343⟩,(R u63 Z3270 63)⟩,⟨⟨Z244,Z5490,Z244,Z244⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6456 u98 98),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2536 113),(R Z7167 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),(R Z5983 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z7341,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩,⟨⟨(R u79 Z753 79),Z6106,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2131,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R Z7664 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5210 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),(R Z6312 u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2363 38),Z7014,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),(R (R Z5730 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z6536 u98 98) u99 99),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7209 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3632⟩,⟨⟨(R Z587 u44 44),(R Z6016 u68 68),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1920 u102 102),(R Z6703 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2880 u40 40),(R (R Z7498 u88 88) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6147,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2165 108),(R (R Z6844 u68 68) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3097 u44 44),(R Z7747 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5256 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1130,(R (R Z6364 u88 88) u98 98),Z1130,Z1130⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7081,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5751 u32 32) u96 96) u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1390,(R Z6567 u98 98),Z1390,Z1390⟩,⟨(R Z2670 u36 36),Z7236,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3684⟩,⟨⟨(R u79 Z659 79),(R Z6046 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1977,(R Z6729 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R (R Z7533 u88 88) u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨Z939,Z6184,Z939,Z939⟩,⟨(R u108 Z2219 108),(R Z6883 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3194,Z7814,Z3194,Z3194⟩,(R (R (R Z4910 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5309 u126 126),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1189,Z6402,Z1189,Z1189⟩,⟨(R u49 Z2510 49),Z7116,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3498⟩,⟨⟨Z455,(R Z5943 u116 116),Z455,Z455⟩,⟨(R Z1445 u96 96),(R Z6598 u99 99),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2743 113),Z7279,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3760⟩,⟨⟨(R u15 Z731 15),Z6079,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6755 u68 68) u99 99),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2989 u26 26),(R (R Z7594 u98 98) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z970,Z6218,Z970,Z970⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6915,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u127 Z3251 127),(R (R Z5009 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5142 u32 32) u78 78) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z6262,Z990,Z990⟩,⟨Z2348,(R Z6993 u98 98),Z2348,Z2348⟩,(R u127 Z3298 127)⟩,⟨⟨(R u38 Z260 38),(R (R Z5605 u32 32) u96 96),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6464,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2542 49),(R Z7171 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u79 Z543 79),(R (R Z5992 u68 68) u98 98),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1787 u36 36),Z6667,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z7401 u88 88) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩,⟨⟨(R u15 Z759 15),Z6118,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2136,(R Z6812 u68 68),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7682 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4552 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5219,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u93 93),Z6334,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2367,Z7032,Z2367,Z2367⟩,Z3375⟩,⟨⟨(R u79 Z335 79),(R (R Z5735 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z6546 u98 98),Z1341,Z1341⟩,⟨(R u49 Z2597 49),(R Z7214 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R Z591 u44 44),(R Z6023 u68 68),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u38 Z1930 38),Z6710,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2885 u40 40),(R Z7504 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6158 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2172,(R (R Z6854 u68 68) u99 99),Z2172,Z2172⟩,⟨(R u108 Z3113 108),(R (R Z7763 u98 98) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R (R (R Z4838 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5263 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R Z6372 u88 88),Z1136,Z1136⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),Z5828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z6572 u99 99),Z1402,Z1402⟩,⟨(R u49 Z2701 49),(R Z7251 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3703⟩,⟨⟨Z682,Z6054,Z682,Z682⟩,⟨(R u104 Z2007 104),(R Z6736 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),(R Z7542 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4080 u32 32) u96 96)⟩,⟨⟨Z949,(R Z6194 u98 98),Z949,Z949⟩,⟨(R u108 Z2272 108),(R Z6891 u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3203 u30 30),(R Z7837 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R Z4926 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5432 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z6416 u99 99),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u49 Z2518 49),(R Z7133 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3506⟩,⟨⟨Z472,(R Z5958 u68 68),Z472,Z472⟩,⟨(R Z1471 u30 30),Z6615,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u38 Z2756 38),Z7288,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3764⟩,⟨⟨(R u15 Z741 15),(R Z6090 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2087,(R Z6762 u68 68),Z2087,Z2087⟩,⟨(R u90 Z3001 90),(R Z7631 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R (R Z4524 u32 32) u96 96)⟩,⟨⟨Z974,(R Z6223 u116 116),Z974,Z974⟩,⟨Z2300,(R Z6936 u98 98),Z2300,Z2300⟩,(R u127 Z3256 127),Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5147 u32 32) u78 78) u96 96) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z6286,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2355,(R Z6999 u98 98),Z2355,Z2355⟩,Z3319⟩,⟨⟨(R u86 Z285 86),(R (R (R Z5658 u32 32) u93 93) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1324 90),Z6479,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2546 49),Z7184,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3585⟩,⟨⟨(R u79 Z555 79),(R Z5998 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1873 38),(R Z6691 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),Z7432,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3842⟩,⟨⟨(R u15 Z765 15),(R Z6132 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2144,(R Z6821 u68 68),Z2144,Z2144⟩,⟨Z3071,(R (R Z7735 u98 98) u99 99),Z3071,Z3071⟩,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z6344,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R (R Z2397 u78 78) u126 126),Z7036,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,Z3399⟩,⟨⟨Z349,(R (R Z5740 u32 32) u96 96),Z349,Z349⟩,⟨Z1364,(R Z6556 u98 98),Z1364,Z1364⟩,⟨(R u113 Z2635 113),(R Z7224 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u108 Z607 108),Z6030,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u38 Z1934 38),(R Z6714 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,(R Z7511 u88 88),Z2912,Z2912⟩,Z3877⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6166,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2181,(R Z6862 u68 68),Z2181,Z2181⟩,⟨(R u63 Z3125 63),(R (R Z7767 u98 98) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z6386 u88 88),Z1167,Z1167⟩,⟨(R Z2477 u44 44),(R Z7093 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3465⟩,⟨⟨(R u65 Z437 65),Z5853,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6586 u99 99),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u49 Z2718 49),(R Z7256 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3721⟩,⟨⟨(R Z694 u30 30),(R Z6063 u98 98),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6745 u68 68) u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7561 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z4147 u32 32) u78 78) u96 96)⟩,⟨⟨Z953,(R Z6199 u99 99),Z953,Z953⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6898 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3235 63),Z7851,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4955 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5456 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z6435,Z1247,Z1247⟩,⟨(R u113 Z2527 113),(R Z7141 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨(R u90 Z495 90),(R Z5964 u68 68),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2767 38),Z7292,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3773⟩,⟨⟨(R u79 Z745 79),Z6095,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2107,(R (R Z6769 u68 68) u98 98),Z2107,Z2107⟩,⟨(R Z3012 u126 126),(R Z7646 u98 98),(R Z3012 u126 126),(R Z3012 u126 126)⟩,(R (R Z4536 u32 32) u96 96)⟩,⟨⟨Z978,Z6228,Z978,Z978⟩,⟨Z2326,(R Z6955 u88 88),Z2326,Z2326⟩,(R u127 Z3260 127),(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5183 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6298,Z1023,Z1023⟩,⟨(R u38 Z2359 38),(R Z7007 u99 99),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3326⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5662 u32 32) u93 93) u96 96) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1328 90),Z6487,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2550 49),(R Z7203 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨Z565,(R Z6007 u68 68),Z565,Z565⟩,⟨Z1887,Z6696,Z1887,Z1887⟩,⟨Z2859,(R Z7451 u98 98),Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u79 Z793 79),Z6138,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2154,(R Z6828 u68 68),Z2154,Z2154⟩,⟨(R Z3092 u44 44),(R (R Z7740 u98 98) u99 99),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5245,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1121 86),(R Z6355 u88 88),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2401,Z7049,Z2401,Z2401⟩,Z3432⟩,⟨⟨(R Z377 u40 40),(R (R Z5747 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1376,(R Z6562 u98 98),Z1376,Z1376⟩,⟨Z2658,(R Z7229 u99 99),Z2658,Z2658⟩,Z3672⟩,⟨⟨(R u15 Z621 15),Z6035,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1944 38),(R (R Z6721 u68 68) u98 98),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2927 49),(R (R Z7527 u88 88) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3881⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R Z6178 u88 88),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2209,(R Z6879 u68 68),Z2209,Z2209⟩,⟨(R u127 Z3164 127),(R Z7792 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4858 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z149,(R Z5297 u126 126),Z149,Z149⟩,⟨(R Z1179 u88 88),(R Z6394 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u104 Z2494 104),Z7110,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3491⟩,⟨⟨(R u65 Z447 65),Z5887,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,(R (R Z6591 u99 99) u116 116),Z1429,Z1429⟩,⟨(R u113 Z2732 113),Z7266,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3741⟩,⟨⟨(R u15 Z726 15),Z6070,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6750 u68 68) u88 88),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2971,(R (R Z7565 u88 88) u116 116),Z2971,Z2971⟩,Z4234⟩,⟨⟨Z965,Z6204,Z965,Z965⟩,⟨(R u108 Z2281 108),Z6905,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u63 Z3247 63),(R (R (R Z4991 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5461 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),Z6444,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2531 113),Z7150,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3547⟩,⟨⟨(R Z507 u78 78),(R (R Z5976 u68 68) u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6626,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7333 u98 98),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3799⟩,⟨⟨(R u79 Z749 79),Z6100,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2115,(R Z6781 u68 68),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z7651 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4541 u32 32) u96 96)⟩,⟨⟨Z982,Z6234,Z982,Z982⟩,⟨Z2338,Z6970,Z2338,Z2338⟩,(R u63 Z3265 63),(R Z5070 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5127 u32 32) u78 78) u93 93) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z987,(R Z6255 u98 98),Z987,Z987⟩,⟨Z2344,(R Z6979 u116 116),Z2344,Z2344⟩,(R u63 Z3272 63)⟩,⟨⟨Z247,(R (R (R Z5587 u32 32) u93 93) u96 96),Z247,Z247⟩,⟨(R u90 Z1316 90),(R Z6458 u99 99),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2538 113),Z7168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3555⟩,⟨⟨(R u15 Z525 15),(R Z5984 u68 68),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u38 Z1729 38),(R Z6662 u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2815 63),(R Z7366 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3826⟩,⟨⟨(R u79 Z754 79),Z6110,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2133,(R (R Z6804 u68 68) u88 88),Z2133,Z2133⟩,⟨(R u127 Z3051 127),Z7665,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4549 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5211 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),(R Z6314 u99 99),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2364,Z7015,Z2364,Z2364⟩,Z3355⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5731 u32 32) u96 96) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6538 u98 98),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2594,(R Z7211 u88 88),Z2594,Z2594⟩,Z3633⟩,⟨⟨(R Z588 u44 44),(R (R Z6018 u68 68) u116 116),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1922 u102 102),(R Z6704 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2882 u40 40),(R Z7500 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6154,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2166 108),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3100 108),(R Z7755 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4783 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z5260 u32 32) u96 96),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1132,(R (R Z6366 u88 88) u99 99),Z1132,Z1132⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7083 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z5752 u32 32) u96 96) u126 126),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1392,(R Z6568 u98 98),Z1392,Z1392⟩,⟨(R Z2671 u36 36),Z7237,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3686⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z6047 u88 88),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2001 u40 40),(R Z6730 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7535 u88 88) u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4006 u32 32) u96 96)⟩,⟨⟨Z940,Z6186,Z940,Z940⟩,⟨(R Z2241 u99 99),Z6884,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3198,(R Z7815 u116 116),Z3198,Z3198⟩,(R (R Z4920 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5310,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1192,(R Z6410 u98 98),Z1192,Z1192⟩,⟨(R u49 Z2511 49),Z7117,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3500⟩,⟨⟨Z459,Z5951,Z459,Z459⟩,⟨Z1464,(R Z6599 u99 99),Z1464,Z1464⟩,⟨(R u113 Z2745 113),(R Z7280 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩,⟨⟨(R u15 Z732 15),Z6080,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,(R Z6756 u68 68),Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R Z7595 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R (R Z4470 u32 32) u93 93) u96 96)⟩,⟨⟨Z971,Z6219,Z971,Z971⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6920,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3252 127),(R (R Z5010 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5144 u32 32) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,Z6270,Z998,Z998⟩,⟨(R u38 Z2350 38),(R Z6995 u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u38 Z262 38),(R (R Z5606 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6470,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2543 49),Z7172,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3575⟩,⟨⟨(R u79 Z544 79),(R (R Z5994 u68 68) u99 99),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1788 u36 36),Z6668,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7424 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),Z6122,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2141,(R Z6817 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z7683,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5221 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z6336,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u38 Z2368 38),Z7033,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3392⟩,⟨⟨(R u79 Z340 79),(R (R Z5736 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z6547 u98 98),Z1343,Z1343⟩,⟨(R u49 Z2598 49),(R Z7217 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R u108 Z595 108),(R Z6026 u68 68),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 Z1931 38),Z6711,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2888 104),(R Z7508 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6162,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2174 108),(R Z6859 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3116 108),(R Z7764 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4846 u93 93)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5264 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z6378 u88 88),Z1148,Z1148⟩,⟨Z2454,(R Z7089 u88 88),Z2454,Z2454⟩,Z3460⟩,⟨⟨(R u1 Z415 1),Z5843,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z6578 u99 99),Z1403,Z1403⟩,⟨(R u49 Z2706 49),(R Z7253 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3706⟩,⟨⟨Z684,Z6055,Z684,Z684⟩,⟨(R Z2029 u99 99),(R (R Z6738 u68 68) u98 98),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2953 113),(R Z7544 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4122 u78 78)⟩,⟨⟨Z950,(R Z6195 u98 98),Z950,Z950⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6892 u99 99),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3232 63),Z7839,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4933⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5436,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1205 u22 22),Z6418,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2524 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R Z483 u26 26),(R Z5959 u68 68),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1553,Z6616,Z1553,Z1553⟩,⟨(R u38 Z2761 38),Z7289,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3765⟩,⟨⟨(R u79 Z742 79),(R Z6091 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2099,(R Z6763 u68 68),Z2099,Z2099⟩,⟨(R u90 Z3006 90),Z7632,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z4525 u32 32) u96 96)⟩,⟨⟨Z975,Z6225,Z975,Z975⟩,⟨Z2314,(R Z6947 u88 88),Z2314,Z2314⟩,(R u127 Z3257 127),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5168 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1020 u68 68) u116 116),Z6290,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u38 Z2356 38),(R Z7000 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3320⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z5659 u32 32) u93 93) u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z6482 u116 116),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u49 Z2547 49),(R Z7185 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R Z5999 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1874 38),(R Z6692 u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2850 127),(R Z7445 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3843⟩,⟨⟨(R u15 Z767 15),(R Z6134 u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2145,(R Z6825 u68 68),Z2145,Z2145⟩,⟨Z3073,(R (R Z7737 u98 98) u99 99),Z3073,Z3073⟩,(R (R (R Z4757 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5241,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1112 86),Z6346,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z7039 u88 88),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3417⟩,⟨⟨Z353,(R (R Z5741 u32 32) u96 96),Z353,Z353⟩,⟨Z1366,(R (R Z6558 u98 98) u116 116),Z1366,Z1366⟩,⟨(R (R Z2645 u99 99) u116 116),Z7225,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3651⟩,⟨⟨(R u108 Z610 108),Z6031,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u38 Z1941 38),(R Z6715 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2917 49),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3878⟩,⟨⟨(R Z887 u22 22),Z6168,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2187 u98 98),(R Z6870 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3127 63),(R Z7768 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z6388 u88 88),Z1174,Z1174⟩,⟨(R Z2478 u40 40),(R Z7094 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3467⟩,⟨⟨(R u65 Z440 65),(R Z5865 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1422 90),(R Z6587 u99 99),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2719 49),(R Z7257 u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩,⟨⟨(R Z695 u30 30),(R Z6064 u98 98),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2064 104),(R Z6746 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2961,(R Z7562 u88 88),Z2961,Z2961⟩,(R (R (R Z4148 u32 32) u78 78) u96 96)⟩,⟨⟨Z960,(R Z6200 u99 99),Z960,Z960⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6899,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u63 Z3238 63),Z4959⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5457 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z6436,Z1248,Z1248⟩,⟨(R u113 Z2528 113),(R Z7144 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨(R u90 Z499 90),(R Z5966 u68 68),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6622,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),(R Z7308 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3774⟩,⟨⟨(R u79 Z746 79),Z6096,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2108,(R Z6775 u68 68),Z2108,Z2108⟩,⟨(R u63 Z3019 63),(R Z7648 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4537 u32 32) u96 96)⟩,⟨⟨Z979,Z6230,Z979,Z979⟩,⟨Z2327,(R Z6957 u88 88),Z2327,Z2327⟩,(R u127 Z3261 127),(R (R (R Z5062 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5186 u78 78) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z6302,Z1037,Z1037⟩,⟨Z2360,(R Z7008 u99 99),Z2360,Z2360⟩,Z3327⟩,⟨⟨(R u15 Z309 15),(R (R Z5725 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1329 90),Z6490,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2551 49),(R (R Z7205 u88 88) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3596⟩,⟨⟨Z567,(R Z6008 u68 68),Z567,Z567⟩,⟨Z1897,Z6698,Z1897,Z1897⟩,⟨Z2860,(R Z7489 u88 88),Z2860,Z2860⟩,Z3854⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6139,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2155,(R (R (R Z6839 u68 68) u98 98) u99 99),Z2155,Z2155⟩,⟨(R Z3094 u44 44),(R Z7744 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4777⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5247 u32 32) u93 93) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z6356 u88 88),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7050 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3434⟩,⟨⟨(R Z378 u40 40),(R (R Z5748 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1382,(R Z6563 u98 98),Z1382,Z1382⟩,⟨Z2660,Z7230,Z2660,Z2660⟩,Z3674⟩,⟨⟨(R u15 Z622 15),Z6036,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6723 u68 68),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u49 Z2929 49),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3882⟩,⟨⟨(R u90 (R u86 Z907 86) 90),(R Z6179 u88 88),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R Z2212 u44 44),(R Z6880 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7793 u99 99),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,Z4898⟩⟩,⟨⟨⟨Z158,Z5300,Z158,Z158⟩,⟨(R Z1180 u88 88),(R Z6396 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7112,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3493⟩,⟨⟨(R u65 Z449 65),Z5891,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1434 90),(R Z6594 u99 99),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2733 113),Z7268,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3756⟩,⟨⟨(R u15 Z727 15),Z6071,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6751 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2977,(R Z7566 u88 88),Z2977,Z2977⟩,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨Z966,Z6210,Z966,Z966⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6907 u98 98),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3248 127),(R (R Z5004 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5462 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),Z6446,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2533 113),Z7151,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3548⟩,⟨⟨Z512,(R Z5978 u68 68),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6627,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,(R Z7334 u99 99),Z2806,Z2806⟩,Z3800⟩,⟨⟨(R u79 Z750 79),Z6102,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2119,(R (R Z6794 u68 68) u88 88),Z2119,Z2119⟩,⟨(R u63 Z3036 63),(R Z7656 u99 99),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4542 u32 32) u96 96)⟩,⟨⟨Z983,(R Z6238 u88 88),Z983,Z983⟩,⟨Z2339,(R Z6972 u98 98),Z2339,Z2339⟩,(R u63 Z3266 63),(R Z5071 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5140 u32 32) u78 78) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z988,(R Z6256 u98 98),Z988,Z988⟩,⟨Z2345,Z6980,Z2345,Z2345⟩,(R u127 Z3295 127)⟩,⟨⟨(R u38 Z251 38),(R (R Z5601 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u90 Z1318 90),(R Z6459 u99 99),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2540 113),Z7169,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3560⟩,⟨⟨(R u15 Z531 15),(R (R Z5990 u68 68) u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u36 36),(R Z6663 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7392 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3827⟩,⟨⟨(R u79 Z757 79),(R Z6114 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2134,(R (R Z6805 u68 68) u88 88),Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z7674,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4550 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5214,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),(R Z6315 u99 99),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2365 38),Z7023,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3357⟩,⟨⟨(R u79 Z331 79),(R (R Z5732 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1334 90),(R Z6539 u98 98),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2595 49),(R (R Z7212 u88 88) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3637⟩,⟨⟨(R Z589 u44 44),(R (R Z6019 u68 68) u116 116),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1923,(R Z6706 u116 116),Z1923,Z1923⟩,⟨(R Z2883 u40 40),(R (R Z7502 u88 88) u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6155,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2168,(R (R Z6846 u68 68) u98 98),Z2168,Z2168⟩,⟨(R u108 Z3107 108),(R (R Z7756 u98 98) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5261 u32 32) u96 96),Z88,Z88⟩,⟨Z1133,(R (R Z6367 u88 88) u99 99),Z1133,Z1133⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7085 u88 88) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨Z406,Z5819,Z406,Z406⟩,⟨Z1393,(R Z6570 u99 99),Z1393,Z1393⟩,⟨(R Z2673 u36 36),(R (R Z7248 u98 98) u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3697⟩,⟨⟨Z676,(R Z6048 u88 88),Z676,Z676⟩,⟨(R Z2002 u40 40),(R Z6731 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z7537 u88 88) u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z941,Z6187,Z941,Z941⟩,⟨(R u108 Z2269 108),(R Z6887 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3200 u30 30),(R Z7816 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4922⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5311 u126 126),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1201,(R Z6411 u98 98),Z1201,Z1201⟩,⟨(R u49 Z2514 49),(R Z7129 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3501⟩,⟨⟨Z460,(R Z5954 u68 68),Z460,Z460⟩,⟨Z1465,(R Z6600 u99 99),Z1465,Z1465⟩,⟨Z2750,Z7282,Z2750,Z2750⟩,Z3762⟩,⟨⟨(R u15 Z734 15),Z6087,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2084,(R Z6760 u68 68),Z2084,Z2084⟩,⟨(R Z2991 u26 26),(R Z7596 u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R (R Z4472 u32 32) u93 93) u96 96)⟩,⟨⟨Z972,Z6220,Z972,Z972⟩,⟨(R u108 Z2291 108),(R Z6929 u116 116),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3253 127),(R (R (R Z5011 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5145 u32 32) u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z6278,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2351,(R Z6997 u98 98),Z2351,Z2351⟩,Z3317⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5607 u32 32) u96 96) u126 126),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1322 90),Z6472,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2544 49),(R Z7174 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3578⟩,⟨⟨(R u79 Z550 79),(R (R Z5995 u68 68) u99 99),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1789 u36 36),Z6670,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z7426,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩,⟨⟨(R u15 Z762 15),(R Z6130 u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2142,(R (R Z6819 u68 68) u98 98),Z2142,Z2142⟩,⟨(R u127 Z3063 127),Z7684,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5235 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1109 86),(R Z6338 u116 116),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z7034 u116 116),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3395⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5737 u32 32) u96 96) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R Z6548 u98 98),Z1355,Z1355⟩,⟨(R u49 Z2610 49),Z7219,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨(R u108 Z601 108),(R Z6027 u68 68),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u38 Z1932 38),Z6712,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u104 Z2899 104),(R (R Z7509 u88 88) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3874⟩,⟨⟨Z864,Z6163,Z864,Z864⟩,⟨(R u108 Z2175 108),(R (R Z6860 u68 68) u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3119 u116 116),(R Z7765 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5265 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R Z6379 u88 88),Z1154,Z1154⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7091 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3462⟩,⟨⟨(R u1 Z426 1),(R Z5846 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z6579 u99 99),Z1404,Z1404⟩,⟨(R u49 Z2707 49),(R (R Z7254 u98 98) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3716⟩,⟨⟨Z689,Z6056,Z689,Z689⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6742 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2955 113),(R Z7545 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R (R Z4145 u32 32) u78 78) u96 96)⟩,⟨⟨Z951,(R Z6196 u98 98),Z951,Z951⟩,⟨(R u108 Z2274 108),Z6893,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3233 63),(R Z7849 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4934⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5440,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6426,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u113 Z2525 113),(R Z7135 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R Z484 u26 26),(R Z5962 u68 68),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6618 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R Z7290 u116 116),Z2764,Z2764⟩,Z3767⟩,⟨⟨(R u79 Z743 79),(R Z6092 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2104,(R (R Z6765 u68 68) u88 88),Z2104,Z2104⟩,⟨(R u90 Z3007 90),(R (R Z7643 u98 98) u99 99),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R (R Z4527 u32 32) u96 96)⟩,⟨⟨Z976,Z6226,Z976,Z976⟩,⟨Z2318,(R (R Z6949 u88 88) u98 98),Z2318,Z2318⟩,(R u127 Z3258 127),(R Z5053 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5174 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6292,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2357 38),(R Z7001 u99 99),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3324⟩,⟨⟨Z300,(R (R (R Z5660 u32 32) u93 93) u96 96),Z300,Z300⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z6483 u116 116),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2548 49),(R Z7188 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R Z6000 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1875 38),Z6694,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2852 127),(R Z7449 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨(R u79 Z789 79),(R Z6135 u99 99),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2146,(R (R Z6826 u68 68) u116 116),Z2146,Z2146⟩,⟨Z3082,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3082,Z3082⟩,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5243,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z6350 u88 88),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z7043 u98 98),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3418⟩,⟨⟨Z365,(R (R (R Z5742 u32 32) u96 96) u126 126),Z365,Z365⟩,⟨Z1369,(R (R Z6559 u98 98) u116 116),Z1369,Z1369⟩,⟨Z2654,Z7226,Z2654,Z2654⟩,Z3661⟩,⟨⟨(R Z612 u68 68),Z6032,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u38 Z1942 38),(R (R Z6717 u68 68) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2920 49),(R (R Z7523 u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩,⟨⟨(R Z888 u26 26),Z6170,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2189,(R Z6873 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7772 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5295,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1176 u88 88),(R (R Z6390 u88 88) u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7108 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3488⟩,⟨⟨(R u65 Z441 65),Z5879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1423 90),(R Z6588 u99 99),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2727 113),(R Z7261 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3737⟩,⟨⟨(R Z696 u30 30),(R Z6067 u99 99),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2065 104),(R Z6747 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,(R Z7563 u88 88),Z2965,Z2965⟩,Z4226⟩,⟨⟨Z961,Z6202,Z961,Z961⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6900,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u63 Z3239 63),Z4962⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5458 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z6438 u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),Z7148,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3545⟩,⟨⟨(R u90 Z501 90),(R Z5970 u68 68),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6623,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2783 86),(R (R Z7310 u88 88) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3793⟩,⟨⟨(R u79 Z747 79),Z6098,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2109,(R (R Z6776 u68 68) u116 116),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R (R Z7649 u98 98) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4538 u32 32) u96 96)⟩,⟨⟨Z980,Z6231,Z980,Z980⟩,⟨Z2329,(R Z6958 u88 88),Z2329,Z2329⟩,(R u127 Z3263 127),(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5189 u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z6310 u98 98),Z1038,Z1038⟩,⟨Z2361,Z7012,Z2361,Z2361⟩,Z3328⟩,⟨⟨(R u15 Z315 15),(R (R Z5728 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1330 90),(R (R Z6534 u98 98) u99 99),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2572 113),(R (R Z7206 u88 88) u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3613⟩,⟨⟨Z576,(R Z6014 u68 68),Z576,Z576⟩,⟨(R Z1918 u102 102),Z6700,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2866,(R (R Z7491 u88 88) u98 98),Z2866,Z2866⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6140,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2156,(R (R Z6840 u68 68) u98 98),Z2156,Z2156⟩,⟨(R Z3095 u44 44),(R (R Z7745 u98 98) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5251 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z6362 u88 88) u98 98),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7051,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3436⟩,⟨⟨(R Z379 u40 40),(R (R (R Z5749 u32 32) u96 96) u126 126),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1388,(R Z6564 u98 98),Z1388,Z1388⟩,⟨Z2665,Z7234,Z2665,Z2665⟩,Z3675⟩,⟨⟨(R u15 Z632 15),Z6038,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6727 u68 68),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z7529 u88 88) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3883⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R Z6180 u88 88),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R Z2214 u44 44),(R (R Z6881 u68 68) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R Z7812 u116 116),Z3182,Z3182⟩,(R Z4902 u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5307,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1181,(R Z6398 u88 88),Z1181,Z1181⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7114,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3495⟩,⟨⟨(R u65 Z450 65),(R Z5915 u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1435 90),(R Z6595 u99 99),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2738 113),(R Z7269 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3758⟩,⟨⟨(R u15 Z728 15),Z6072,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6752 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2987 u26 26),(R (R Z7588 u98 98) u99 99),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4327 u32 32) u96 96)⟩,⟨⟨Z967,Z6211,Z967,Z967⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6909,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u127 Z3249 127),(R (R Z5005 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5463 u32 32) u96 96) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,(R Z6454 u98 98),Z1277,Z1277⟩,⟨(R u113 Z2534 113),Z7159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3550⟩,⟨⟨(R u15 Z513 15),(R Z5980 u68 68),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6628,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),Z7335,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),Z6103,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2125,(R (R (R Z6796 u68 68) u88 88) u98 98),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z7657 u99 99) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4543 u32 32) u96 96)⟩,⟨⟨Z984,Z6242,Z984,Z984⟩,⟨Z2340,(R Z6973 u99 99),Z2340,Z2340⟩,(R u63 Z3267 63),(R (R Z5072 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5141 u32 32) u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R Z6260 u99 99),Z989,Z989⟩,⟨Z2347,(R (R Z6992 u98 98) u99 99),Z2347,Z2347⟩,(R u127 Z3296 127)⟩,⟨⟨(R u38 Z256 38),(R (R Z5604 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6460 u99 99),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2541,(R Z7170 u116 116),Z2541,Z2541⟩,Z3561⟩,⟨⟨(R u79 Z539 79),(R (R Z5991 u68 68) u98 98),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1786 u36 36),Z6666,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2829,(R Z7395 u116 116),Z2829,Z2829⟩,Z3828⟩,⟨⟨Z758,(R Z6116 u88 88),Z758,Z758⟩,⟨Z2135,(R (R Z6808 u68 68) u98 98),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7677,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4551 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,Z5218,Z35,Z35⟩,⟨(R u86 Z1053 86),Z6320,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2366 38),(R Z7031 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3359⟩,⟨⟨(R u79 Z334 79),(R (R Z5734 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1338 90),(R Z6540 u98 98),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2596 49),(R Z7213 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3639⟩,⟨⟨(R Z590 u44 44),(R Z6022 u68 68),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 Z1929 38),(R Z6707 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2884 u40 40),(R (R Z7503 u88 88) u99 99),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6156,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2169,(R (R Z6847 u68 68) u98 98),Z2169,Z2169⟩,⟨(R u108 Z3109 108),(R Z7758 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5262 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,(R (R Z6368 u88 88) u99 99),Z1135,Z1135⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7086 u88 88) u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3456⟩,⟨⟨(R u1 Z411 1),Z5824,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R Z6571 u99 99),Z1394,Z1394⟩,⟨Z2700,(R Z7249 u98 98),Z2700,Z2700⟩,Z3699⟩,⟨⟨Z678,Z6050,Z678,Z678⟩,⟨(R u104 Z2006 104),(R (R Z6734 u68 68) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R (R Z7538 u88 88) u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4054⟩,⟨⟨Z948,Z6188,Z948,Z948⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6889,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3201 u30 30),Z7817,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4925 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5312 u126 126),Z194,Z194⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6414 u99 99),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u49 Z2515 49),(R Z7131 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3505⟩,⟨⟨Z470,(R Z5955 u68 68),Z470,Z470⟩,⟨(R Z1470 u30 30),Z6608,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2753,(R Z7287 u116 116),Z2753,Z2753⟩,Z3763⟩,⟨⟨(R u15 Z735 15),Z6088,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2086,(R (R Z6761 u68 68) u116 116),Z2086,Z2086⟩,⟨(R u90 Z2995 90),(R Z7604 u99 99),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R (R Z4522 u32 32) u96 96)⟩,⟨⟨Z973,(R Z6222 u116 116),Z973,Z973⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,(R u127 Z3254 127),Z5032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5146 u32 32) u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6282 u116 116),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2352,(R (R Z6998 u98 98) u116 116),Z2352,Z2352⟩,Z3318⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5656 u32 32) u93 93) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1323 90),Z6478,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2545 49),Z7176,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3579⟩,⟨⟨(R u79 Z551 79),(R (R Z5996 u68 68) u99 99),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z7431 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3832⟩,⟨⟨(R u15 Z763 15),(R Z6131 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2143,(R (R Z6820 u68 68) u99 99),Z2143,Z2143⟩,⟨Z3068,(R Z7685 u116 116),Z3068,Z3068⟩,Z4747⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5236 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z6342,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7035 u116 116),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3397⟩,⟨⟨(R u79 Z346 79),(R (R Z5739 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R Z6555 u98 98),Z1356,Z1356⟩,⟨(R u113 Z2633 113),Z7223,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R u108 Z604 108),(R Z6028 u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u38 Z1933 38),(R Z6713 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7510 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3875⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6164,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 Z2178 108),(R Z6861 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,(R (R Z7766 u98 98) u116 116),Z3124,Z3124⟩,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5266 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z6380 u88 88),Z1155,Z1155⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7092 u88 88) u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3463⟩,⟨⟨(R u65 Z434 65),(R Z5849 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z6580 u99 99),Z1414,Z1414⟩,⟨(R u49 Z2713 49),(R Z7255 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3719⟩,⟨⟨Z693,(R Z6062 u98 98),Z693,Z693⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6744 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2956 113),(R Z7553 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4146 u32 32) u78 78) u96 96)⟩,⟨⟨Z952,(R Z6198 u99 99),Z952,Z952⟩,⟨(R u108 Z2275 108),Z6897,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3234 63),(R Z7850 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5443 u32 32) u93 93) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1235,Z6434,Z1235,Z1235⟩,⟨(R u113 Z2526 113),(R Z7136 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3524⟩,⟨⟨(R u90 Z488 90),(R Z5963 u68 68),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6619 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2765 38),(R Z7291 u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3771⟩,⟨⟨(R u79 Z744 79),Z6094,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2105,(R Z6767 u68 68),Z2105,Z2105⟩,⟨(R u90 Z3011 90),(R Z7644 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R Z4532 u32 32) u96 96)⟩,⟨⟨Z977,Z6227,Z977,Z977⟩,⟨Z2319,(R Z6951 u88 88),Z2319,Z2319⟩,(R u127 Z3259 127),(R Z5058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5177 u78 78) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z6294 u88 88),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2358,(R Z7005 u99 99),Z2358,Z2358⟩,Z3325⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5661 u32 32) u93 93) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6486,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2549 49),(R Z7202 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨Z562,(R Z6006 u68 68),Z562,Z562⟩,⟨Z1885,Z6695,Z1885,Z1885⟩,⟨Z2855,(R (R Z7450 u98 98) u116 116),Z2855,Z2855⟩,Z3848⟩,⟨⟨(R u79 Z791 79),(R Z6136 u99 99),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2153,(R Z6827 u68 68),Z2153,Z2153⟩,⟨Z3086,(R (R Z7739 u98 98) u99 99),Z3086,Z3086⟩,(R Z4772 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5244,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z6354 u88 88),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z7047,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3420⟩,⟨⟨(R Z376 u40 40),(R (R (R Z5746 u32 32) u96 96) u126 126),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1375,(R (R Z6560 u98 98) u116 116),Z1375,Z1375⟩,⟨Z2656,(R Z7228 u98 98),Z2656,Z2656⟩,Z3665⟩,⟨⟨Z618,Z6034,Z618,Z618⟩,⟨(R u38 Z1943 38),(R Z6719 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2921 49),(R (R Z7525 u88 88) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6174,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2203,(R (R Z6878 u68 68) u116 116),Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R Z7783 u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨Z147,Z5296,Z147,Z147⟩,⟨(R Z1177 u88 88),(R (R Z6391 u88 88) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7109 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3489⟩,⟨⟨(R u65 Z446 65),Z5886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R (R Z6590 u99 99) u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2731 113),(R Z7263 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3739⟩,⟨⟨(R Z697 u30 30),(R Z6068 u99 99),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2066 104),(R Z6748 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2968,(R (R Z7564 u88 88) u116 116),Z2968,Z2968⟩,Z4230⟩,⟨⟨Z964,Z6203,Z964,Z964⟩,⟨(R u108 Z2280 108),(R Z6903 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3241 63),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5460 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),Z6442,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R Z7149 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3546⟩,⟨⟨(R u90 Z505 90),(R (R Z5974 u68 68) u88 88),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6624,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2792 86),(R (R Z7317 u88 88) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3794⟩,⟨⟨(R u79 Z748 79),Z6099,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2110,(R Z6777 u68 68),Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z7650 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z981,Z6232,Z981,Z981⟩,⟨Z2330,(R Z6961 u98 98),Z2330,Z2330⟩,Z3264,(R Z5069 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5209,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),(R Z6311 u98 98),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z2362 38),(R Z7013 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3351⟩,⟨⟨(R u15 Z318 15),(R (R Z5729 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z6535 u98 98) u99 99),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2574 113),(R Z7207 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3620⟩,⟨⟨Z579,(R Z6015 u68 68),Z579,Z579⟩,⟨(R Z1919 u102 102),(R Z6702 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2872,(R Z7497 u88 88),Z2872,Z2872⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2163 108),(R (R Z6842 u68 68) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3096 u44 44),(R Z7746 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4781⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5255 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z6363 u88 88) u98 98),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7052,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3437⟩,⟨⟨(R u104 Z383 104),(R (R Z5750 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1389,(R Z6566 u98 98),Z1389,Z1389⟩,⟨Z2669,(R Z7235 u116 116),Z2669,Z2669⟩,Z3680⟩,⟨⟨(R u79 Z657 79),Z6042,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6728 u68 68) u116 116),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7530 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨Z917,Z6182,Z917,Z917⟩,⟨(R u108 Z2218 108),(R (R Z6882 u68 68) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3188,Z7813,Z3188,Z3188⟩,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5308,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1188,(R Z6399 u88 88),Z1188,Z1188⟩,⟨(R u49 Z2509 49),(R Z7115 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3496⟩,⟨⟨(R u65 Z452 65),(R Z5918 u99 99),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1436 90),(R Z6596 u99 99),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2739 113),Z7270,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3759⟩,⟨⟨(R u15 Z730 15),Z6078,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2076 104),(R (R Z6754 u68 68) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2988 u26 26),(R Z7591 u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨Z969,Z6212,Z969,Z969⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6913,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u127 Z3250 127),(R (R Z5008 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5484,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u93 93),(R Z6455 u98 98),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2535 113),Z7162,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3551⟩,⟨⟨(R u15 Z518 15),(R Z5982 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2811 63),(R Z7340 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3820⟩,⟨⟨(R u79 Z752 79),Z6104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2130,(R (R Z6802 u68 68) u88 88),Z2130,Z2130⟩,⟨(R u127 Z3045 127),Z7663,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨Z985,Z6246,Z985,Z985⟩,⟨Z2342,Z6974,Z2342,Z2342⟩,(R u63 Z3269 63),(R (R (R Z5091 u32 32) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22590 ok22590)
