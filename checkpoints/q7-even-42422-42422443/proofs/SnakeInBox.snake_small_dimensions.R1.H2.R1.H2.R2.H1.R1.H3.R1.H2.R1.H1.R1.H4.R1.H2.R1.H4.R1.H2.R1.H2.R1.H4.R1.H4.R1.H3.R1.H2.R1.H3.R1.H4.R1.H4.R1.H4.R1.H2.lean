import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s39679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 6789068426640514777096) (lf 57349)) (node (lf 121508719730829) (lf 10939269166) (lf 8707709977384637136946) (lf 121508719730829)) (node (lf 98531217821735768159698950) (lf 7896107267041817853976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1135026961187029068) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745036271621) (lf 3195211) (lf 8707809033486695284744) (lf 13745036271621)) (node (lf 10846928735012479320070) (lf 113260637044800) (lf 8707854102468317904964) (lf 10846928735012479320070)) (node (lf 12249124496039062568972) (lf 1008892084881031196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 70926084186217) (lf 765688908842614796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971768328) (lf 3441009) (lf 6936723450620822208532) (lf 1224996691971768328)) (node (lf 1466517) (lf 1135030264486920288) (lf 1466517) (lf 1466517)) (node (lf 136354475983048) (lf 117655261069358) (lf 136354475983048) (lf 136354475983048)) (node (lf 2056315) (lf 127556167467044) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 136350381572112) (lf 909828284765110308) (lf 10330428900450345582600)) (node (lf 9224227824150620029082) (lf 963880277192015888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 9298167921729048674362) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 909830485197799484) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204359) (lf 3457327) (lf 1044909887320260616) (lf 1204359)) (node (lf 778263) (lf 123156241842222) (lf 7453367412465659838520) (lf 778263)) (node (lf 57729259986953) (lf 9150593950447406153752) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 1008926170815397978) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1812045835) (lf 3277139) (lf 828739301008506892) (lf 1812045835)) (node (lf 127555698213000) (lf 109964249628744) (lf 8707908148962381332554) (lf 127555698213000)) (node (lf 1687752) (lf 9298140883638609985564) (lf 1687752) (lf 1687752)) (node (lf 16577880275) (lf 1044940126306500620) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 3416479) (lf 7231952420594004721684) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1008889885857349648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 837769593765707830) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 990883183862710310) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 83567984271384) (lf 1062957271447273508) (lf 6107144219)) (node (lf 16980091067) (lf 1135024762163740688) (lf 16980091067) (lf 16980091067)) (node (lf 1843361) (lf 138546787221568) (lf 1843361) (lf 1843361)) (node (lf 3285391) (lf 1044942878508122180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 8560090965708674318344) (lf 4630618117)) (node (lf 1318945) (lf 100066497495094) (lf 8707908139066776682552) (lf 1318945)) (node (lf 1908937) (lf 1134992876326207516) (lf 1908937) (lf 1908937)) (node (lf 15906726091) (lf 860268901815189512) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453313345080875483148) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 136350381572172) (lf 15906201741) (lf 15906201741)) (node (lf 1089990970752647314) (lf 102258876825646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 882786897200971796) (lf 8121147447) (lf 8121147447))) (node (node (lf 702645114753925252) (lf 10939293760) (lf 8117450179329202356244) (lf 702645114753925252)) (node (lf 1405189058732695606) (lf 102258474074128) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332555816989) (lf 9298059833138968330294) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 1062954526829281322) (lf 17249050845) (lf 17249050845))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 8117414160427787976742) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 9297861658262689251352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 981894675969966152) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 945866978798223434) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7305793433487435923464) (lf 2617368583)) (node (lf 303139) (lf 927843788759089210) (lf 8560280145480326545468) (lf 303139)) (node (lf 981897982089117834) (lf 981870486714056732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314408012) (lf 909832137216704520) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1140973579) (lf 3228003) (lf 8707754992490189996044) (lf 1140973579)) (node (lf 63225878437907) (lf 1008923977362178134) (lf 63225878437907) (lf 63225878437907)) (node (lf 14430134423) (lf 136347495432238) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 105015306240036) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 107214866432016) (lf 1044926379994693668) (lf 12282159239)) (node (lf 67624059232307) (lf 1116992771199516688) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718491165) (lf 927843783054721082) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 860290895269298232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 963877533110681628) (lf 8117396148228301717546) (lf 85837127663780156267462668)) (node (lf 6778626117) (lf 8264961083723387158552) (lf 6778626117) (lf 6778626117)) (node (lf 6778560549) (lf 9150593976835685220424) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1062970465587028060) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 7453151213295266594824) (lf 548869)) (node (lf 8117414157133615939724) (lf 109964249595950) (lf 8560172053591711318066) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 9150485864056349065240) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 136347495825484) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 3375437) (lf 666609713080860684) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 119857706909760) (lf 8707773038774536716358) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 7896134290838605381660) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 828739303625916428) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 3539313) (lf 8117315071340380995604) (lf 5570207763)) (node (lf 103366442500244) (lf 138551552344176) (lf 103366442500244) (lf 103366442500244)) (node (lf 136354475868312) (lf 119854284357678) (lf 136354475868312) (lf 136354475868312)) (node (lf 8389615675) (lf 129749620613156) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393367) (lf 878287699444989976) (lf 1062950674377408548) (lf 12416393367)) (node (lf 35738222026781) (lf 117653516156944) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 963880277192015936) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 1044940129527726140) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3195187) (lf 7748380183268449107976) (lf 1335435)) (node (lf 1319063) (lf 13087146030) (lf 8707746009480191049784) (lf 1319063)) (node (lf 13490512069) (lf 9298275989428408090648) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 1135043453861691504) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033385995) (lf 3424597) (lf 909804095509135372) (lf 5033385995)) (node (lf 58827831861259) (lf 1008916280780783688) (lf 8707908158857985982556) (lf 58827831861259)) (node (lf 1728595) (lf 1134992876326748188) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 105013292859412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893651) (lf 3539325) (lf 8117396136133673811988) (lf 1677893651)) (node (lf 135801968418983) (lf 85764994203664) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 100060658925622) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492541) (lf 1062940778773078054) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107127819) (lf 927848735823216664) (lf 990902974870536228) (lf 6107127819)) (node (lf 16980091037) (lf 123152819290128) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1008923970718318656) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 1062957271447494724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 7453313342881852227592) (lf 9463472261)) (node (lf 6509830173) (lf 963877534855512118) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 50033081294923) (lf 819740899189112860) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 860278797419986952) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3293533) (lf 7231970430594467725324) (lf 15944059559941)) (node (lf 129754989936780) (lf 963883583041880142) (lf 129754989936780) (lf 129754989936780)) (node (lf 5570600981) (lf 963872580610506798) (lf 5570600981) (lf 5570600981)) (node (lf 7986798647) (lf 909808494965243924) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 113260637044803) (lf 8560181044298291658772) (lf 3691192343)) (node (lf 12416639129) (lf 117653515911184) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605901) (lf 1116992771199696950) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980353213) (lf 860290894866645042) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537051025421) (lf 89620667170844) (lf 8560172046994641551398) (lf 33537051025421)) (node (lf 565315) (lf 900803493190025240) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1135017065582264392) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1044946171204460618) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8560172030501967134728) (lf 10134560903)) (node (lf 1368227) (lf 1008908582051905594) (lf 7748524331441874059332) (lf 1368227)) (node (lf 51132458688581) (lf 1134992876326354972) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484325) (lf 990896930509520904) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 3178857) (lf 8117513225325939146764) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 1135024764781297750) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 981894675969933358) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756623416) (lf 103360468844580) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1253401) (lf 10939367440) (lf 846770192460890148) (lf 1253401)) (node (lf 32439015923739) (lf 102259682131984) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 1135009369000771642) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 891817741928415288) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1008913529384468508) (lf 7305793452179133595690) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 7379535382582227583000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 9298276015816687157320) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 5460866824533992112136) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 8707529810309797806088) (lf 155659)) (node (lf 270359) (lf 13086851118) (lf 8707908135768241799218) (lf 270359)) (node (lf 8486466157489772093634) (lf 981868287690899480) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 8265105228598277226574) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 3490125) (lf 7231790286609372577804) (lf 10268778631)) (node (lf 1515687) (lf 10939662400) (lf 8560280150977884684358) (lf 1515687)) (node (lf 13893197967) (lf 9298086840443081441308) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 891817738975625228) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3449251) (lf 6936741465019331723284) (lf 10134659219)) (node (lf 65424767508531) (lf 819738698689216528) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033349713947) (lf 1117015860944044078) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 860290894061338662) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393365) (lf 878301993096364056) (lf 990895278289027108) (lf 12416393365)) (node (lf 1423172670715281436) (lf 136347495530512) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 12987084341976450695200) (lf 1117002666804314176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 891820491177246788) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7305676339897124077576) (lf 7158066364012550996100)) (node (lf 1269903) (lf 136352529055790) (lf 8707755016679445807160) (lf 1269903)) (node (lf 13490512009) (lf 900805692213280796) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 12818571300) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3408215) (lf 6936723446222775697420) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1135017070347386952) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7718264915) (lf 900819985864507438) (lf 7718264915) (lf 7718264915)) (node (lf 16980582629) (lf 860280997248581652) (lf 16980582629) (lf 16980582629))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 7305757411287486660628) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 900805692213133328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 100063074844726) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227422780) (lf 882810541734133802) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361547) (lf 1008895936929988632) (lf 1044956066809085988) (lf 10537361547)) (node (lf 516155) (lf 6715317487938654404632) (lf 516155) (lf 516155)) (node (lf 942147) (lf 1135026961187029056) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 945864786217418822) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707691939896383438856) (lf 13221601413)) (node (lf 4362346513) (lf 107214598438966) (lf 8117459208518689669180) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 7379535384781250838556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 860288693024784392) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 7453367388276404027404) (lf 9887797105876965343236)) (node (lf 11142112669538808283150) (lf 113260637323342) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 186923151409172) (lf 1135009369000722478) (lf 186923151409172) (lf 186923151409172)) (node (lf 16712130775) (lf 990873288258060308) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 107212584452112) (lf 8707773011286746021908) (lf 5838659591)) (node (lf 136901614297241) (lf 136347495284752) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389402717) (lf 8265123229802647207990) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 909832140035276850) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 900827138327379996) (lf 8117459196424061763622) (lf 33537050976269)) (node (lf 1614019) (lf 1008889885857529880) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8043744296414825070664) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 990907373118521426) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 8117459179931387346952) (lf 13355835527)) (node (lf 160535408844834) (lf 1116994973108994106) (lf 7748542345840383574084) (lf 160535408844834)) (node (lf 51132458688525) (lf 8043681221830785957916) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1062954524547579912) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3342697) (lf 828743699055018004) (lf 13892706439)) (node (lf 16308953267) (lf 119859854573658) (lf 16308953267) (lf 16308953267)) (node (lf 15101255833) (lf 117653516156974) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 108864469516324) (lf 16712130793) (lf 16712130793))) (node (node (lf 31338296188949) (lf 117658683621392) (lf 846774590507466788) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 1135009369000722448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 9150485882748046737466) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 1044940129259290680) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 1116999920441557020) (lf 8707746001783609655338) (lf 88521223348365)) (node (lf 47834058006599) (lf 9297996766251510611992) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 1135020364117164108) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 6936606350433440595976) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 882780298319003656) (lf 1204357)) (node (lf 221199) (lf 117660831105070) (lf 8117414170323392626744) (lf 221199)) (node (lf 8486466157489704943750) (lf 1134990677303197720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 8265123247394833252438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13490135177) (lf 3490127) (lf 8559955859918876213260) (lf 13490135177)) (node (lf 15637733513) (lf 138551552344128) (lf 8560235117180634153034) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 9298122869240100470812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023667) (lf 945860934504169484) (lf 2023667) (lf 2023667))) (node (node (lf 12013723795) (lf 3187075) (lf 7231925398996240449556) (lf 12013723795)) (node (lf 30239992635415) (lf 83567984181264) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1135043453861691438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 909832139229970470) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 89620398735384) (lf 909834881834975268) (lf 1269787)) (node (lf 1548475) (lf 1135020364117164048) (lf 1548475) (lf 1548475)) (node (lf 15101304993) (lf 119852807848000) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 945863686705791044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 7231925392399170682888) (lf 2483101701)) (node (lf 1564823) (lf 878304194132918326) (lf 8117513249515194957880) (lf 1564823)) (node (lf 15638012101) (lf 981870486713909276) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 127556167467103) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3359067) (lf 7231925394598193938444) (lf 13624270987)) (node (lf 1053944578863022218) (lf 123156241842252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 1008906378532012078) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110080740) (lf 860290892853379092) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 86321931657349) (lf 13086515216) (lf 8560136008302017871892) (lf 86321931657349)) (node (lf 66524816023607) (lf 85769423388688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 7896107283534492270646) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 945860936517435434) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 1116982327987077144) (lf 6936777503711955402790) (lf 14698111123)) (node (lf 1564855) (lf 702645109854011416) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 136347495825472) (lf 1925349) (lf 1925349)) (node (lf 3522827) (lf 1044943978019749958) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 7748479262460251439112) (lf 1006706695)) (node (lf 15100813469) (lf 900822190994817082) (lf 8560199080687033729084) (lf 15100813469)) (node (lf 129207314800843) (lf 9150422815860589019164) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722662989) (lf 882810539452432392) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10537246859) (lf 3514795) (lf 7453376395475658784780) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 1135020368882270286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248672278) (lf 117653516058670) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 1062930883168428052) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 13086605328) (lf 8707908119275567382548) (lf 12282175639)) (node (lf 16711622809) (lf 900819985864507408) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1116992771199991862) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 1044940128856637490) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 107212853313564) (lf 8560235097389424853030) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 6863008534118911098904) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8265123239698251857992) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1062964968028889170) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 8560199052099731406856) (lf 7305658333200028598407)) (node (lf 1368103) (lf 5100797987) (lf 8117513256112264724548) (lf 1368103)) (node (lf 59928551661581) (lf 9298059818845317169180) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 105012755988492) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 945837291111481364) (lf 10035172900632860393480)) (node (lf 12416606357) (lf 123156241973344) (lf 12416606357) (lf 12416606357)) (node (lf 16711950537) (lf 138546787221550) (lf 16711950537) (lf 16711950537)) (node (lf 2105593) (lf 115461539381284) (lf 2105593) (lf 2105593))) (node (node (lf 10330320810210796666888) (lf 123156241842192) (lf 1062947375842476068) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 7516717072) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1008908577555447866) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 882808887433527356) (lf 2105473) (lf 2105473))) (node (node (lf 121508719763613) (lf 107214597963822) (lf 7231952437086679138354) (lf 121508719763613)) (node (lf 98531217821735768226848834) (lf 83570400428056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1117010363385823308) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 8117197971152999383048) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 6936642379230459625480) (lf 90117)) (node (lf 6936696433977169445004) (lf 4496818222) (lf 7305793456577180106802) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 8043681219631762702360) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 123152819290188) (lf 15638257831) (lf 15638257831))) (node (node (lf 40133315338245) (lf 3244363) (lf 8560280116893024223240) (lf 40133315338245)) (node (lf 10847144912193109418018) (lf 113262784528448) (lf 8707908145663846449220) (lf 10847144912193109418018)) (node (lf 12249124504285601153036) (lf 85769423781916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 860285394758287372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3457393) (lf 7231871355800711905300) (lf 1204243)) (node (lf 1548473) (lf 136350381572208) (lf 1548473) (lf 1548473)) (node (lf 123159665246360) (lf 1117010363385823278) (lf 123159665246360) (lf 123159665246360)) (node (lf 8389615731) (lf 127550328922148) (lf 8389615731) (lf 8389615731))) (node (node (lf 84122774184073) (lf 136352529055760) (lf 945857082320945188) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 109958679560208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1135009369001164858) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 945860937725395004) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335431) (lf 3506479) (lf 1062924286098178056) (lf 1335431)) (node (lf 778255) (lf 123151745310766) (lf 7748515317645549535288) (lf 778255)) (node (lf 57729259970569) (lf 9298167903037351002136) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 9150593986731289870426) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885787659) (lf 3293523) (lf 846753699786424332) (lf 2885787659)) (node (lf 1400875) (lf 963880284506996808) (lf 8560280157574954451026) (lf 1400875)) (node (lf 1835214) (lf 1008892085954936860) (lf 1835214) (lf 1835214)) (node (lf 16577880243) (lf 1044912086343999500) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7305739396888977145876) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 83570400100368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 9150422830154240180278) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 1044940128051331110) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 89620398833688) (lf 990900775847247908) (lf 3959644179)) (node (lf 139100906021021) (lf 1008926169741606928) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1008919572671742016) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1044942872669577284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 8707664918298619166728) (lf 2483200005)) (node (lf 2214830105) (lf 107214598144054) (lf 7305793462074738245692) (lf 2214830105)) (node (lf 1646729) (lf 6863008536317934354460) (lf 1646729) (lf 1646729)) (node (lf 15906726059) (lf 666607518017028104) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3539291) (lf 8117396131735627300876) (lf 1155085)) (node (lf 1548429) (lf 136352529055820) (lf 1548429) (lf 1548429)) (node (lf 8929206034056095482002) (lf 900822184887795758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 891817739512496148) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 109964249595939) (lf 8560172037099036901396) (lf 1237015)) (node (lf 1405189058262908952) (lf 4295344144) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 6241869901) (lf 963870381587398710) (lf 6241869901) (lf 6241869901)) (node (lf 17249050813) (lf 1062942977796333610) (lf 17249050813) (lf 17249050813))) (node (node (lf 1286173) (lf 878301993364799516) (lf 8707709970787567370278) (lf 1286173)) (node (lf 11806492703664705601568) (lf 819738698689396760) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1008916274136842312) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 990902981514461258) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 7453367386077380771848) (lf 2617434119)) (node (lf 319523) (lf 927848738104918074) (lf 8707854098070271393852) (lf 319523)) (node (lf 1053955576127045770) (lf 1008892084880932892) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590604) (lf 909801897895477256) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1140973575) (lf 3260771) (lf 8117477196528920117260) (lf 1140973575)) (node (lf 11289668611578869858322) (lf 117658683834454) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577650887) (lf 138546787123246) (lf 16577650887) (lf 16577650887)) (node (lf 66528440295481) (lf 97862910623780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642887) (lf 10939269136) (lf 1062940778772611108) (lf 14429642887)) (node (lf 33539064422427) (lf 1135007169977434128) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726917660) (lf 1008908577555349562) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105591) (lf 882806686598291512) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 981874339434151964) (lf 7231970447087142141994) (lf 85837127663781805736230924)) (node (lf 97926681079912863791333380) (lf 819738702581776408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733)) (node (lf 3244315) (lf 1062977062656868415) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 7748299118475156291592) (lf 90119)) (node (lf 8117414155484147122316) (lf 5100650531) (lf 8707746006181656166450) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 9298059816646293913624) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 138546787516492) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205138888510980100) (lf 3391821) (lf 6124985642184786214924) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 119859854393408) (lf 8117513257211776352326) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 8043708243428550230044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 860290892316508172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 3252619) (lf 8560036929110215540756) (lf 3422773267)) (node (lf 1499191) (lf 1135043456478969976) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1117012562409111598) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 860280998456541222) (lf 8255332411) (lf 8255332411))) (node (node (lf 88520954912905) (lf 89620398587928) (lf 882808885621522468) (lf 88520954912905)) (node (lf 68723839311931) (lf 119852807847952) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088922204) (lf 981894675969933376) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969217) (lf 1044938474623066172) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3227955) (lf 8707610875103090622472) (lf 1597579)) (node (lf 1319055) (lf 136347495284771) (lf 7748524324844804292664) (lf 1319055)) (node (lf 13490512069) (lf 819740897712652316) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 105012488036360) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 3473749) (lf 990868890009763852) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 109962102440008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 9298275991627431346204) (lf 6107619411) (lf 6107619411)) (node (lf 16980582643) (lf 81370236092436) (lf 16980582643) (lf 16980582643))) (node (node (lf 1946329107) (lf 3359103) (lf 8560117993903508357140) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 819740897712504848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 963870381587300406) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 860285396771553322) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 963859940656201752) (lf 1044946171204288548) (lf 6107389979)) (node (lf 16980091037) (lf 1117015860944044048) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1135024762163740736) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 909835989198389318) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 7748461248061741924360) (lf 10000343173)) (node (lf 2214797329) (lf 981891933365026870) (lf 8560172059089269456956) (lf 2214797329)) (node (lf 43435877294091) (lf 819740901605031964) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846250155) (lf 747672311309844488) (lf 16846250155) (lf 16846250155))) (node (node (lf 42332338626565) (lf 3342685) (lf 7748479264659274694668) (lf 42332338626565)) (node (lf 25841409253391) (lf 981897981551394894) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241689621) (lf 1008908577555300398) (lf 6241689621) (lf 6241689621)) (node (lf 7986667575) (lf 945860935041040404) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 10939662403) (lf 8707754996888236507156) (lf 5838675991)) (node (lf 16711622839) (lf 119852807602192) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 1135007169977614390) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513899808129212) (lf 882810542271004722) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569883) (lf 85766403784732) (lf 8707745999584586399782) (lf 51131384569883)) (node (lf 581699) (lf 83567984361496) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 7896134315027861192776) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1062960575552520266) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8707745983091911983112) (lf 11208302727)) (node (lf 1400995) (lf 1008913531397734458) (lf 8117459212916736180292) (lf 1400995)) (node (lf 59928551710789) (lf 900805692481929244) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554371817700) (lf 990866691188293640) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154239495) (lf 3211625) (lf 8560280119092047478796) (lf 3154239495)) (node (lf 92487031319406406267060242) (lf 1135024766928781398) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798001593970114710) (lf 109958679560238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264484920) (lf 107764957872164) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 13745439023113) (lf 13086851088) (lf 882798990016725028) (lf 13745439023113)) (node (lf 67623924949035) (lf 981886979388424208) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 900822185156345914) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 909832140437930040) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 89620667564060) (lf 7453367404769078444074) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 837753098675372056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 963883575726948428) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 630578717038575624) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 747672307484622856) (lf 77978150488493595035746308)) (node (lf 270351) (lf 113260637044782) (lf 7231970454783723536440) (lf 270351)) (node (lf 7896134315035445444742) (lf 1008889885857775640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 981897975981359182) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13490004103) (lf 3359055) (lf 7305577262904345001996) (lf 13490004103)) (node (lf 1368201) (lf 13087146048) (lf 8707854103567829532742) (lf 1368201)) (node (lf 16040714439) (lf 8043744272225569259548) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 891789698409218060) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 3473785) (lf 7231889370199221420052) (lf 10403094675)) (node (lf 31339772698647) (lf 837753097467133968) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694811) (lf 1135030259721961518) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 882810541465698342) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 837759151089598488) (lf 1044938474622779428) (lf 10805780617)) (node (lf 1423205656265465914) (lf 138546787221520) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1585337444088922144) (lf 1135017065582231616) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 891820484734795844) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8560054936911655288840) (lf 1089541)) (node (lf 1564827) (lf 138549404860462) (lf 8117477220718175928376) (lf 1564827)) (node (lf 15638012103) (lf 85767007617052) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 105014501302310) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3424599) (lf 8117315066942334484492) (lf 11476770955)) (node (lf 12550758539) (lf 113262784528460) (lf 12550758539) (lf 12550758539)) (node (lf 63227757748243) (lf 100060658843694) (lf 63227757748243) (lf 63227757748243)) (node (lf 2072825) (lf 860285395295158292) (lf 2072825) (lf 2072825))) (node (node (lf 86321931657363) (lf 3473791) (lf 7453331363877431509012) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 85767007469584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1116992771199598646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 882798991828877354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 1008913529116033048) (lf 1062970465587003428) (lf 12550643867)) (node (lf 516151) (lf 6862891440528599253016) (lf 516151) (lf 516151)) (node (lf 942115) (lf 123152819290176) (lf 942115) (lf 942115)) (node (lf 3260681) (lf 945864779774967878) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7231970428395444469768) (lf 13221666949)) (node (lf 6509830161) (lf 1135007172595253302) (lf 8560181066288524214332) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 837755297698627612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 860290892048072712) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797112474236461066) (lf 3440993) (lf 8117450174931155845132) (lf 9887797112474236461066)) (node (lf 11142328850567594852390) (lf 113262784806990) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 186923151294484) (lf 109955995140142) (lf 186923151294484) (lf 186923151294484)) (node (lf 16712130743) (lf 1044940126843371540) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 89620666875920) (lf 8117513229723985657876) (lf 5838921751)) (node (lf 1515673) (lf 138546786975760) (lf 1515673) (lf 1515673)) (node (lf 6510321693) (lf 1008906379606097974) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 945860937054306354) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 85767007526940) (lf 8707755006783841157158) (lf 51129237020685)) (node (lf 1630403) (lf 83570400280600) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8265105225299742343240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1044950575089516626) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 8707754990291166740488) (lf 11208417415)) (node (lf 1315106069256880132) (lf 1135009371618508858) (lf 8117477227315245695044) (lf 1315106069256880132)) (node (lf 59928551710733) (lf 8265042150715703230492) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 1062924286098661384) (lf 7584210991) (lf 7584210991))) (node (node (lf 113259295359110) (lf 3539307) (lf 846758097832935444) (lf 113259295359110)) (node (lf 12550824083) (lf 1117012567442522202) (lf 12550824083) (lf 12550824083)) (node (lf 16711868617) (lf 123151745384494) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 108858027065380) (lf 2040055) (lf 2040055))) (node (node (lf 31337759285257) (lf 117660831105040) (lf 882803388063301668) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 109955995140112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 9298059835337991585850) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 1062954527768805432) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 1134996726765027356) (lf 8560181056392919564330) (lf 103914654638229)) (node (lf 47833655336967) (lf 900803493190172696) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 981902372551442508) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 7231754255613330292744) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 891787497707962376) (lf 1335429)) (node (lf 516123) (lf 119857706909742) (lf 8560136028093227171896) (lf 516123)) (node (lf 1646665) (lf 9298086838244058185752) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 1008923971792142422) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900803497552822404) (lf 3539279) (lf 8707529812508821061644) (lf 900803497552822404)) (node (lf 1515657) (lf 109956263641123) (lf 8707809069770579001418) (lf 1515657)) (node (lf 15101190345) (lf 8265123215508996046876) (lf 15101190345) (lf 15101190345)) (node (lf 2056435) (lf 945832893937762316) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 3219847) (lf 8560090972305744085012) (lf 14161207443)) (node (lf 65424633258023) (lf 927825091356721168) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825607806998102042) (lf 837769590544482358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315707) (lf 945860936248999974) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 83567380529176) (lf 945863679390810148) (lf 1946378259)) (node (lf 12685107357) (lf 981902372551442448) (lf 12685107357) (lf 12685107357)) (node (lf 17248821469) (lf 123151745384512) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 945863680263340100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 7305712368694143107080) (lf 4630585349)) (node (lf 1826967) (lf 100066497396790) (lf 8560235107285029503032) (lf 1826967)) (node (lf 13490495625) (lf 1008892084880785436) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 129755190755423) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476885643) (lf 3391835) (lf 6936804511016068513804) (lf 11476885643)) (node (lf 1548459) (lf 123158389325900) (lf 1548459) (lf 1548459)) (node (lf 1089990970954113218) (lf 100063074762798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 846758100181942292) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 10939293712) (lf 8707709960891962720276) (lf 10537345173)) (node (lf 66524279136281) (lf 1116978477548142608) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 8265042165009354391606) (lf 6510321755) (lf 6510321755)) (node (lf 16980599005) (lf 990896932791222314) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 1134996726496591896) (lf 6936804525309719674918) (lf 12550627467)) (node (lf 70922862567481) (lf 7600761203478323494936) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990885) (lf 138546787516480) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 1044943972181205062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 8117414143935113560072) (lf 1543577607)) (node (lf 15100813465) (lf 900827140340645946) (lf 8707773033276978577468) (lf 15100813465)) (node (lf 120410416439435) (lf 900805692213428252) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 882780300131205128) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537246853) (lf 3539297) (lf 7748524300655548481548) (lf 10537246853)) (node (lf 1466419) (lf 981902377450422358) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 119852807749678) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 105014500835364) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 100066497314832) (lf 846767993437601828) (lf 14429659287)) (node (lf 1531963) (lf 100060658843664) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 9298276005921082507318) (lf 8389369933) (lf 8389369933)) (node (lf 974959) (lf 1044932977064927282) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 927831143905607708) (lf 8707908129171172032550) (lf 85837127537679366701088780)) (node (lf 5167980613) (lf 819738699360550936) (lf 5167980613) (lf 5167980613)) (node (lf 7047258149) (lf 981894677446475848) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1044956072647655516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424585) (lf 8707773004689676255240) (lf 1122313)) (node (lf 30239724199943) (lf 10939367488) (lf 8560235113882099269700) (lf 30239724199943)) (node (lf 59929625468941) (lf 927827290380402716) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 76972189581324) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 990873288056274964) (lf 1224988445433233416)) (node (lf 1515699) (lf 123158389456992) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 1117005965339246638) (lf 15101141145) (lf 15101141145)) (node (lf 2040041) (lf 115455096930340) (lf 2040041) (lf 2040041))) (node (node (lf 10330428900450345598996) (lf 123158389325840) (lf 846777889042399268) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 136347495432208) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 102262098198586) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 891817742196850748) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 102265520603182) (lf 7231970451485188653106) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 1116976278525181976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1135024762163740748) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8559919828922833928200) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 7231790284410349322248) (lf 155653)) (node (lf 8117288054694580748428) (lf 13086752814) (lf 7453367409167124955186) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 8265042148516679974936) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 1117015860944044108) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133852209157) (lf 3293515) (lf 8707854069482969071624) (lf 40133852209157)) (node (lf 10847144907794593103878) (lf 117658683621440) (lf 7748542346939895201862) (lf 10847144907794593103878)) (node (lf 12249124504285601103884) (lf 1116978477548535836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132323242088) (lf 801717705861644300) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1543675923) (lf 3482023) (lf 7305658332095684329492) (lf 1543675923)) (node (lf 1515669) (lf 136352529055856) (lf 1515669) (lf 1515669)) (node (lf 136354475983000) (lf 1135024762163740718) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615723) (lf 129749620351012) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 138549404860432) (lf 990893079265738788) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1117002666804314128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 9298276008120105762874) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 990896933999181884) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3522863) (lf 6789149491433807593480) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 123158389325870) (lf 8117450199120411656248) (lf 86441664369572614215221262)) (node (lf 1477220814650114056) (lf 1116976278525575192) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712016103) (lf 9298167939321234718810) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033271307) (lf 3342675) (lf 882782497342259212) (lf 5033271307)) (node (lf 32438747488267) (lf 981894683016511560) (lf 8707854110164899299410) (lf 32438747488267)) (node (lf 15034073288) (lf 9298167905236374257692) (lf 15034073288) (lf 15034073288)) (node (lf 16846315731) (lf 1062954524816015372) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 3473789) (lf 7453313349478921994260) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1116976278524854288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 9297996782744185028662) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1044926379995160614) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 83567984533528) (lf 1044943972181000228) (lf 6107127827)) (node (lf 1548445) (lf 119854284357648) (lf 1548445) (lf 1548445)) (node (lf 876645) (lf 113257214492736) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1062957271447273535) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7231952413996934955016) (lf 4630683653)) (node (lf 2214830097) (lf 927841589735833654) (lf 7453367414664683094076) (lf 2214830097)) (node (lf 15638012041) (lf 819740898383806492) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 105012487553032) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3178845) (lf 8560117989505461846028) (lf 15944059559947)) (node (lf 1941693) (lf 138549404860492) (lf 1941693) (lf 1941693)) (node (lf 6241804357) (lf 102259682132014) (lf 6241804357) (lf 6241804357)) (node (lf 7986896951) (lf 891794096455729172) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910035) (lf 13086851107) (lf 8707745989688981749780) (lf 1677910035)) (node (lf 1405189058732695576) (lf 109955994992656) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8389369947) (lf 1008906378532192310) (lf 8389369947) (lf 8389369947)) (node (lf 16980484317) (lf 860288695843356722) (lf 16980484317) (lf 16980484317))) (node (node (lf 15944730714125) (lf 837759151358033948) (lf 7305793449980110340134) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 837753097467314200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 109958679593032) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 990902975072010314) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 7748515291257270468616) (lf 4765048839)) (node (lf 352291) (lf 963877535123947578) (lf 8707908141265799938108) (lf 352291)) (node (lf 1053962173196812426) (lf 85769423683612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314358860) (lf 945860934235734024) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3154255887) (lf 3309923) (lf 8560199054298754662412) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 117660831318102) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14430036119) (lf 109956263641134) (lf 14430036119) (lf 14430036119)) (node (lf 70926621024313) (lf 105015708942372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429905047) (lf 13086752784) (lf 801734195516096548) (lf 14429905047)) (node (lf 67624059232299) (lf 102258876825616) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218715) (lf 102262098100282) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 882810542673657912) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 981891931620196380) (lf 8560136020396645777450) (lf 86322065875085)) (node (lf 125357748953282) (lf 9297978751853001097240) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908965) (lf 1117002666804641864) (lf 1908965) (lf 1908965)) (node (lf 3277083) (lf 1062977068226936936) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 8117233999950018412552) (lf 155655)) (node (lf 8117414157133615890572) (lf 10939367470) (lf 8560181060790966075442) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 927825091357147160) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1135043453861691468) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143286557491204) (lf 3440973) (lf 6789068428839538032652) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 123156241842240) (lf 8560235114981610897478) (lf 15503515783)) (node (lf 13893198023) (lf 8265069172313467502620) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 882810539720867852) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 3375481) (lf 8707610881700160389140) (lf 5570256915)) (node (lf 31339772796967) (lf 702645106632753168) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1135026961187029038) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266875) (lf 860285396503117862) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805780629) (lf 107212584632344) (lf 891816085010481188) (lf 10805780629)) (node (lf 68723570860061) (lf 123151745384464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457348640) (lf 1008916274136809536) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8657838145) (lf 1062954528037240892) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3277107) (lf 6936741458422261956616) (lf 1335443)) (node (lf 1564833) (lf 136350381572142) (lf 8117459206319666413624) (lf 1564833)) (node (lf 1646791) (lf 837755296490569756) (lf 1646791) (lf 1646791)) (node (lf 16712016073) (lf 105012756471820) (lf 16712016073) (lf 16712016073))) (node (node (lf 80396297311661228071944203) (lf 3490133) (lf 1044912086343516172) (lf 80396297311661228071944203)) (node (lf 10994736881380318601250) (lf 109964249923656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7718232147) (lf 837769590141796398) (lf 7718232147) (lf 7718232147)) (node (lf 2040051) (lf 860278798225293332) (lf 2040051) (lf 2040051))) (node (node (lf 1946361877) (lf 3383707) (lf 8707691946493453205524) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 837755296490422288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 981884780365217846) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227553884) (lf 860288695306485802) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85232590957988797898440714) (lf 963877532842246168) (lf 1062960569982205988) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 1135030259721961488) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1008926169741606976) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 909835982755938374) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3309885) (lf 8117396129536604045320) (lf 13221568645)) (node (lf 4362346521) (lf 1008913531129298998) (lf 8707746011679214305340) (lf 4362346521)) (node (lf 58829174300683) (lf 9150404801462079504412) (lf 58829174300683) (lf 58829174300683)) (node (lf 15772246187) (lf 860280996443275272) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 3318163) (lf 8560136003903971360780) (lf 42333143965709)) (node (lf 61026049810471) (lf 1008919572671741987) (lf 61026049810471) (lf 61026049810471)) (node (lf 186923151409220) (lf 102262098051118) (lf 186923151409220) (lf 186923151409220)) (node (lf 16712130803) (lf 945837291984273428) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 138549404860483) (lf 8117477200926966628372) (lf 3691175955)) (node (lf 12416639129) (lf 123151745138704) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605853) (lf 8265069186607118663734) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 882803389875388466) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 107212853215260) (lf 7453376409769309945894) (lf 18143888187405)) (node (lf 614467) (lf 963853888912736280) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 8043708267617806041160) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1062960569982378058) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 7453376393276635529224) (lf 13355786375)) (node (lf 1466531) (lf 102265521045562) (lf 8560181070686570725444) (lf 1466531)) (node (lf 42336231399437) (lf 7600959364060951412764) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1044940126038065160) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3228009) (lf 8707854071681992327180) (lf 5301985295)) (node (lf 12550856883) (lf 1008926176385433690) (lf 12550856883) (lf 12550856883)) (node (lf 15101255881) (lf 1117002666804314158) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259417144) (lf 107758515421220) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759301641) (lf 113260637044752) (lf 909820588183601188) (lf 31337759301641)) (node (lf 67623924949019) (lf 102262098051088) (lf 67623924949019) (lf 67623924949019)) (node (lf 138553499295962) (lf 8265042167208377647162) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056383) (lf 945860937456959544) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 107212853608476) (lf 8117450191423830261802) (lf 121506572230797)) (node (lf 125357547602052) (lf 837753101091291160) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876165) (lf 981897974504865868) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 6124949611188743929864) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 828737101985251336) (lf 1106053)) (node (lf 778273) (lf 113262784528430) (lf 7305757431078695960632) (lf 778273)) (node (lf 8486430125394151096454) (lf 83570400526360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 9298140911126400680014) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10268778629) (lf 3408207) (lf 7453151215494289850380) (lf 10268778629)) (node (lf 1908903) (lf 136350381572160) (lf 8707908146763358076998) (lf 1908903)) (node (lf 13893165199) (lf 8265105201110486532124) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 909832137485139980) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 3506553) (lf 8560054943508725055508) (lf 12013707411)) (node (lf 65424767508519) (lf 83567178874896) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961290) (lf 136347495825454) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 882796792805621798) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 878304192119652376) (lf 1062952873400696868) (lf 12416458905)) (node (lf 1423205656064114716) (lf 963883575726948368) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843421) (lf 113254932774976) (lf 1843421) (lf 1843421)) (node (lf 141304157634784) (lf 909834889686761540) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 872488965) (lf 3424567) (lf 8707628889501600137224) (lf 872488965)) (node (lf 1826971) (lf 138551552344110) (lf 8560199078488010473528) (lf 1826971)) (node (lf 13490512009) (lf 927827290380156956) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 107764958093380) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3473751) (lf 8560036924712169029644) (lf 13624254603)) (node (lf 15772115115) (lf 117660831105100) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 963870381587218478) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2040037) (lf 801722103908155412) (lf 2040037) (lf 2040037))) (node (node (lf 10268876947) (lf 3506559) (lf 7748479269057321205780) (lf 10268876947)) (node (lf 1515577) (lf 981870486713761808) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1135007169977516086) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050138345532) (lf 891817740988891178) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698127515) (lf 89620399128600) (lf 1062977062656868388) (lf 14698127515)) (node (lf 516143) (lf 702645109048705048) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1117015860944044096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 990900782491205702) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882786900221427845) (lf 3408193) (lf 7305757404690416893960) (lf 882786900221427845)) (node (lf 6510092321) (lf 102265520652346) (lf 8707755018878469062716) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 8264979100320919928860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712141) (lf 846751503112175624) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474035109892) (lf 3473761) (lf 8560172032700990390284) (lf 9887797112474035109892)) (node (lf 11142328850567594852366) (lf 1117005970372755534) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 5100797998) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1044916484390510612) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 107212852920336) (lf 8560235087493820203028) (lf 10268893331)) (node (lf 2039993) (lf 837769590141796368) (lf 2039993) (lf 2039993)) (node (lf 68725987057741) (lf 9150593966940080570422) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 990896933328093234) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 89620667269148) (lf 8117477210822571278374) (lf 51131384569877)) (node (lf 1663171) (lf 1116976278525034520) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 963880278936961096) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1044950569250971730) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 7748542312855034740744) (lf 13355901063)) (node (lf 1315106069256880132) (lf 109962102112320) (lf 8560199085085080240196) (lf 1315106069256880132)) (node (lf 59929625468997) (lf 900805694897848348) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 860268902083624972) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3178861) (lf 882786895388770324) (lf 9346855575561)) (node (lf 16308986035) (lf 1135026963804553306) (lf 16308986035) (lf 16308986035)) (node (lf 14430052505) (lf 7516815406) (lf 14430052505) (lf 14430052505)) (node (lf 16712130745) (lf 111063492804644) (lf 16712130745) (lf 16712130745))) (node (node (lf 31338296188937) (lf 119857706909712) (lf 909824986230177828) (lf 31338296188937)) (node (lf 103916399648923) (lf 5100797968) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 963872580610654266) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 882808885621547068) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 1135014318951071772) (lf 8560199070791429079082) (lf 121506840682645)) (node (lf 56630687948871) (lf 83567984508952) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1008923970718318668) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 7305541231908302716936) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 945830694041714696) (lf 1597573)) (node (lf 778267) (lf 119859854393390) (lf 8707709980683172020280) (lf 778267)) (node (lf 57729259987013) (lf 8265123213309972791320) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 9298167937122211463254) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1138699) (lf 3162451) (lf 747674506507878412) (lf 1138699)) (node (lf 1908921) (lf 109962102145096) (lf 8560280153176907939914) (lf 1908921)) (node (lf 15034073288) (lf 981870488190664732) (lf 15034073288) (lf 15034073288)) (node (lf 1990867) (lf 990896930777956364) (lf 1990867) (lf 1990867))) (node (node (lf 12013756563) (lf 3375485) (lf 8707664924895688933396) (lf 12013756563)) (node (lf 65424633258007) (lf 963853888912556048) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 7379535399074901999670) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 945847187588923430) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 107212584779800) (lf 990899676335603748) (lf 1946378251)) (node (lf 16980091067) (lf 1008923970718318608) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 7516815424) (lf 15101304993) (lf 15101304993)) (node (lf 3219847) (lf 990899682979577924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 7748434226463977652232) (lf 1409392645)) (node (lf 1564815) (lf 107214598045750) (lf 8560280143281303289912) (lf 1564815)) (node (lf 15638012101) (lf 85769423536156) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 860264503768612872) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3440987) (lf 7231952416195958210572) (lf 13624369291)) (node (lf 1400973) (lf 10939662412) (lf 1400973) (lf 1400973)) (node (lf 981902380672499858) (lf 1116992771199516718) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 882786895388991508) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268876933) (lf 107212852977692) (lf 7305793440084505690132) (lf 10268876933)) (node (lf 66524816023577) (lf 1134992876326060048) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555817037) (lf 900819988549009462) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598973) (lf 1044940128319766570) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698111115) (lf 89620667023388) (lf 7231952430489609371686) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 702645112269930520) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 1135043453861691456) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1062958376529264710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8560136001704948105224) (lf 2617319431)) (node (lf 123156108116120) (lf 102265520750650) (lf 8117513251714218213436) (lf 123156108116120)) (node (lf 129206509461643) (lf 85767007764508) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 891817738707189768) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771370446980) (lf 3162467) (lf 8117459182130410602508) (lf 85771370446980)) (node (lf 32439284424723) (lf 981902379597906006) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430134471) (lf 123151745286190) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 91265840758820) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 107214597963792) (lf 882796790993436708) (lf 12282159251)) (node (lf 33539064487979) (lf 1008906378532012048) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241755165) (lf 900822184887844922) (lf 6241755165) (lf 6241755165)) (node (lf 974943) (lf 1062954527366152242) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 927848736091652124) (lf 6936777505910978658346) (lf 85837127663781805736280084)) (node (lf 6778593349) (lf 7379517368183718068248) (lf 6778593349) (lf 6778593349)) (node (lf 7315693637) (lf 9298140907827865796680) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 1044956066809110620) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3457353) (lf 8117513223126915891208) (lf 13745036271623)) (node (lf 56628540203047) (lf 5100822592) (lf 8707809066472044118084) (lf 56628540203047)) (node (lf 12249124504285601153092) (lf 963856087936237596) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407344877774) (lf 860278797688422412) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1224996691971784716) (lf 3375473) (lf 1044916484390027284) (lf 1224996691971784716)) (node (lf 12685041813) (lf 1117015865977405536) (lf 12685041813) (lf 12685041813)) (node (lf 16711950489) (lf 981902372551442478) (lf 16711950489) (lf 16711950489)) (node (lf 2039993) (lf 120959097602084) (lf 2039993) (lf 2039993))) (node (node (lf 10330428896601853558792) (lf 10939662352) (lf 882806686598234148) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 138546787123216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 1116994970222952506) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 891816086688284732) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 107214866432046) (lf 8117414167024857743410) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1134990677303099416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1008926169741606988) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 8707493781512778776584) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 7305577260705321746440) (lf 286725)) (node (lf 8117414157133615939732) (lf 109962102112302) (lf 8117450195821876772914) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 900803495874592792) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 1135030259721961548) (lf 16040911015) (lf 16040911015))) (node (node (lf 40133852274697) (lf 3342667) (lf 8707908112678497615880) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 117660831105088) (lf 8560199086184591867974) (lf 10847144912192639614982)) (node (lf 1695823) (lf 1134992876326453276) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 860288693293219852) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 3506545) (lf 7453232284685629177876) (lf 3422724115)) (node (lf 1548437) (lf 138549404860528) (lf 1548437) (lf 1548437)) (node (lf 136353804779672) (lf 1008926169741606958) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615707) (lf 129755190755364) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 138551552344080) (lf 1044936275599491108) (lf 10268893321)) (node (lf 1548349) (lf 1135017065582231568) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 109956263641152) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 990895278490615868) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3162419) (lf 7231871349203642138632) (lf 1204363)) (node (lf 1319067) (lf 10939662382) (lf 8560172056890246201400) (lf 1319067)) (node (lf 1477237857281671176) (lf 1134990677303492632) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638257865) (lf 1117015860944175200) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885902347) (lf 3391829) (lf 891789696731217932) (lf 2885902347)) (node (lf 58827831894059) (lf 1008916278633300040) (lf 8707908153360427843666) (lf 58827831894059)) (node (lf 1835208) (lf 1116978477548830748) (lf 1835208) (lf 1835208)) (node (lf 16846315699) (lf 1062926485121916940) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 3506557) (lf 7748461254658811691028) (lf 15944596496403)) (node (lf 100617327796375) (lf 1134990677302771728) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 900819985864589366) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 1062954526560845862) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959644171) (lf 107212584878104) (lf 1062958370958917668) (lf 3959644171)) (node (lf 2072765) (lf 1135026961187029008) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 1135020364117164096) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1062957277017636932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 7305739390291907379208) (lf 4630814725)) (node (lf 4362346525) (lf 927848737836482614) (lf 7748515319844572790844) (lf 4362346525)) (node (lf 1663051) (lf 7379517370382741323804) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 74773166325768) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3277149) (lf 8707691942095406694412) (lf 42332338626571)) (node (lf 1941645) (lf 138551552344140) (lf 1941645) (lf 1941645)) (node (lf 6241804309) (lf 927843783054671918) (lf 6241804309) (lf 6241804309)) (node (lf 7986798679) (lf 909832138022010900) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910023) (lf 10939367491) (lf 8117459186528457113620) (lf 1677910023)) (node (lf 1515703) (lf 5100650512) (lf 1515703) (lf 1515703)) (node (lf 6241869853) (lf 100063074943030) (lf 6241869853) (lf 6241869853)) (node (lf 16980484285) (lf 828760194346844210) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537051025429) (lf 878304192388087836) (lf 8117450189224807006246) (lf 33537051025429)) (node (lf 1597507) (lf 83567179055128) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1117002666804346952) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 1044946177043005514) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 8117450172732132589576) (lf 9597689991)) (node (lf 417827) (lf 981891933633462330) (lf 7453376426261984362564) (lf 417827)) (node (lf 8634058124478159274122) (lf 1116978477548437532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 945830694914506760) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 3342691) (lf 8707773006888699510796) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 1117010368419266646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650839) (lf 963880277192015918) (lf 16577650839) (lf 16577650839)) (node (lf 1693423836756623464) (lf 105015977410596) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 7896026202252887867526) (lf 109964249595920) (lf 828755793682972708) (lf 7896026202252887867526)) (node (lf 67624059232283) (lf 900822184887795728) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890977949) (lf 1116994970222854202) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 882806688410271800) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 1008895937198424092) (lf 8707709972986590625834) (lf 103914386186389)) (node (lf 109964384813188) (lf 837753097870065688) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241477) (lf 1135017065582559304) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 1062977062656868447) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 8559955857719852957704) (lf 548871)) (node (lf 270363) (lf 5100822574) (lf 8117477217419641045042) (lf 270363)) (node (lf 127007486173319) (lf 963853888912982040) (lf 127007486173319) (lf 127007486173319)) (node (lf 9076870068535266164902) (lf 8043744299713359953998) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143287027277828) (lf 3457357) (lf 6936642381429482881036) (lf 9740205143287027277828)) (node (lf 1035927981061849222) (lf 123158389325888) (lf 8707809067571555745862) (lf 1035927981061849222)) (node (lf 16040714443) (lf 927827292662120476) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 882782499154460684) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3424633) (lf 6789167512429386874900) (lf 5570453523)) (node (lf 31339772796951) (lf 83565970915344) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072694859) (lf 123152819290158) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 860288695038050342) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876937) (lf 819744752580083736) (lf 945859281344233508) (lf 10268876937)) (node (lf 68723839311901) (lf 7516815376) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 109958679560256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 1062952873400983612) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3309875) (lf 7231889363602151653384) (lf 1597587)) (node (lf 1269911) (lf 136347495456814) (lf 8560181064089500958776) (lf 1269911)) (node (lf 15638012103) (lf 85766202310684) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 105013293342740) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9597722763) (lf 3359063) (lf 1062926485121433612) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 1117002671837872200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839151123) (lf 100059853537326) (lf 5839151123) (lf 5839151123)) (node (lf 2072819) (lf 747678908379611156) (lf 2072819) (lf 2072819))) (node (node (lf 1677893637) (lf 3408255) (lf 7231970434992514236436) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 85766202163216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1008906378532094006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553852) (lf 860290894329774122) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537361555) (lf 981891931351760920) (lf 990907372917112868) (lf 10537361555)) (node (lf 532543) (lf 702645107840745496) (lf 532543) (lf 532543)) (node (lf 876611) (lf 1117012562409111616) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 945864778902454335) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3326269) (lf 8560117987306438590472) (lf 10000375941)) (node (lf 6509830169) (lf 100066497790006) (lf 7748524327043827548220) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 837755296893321244) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 860285394489851912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 7305793435686459179020) (lf 9887580933094851559428)) (node (lf 61026049810447) (lf 1008919579315667022) (lf 61026049810447) (lf 61026049810447)) (node (lf 1531274456344330260) (lf 1116994970222805038) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16712130791) (lf 990896931314827284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 89620398407696) (lf 8560199058696801173524) (lf 5838659603)) (node (lf 16711622839) (lf 7516569616) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 963870383332311094) (lf 6510321741) (lf 6510321741)) (node (lf 1056887) (lf 891817741525762098) (lf 1056887) (lf 1056887))) (node (node (lf 33537319477269) (lf 900809546141335580) (lf 7748524314949199642662) (lf 33537319477269)) (node (lf 680003) (lf 981868287690653720) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8265069196502723313736) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 990907379560972370) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 7748524298456525225992) (lf 11208351879)) (node (lf 160531180961796) (lf 107214866874426) (lf 8707755023276515573828) (lf 160531180961796)) (node (lf 59929625469003) (lf 7896107269240841109532) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 1044909887320743944) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3309929) (lf 8707908114877520871436) (lf 13892706443)) (node (lf 12282388627) (lf 119857707090010) (lf 12282388627) (lf 12282388627)) (node (lf 16711950551) (lf 1135017065582231598) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756508728) (lf 122608700391460) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 18143619751945) (lf 113262784528400) (lf 1062942977795899428) (lf 18143619751945)) (node (lf 67623924883483) (lf 1116994970222805008) (lf 67623924883483) (lf 67623924883483)) (node (lf 123160135155868) (lf 900822187572265018) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023663) (lf 990896933730746424) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 1116982328255512604) (lf 8560172049193664806954) (lf 121508719730843)) (node (lf 1630279) (lf 9150422813661565763608) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1008919572671742028) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 6789032397843495747592) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 846751500763168776) (lf 1138821)) (node (lf 221207) (lf 117658683621422) (lf 7748479288848530505784) (lf 221207)) (node (lf 8486466154191170060422) (lf 1116976278525280280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 9298167932724164952142) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004101) (lf 3457359) (lf 7748299120674179547148) (lf 13490004101)) (node (lf 12416508041) (lf 138549404860480) (lf 8117513259410799607882) (lf 12416508041)) (node (lf 16040714383) (lf 963856089681149980) (lf 16040714383) (lf 16040714383)) (node (lf 7718199347) (lf 909804096918732812) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3539321) (lf 6936777493816350752788) (lf 14161191059)) (node (lf 65424767508503) (lf 900803493189845008) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961242) (lf 138546787516462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 891817740720455718) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 83567178965016) (lf 891820483057057828) (lf 6789122479188201341064)) (node (lf 1423205656265465884) (lf 113257214492688) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 17248821469) (lf 117653516156992) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 909834883244310596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 6936777487219280986120) (lf 1409359877)) (node (lf 1237135) (lf 837769597188259894) (lf 8707773031077955321912) (lf 1237135)) (node (lf 1646789) (lf 963856087935991836) (lf 1646789) (lf 1646789)) (node (lf 8255266859) (lf 120959097626716) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3490135) (lf 6936777489418304241676) (lf 11476787339)) (node (lf 15771984011) (lf 119859854393420) (lf 15771984011) (lf 15771984011)) (node (lf 133605361377491) (lf 981884780365135918) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072805) (lf 860288693830090772) (lf 2072805) (lf 2072805))) (node (node (lf 10537312403) (lf 3539327) (lf 8117414150532183326740) (lf 10537312403)) (node (lf 35737953558553) (lf 1008892084880637968) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 900819986133090358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498287898684) (lf 909832139498405930) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550627475) (lf 107212585173016) (lf 6936741474914936373286) (lf 12550627475)) (node (lf 1564859) (lf 7379400274593406222360) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1135030259721961536) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 990900776048754758) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3440961) (lf 7453331357280361742344) (lf 1105927)) (node (lf 10805813401) (lf 107214866481210) (lf 8117477222917199183932) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 837755300114546716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 882780298319224840) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797112474236461060) (lf 3490145) (lf 8707745985290935238668) (lf 9887797112474236461060)) (node (lf 11142328850567594819598) (lf 1135020366734786638) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12617996332616565440534) (lf 113254932676654) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 1062954525352886292) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 10939121680) (lf 8560280123490093989908) (lf 10268893319)) (node (lf 16711622809) (lf 100059853537296) (lf 16711622809) (lf 16711622809)) (node (lf 53332555702301) (lf 9298167919530025418806) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 990889780932476978) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 85767007789084) (lf 8560199068592405823526) (lf 51131384569869)) (node (lf 1728707) (lf 1134990677302951960) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 9298122893429356281928) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 1062964973599031378) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 8117477194329896861704) (lf 13356032135)) (node (lf 1315106069256880132) (lf 109964249595968) (lf 8707773037675025088580) (lf 1315106069256880132)) (node (lf 51132458639373) (lf 9150485866255372320796) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 666609717040283660) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3244397) (lf 891794094777729044) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 1135026965952036954) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868569) (lf 136347495530542) (lf 16711868569) (lf 16711868569)) (node (lf 17249018089) (lf 111057050353700) (lf 17249018089) (lf 17249018089))) (node (node (lf 84626873552489231146975240) (lf 119859854393360) (lf 990889780730806308) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 123151745286160) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499295900) (lf 981886979388571706) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445859000902036996286) (lf 882810542942093372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 100066497314862) (lf 6936804531906789441586) (lf 121506840682637)) (node (lf 47834057990151) (lf 1008889885857677336) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 117655261069388) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 7453115184498247565320) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 990866690986508296) (lf 1138823)) (node (lf 188431) (lf 123151745138723) (lf 7305793459875714990136) (lf 188431)) (node (lf 40136939708425) (lf 1008889886931681304) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1117010363386036310) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1006739467) (lf 3195219) (lf 801717702841630732) (lf 1006739467)) (node (lf 1908873) (lf 109956263641155) (lf 8707854105766852788298) (lf 1908873)) (node (lf 15034073288) (lf 9150566931048665137180) (lf 15034073288) (lf 15034073288)) (node (lf 1990835) (lf 990868890211549196) (lf 1990835) (lf 1990835))) (node (node (lf 14161240211) (lf 3391869) (lf 6936804515414115024916) (lf 14161240211)) (node (lf 65424633159703) (lf 981868287690473488) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 837769591349788726) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 990896932522786854) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 900827138058944536) (lf 1044942872669356068) (lf 3959660571)) (node (lf 12685107357) (lf 117655261069328) (lf 12685107357) (lf 12685107357)) (node (lf 2105569) (lf 136347495530560) (lf 2105569) (lf 2105569)) (node (lf 3227907) (lf 990899676537126980) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8117369107938839773192) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 900827140072210486) (lf 8707854095871248138296) (lf 8191210140627507527822)) (node (lf 13490495625) (lf 1116978477548290076) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 630578720997998600) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3473755) (lf 7305739392490930634764) (lf 13624500363)) (node (lf 1941675) (lf 13087146060) (lf 1941675) (lf 1941675)) (node (lf 1089988771729391762) (lf 1135007169977434158) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 882810540257738772) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 10939293742) (lf 7453367392674450538516) (lf 10537312389)) (node (lf 1405158271937331224) (lf 100059182383120) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725987057755) (lf 9150485880549023481910) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 1044928579018416170) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698373275) (lf 107212853067804) (lf 7231970444888118886438) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 9150287705672744402968) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 963880277192048712) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062958370959122502) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707709954294892953608) (lf 4764803079)) (node (lf 1335331) (lf 107214866579514) (lf 8560235109484052758588) (lf 1335331)) (node (lf 1053962173398212802) (lf 927827290380304412) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429734148749317144652) (lf 891787499385962504) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 3195235) (lf 8560181039900245147660) (lf 1171471)) (node (lf 63225878470707) (lf 1008923975214694486) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 7516717102) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 105014769303588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 102265520603152) (lf 891803990382395428) (lf 14429642899)) (node (lf 33539064487963) (lf 100063074762768) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 102259682181178) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 1062947375842844722) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 963859940924637212) (lf 7231952432688632627242) (lf 85837127663781805736280076)) (node (lf 4899512325) (lf 819738700165857304) (lf 4899512325) (lf 4899512325)) (node (lf 7315693605) (lf 1008916275210747976) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 1062970471157170268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209159) (lf 3162443) (lf 8560235080896750436360) (lf 40133852209159)) (node (lf 56628003266567) (lf 13086851136) (lf 8560280149878373056580) (lf 56628003266567)) (node (lf 12249052438445024641036) (lf 981870486714155036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856946281) (lf 860280996711710732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 1062930883167944724) (lf 1224996691971784712)) (node (lf 1548467) (lf 1135030262339436640) (lf 1548467) (lf 1548467)) (node (lf 16711753881) (lf 1008923970718318638) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 120952655151140) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598984) (lf 13087146000) (lf 891813885987192868) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 109956263641104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1135009369000869946) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 909832140706365500) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730837) (lf 4295344163) (lf 8560136024794692288562) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 900803493458673688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1117012562409111628) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 666607514057605128) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfa87cd0f9233643d4263919c8b2715e42c943eb809a0faa9cbc3b902b20caa9cac2490aa615e43c2858f0dce4e4e469890f9222243a9c8c5790492154c2c7538fa71e4e440ea81d71fd14e4680681d11ff14e3e8018ff103a6416a25fc6a9097d4e360d880d9040512fe09084bea197432c84784c921914e2e2bc878d0b1e4c9c1e1510987aa19342e950b3a21242cc0e891c087030edc1c05389844e08bc0cb5387a6fa095c1178206a70b045c26053838eca18f43a553818b06161425d537f8c16181c3bb42e784ce0b9a9bec257032d4dee1eb8117097d425e262913503ae425a9bcc4c924b943ee38b8380a1f34de487c84c521f54de626584c9235d35f66cf8c85071235f29bbc3d7097d4dd62fa805f0c3e4dce046937191de1ed646687b4a5ff0f4c21986010829206e97f881aa6df039416b536d8bf21a4418d85b5050e1e9c4734383876e0e0a9b5c3b70e2e0e0a9b4c1b304114d9e2b584a6a6cb1dec39853638bb2187a9b0c26501460ac29afd35f26c2434c23590eca6c34d7c9b0846921ad4d86237935fa1ce438c23a90d0a6bb1df439852d9879a18e496c9356a6b711c42369280a6b30edc34d869f06fd4d5e13280ab056121a646688688fab23343ea48e188ea11dc7fe48158b82170c39147c98b7216ec39146c584a61e242bc8673076a03941ad88cf11aa24b448287f1103624ac3e4890326aa0b5c07e80ff0d121a2c15185f700ba028c01a86350bae0ac440c8815119a242c3d188e11016004c2da8287029a1b14112876103321c041c153558ce60ed407282d4a6a71df4383865b0a921ccc3449351923e248447f534f8f020f022c8c5790f1216429a6c3e30cb61872003c0d9000e01bc018534b8bbe18d413280a304ee0abc40887faa6934ccc3c78776a68f02ac15748279232209a355c5d30d5619aa190c3b306414d163d78862a64b0ebc992534380760f8a9a0c0b508c14cfe0da81b108c14cf6429933b925a206a99cc5790b22076c99bc8d10fd324843f45335a5fe224a999c7130e22174a998c0b508c54cbe10c80fca65b1c542b4874aa65719cc3455329816a1192993c85b11af236446b532584aa0f12991c70f03560dc2106c583076e1c843bb420b8416089c106530d8b6a4c3433142758bb609d2990c5fb00ca0ffa98fd2b5263b022c98dc7fd0f5f246c3d753198092037298bc05f02d2023298ac48709414c4e47b87fea62322bc49687d6a61f1e64430530d91ea246446e427184c209c213bc261007e09da985c6330cbd4c2631a865ea60f0f8c331930590ca23de48588f68f4b21a43d292fd90064ad297cc1fd25ef013c06e52f58dba059419752e781624b9a977c7fb256921fe43f891910c14bb643f89190ff509ce02082650bc209ca973c01f002e02bc04d818b030608fa957c249044a163c3f8892d119d45ae48f89210f891f4e40088fb0fa53bbe37886f70eed2216376886f8fbe236448a48078e2a14ca332c3d5100d198633285a50cc12026319846f0cc5201e32680bf08c51e7638f837e87d316a430e41138226044411f40018066000496d92ef007600e497a40098c3e4be44034001910a0394041808101ce037c977800125ee00221f3c3d107cd002601d8039006e43d47758eef006645ac97688130f3a202443792fd25ce45748cb83d3000e10b4618400187d20002003c1e503e2036411f8111000d000601c803b22d64bb4409879d1012467c98380012609001e13480dd006207949574001807600e4003800100120a148cb85ef085e18bc25384fd17914c1e01c803b0bca467a957c1f1255d4c1614a915c901f05641a481968f4f1e9c40740098012001c00085fb050a0ff4981c80d10eb233443a53018ec21a2c49592ff925a23f2436c91910fd1e663cc886ca5fb001c00085f705094bee43692f9923223a2447c905111d221644292f780664b6a8b6c6350c6645b2408c91910212216977803b0072221497ac2c72341221607380e503864bbc01c803b0066002400180dd22d602d431a92ed233220643d2888508a6115c237850b233a4bce2ca856ea5e31cac33143ed8bd60fb2977c039006a00ec85283d100660fb401c8035007617b485252ed800e000c31a82ae9143056c11f47a18f422282973c00900024b762fa83fc91d71e7447543e980664b741f492e6a5bb00ec01c80330bce4b72416c7a110594bae3ce886ea2d70af48b552e987a20faa414c809123620a2973c03b007200cc8cf92e587a20fb296cc45325b22062971c77d0d154b8648d8808a5bf179c1f4c3d108720fa296ed19f25b70f442f683eca5b31e9444252d79012246c40952d58f061ba2969c919100d4b4641592cf92162052966c10125972354964c9050f914b1e0af816300614b160b0815d00614b0e0ab815500614b0638a81b50a651eae07280fe87870ebc1e147a98ce61e242bd80e504a6164446788d50f561ea445c87c91206146407e84730d114afe114822f041148ce95f922508da48ca95fc47108ee488295ec1b1036a119291bd2bd246e11e491052bd88e611b491452bb87aa0f4495d925b08f2491295dc47308da493295cc269004a171414752b7845608c410452b584c209ca959c4ab15694ac603792af80e608fa956d2ad255e00d401c9088a55f4ab47ff803f1fd14ab601b803d00863faa955c2550781) (ReplayFast.packedGroup 6 0x192c15c542d8e2a15943a552ef8f2e4bbaa15c0e50ce64aaa9f3c38f27cd50a69a780fca84f039407e54258ab2508e3bf93c0a80b0e3ca025421848a154c9c548a18b0a2282a0fc78107861ccca0ec8f310a904ce09c81330061506e04380fea83309541c3938aa7434e8434453f18ce64fc2a0bc05107cd4fc63c593f0a82b1f6c3e3541384324fcaa08c80510d5503e9658592a81b4cec3e1540b846e065a28cc70f08921462a04d2c50661501e076848aa80b091c2ac938aa8071c8429b5401825a05ea9ffc6cb27fb054c26d53fb91a223cc39853f982b20cba364c8270fee0b9c364866f11b94f3633893cca7ef039c24584210d154fd607293f387864f4c07e53f1a7ae4f1434453ef8e661fbe3f78928a7db06ac28c53eb82b20cc29a1d34327814cbe99781dea7d317ac1f253e78f020f0a9f2c1b50a694f8e3388488a7c3183420b53df8bbe4f769de93dba626198a9ecc1bf0e4214d2346c12d03b91a1e34687510d0d4f5e12393d58f160f0a9e9c7cb10b54f463c683c2a79f235c41153cd81ce12229e5c8fb0d154f260ef933727814f1e38a8534a78b217448453a1a6da164a9ccc7df10b54dd60d087070956145a9b7d3c126db235c483535ba12e03fa9a7c8930f854d3633b82d6a68f1c1c28b53438e6623cc4685339a77e4c7e96580fea60f1ee446752dd80ce01a411f52d980261fca966d2cd277d4abe11288e2a55703f434490978f9a242249bc0e701fd1b161db86c4926b175c9a64007809e001a355c5e90d5524ce2bc92ae92630f2498347a98a7a1ea2497c6bf274124b6131936c9257132c84b492188424dd248fc2492671246e01c931e8b1f1e142c749198af64e62488c47326b5242e05592d8920b0ed49b74903875e4d3a46cc3c92685233631c934691830f2c96e427584c209d2171c26705c509be130826e878b0ebc1e242d5876a0b52156c26505590ac613282b0855f09941574457879a115a3d5c2510f550fe61e583f887ff0f2c1ff432387660c8a143c263050d0a0e1318282850b098c142428184c60a0216bc3b505ad0b461da82d088a70f34229432587660c9216cc3b505b10b4e1da82d28557099415542eb84ce0baa174c26705d10b9613382e490bf0ebc95543c1875e0f021dfc3af077d0ef61d783bc87c70f241f143fb87960fea1fec3cb07f910061e58400896b0f3c25a45198af61462244c57f091114562bd85148fcb217c3f240ad90be02b242ec85f10b9209642f88248fc3217c3f047cd90be1f32112c8d9044922b646c88ac8fdb23643f6489191b2224244cc8d91131214646c88c08f9723643e547df91b21f7a427c851109d201642888048f8321443e047b790a21eda418c8511061004e46680129193233446447bf919a1efa451c8cd114523ee4828902912f241444b487d920a21f2410c905104122a648888a891672444459487b922221ea479c921123d22ee49088ba914f2484453488b9242222a420c9211081237649688dc8f7324b43dc48b9925a22e2457c92d115d224e4968892907f24b441f4833925a20ca3d1c8fb0f45231e47d88c6909723ec425483b91f620ea0d6c90b0359220e48588829093242c42447bd92161ef241cc91b10711fde48c87f68f2f24643cb489d923222723b0c9330ec1239e49b876091cb24bc3b048e3926a1d8246fc9310ec1237649587608c7723cc31d45b591c616d23fcc8df0b691fde46e85b48feb239c2da47f391ca16d2112c7f704491fc63fa82248fcb1fe411247e38fe608923dcc7f1044906b63f181ac8f471f940d640ad8f7202b2009c7a300251e7e3cf80128f371e6c00947978f2e004a9e1c7090e614b9602992e486e30ec41b8437387620dca28dc57b0a35145e2bd851689b315f426c44d78afa135a26dc57d09b5122e2bf848a88a30f342284455879a1152227c3cd089d4f062bc858e8b1715e42c5458d8af216321f6c3d107d94ec62c193b0a75709549d5519b876e466a1f5c3d107d5201e2c18806a7071dac9c1510984d6442287dc3b721f54e161eb9384a77f094c2c853258f1a4c929abc63926ad4cfe1ea933ea6830f549a0532987aa4ca29dec5df04ed4c8e1d89322a6630f54998532187964c829ddc05125c91e761db879ca58315a496044998b0e1262297c5830a5d0f961e883e488cf0f54233446187aa118222fc3d508bd0cb61dc832c86630ee4198433387720cca25dc3d709750e161db838486ff0edc1bf437d876e0df2147c269051d130e1eb84c2897b0f5c25e441787a6105a275c58509d50cae1dc832a865f0ee419742f784da0bda15cc26b057110661e98418882b0f4c20a441187a61042209c3d30825118e1ea846288cb0f5423244c187ae130229bc5830a6d14ce2c185328a63160c29845358b0614d295ec3d525794ebe1e993aea7030f5c9c052f587724bd296fc05125bd4ee602992daa76f05ec9dac8d30fb724443ed48b791b222da41ac91110694ece037823ea76306f440353af80ee183420c53ad84da1c5c38882f6a75715e43c6858ea7531e342a9812d27224cdc9d253a787124e9a25fc3d7097d4e9e2a9939aa74b091c1c493a3833e07729d0c7850afa4e6425588b9117624b449088cf1162163c10884d8a73f1e142a99391273b092446d81dd0fdf217c3f7539b84aa4e2a9ccc1ab0e1e12ac28b519b8e2e)) (q (ReplayFast.packedGroup 6 0x11e49b080eb0996198ca93865f07c6034438481cd084603fc8b5935c9c670d841628f1093970d8415d8f1086c3064409283b7045a08cc1c395131e1a553473e820303a2313c1ae8f0b057e544c7868191024a08b411983872a9a080c1db8e7d03a2313c1ae83610772311416f8edb06223c8c2ed8043256a20044258397139630bc3fd82611c660eb479395250e521fdc2f885f32a550fb61db864307da005c15c554daa263c34aa8835d2a9955460c88125070e544c1848edb06223c8c2ed8043256a200442583b7072204b4aa7c35317cd553615e8f0aaa270c4417d95371e36064426495131e25551e2f693baaa5b39f41638f2683233ab41828f0f06223c8caa386e30dca0c0478683071e2238cc1db83ad07720644aa5954d0676346c1b0835d2a5a34c2aa6c3b7075a2f9c1b0835d2a5a2fe2aa5c3b92a9332bc19d8bc6aa8f0c447878edb1e46176c138880110760d140b487fd11d60a84a89804b1e26542ca888f172a8b01b404d554385420c461888edb0bc23c4c2ea953d88720f92188cedb0622010c95a880110961794aa1953d25e60e5c1d38f10a5e73b6c02192b50ffe23dc0e195451e2207440ea8e7d1e3e1d149dd8f271e265494331846b09923c6478d851d25e555163a387491e4e3c7ca92855d0cc5550e392953caa8317942648f1b0df654fe34e86b8aa7b0c4421ec5e50df61ae42e1869d1e361324789843d0c5d54ee1618f10aa7304240838f1b2a6e3c322f3c43d0bce0f92a9bc3b7077254d609086a905ed54ce320866a86233ab41838310aa631654284431186220c0478655258c6a5494785552f91ee1972364c26f2a3e0342188c29f062119be001800505624b4417443119db6392401c8f1106220af41638f0b1e4e0d742ef8635256a1fec4008811104e212c9ab82b107220e4c78c801103861c9439582e91e3e1a5c78d851d0ae90c467248f111db638cc1db83ad077239f43378d1b198254bc79382c9277a549415188010d92212c1c987270e5254b418283111e1d54be1db8cc10c2219446b2867316ca241440d86868d933b6c9de87ff11ee177c32f84792a3919be7888611053a3c3c37d8edb007209bc3ff88f7100220ec3fd835d1e160d841af83b90cde1b24a94cdb9067634c2364cedb057e2fe4793813b0bbe549432e838d18c919be7858edb04c238cc1d682bf1e4e177ca929529068a0cfc360878305be0b74a968a030fee1b2433788fd0d1554b6339952b85a620944735529875a05b40ba952b06763384a948b7aaa570eb41dc8caf16ae54a6072935510421fc2a93c0a301a954961db86310c660ae405f8f18aa470d74a90c63526c1547e3de87feaa3b4ee4789551b8836023402f84291e2d546626a84dd1e2e545e21085f52a2b017c1ff5513a99e0a82a88c41d0bea4d8aa87c4dd26f554363008416887f10fc1f5550b883610d49b185f51e2d542634e9384aa0f19cc344550587621c2446e55039066214aa80c78b27e709449f954ff90ba239aa7ec3d714fe2a0c5438a8b29f712ac2248543252d1a8e35386a2a9f31c2439954f78b2a127aa7ac04304dd53ce066824503bd53c635f86e6a87303b4a1c54a184a6039ca508592a9df0234a76d31b256953ae0df87210a654fee3bf93faa9d34f4c1e254e7833e1c241b843a187424daaa72c78d29c7094c2c954e18d96054c19154df82961afc26c54dd8ac24fbe1c693eea9b74b1401882ef065d536633886888fd723ec3f54d219a3a186469054d78d7e534c48a88d7116e164c10884d8a9ab059427554d38d7e1ba2a68d35f122249cc23c929e8237047c08d823ea99f10eca3454cd8292052c6a154cb83660e6c10154c98e0e15149ae54c7876e06cc11f54c583660e0aa27c087289d530e2a8939aa923054ca4854c186e60f0ca5fc84110a951cea3983e2a88b0e8ca2253d184aa4f42a5ec70f27d952ee0d990fa83230644a5cc18f054152de2b5825926d152d6128935529671e2c99d8853078952c6122877d019a5152a23c8dd288d4cbe12287cb0fda4cbaa12c0e7048a5094a57d2cb01f952b6a2580fca60f15e40a593070b2552ae02e8286a953021c0bf54a784925092a52c7690dae1b749bd8532a947012c04d54a18912527e44b88d4a93b0e7c9b4549b80160352a4cc551049e4feaa4bc8f310394fee9fd93c0a8af092ca2b53438efe4d0aa4ac3d707aa14c2a49c1b3040d5246365832091371f9444d548f82a61b2c957548d837208faa45c07b01fd4d3e9a780fea9131fbc0ef54878ce6521613c8904a7df067c38493ef03bd520e3ed87e2a90301742fb92d8a8ff1fbc398547d83460dc2a3dc0d128f31f04435547785620174a3ac013103151ce30f947191d6218aa37c76d0e9551b638f82b5070551ae02592dd006151a602683e6a8cf1f6c42b83c4a8cb06d42b38208a8c722cc4695429a8521222a30c8fb0d0d517e45d88d0a8bb0f0c0ef945b8fda216aa2cc0e701f9515e33880e72555515632d942aa8a722bc4678592a8a306bc0d88030a89f05240bf544d8d3a4deaa25d2c90fe15126479872ca88f23f4344544583664daa3d4c1ab0e1e1ea2a21c7630ed21d2aa20c2b9059150fe3c887170e9550f63c0838b27e51b5636a8776a8771124a1cc67709111a8e3518776a86f19dc16a54358c3e50ce47587fca863216c46b8592a85f) (q (ReplayFast.packedGroup 6 0xa3c0358e5caaab11ac0238f13256a200c43483e3083a554e1498e5caaa30a4c726554d9e1e54961498e449e1f3c4c7878f911de23ef402384232a4a3eac235952d8f4a0f8aa92c423008e3c4ca9d8f350c6a4ad43fd880310021ffc3fe8811104e1ed4434884b11ee23ac46c847508f23ed474895250cb60a441618f691ef60d741c982b100160044046833705c55496789953b1e6a18d411c83b90ee21874311865d0bde1b84392828f00ae02340b485950a0a15b428e84ea9e1f0eb4a968eeb1c623c1ca928f0f1de9549601d85f50842017c1e5826708d618cc1f1886110d6218c3cc87f70f6e5492787c03b1c6217d4210805f0796099c1d6953b1dbe18d478788ef0fe6187430f868f0d2e1a5434887830cfe3be447188b72a9a0f8c430886b0f321edc1ff94df011955361dc847508f23bf473c95438a3a02d42608465004255062e0828e9e1f54ec76f8635007617d4210805f0796099c43a87b510d223041ff808d11b2121c26a816908ea3c3c77e851d0b2a3be428286970dc21fdc4749510a85300ec210880310d2236423c846b285154b62fa842100be0f2c1338f130eda1dd411e83ad046600e4aa08e351f4e4ad4a9687fb1e621e64a9d83ff09323e5426a86330fee128c34786970b2a3e6429a84baaa83550c210954111b1550e01c87a4aa8300e4aa0847908d64ad4a14c5f50842017c3fd88030ffa1e643da88eb11820234045861d0496039c33f9428aa8300e42fa842100be55043cc83ff09aa4ad440187fd0f6a23ac046861f02d21b8428285951fbe132c2628ed7289a3f5aaa0c0390ff609d2a9dc3b72a73193405f82b8aa5b17d402f82670c6a4ad43fd88030ffa1e643fb87b52a4b23ac46083ff0d2e1a54348808d0c3a187c33894df0f06547645b88e287db17b41f6550ba8661872a1ac6350fed4bfe60b92e5a5ca3522979c5c108c54b9619b833b1b3d3c9e2ed943504e93c8e2bf80ed04493c7e975879a9e372c4419c8b149147228c4014f198d2e1fda78bc01310053c4e1dc8f118c1a01dc1474f0f8772117c23085c1003e0a3a756c64126510d862ef92b5262620220c8c3611d5a0644a8e4edb8136392600f80dc8323064478f8e4908ea11dca964e499db6011c2f081911e3e0d8475684c51e361a74a878f17256a200c43483e32a16107c7244f0d900a4ad273ec80504e13926791829f1c9110bea2d81dc83230644791842f0882165478683611d5a0644791842f0b2a110473e8775047a4e1428e95189cfb08e43b88e7c9e1b08e43b8869d1cfb1bec2758500885f0d84756842f093b1a74a87442f83223c8c3b68233085e4bfc2468f190a6e39f2217c1911e4610bc2ca876d0466007c7868537091a1272786ce7d1e3212342304e7d86c23ab476d8595277215bc78981c303fa17840238e7d256a11b4785c0a510061efc06a419186c23ab40c88edb0eda08cc2ed8f271e3616549dc8f13008e4ad43fd87fd104e23ac182830706023c3c7888f0d021e1a5c17482e706ba0ce478595111e2e10b497285370ada15bc359813b0a114b9624686649e4f3b6c2ed83611d5a4bcc9728f13008e4ad440188690ff61e6408b85952a160f8c7938f190a3a4e1425e85c909aa137422f8f17090e546e2fa83f8aa170d84756841d08463c5c724950f0b86542a793c3611d5a11ac2368f271cfa07f43a28576a5e70d847568edb0bb61dd411e85bb270a14749dc8f1325e6543ca8cc49929ed4bce76d8047256a200c43483611d5a16ec9c2851d1e32106c1f1846b0bd23c9a21ec51d26510fb621b83e486c354e476d804307da10f478f84cb1e2617b41b088030faa04c40e993bb1cf910f61f695391db6010c0c883610ff6200c41387d50262546421e830305f61bf47888f0d07120e3c17485a70d1e4bcc35c5519aa720fb476d804306c2200c3ea81310386544e35b89caaa17106c20e8f1709ba10fe0368416887b0d843fe88eb0ff621b40928edb076e10f478985e109923c6c34e953706121d24aa086b91e461b84a888f1709ba12ec9bb850b0a3a009c0108f190542542c20b85c10bde0ae430f8f0b07b602ac31c8454887b0d8440187b507da3b6c021843f1c92546c1f2442b814a03521f6c43d06063c4417d8f0d025a3b6c3b687670dfa53d4400884b07da3c7c26584c71e263c6c2f6869d0d721c943a5839506ba0afc78543ed887a0fb414e8f2287db05a421e86fd1db60c0c78894f50ff61e6414d8e492a76209c17d8f0d2a72546478d83cf0d2e0ba421584c906ba3c9c78983ed1e1510ae76d85db0f320984a9295131e261fdc2fa8f1708560f92a8cc69d2a321ae42828565097554ee2f285ed1e463c4ca89c4c91e365464719c5950a0910f60928f0f02e63924a678f130996132478f8f1b087a54dc184443d85fe3c340b98e4903220cf419b812d02d254e476d83b906c21d243fd87fd087a209c4758f231c66176c2d586970c3e3c6c20d95130d6a10fc78995111e2e1374a95c5950a05544e1d28c4ca2d7006401380dc9c67064418182ff1e1e3c3419b82e686c353d476d419183220d84a9d43118b2a14742b6419183220c4478949cb8b2a15da188c3611e220c0c2f6843f2a85064673e83611db60c4479185db0322010c95a87ff11ee200c43487bf0ff62044a9c82610792272c78580a3002638cc79395252696) (ReplayFast.packedGroup 6 0x56440b4955aab2304c4ac7c1c301b956361db86432abd562e03d8611015a09e417d82a0ab13201413a5587a626197a47ccf0d11f15046a088274ab0b177c01c92b4ab0718d43198f3d2a763f1aac0c35d0cdd55feabf803b006a3a32abfce59008238f2abece7f2a763a52abcc5f50c3955de0359572aac71eec4368452a6374c6ca7a55618d3a4dda0c8c72b06c102b60c882950159555e693833b1b21552e2e482b8a5731bec3174fb9876e0ee4ab34e6d820e042477095371df123360fe80dc8f4b028c0528f312a763e52056c3ed015a0a5e14b85db0bb23baa14bcfa10bc23c02056c3ed03221e9405682971f4239b44664f13906a1f8a736c291032123367b880471e263ee495a87fb1006200440888270f6a21a442582931cda017c20f808d2ad2022c1f18ed306020c1c7ac8f89057e0b1c79e8ea106ba03349b083910b5a0cdc172429783220fb405687a51e260ee414b86e10bd21acc35692b91f22233433584210b823964035828ea5733c4c1dc92b904d2011c95a9543100621a4aab807b08462364aa585ef0ba619041639560aaaf3c4c1dc8e5d00d60a3caa9c5c10cd5552e02392b52a861ff472e88eb1f63108c9b14e7d912e22d214bc19107da3c4caa98296919b064478983ed1f2217d41308651077209c43fd88030ffa20443da88eb0c3e18743c1866b0b821904321828f1f2a3cc402b806b119a39643398039089a022a14bc19107da02b414b82a99cfa23c214bc19107da3c4c14b8f910bea187c30e819107da1e947d8812505513ec631d87451f3a3ec475f5525821e1e5a31dc5e90c753ec609285e9098e3e64a9b869d0d721d1c761c29106110aa61f68191015a1e9415480392aad0aa61f681911e263e442fa8651256a1fec40187990f6a5494aab429783220fb405687a51e26011c95a8803100221a442583e3052e558c79a82a91d860c0418386751e9e3dec7da835d0aba156c1ca42a98bd213242658fb11f6a1a74154429783220fb405680470f4a4ad4401886907c61fec3cc83c904c20ee42fa95430c3a552c09284c9099655dc19a82972af2015c02f828f1cd216dc2e0957b8e8a19aaabcc78307fa0ffc33886bf29a6245445b889909b2087c0a784890896004aabbc78303220fb43d28651047208b41dc9577051e015c03583fd07fe065c33886bf0d12240447e88b326761364a6f821f02a60b5c5e155778b6e170433583a706121d14a9b8fceaa9706441f687a5015a550c2fa8047256a200c43483e30f6a1fec3cc86512a4a0a4caa55575876e0ee408a82f6aae7012c0c7955b8886026aaa5c6751cd211dc1638e3caa4b1e0c02f956b01160ff41ff8169049619c42269511067a552aa88c14b29a623be437817a889b541c40d8904815b1e9478983b91dd63c04778841d015a23bca9288770f321edc430844d1d520c1433a8ee51dfa0a4c722803b11b2153c26295112ad63be419d833d0d3a4dec69384ed1a5d54963d28eeb015a54942268ea8aa4b1e9477580ad1e0223bca9286751df95496a928f131de210742fa865107720c14aad8ee510d61edc1498e4500be0ff4a88861d2ad6022c372867106760cf40ba80e71a5211dc95548ef9e263bc4780841d11d223bc3cc8869089a3aa433a955b1df955c63209330aab73c4c77883b9257209a42f4952507c6131423484771df23bd473c869d022e190405a804f0ba600c402b955aaa4b00eca9246758bd21d1431dc6b90b9219aa226c4c909963be477e869d06bf17a4154c7450d7102b61aa86e11e263bc478086511dca1ab4a92841d0bea0f2401d805f124254440b988e911de3aa43cc88270f6a21a4180830707fa0ffc04583e31dc23b9c07384d504ce4dec77c8697021e1fdc17487970cea0aa4226870d06be031c056863aaadf147425d556d890e128aaa1c0472a864ad2ab5c05f011955a6021817329dd558e160953b2ac33a442368faaa8f301041f194792a4d557613894330c35550e3fe88eb2a211e961db83b90f4a5574ab095632a860084ab3c69f05ed550eab18f13076e0ee414785c305ee0454aa18f911dd63afc17d827100863d9440187b505263964aacc05f02e60232aa1c3b707720a3c2e182f7022a54dc78995592a8655967d884c91d8555667eb84c91dad550e1db83b9051e170c17b8115004e17bc2e095372a863be4aaac4c91d51550e1e48261008e09d43fd88030ffa50a43cc886911d655541f1861d2ab2195423195430fee121c25683f8aac73c4c7a58f4f1dc23d74023827528520a4c72755619e26554eaa98f910842555aaa9cf13083a108caa9555d9f423d64787d53706023f4c2648ed28f4b3c4c7878fa11f723c047f28047052639b420f955d1d4211e43d2555d9e263ee420f80472aba3f1c23587a58f4a2362aafc0b3057155767898fb9083e017c02383b92aba4ad400a87fb051e1e64aad555d816a3c4c7dc841f00be011c14892b51ee2200c3da8869011a23640b9847501ba3b4c0fe8fdaaab717042f79331090e0ff2aa8c0a301a155362ca84a69e1f3c3caa695512aaf0a4c72c5551aaa20a4c7385551aaaa5564a9d95570c6a5542aabd5552ab2555c34786972a8555661498e60aa87011c78983b905263974732841d256a200c43483e308ea11e473495431c79555e02383c92aae099c78687f4aaaf3c4c1dc85ef0bea)))) (q (q (ReplayFast.packedGroup 6 0x21a447b851b1d66213426484cb1ea63d5434e86fd10561ae439287451eba18d433183db08d63d44ac9851d0b2a393c9a0890b00ba121c2468f5911823d3a415c5b90bca17a421e8f591eba3d4423583e3084620aa28dc0470bc24ad43ff88f71002212c3fd882710222014627851b057a3ac228dc35d0a360ab415585ad16d70044174451b86ba0f241638ed70c6a146c158801105c5146e056827d06360c6416582cd06ba38bc13183ad0c6a0ac43fa80a70d2a146c32e8393072a1e2c12392ae8a370d7469283910f0202b413e831b06320b2c166835d26ae3b1c7178263076e0eb431a872b0e4e0ac43fa8ecf11c6029c34b8851044a3b2c28d82510a3a2daa692c3b7071e0b1c6af8ed70cb635923d1c35d10960e441268781078a216c429822511ba042c05387070f45313e02385e1256a1ff447587ff11ee200442588030f6a1f543fd882710220cd405683b7075a041c26484cb109a0d74171935705d20c6418d85ad0b561a3c15682b10596029c62783551a4a1ae42f28e2b0e5238dc0968391049a0f1442b885b0fb6243c112817f0dd238e4211861e9c6f0edc098838f2a9d38ae1ca812d06a62fc2692c651015a09ec19a876d0ece1c943a58663072a0f6c09681cf011a3494ac98e2a989f38dc1aa8c4f0d7138de2dc85e91fbe3f2c21e8fd6989f0cd43928395025a073c6928e370e8a38ea426c0470bc24ad43ff88f7100621a43fd8799057a2132485c44106a61422426c4cb099217840568f391e761a7437e884d0d721c943a28f411216198c1ed846b1e6e564c28e8e4d268212ec02e8487091a13541fd8f34921718c4319843d1e6d21362f080470b7217942f4843d1e7a3d0479b846b07c6108cac98e4c9057564c72747d190ba245a13fc4451dd639e413f882b1dca1f441828ea88fa33b9c7728ee1045a08cc0928107008a313c0e18207109a05a41ab81310fa2557c48555a580925512aafc8f710921c943a28f072b4a3b7c1ae8394909b1bf44268725121756acad78f070bba011408383c9015a098c1ae86352abe1ae42db85b90bca3c042fb95b10d2e3be421e8ef508d602ac9ab890b1032121c434801307c6015c032841b082a3bc2ad8c2e910621fd2ad7c5e90d72557e34e943d89923be2426c107109a3c1cac685e90e8a3b7c35c835d0d1e0e541748827108d2136426955f0c6218d4a1e484d815a11ac77a85952a7614142848edf09aa106c216835d1de20e5499088751099557e2ee804512623f4e20d9530989f01147738ee50992132c77c8efd0d3a1bf46278edf2a765634aaf8ef51e0e18c42dc846b0bba1ae4392893108360d4ca984c4f9dca02b41db83b906ba3f4c6218c4f18b20c6c3c386e9122e0d4c42e8bb3049a0f127e9c35d015a0edc1dc812d039e071c7e98cad1982333c18d95ad8f0e563e374891710ba0f127e9cee51c6202b41db83b9059634941a98bd89a4b02b41db83ad0632089442d835317ce2fbc417c787078920ae1618e7884ff39e4161827f1dc202b41868335076e0ee47738309057a3b7c1ae8d250b6a07f477e82c70e563c1a13fc27f1dc202b41868335076e0ee41618ee7061220ac3598ef91a4634cc26283891dfa07f4626482b9dce3b841db83b906121acc691958f06ba563476f427f858e3b84056830d076e0ee47e9827f067a346c4158d352b1e0c1c77c8ee7098a0e3477e81fd188920ae7838ee10e4a0e9c773835d2b1e3b7c77c95a50d2e043c47a882705cd09fe3708fd3058e3b84056830d1e0e563c77c8697021e13141738efd105e20ac41681fd0f6a23dc13f83071dce16d41ae95ab9dbe557cad4c5b90b921ae22dac3b70772346c692838f188509fe2ee83c9015a098c1db83b90e4a1d2477395a51dbe18d41ae85b517b232b4337866304fe063c1ed808d1c8956962ee953b2abe3bd4318846b0cc5563e783876d0ece08cc08b869d0982563c77e85352a763b7cad283070e9556961db83b9060e3b9c395835d1a49563e34e811709823c1c0fe851d1dea0c1c2358ee72b170edc1dc8d1f989234a41c48d1eaaab1d24184543daabe3b7a7e9c33505860c227e7c0e504a250f23d3c7a710d53ee614185ab05cd1116a9b84451dd63be418095549f3b12342504ed3a5a60a12222d537088a175414b85e10bbe3e647d383010d3e3afc263958f1f391116a9b958b060211147698e99099239d2769ced31f7254dc2648fd29f731beca9b84c909963ee47e785e50d3e1ae43a485e522d61104ad255a78b8616ec3174edb80923b6a769ced305860edc1dc869f05ee009c00c85e50df6110406e95a5845a08cc10393670d71563e3a286fb0d713e862f1862e888b0c04ac58fa11d1a3afc02195371f320edc1dc92b510061f5434f82fb05ee3d9400c80270042563c22255a3857a3cc2222c109026205a40b98e59088a026aad0c339067a2f0aaafc3b72abd567e32d92aaab3b02b413c82a0ab170c04ac5559580da55caac5d58b2a6e565476584c51d9e0becace95931c81567605686112b3709e4accc07b05415656aca958aab2f0064010809aab2b02b4a9b84c905f63db42658fcf2b26399402e84232ad1564e2ca95918886129aac5c2712a6e3e641e78e8d015a17dc13183b707721fec40187d52b16396402482c71f4e0af479886350fee1a3caba82f71d7e040c01380210086) (q (ReplayFast.packedGroup 6 0x1ddaa4fc6c10641122e9e0949f09155876013801903ee0372b0dc1b50a6558662e285bd0c5d585e03a8412ac2b08bc1148204ac27181420a407180e208fab08c289066153b60568f711e7a3d641ae830d0cdd0226a7680888c87190c74649ad849a05ea4d5c9ab135a174a92bc24704a209345865245a48a11d42359256a48b49242379244ac1f193405f856908c94fde33880e710b621643e5889911f64fdc07f560d8cf2174ab05c0e5295e4efab04c0e70ce2122ab03c69f0d71581605e852508c952362c1948cac0714f49df56018ce25712affc91928be1632afec24903bd308619c833718410fde26c84d70d8e0fdc96c55fb8f0a534aa29c785049e514ca6f55f9915e2432afbcecf2beb21d44015559806e5562af9c03904e9542ea8592b4abe3010c95a47cf8f5e1f3aaf7c7b710ed57b601c805d29dd014602892e8a59b094c966543584ca175ca1a55b1821e1a5cad855eb83ae0352af4c05d1235579e40293bcabcb0c1c16455e3904e0b92af0c42311b157460e195d0abbf1b0446e55dd8bee1872aedc2550f1a0f1499393aaa897512c07f55d5abaa0f8a44dc89b0911161e2c0858709454db69b68688abb3176c13b55d786ba4d5a1fec0650bf60ff2aeac86b0f820352261c5c90985574e05f864d08cd57463928570ab9f0cbc19882f12b9b0a2c2e9543781da50daae5c3ab041157261d5874aab8f4f2c1e255c58f124efcae1d36d0d15570606887bd0f3d56fe3c583bea7974f2c42c55bda83a1cc2047d4ed011d4e0634e9380897b045c25e55bb8c82117aa2ec06d0825504e2b080cd048a1df41c7941328b956e635f814b0f0e0cf41e288570fb622cc487817f09b6108437655b78e4206fc1c155b5871e0e345f355b38d2a1c2417453e180ee4f82ad7c5790aa2163cad5d3930dd1568e1ce90faab1b0d341985471a8e21872abec11b26ed55ee03282848d271a4c34b8370a5fb1efc97e555f8e2a14baaa7c64108c553563268464a96f0d542845341890e114a7ebc0a508e603427dcc3cf021a02843cb4189832a062411f4f7b8ada06d42bb4f558ada15dc7a9c1b50a6d3ce624394f69e6f142436885029e6b4c542294f2f8bee01741424453814a18cc2294ecf8bea108402f83fc9d9717dca554ec78bea108430f4eb3a5c21e6a229c47308a53a6623c83e29d231b74a6a4e8b8b7216dc24684151d07007c2314e7fa56a0e54424c8490ffd39d61d194b69c5f00fc01c8ff29c5b0acc0dd837c905b043c1748e2d256919be33785a704e21fec40888271c5d19be172866f105a20041374e4d80860d7408382b1102e204441687fb05d2169c95a46439d06190c1838e8a9c7b4ad41438e3ba5c21ff2321c305008e178495a87fb1022209c71d8e7f2a7655f443692d3015a1db41198e87061a38f417385ad0b561a3c34b82871d32002c9c2850b0a6a11542358ea50bd2190cabd4e3d84d602b4008800d021e0a1c74c85a90bde17dc1eb869d270a3a8428585e508aa174c23586431d4938ee056835d1c5e0c341828e869c6f1a7428e93849c5f0b9417185ad00220ac2715c7870782242e3e886e8839f073c4858e2a9c5b209c3fd42839c5a1fec95a85a70b460b9c41482829c5b4b4c4138fb89c570b0c746490b839e09fc22280ad008e17841618e831cea041c4858e7f06063a1c18692b50ff64b4c41382e70b561a3c34b82871d32015c02e80651c7a3a441db843509ba105c9bb85c1004e0ae2692c46b1d49313e9f387b910a5242e08385e1008e13242658e991d3a1a7448583031d0d242e056830d256a1fec969882710da0b9c17185ad0b560a0c14382a500ae01740328e3d1d2210d426e84130976121c285851d08ae3a52426c435013520ae123945c8feb21ac40287a38bc209f602392b4839f09fc22281cf1eee3a2c13e82bd1e5d09f675c84c91f061a742658f8504fa3e3402385e1256a1ff447587ff11ee200c43487fb0f320f2405686350f461c9418486fd0d7217947c485f7126a108c14d8e528f4702b428d86631efe0f6c28e93410976123426a93211ef50ab679188e284fb3ae402385e11e92041c95a87fb04fa394c14d830884fb563479783c9015a098c02e879701563dfc32084c909963e0c21e8f84839f09fc222822d04660ab47468e831cea080c02385e1020e4ad43fd880310021ffc40288270faa21a442588f7061209f4174868f039e3a9437e85e906be1ae474e872503aa0e520e7c827020e0ba434785ad05c620441e48e2d015a098c1db81cf1cfe55f4235851b07c6197c39286fd0d7216e42f282b91d42027430c879704f6333a13ec10707920ee41ae8e7f2afa1e8c26484cb1d323a7434e86fd06be3a9428d838b185e09f462247a386ba55f473f810707920ee40ea838d07123a7428d8ea50e8a34d4671827d85be09f228dc46b0c66198a13ec0ad04c60edc13e827b0fea1e5c318809d05710ab613f84450a360ab2394c30d06850ab675f80431e9638d418482c71f4e177c95a87fb100620043ff8811104e1f5447b95a3039f212c19a8107015a0eb41ae8635039e0ba417182ad05621ca4393869106320b3416580a711c638dc11282430f45073e08380ad075a0d7431a82ad05620ba41c9839505c6197416682cb014e1a4434a878b039e0c64957451b815a011c2f08309256a1fec40187ff0f32) (ReplayFast.packedGroup 6 0x2d92ba8c65b29f15d3e2b393e4ae6b1e1cb9a574d8b2a4032b78d6f11b412cb61c5838f16595d2e1268243165d5d2631e866aae8f0e641c1571f82820c2216cc2a305b14ece33485d28ee71dd43b9971f27660a3ab32d66527815d1609084c0ae8704ec9be57418ed61dbc1cc96ff85da5bfc1c042f585ea0c22b39c0652ce53c6e024809a96c32d8478d833d06762d5a5b0cb7b164a0cdc5b0573f881a01e2b9eccd50cb6338ab9dc01b00520372203c40700f1392600a8e48ae730e9409b8202ad6b1dac3b796b4ae6f1074abc4bb1976a0ce45d84be7833e4cda5eccbe706722f624c8d6eb06722642b9ac77b1b6d5cce1cc82ed1c590be60d982f9070157263b587650ad65722b98c2b301815cbe0a48a4eae5b1e1c1e0572b98c6358c1c68db6ae530e2c6295727822e0502628c38b18a15c962369144a687196c9a157238f0a1e1c6d9569380be246a5f1cbe306722fe2a94d6932a515c862ef9568a63b00e498e826eae3f01ccb81571d9b1e379419e8c069a9f1afc3608d4e9a571afc695571bab1a536ab70c57d2dc15c6632382b8ad9f1794b6757178c0a1042b8ac65b29b95c4e6dd8c65071a359269cc14b029234e2b88c7870f163792b87c5dd2c715c0e3ba876b0ee61d94b81570d8c8a118ab85c61921064a46948841f24fd5c2605880af047d5c1e00a801701e55c1634e852eae074dfc147485f8aa6217ab80c25702760d4c9c38207012a02440d781b1006209b418455a385da568cb7fc22f065d5bf60138140addf0cecb7756fb84d609b4544965714a95b9e19e965e8faf5b9c3eb56f989565b62b7bc143066524ce2a081a112655bd6b1986eaade7165493156f18a9a3662b77c77b048604b4b7256ed866a0cb2b1ac39b05ea58d2b28c6c12ca15bae4ce833b1479527ea4f88332b615ba621284c909ad5b161a496c49207091c1c789030fa2593ab73c1a10f71597e096824d071e157c481885710b61f6c3f6965eadcb052436088eead67157cb5956e3885a13aab70c6bf2a0955f6133957cadbf06cc1cd96dd85da0e02b6dc26904da0cb2b2fd65f02f55b66a6f84d1114e22c2b6bd5050e120e3448e8730adab15f49ba87072da722ec47256d18b2a44a2b67c5fd0c5d583633d960cad9b0bd41c053b58aa604b42c693b502f158ee30c963aad97013c0a056c990520ba2b63c05901150bc6178832eac770ce4b1d56c585e24fe29dbc24f025a4edc9c856c38e1e06ac28b46efa34a107c8cf46eb8dde1d3c37556c18846499ab5fc1b509815af60da8204a7870e2c9e156bb81e608fab5cc249165d4cde99b858cad6f4ddc29b56b58a6e08bc27556b38e625ac63f781dcac7f0cf4b1f56758ef659d2b57c55b2d5b0f6c24256ab829605e2b54c3472d415a9e2b493e491df23bc37456a58f0a164ab51c8a909a15a8617692f4ad3f0594199569d82a613629ced39d27814cde99b95fcad37017ca8b95efabde022ab4cc8752af55a5e3bf855127815a5625584d8ad270cf419b8d58a6234c440bf569187b61574869568f85da568ab46c22f06655a2e0a4949e8f371ebc3cd56898a6a14bc0dc9376ad0f0f6c2ae8484ad0b1e242c956838a8636b2b40c7890b1559fe41a8322acfb108c2109196acf717d479356798226059ab3bc6191a6559d62ad8736811f00e40475483a90605ea437c86f02fd48de91b90c7217a11ac86056738bf61002b38c1bf036e1302b37c0392be6108402f931cacdb05fc43786e8acd705941984ed39da61feab34c039007e3ff2b33c41f23e5421e8439283083e4a52a96c0472a5954bea9787feaccb4b2c07c557b8bf655eab31d2a121de11b494152fd848e0e3c48152ed91762152108c03f25fa55420f1c03f25fa034a0f0d2ed08a906060f0820f03c505f60c0821102f959860cf939eacbf085c0ee565d9b1e34f419b8c06acb74684857846d2359596603484eaacaf06fc1c2565581ae46b48d084692365594e23a90a4910b1b04442944e835b06b43cf5651921e1ba2b27c77b0dd159363608149255d592e3c2824f0b2559168be96452029592623588d8a5af4b5c1424875901a21d4990564788e61222b17c0172c5d591620f917eac8700dc80c563f849a58fab20c421084649ba42fd3ab264e217ab1fc78d2862217ab1ec19f126558ee36086ec81af035c8ce846f2331035e23584752351034e06b800301a50be617c8202ac7300ec0459345a68a2362b1bd3930b2558d60d98380ac67243c4805631ac62466423990a4ac6311e423590a8ac5f007c04d562d891e4cc2b15c06d082951c6a3883e28f4f1e9c1f155b1921a1ba2003c269000d022601c8088aafb0f3cad8482d8d2e20b29c0d3812af94c1e1279306926317744984643888a190aaffc53b2bfd57ae05195eaab5f1decad754298bba50a2226c6730899550e2ec9542a9331dfca4c544f8496513a9fac25127e9582e129960a8a37177428d4f23876a3c8aa1dc0ed287514660d58518ac530944a13538b84a64e2a9bac54726e9163e2bc858eac231784b14558d82c25842a73c1592b1938be0238e2ea8cb0e34a7353e7848e4f9a960c25928c9217e3c6885e8b07160c9605629808e0f8ab13d6272c5229cc1c489f2ac530e2c1c789c4ac4f295454b838d139157862ec95e0ac4b028c31a82aeac4714ec9d556218bb209f2b0fc5fd0bfe))) (q (ReplayFast.packedGroup 6 0x357ac2ec30d1e95616e12682511641616631a8662a8f709940518796a5af51ec46c41b98372048a769ced30b4a168c96b82ae9da74ad476987fb0b52204415758578bb657cca198ec69da73b4c95a5327afc64c9cbb05855836a09642b38206b0a7151448c5851810e05e2c27c0e52959613645d88b08faf1f5c0bd584b85fe4bd2c18c565100d06f60de9830b0230124c08572db0821cba7c3cf871ef2132c75d5489a9121cc2a0ec731283a5cb2c24c2bd2b6d611e38c85d308b214d2481c3391205586e2be8c7c8d371a6c34e961ab08706fca0184bf308561160df98438e420e02c20c929307f21741e1583d9fb213247d4583b871e51fac1cc5bf0ba21ae2c1bc5e90cd551fe2af947f0d1960d62f683e4b067179435c582587aa17a4c125831837200c2442c33b11090f06a2d83c0afb75f6c2e9582f846e13aac16c2310a6d60ae38a8536a80706fca0147198e321c742e95829803600b40a056fd802e5bf2c13c65b1f51609632085d2b0470b1c73d58218082114443f83e2b03f15fc2bd80ab0c72115ac0ec2931e29606e1628f78b03300840a058178096063c04d58158c6a4f6a228c57f0af61142c09c2951e29604605a8030b01f1e641fd580d8afe15ec319844eaa3715fc2be951a88a30294228580b822e00c2c04c7992a2d601e02f83fab00b204405382b103461e5ac01c69705cd60063198454a8c75a14a3184daaf8303b4be055e3861a09bc33787fb0b5a578abffc3b90da61ddaa6ac0bf29a95ff603b97fca5634ac414756678846599a80dd1e923de108481746efa03659f437757fd8c1a105280dd0212032107480d46a18d4a1a843bb57fb88ee5782bfcc243048a2c6234cc69b0d321ddabfbc2512fc95fd638b8384afe71c1c2a2872cafe30e0409187210e3612ea9a6c0ed269921063c688408d9b1b3c36685d2a12f1e2c3d5909726555fbe1e2821f10ae1f6ca5457ed84a20cdca33944eafd719cc48253b38cce4ecaa74c25129d15fa61a893eaa9d353a407f57e790ae4c92bf2c6bf2b5952a612594a8a7334e64bb057e38f12538a22dc45b09315f863c194e311a6235448788fb0dce5f7e3ad868aafbb0cf499257db80521192becc39b29895f5e20897172fab18243bb57d3ac3e18babe8c5eb25d15e9e14897a6af9f0944bc256f58c325bd461057cd8ce63082be5c25107855f269de951f2a4d5f1e1d297c6ac671864339963329e15f1e09d820aa7ef09443c593f707855f1633982d710363082be1c6730d12206c16b4c218f063082be0c67728725e8c16b57bf921e1f1abded4e901f95eae30c97aaaf7705640cb47d380864ad43e98130af7309443e857b7853e0a740cb57b5a4fe131c93d57b38d3a12eabd8c5c30c5d5ebe3389784af5b039ca8057abaf2e1a2ab19d6330d1538f619b8e3c87cf014c1f357a98c92117abd3c293032d5e961a693f8a9830d4c18454318f0e210612a9430841f1e2c339820f05aa084c10c94c0841f207499d884110a60dcc10793d4af47226441157a184c2017478bcf1704dd5e7e26584c921d15e762fe92b8af37317c6b0838d1b4d5cae1c58ca898ab3154b9557998d065e5eb1986e6925f14ec497568185665a02bc3c6472f0d5dee2f0977aae6b1e14b9a574b84965d2ab91c7832e455a2e19d968aa80f19dca0356c58dae5b12b1ac71b2c695a9e38a96a6acd71b74b35562d8c8a58b2a5dc3a3297524d61e48934913715fc44d54fd87aa53f2b2cc06d2cb1584e24996128d9300fc36457959b3a35ec1c48c82af272b942558af0af2317ac1f5568183765d1a9b6c78926da5a02bc7c3891af135b66c68c73071235b2bc6ca6f071227b29b7c78926de1a22bc5d74723360c049c4577faefe5d82bc4c2ed23355e1e303867caf0b5dfc9ea57839fde108c85e57818d6614227fdcff5083a3feaadcc24d2b715dfe9e28d80aefb414c82a954320b94ec69d8954ea2bf017402f915eaef717742ec91b4aef3176c2ef85e1250540f6083810920795dde284850102b613aabb2c3892ec95dd602e85df12355d1602f805d23a51aa635497448d93028c364577380864012bb8c5df25695dbe82f9265232a4934a08c03b28225782bb6c38914d55dae19e8c1297cf09245f353cb8f164f2c9eb576988820a82bb3cde5067234f2bb2c19f10555b960968c109aab0cecb724bb197623552bb1c24d067a5d82691d58f1a891f463c387d107892ec619e8bb09843186434549b184aa09344d84be19842348c19e8be0aec31e2c1e2552d8bc254b2b75c339067a2f7a4c8c991067a5baabafc24d02f1354e6a98337183d50c6a189324aebb04540a0575b883e437abacc78927415d5e12a971f8f1a164c99393d0ad6317dc79355cfa78a4f52ae6c01b005a09b4b8f558f8f0e1b843608c212b1d36161a396db2b9d0bc61a396db02ca59ac17895cc9b031e2c3444c559b020e2c1c78c549b0336041c48ca48e671c240cf96b10e6535566268337177d120e241888b11a1348e6108d5497df2fbc19b8d2298b336141c5838f18b1361665583891b09356e61483371ab55d561d5932cac6f1e14b1b95faa9a32cb45be53fb8c8a123c22f53c984a64f229afc55127f524469af94d1122211ec23b9276a79303342ab93c88fa31f44375575380ca0a1a437c14b10de534a346c55f0d192cb65968b2f071a) (q (ReplayFast.packedGroup 6 0x4fbe5418a8f27de14e472c53ef95062a3cc6e89cd315e2a2c29f8e59940a19ccc6a89649507165453f87251526396432d98d7018663744e698c71516152450283d5253e1124541849b1526259453b877d2a0e4fbcc62499d87a60f5c74884f1147a05244ce58c387aa0f5c38498c2a8bf1564124877f26ea517c9e058dd94fe2a4c50294b112c9636e1ed8a76b1b31594c6058d787a20f544888a7e93e327a44e884f913e16356129936eb1a70f541eb8a5b28062a92c68c3d307ae05240a598cf949a3a4457058cd9d22290a4b9c95d1d2225cac65d8cb15fa1e2458258cb8f061e1457d58c993863a444f058c187aa0f5caaf58b58abe15444f454fdb16a27429f7c3d107a64a4c20f9280a7c762bc5454895a4be4984262924a8a5f29fc4b28a83005600741ea83d70942632444a90e7139a03749f18a8b0e2a159429753e392ca03341ea84490a96165487150e7b18e15ac27694fc912b29fc5418a93153239643be865b112a29fc4b2802b003a0f541eb89cd01ba158406693ef21ce295c22498c0912b2a4c32d877d12ca2a0c07398c715161c1c224854927c6512444a58c9849613ec4ce58c78ace62ba99ac0e708da11e49f1933529b1631648387cb01f54b3606692ccb187295c38398c1a8062a2ac5fc22f0452081ac5ed28b0992451a951d2a30992455ac5dd23d08464132c5ac989083600941e8801d12aa026c04398b5316e419cc5cc4c9201962de26384c5200962d61e883d7201641f42659064b1670cf4bf258b1895649e2c57c1b5292962ae1ed98aab15b156c2a18af6b1570f441e998a9a4fe419cc53c42124d5629612b813b040d628e176884cb14352fc991589f869e2132c4ec1af026e081ac4dd27927d24a92afcc6bf067a537cafc86e8acb7196c9b75631ac62596ab5ec2572d7962662af8c80a6bf0e2c9af58978df21e52c4ac7770a4e61f2c49d12b244e132491d573183765cc2b95cfe508f23a82a7cc38b29f13f2e23c846d1f955c4eb8990a900824662b89c03f008e43427e1c47708da3f0a212c3db08494c4619b93108c7b18f431f8776ad775c24b5d53fd874a082a6c1d71327fa315c1c78d82a7fb0e24b9553118d96052c98893fcaef71a742605779aef25dec8d085d7233d581eb038308b12301141f1588f8d3a6092c46c0d92df92dae1ae8b6b0561622e3a29836b113155c9b756a584a65a9273ec6bf029619c407384891cfa1362342c72d26a21a12b4fc6dd2d3d61fe28e86a8b0f311e41f6987907da11e4c44903930fe11ec9038877088210b42ca9209240655b47675889888661fac43c05f079e1e643cb84b32a2d1fce02f85f5079e00d42eb8265014618d43fc87f325d6004c2579516b10b183414892f5051d620e324852308c9620624697fcb0ff11e41f6847b2a9a481ac3ec6a1098161ee05c849108c161e640293bd22e561de2f2862eb0eb148cbd452e98a4a07a42b74e8b9d1612349748015002e4bcc20a58738d3a147426057e98da65fa2c38c5532bb54f4e9e980fa9e270524789968ab0df0914066942ab0db0e249eb586b866e5dfa47cc8f930b10f962f6841b07c9619605281d708e20352c2ec5e30cd509f62ee827cb01702d406e5523b0ce548a466c04f016a233236ac5c9098116162c286d48d471a8c17b559f8efa567ac01c5bb0cd53096a948c248203012cc0540fb81f6084c08057df8f06215c42c890f11f65f7c37647e5876605243f25751845e0e02b66c78103421534415534f81ce4d3cb045679885a1262af1c71b2d99570e3be9750aa3f4cd4a1d532d836a15a499682c70411519e33993dd8f12570cbf1534b8a3e12ea7d3c6a91d213e6653f8a7b0061269e4d389a300613e5697a85069f2312aca6f4f7782fa3d9612694669e97043cc014f318bb609c2418c83111e118a632084648c4b189431485d29cf31da41c046438c8639e2775d679047d3afe13582c89d6717842ed9226819f00fc95a951f019d3a362e685bf0cd539662e585bd0cd538d62e085b90c5d2136369832e8f4b0bbc195466fa8a2080a32ec59512210a167598284888b123421694f682e311147bb82bb1e620b147d3863505863a343d28eeb277a1fec40882b10ffe23dc400883b104e02b49a582cb059a177c01f83a704c638d41d683b905fe0c1c1818f4b1d7e3d941b4836b020e0c3417385b10d221e5c031865d039a05c43e9465d844a216c471866f1a6a4f5432e466f8f021dec1a044459dd602b41db84451e6254e415f82bd1f2a3e9c746863308e6177c9de87a5007e4f7440187250f7e618c06a8ebf03860e3418283010b6a61747b244459dd602b413183b7077219bc1ae8f4b2a6a11147cc87a5007e0f3c180869f1d7e0bdc0e881090032008413797a10ff6200c72c87970faa01940988f9102d22132337c3b9076e19bc7a595351f320f3c7758445007e1e94056826304de1fec40188110556578c13d80130206559aaf1c4450602030c1c383b7045a08cc1dc8ebf04060744621466f9dd602b4af198651eca0c3413885a50cdd6196af18eeb30d600e4c32586b84de3baaaf1ceeb015a1fec41395e330d63d92af1c30d2bc60014171586b8ff661ac4089361060a073ac35c7fb104e16b41748107060a3afac34d52130cf20443fd93bcb0cb0a6c72c5863807a074406a58618bbe561c9de585f871a) (ReplayFast.packedGroup 6 0x15ac4d488c3122e146448c89ab15923a44278899131e526a62c68787004a00741e983d710ba1f3458289a90a0e3a444c8809b2c320f14c55824d133d26a62c685cf0b7a172c2e289a8a5f71aec3744ac995fa2a8a4d5c49b09da2b224d4c49b09da26a425597932ec626aa8a6c24d2ec126a61ea83d70a2e4a5c45e844911662b24a6f89a8960b0f441ea83d709e213ec57e8aa3095628244b3929724f211b4b144afd8b1a0f441eb83db24f25e4cb0c861924fd2776518853d07a20f5c4ee84f113c212ac2ca84fb24f20f6c4e849dd805e00740a0859515e611244ee849b29f92bce1e883d507ae49cc94b84c922992b763c38919307e230a502c78307a60f5c50288e3159f1afc36098cd156928c629e8ab7146214bc2ca858d159e2bcc27d84ed135e2b744bb824b31652bce578858d07a20f54b0c8aa507b6186493a846f24fd2b3e578858d07a22bccb0c8aa507b618649414a31956e2bc429e858d0ca216542978af3159e28c2579c49b09f62b2c4d789770ce2092c19e977e959f2bc42c683d107aa586455283db0c3249d4238927e94632bc42c689770f060944a158a1c94331dbc27549cd86721ba2386c8dd0e161c34986498389565a72497c67312b1239633998e08a7b632c1d8858d07a60f5c29e8abb157e281455b896b125e15e429d870f277e273455a453d8b1a0f4c1eb853d15f62bc4514897f125e15e40d580e504a62b94b528e9111b6294425387e50f5313d44db453daada260cc6583b10b1a28c42bd870f0a7a633c512982b12f61d84472854301ca4b2447d88bb0d1230849f6891908e62aa457080fd09ea092c4d9453d83561c3c2bd98cb076216341e983d50a7a162c46d88d70f52238c33686730932256425380df125e094cc708a190fca13d44c647a98d7e1b04c7087a912e528c61d8858d07a20f4c1ea83d715da287451889770a9e15e42c580e528ce19cc129960b119e23549b7933b11ba4b24239847905aa1c2c07f92670fe649c2561d3a70a5d2abe19c932494630f4c1eb86bf0d82636a4e6ce91119e577c5214983b1960ec42c68acf15a62b2c2bc892f0a761c3c523858b0d82235c4718673142916365188983139a2abc57e8ac30a9e094c2c688d511f614bc3c69507160927364c18b05155e2bf44e68ac30a9e28c4573d5c50cb21e24129858d11aa4b241e883d307aa582c072847908e603fca5092671d9e4bec7634ad5819a1654b484aaf8b9e16f4557849b15aa2b0c2ca84ed15ce53ec57998c10d7153ee1ea83d729f52abe2e785bd0d7263645578af2b2030f441ea854308920f6c93958b1a0ce41c420e9082955f5864557802507a200741eb8ac30a860f6cc7f809b09e21654c588ae6b1ff1654c5558fd947e021c4ae58f38dd21bac36098f2b1f7107c93a58f98842136ac7bc3b1076a27f24dfc0e5137d58ce3c19632b1eb090c1258954b1e728fc30c8a50b1e3094c98f58efab7a4f9ac76c39931d70bb418458cf87a60f5c35f86c1319d63a61cd9492b1cf15f42bd8adcb1cb039451258e3871a4e8a523c3d307ae291c7488ac892e70f4c1eb8972b1c30f4c1eb89f91d222862c6fc3d307ae1afc36098c8855b19dc15658ddafba14bac6dcadd1d22292aa24d44911a1635e3c6878116015b361c796ccaedb5db44f44a878d2e2a1ac61c78b0d1560ae3398a24aea70394508575188da49baa5fc9e914d6095ca5f56498f021cb2a5fc13b299510be21797caa68b0334b0552ef8b9e16f435c52d194ca500c56e50e7848e06840ee4e598e0e1e043984639814a18e41584a99a97e5192549c2350eed2a3e369832c95174b4c4b24a87821e0d7417492d126ad2a0e0d9837c94ff04243e944b58afa15ec25a4a7784c200fc05292ee92671dfc49944a5890e129252bc2ed065a0cac3b49750947b1774b244a058ce628424e6c673146126769a2808c92cb17ecba9452f92ca2a3c2978a83153200ac00e80dd133a29dc24d90e6933b00ac297801d01ba2a0c54c83ab12ca2a3c53f89cd133a630454583d107a60f541eb841b07b6128493c84ab058e2a1cae49443305e12624e6ca8315322674c608a5692cb2a0c54c899d31822a2c29780c3152628144b2802f004a00ac00e960b0a7a3e624cec52f01862a4c4b28a050a722674b058a8e8a5f25945418a991cb22a3c51e852f0ad660aa297ca3d15062a6472c8a8f31b22a2c4b280250b7a0f4c1ea98d714fe033416289cd041614bc95b84990a8655cc24d8a772f3a62aa51eca3d1cb22a3c5418a9931b2295e545854314fd28f672c8a8f133a0f44869852f14fe126cc6d499d95062a64c6c8a8b0af62a4c502896501ca0ed429c856b139a09140d080fd295a1f0c3e2899d267622e43f48a8726aa077c48c815305460e1c52b9789147939665498965140a396429c960b12ca2a0c54c83d731862a2c2c1982ab187142c5028a9312ca14e49df88cf26764d54151858915062a6453f856f0f52511452b582b94fe03344e64e5995262a0c54c98c131ae2a2c328853b1cb14fbe1ea83d730554f8e12980fc95074fbc5418a8f31ba273429c853f27c54fbe5418a8f0efe28144b280e504a64f0446a92c927de030c07e53ef95062a3c3bf98c312ca094c9e088d111e61cc41c388cf267628149f78651152663569aa82a305914fbe9f78a92b18b094ca57d4af2781))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8438b87a913b20e8c2b58e75288a0b043a547a98b2a05f423f8547038600bc012802b003a0f5c27d89a7028204b48a9450d82fa14341f88ab48a1b121c0be83d307aa0f5c9428faf0b2a4a2c23f850d13511c161ea83d712ee500c4b0450f87aa0f5c96844b18e0a1c0c3fc447f82fa0d7c1ea83d714be500c55b444989560be626c8217268d09c636089cc832b1ba419c852e82fb0d7c2c683d307aa0f5c0be8a6f28062bc42bd85430962632c57d87a92f263a4452883b30d82162c46788db032a143c288844911ba2b4c33684a7093213d44bf80df136e094c3f241958b1a05f425898cb15f60f5c1ea835f14de500c3d4979315e2150c2c588d3121e1fcc468888b106a0f4c7488a5104e20f44939847f0ada030c38b83a329760b6c297968b067226dc910819505f11ea60be83d307ae1f7c5728e9114a212c457d98cb04e20f541af8a6f28062bc42a1858d07a2162c4698835121e1fcc93c856d29760b6cb4587a9094d1fce1e983d71d22294436083db155a13d44db833b0dd11f7e0be84b115f6632c13883d707aa0d7c537940315e2150c2c686bf0b16514ca6b88d3136e0cd445988a909b21334268814307b604949be8443155912c61eb83d506be05f453794030fbe12c45698af10a86126c556859515f91f7e0be84b115a60f5c1ea835f14de500c5788543004a0074278849b155a586404d98fe896305f41eb83d506be29bca018af1089212c4bc984ed155a1654c8044b182fa0f5c1ea835f14de500c57885430b2a4a5a138c17d04e22bec1eb83d506be29bca0189ed0056007406e897f019a1654578854307a24aecb48979309da2ab2138c17d07ae0f541af8a6f28062bc44f681a10a86163401583d1003a16243c2856f01ba25fc95d80cd21a6132448f417d86be0f441ea83d702fa1f7c472865d04e215bca0189c714d627f42c6878327222354964824906be2584066942684e323941ea83d10fbe1974977817d0a720d7c01585cb07a60f5cb53898904e20ae45358a6713fa4d9c4b0960b28ce110c239847924e247ac831926709621fca138d2ef06be262432c81c311ca0f541e887df0cba1c940be85390b1a511415196310a5e09c4512897b296a0cf4a5f89b284e34e6c1ca884904e126261ea92ef11ca0f443ef865d02fa14e425183d507a219742c6878306be26249b6868914d6289447e944526760a8c9aa897a93130f541af83d30cda19cc24c89fd046208ac1d194bb127b0c0410148e5a5de05f429c835f0ca20afc2ca88e50ade5114535936d0ce627f2472c3d307aa0f5ca0193ef14d608c49b6866d0ce2126453147dfa5de05f41af80c30a7200ac00e82bd01ba15aca228a6b12c2582c4fe417d8b9e16f40be86b8864324f42ad898913e905f60be8321057e0b1416388e50a861f7c95d48e5a88a63044f2855d233614bc2c683d107aa0becbc48a4b067220ce91990c28fbf05f419082c5057e466c29794450ca263042c6854309561f7c1808af3089226acb0c8b05159227423efc3d307ae1f7cc158ae113d23a441238a4d06725dfa3efd5db26da0ce4472432182fa0f441ea89110056007415e944501b905f6c60835f14ce150c907817d07a20f541eb929724f211ac952417d87a20f541af98c114ce150c2c6878307a60f5c2558a6524c60ecc360925b0cb20e9ca2184eb2caa050c0ad899506761ba448a890d0fbe20cc190882d025e00e40be525b87aa496c94f520f8a860d7c2e7802f07a60f5c32882c7257612ac9078a651d220bda95dc3d107aa0f5c94b927908da43a2907c5430b1a1e0c1af83d107aa12ac93183b30d82496c907927323525c4c1f0882ca4b715ec287925b13f9498e1e983d714ca3a4451c525b8ce6511a7c8c24b1aa92b0e384825526bd26fe4c1984d30a5262629c98af31590ab62bf82ac86bf173c2de835f0d7124f62ae855f158d1466922925b249a11a4931435f8a32630429c93ef03320f5c2c198d9076216341af89e912aa1e1412993c111b626fc4c4893d1463106c25349898af20f4c1eb93070fca632249ec35f07ae14642c189d112aa26fcc6c89e904a616343c298c10a724f0446a92c9119e27642bc893d27de06641d883c7131213d44f087b901fe03f402d80c70196053c3cdc79b01190d7e28c98d906be2b0c55d435f8a326364c658519318214e49f7819931b214bc123838906be04949ce842f12f50d7e1c482470056146400e83d70b060374c60853927de0664c6c85cf146225ec99b83a706be4aea518c3d107ae03341d390ca93231afcb6989188a7b2a844b581c3005e0094015801d0136269c0a0812d010e5d3228cc991090e1464518870f0a7a0ec44d44acf8f06221630c8884940b0f441e983d70c325c2c83484c520fd26a62c6857b005e0094015801d157e128450284fb09da22dc4d38f911569264628c8a310e1e15ec29e83b10b1a0f4c1eb8ab30936284455f8aa10ce61e0c30c8acf26011466518853d0a3226444d4849b2c3200ac00e81c301ba152c2c683d107aa165432e865115922c16012801d31fe2bf4278809a95932ab4504896713bb1e0cc3749a9805600740e180dd0a960f5c250896f019a16544d584ab21d1264651885190a9614f42438449038600bc00e84a10b2a13ec0a08af28a3328c42a1852f0b1a1e1c51881ab0e1e14f41e983d713ba) (ReplayFast.packedGroup 6 0xe2c4b043f18f56503448243a390721ff21afc07f0352069419a89fd12b2092c0a783d307ae3a44012801d02d2026c1e8852f010a1bbc1af884d029e1b841e883d30d660bfc51a838b2ef90d7e514814f045e1acc51a8503071616549ea949510aa287447985451cb1021637d814e80ff01fc4ac8087141101fe1af81a9004a00740b4809b0746021c01581a50b960ae44bf8673061625cc49c896100fe02140ba83c707a20f4c1eb83f1054a0a54377852f0f1609bc3fd879707ee1a2c6c0842108461854a1a84b324d10fde0a7890910ba4f541c586b3130d0fc614a83d107a6599c80d43df884647ca1d1c35f04f205b40ba83d307ae06a474881a531ee296c4b38aa30afa0e8c55643dd8356067c55289d1318e140a1d1c0e50ce60b5c41188d7044a5f8c0d5819f15522a94c6389d086bf053c19a8025003a05a416cc09b0df60a820d4c52f034a63dc19b8a3931fa25744fc835f0f5609340a787c325922354a728a4d09de29242be814b0f7206ac0cf8a4b318e270a0d2c52f066e0e8c0d2895d13f206a4526878d05b263f4a7192cb0f550b661eb83d52806292c1ad814f2c4614ec46988cf11664cec45c84f31492052c25584d909ae1d543ad8515120a0b544b2880b259e4d5a0d4c14f09f214bc19b81a5029e13bc52481a907ae0f54a018a4b004a1714147816907a200741e98a3f013612ac814906f20ca01942fd83df07ba38f480e41a9829e13e4c7e41a5834a053c1ea833507a6628c11b81a908fe25ba160c65b2f8506a60d283d707aa500c4bb81a5066a053c36995a3035215144c341a9834a0cd40a786d32b46628c29783a303520f4c1eb8e9109f20b0419b833512e625644aa84ab07361432160c14307ae0f54a0198e7049a0ebc16081a10fc622cc16c8aeb156212ac1f884d685b309340a1858c858300bc0b4801d038605041eb83d528060d6c1e98af70a1e634c2af812d07e216548a341a987ae0f54a018977029e0bb45478279314608bc0a186d32b460ebc1ad898712b225ec29f867705824eac4aa88cf07364cec16c837c834b14f41eb83d528060f4c74898e7029e1b4c1d1852f049a0cdc1d7835b066a628c17695a302862a3c13c81a531c2143c575934d0b1a208c4f082250736151428685112f8106960a782ed151e09e436995a3049a0f5c1ea9403034a635c0d494e311a6233c454933b269a287451a853f31da049425584d08353053c36995a33146050c1eb83d528060f4c74898e715da2894580858d13d20e6c25585450a1906960a783d707aa500c0b48025003a0f4c0d28a1d095613e404d8a09010e0fc483741a5829e1b4c1768a8f04f2628c11781432b460f5c1ea940307a63a44c73824d075e0d6c1e383d10cee4d3440f8823267620843ed88b3044a214c47e87052f960e1cb7f837d0e021d8436198ed09f2049437d8179010e020415f98d31562250c5569779034a06a4a6c865309560fda382c74f0f0213642558af68b1f09e416b453d874614bc19b8335029e0f4c1ea98a3046e11fc29e8a468b1b0ebc0d08c4e8a7b053c36995a315b228541eb83d528062b2c2558545073214360a782ed151e09e4c51822f06fa0a8c168881f31da22a409284d0874714bc1268337066a053c1af86d30a1a568c1d1450d81be0f4c1ea80e501ce11fc50a43a3930e0d7c06f833507a60f544ac897f125e0e8c23fd74109310e8e3c0814f04320f5c1ea940301da2b2c52398a305da08bc54782790a8a12ac9a388bf1186208442e82d307860a8c1c3837c86bf27e4072895c8583261c499870482fb1b4c198414f8b1a053c29e83d707aa05f4a01850d029e11fc127858d0f0a0b041af98df074656ac2c7435f82fa4bbca5d82db0e2e0f5c1ea9403029e11fc127858d06be5b7c3cf8a4b10b614ec46b858e8f3f11fc0a798dd0b190d7e3c286c10292527a0bec17d06be297a29ec33d0a5d14362c6814f0a5e0cf42c6847f0f0a053c0b482c107a60f5c9c888d3121e4edc0a1850525f613aa23fc2c102fa2aea1d1c3a30a76154c4f243a393d2151c5764195914e20720a8c03b1339053e0ca82c125de05f41af858d005e009401583c707a200741ea83d714be251455d847f134e500c29d84f5156a143435f896b04a6163c46988b311520e8c26c89d90ade03740a7815124f243a402080c50f3e0e9c3de925d30c613421d1c17d06be297c0d992ef0b1a1afc23f88b313065a3c521419585824bbc0be835f0b1a0f1c0ca8a5f128a2aec4b583a32d4a28443628abe832b14f44aa82c113d21634b5288d3121e1e14c6f83d307ae14047488195138514f60be858d07a60f5c550853d1d22290c360817d05822aec2c693950c322afa29ec501058305f401780250056007416084f1134e0b0427683d307ae0b0474892ef02fa163429e856b08fe290c4b598f513b215ec1d9814906765d4c09687d68a7b05f455082c109e2009400e809b0a7a4bbcc6c858d005e58643f987df02821ea409687f915e225fc2a3808720191fe61e883d30c325c2c26291428fe70d7c2c68a6f12c2021c50247a9805e00740a094fc8a7b0b0427892ef02fa0d7c52f847f0fbe27642a387a90a791f7e1d1856b297609640d98301040d0b060be858d05822acc55a849b14222afcb198aa085830b04286c17d256611fa160d2ef0f2205f41af850d14be)) (q (ReplayFast.packedGroup 6 0xcd4184813b131660e419b8a8f13ed1c1611a8a3314021d3c50d87350e091d3e5008a27046a28cc3c581a913f61c242af98ee8e6b24a442e93e68e0b153472c42af84da09ac1cf8a82846b0e9c11a42818aae4e6a11ac235144e255c4de826d04d6466c4fd819f14021cd43c597cb10b61fb4506855d29e508d651387051402255c39a878b2f96216c3e5826d297627ec1d5893f04be09a41358a0d046a3afc061950101f6038407180010e9e196432a879f0ff64ad48ad916922e20abc40c881300264b84140479f84da097c134826b10224b4c3cb82af236e4774140c2dd05011d3e134826b2386465476991e6846b255c5068a010e6a1e2cbe5885911f6216c46b82510756008c2e685c70ca21d1439c82c70e7e5ebc3448209256e4cb4509866d046608d495e8a1b0eee1264b018a210936138c20b4735940209b41358387233627ec1c489bd0d6628b439a898b0e6f04eca6047359402093419e8957264e5fdcbdc8a21142e18642768a068e0b289c500826d04d6090411397f513f61c145108735071226f43598257145a262c4ab833d264d1cd650086b3145a1cd44de85532716255a39aca0104ae58fc4c5470584da09ac11397f513f609045008a2704b609644c589bd12ae067c1c4986d10b61fb409681d9019a283230ac3a70591173e32d8a0c835306fc0d445cb84da09ac1ce919a8b8b1e1ca7445bd8e6e1d3439a458f89ba4f822c1c6f30df21dda29ec0b525ed14be26584c92471143e2fb85db0c3d1436367860e87a71e04ade83be87a300ec49843c78a8e157c2a98e24870b0924123824516ed06a6136826b0e420e120a7c247048a258a041c5370a621c542bb402fa4ae0ef2015c78b2b8d009601290530842492a012c41f083a417200ec02f0a5e1e2c0d4853d0056053c1e383d107a60074c158aa9144a25eca5a98e504a25d84a74885b10a6216403d8083010e1f2c99d88fb13660d5407e89050d1613dc28680a32cfa2b8425797a0803b14f40a78025003a13f404d858306aa1bec29e8025003a026c015814f0dc20f441e982a104f2163c28786ef244e615c90f458f8a5e14f4017802b133e28244b3824d0ce652cc4824583829e0d54015814f0dc20f441e99045208e4054aa186fb209d14f60d4814f09f225ec297814f09fe13e44d9824d31a200bcc15802b31ca5d8442b88530fb64cec0bf807b0c5a0d54150827905ae289228ac24d273226b21ebd8b7201906a61eb852e810b108490f402f805e2ab42978515010a06a40a783550a1e00ac0178025003a13f42ca809b209a131428643d5a18a107485f41a980560f4c1e8814f06aa487c04292270bea1b848be8eb32ab900be0a784f915f6053c27f81a9005e00ac1ea8a5115ca26dc0a9852f0f1a576c9db85510a7627b458496a715e1145657d83d7805621021a8c54f2bb500be0a7834f06a226dc1e983d71d222b940a5852f049a053c0158025003a25fc017807b013605fc27c87db2fce2bea017c52f005600bc4208afa805f0d444db83d307ae3a44015814f005e0f4400e84f9155a14340439793208a631c26484c502825b42288d047083a413a287c02b07a612ce20f8423245d0d4629784b306a202645564351829e0d441e983d71d22143c015814f07a20f4c1eb97932456488c37d841d2475143e0a783d507ae500c53784fd15f65d5c1c586b3161112ce0ac814f06a200ac27e8afb2e8612cc42f89ec8a1b00ac1e883d307ae48ac911841f209512ce0ac814f06a2628cba1978c88ff1b2c4c1402b829e00ac27e847e834b0cd4150402b834a106c012801d013600aa190c68b04f201fe30882a0805701fc0d2814f005e0094015801d08fe269c19086fb31fd0c86190854331b226ba23fca31034910be98f94e486bf19cca8f8d80834b01fc19a835f133e14bc0a784fd1552259c129971f070e10bc03d83d709ee2a8c1ea81a515620e2c1c78a5b13a204eca01856d270d06964b382532e3e0e1c3c6859307ae11fc55298d30b06069223fc96704a6250c1e395ff14b628243628aac885f259c128878d0b26235496487ab14110d7e0a784ff00fe2544297807f06be26cc4db97e311aa23ec96488cf26761e24129971f070e2634a8393552c5219441fbc2a307bb030c164435f89f2053a0d2d3a713a101fe03f8443034906a6279814e834b14bc03f814f0c5a13e4279841b034a0cd4370824d06be06a41ee897b13e25db4359819f025a635c58098b5085d0f76126814f2e3e4ea41c586b313e90d7e4b08a6b0f1a164c467933b13fa29bca4382a0847719cc2c741a9849a053c0d48ae10d665c7c1c58aea835309340a781a912f61accc6b8b0107161c24be5885b10aa2144479985315da62bc29c873083531e34b8f95ff071608ec57b81a90a7262ba11dc6b3029d06a60a786e1130e0a8451a8b09158e09e4226867315cd01fe0b481a507a60f5cc7b81a91d2201fc11d8a5b12ce282455183dd049603942be814b289508ee0a786fb07a605a41af807f029e06a41eb8e91034a0cd411d884d02fa1be42c382ff0d66140c01585cb0572053c2e785bd003a19ac16480dd318e1c8c1fb866d2ffd08ee11d822f07a6009400e816901360d7c03f814f03520f5c74881a50b960cd42e786f90d66140c2ca94950e465ffc33682a107ef09e429783f112fe261c4bb896b26a6) (q (ReplayFast.packedGroup 6 0x30c0ef853928860ccc19694e702860cd447287b910a624349e88a852bf62a520efc37103be27249c5895283bf15e413682692d3e08d41da824903be1ee43f4814310aa0cac9e8834d150a052c4cc43718fce214cafe837086e719ccbc24371a7a22722191c2490b210ab61568323151a279c11a897915f24d5499e986c86470ab411a826b0646258c4e48a9101ca09143c4935510464cec3e588fd01fa0f74a834323846a09ac12a832312a627ac072867326aa208c99d87cb11fa03f41ee8d80864708d41c4819f27a2214c99d883f06e61d5c16a80e5050225a2156c26d04d605dc8cd8235138a29a452a824912be0394536867326aa208c15788d70f964f449df81d701f9068e1849397028105de11a8177066a068c54b8b07130a19cc3c5825106e1068e0bb82ad034609441268353129d068e156878102ee0cd4136826b078a068c38087570e120dfc53682af12bd068e0bb835303450b6633982ae83470ab43c08177066a0f14429823503460b641918673066a0dc615783c486470d1c52742d9846a09b4134897d12b619ccb4f8839121225c44af96e11301068e156878102ee0cd41e281a310ae216c16c82eb06aa59444c042eb878a0abc11a80e5078a216c1da89b502920894791857915a22be4a74849b010e2aaa16cc235076a1d7c339897d136a03940a482248347215c41a82ad02ee0a6c19a823504da09ac10b819906fa0b643ad867314da252c1c581a3034e0d1c5278323059a45a4496902c85b309b4135819906fa087410c885326760ab43c08177053a0a6c11a83b505ae0b5446e85f905b20dc436586bf0d862124175882906d240dca558e3b0fc520a651b890914e10bae136901722e252ac41482ea90930e2c1a38a3685d70da408582ea8fc700e4137437192e20abc57142d990a64cec10c823505aa029c16b826d04d606641be82d91276257c1c581a306d245c4496903685b309b4134969f10a64cec10c823505ae0ed43c0821d11ba17e4135819906fa0abc5278a6d136a1b0418d838b22e240dc8ff8039010e3c9a157c85911f6216c3e5823504d636041ee9628855b05dc11a826d04d6258c548867305b20ab40cc837d14aa067c0d589c9151224bc16492c10ca21f8a156c17705b22a443be82350ce6258c07282af076a09b413482ad14765a7c484834d150a2a544cc857d0d7e052c95742ad82ee0b64548877d046a19cc4b180e5055e0ed41a9835513322a540a486c12c9a0ab42bc8a81151a126c4428a7485b3258c125835313310abe38087070e125bea0bbc235076a09b4016826b00360c241b88177152e258c5488a5501ca19cc3be81a906fe0df441c82af15121c040cc8a3b139215ec0a7948f150a050427b983882ef0dc41368309046a0b640bb893f0ce61e2c136826b2c4e0df40cc837f0e020c240d48839046a0ed4016801b028260e442484f71266250c123838f130a2ba4072948e928708d41da895313be0394128948e927f27ac1c78b069273214c99d885b076a03941288905063e0892499c57d0af62b6a0bbc12504da09a4157813b12be29b44c9983904a22a3c51b833702925d8442b87db02ee01ec04382a10c5a296216cc37104da0c2449982af027629ccc1c94c305b229a2499c37104da0c240928933160e261453989f30f165f2c0d4885b15ea1fb42a390e69267230c42d88550fda23cc499855f04d616f41ee8180926727144f581a92992278a461c7812f964f9c4a9437184da0c24092823504d60dc454b8b07130a19cc3c5825111865f2c42d87ed126627cc0cf81d901860b243289784926708d41b88985160e2a5c3c5826d0612230cbe5885326764d54152867301ca0b5c42b87db04a225340928269027626ecc1c8a8f14a6052419b91f722f605dc16e892c91872a5c128823501ca0d6c1da826d04d2589c09d89bb30722a3c5298149066e52d4bb0835d06c6216c7a3822486e30d6c13683090b7e1734135837112c62a44461962702762664125892f0cd60b223f1c7e3151924be3be82350186515453d48c386e22a443be870904da0c2409288c31392053c0cf96b2918709b4184813b133260e4a4c82d915190dc61368309024a1e041c5892f06e224a442e97cb0786254c126813b129d0dc61368309024a24bc1c587810e120d6c13587310e5e194416488c3018608d41c5878127ea254a153c371054e0dca461c0c3027660e416c8781046a4fd4461855512d10b660118269003613e416c492f87161e04384826b048e4f9c0cf885b10aa1fb447981d907ba1cba496c0392f4121261368a53061204ec424490984da09a41a78a8e91cb26c4546824f1331230e11a8a691f9e25e245fc0412a4d217e34b95811059212651d838f138120e6136826904d60dfc1be87692d19207632882c887bb19441ee42a7854e24b21b3c36711b901fe47d92c904d219c449b868b00f601fa40cc36b06320c6c95747f993ce0e2453447f392c6257c1c489528fc715449b747df84a25d823ebd46112251e7e3cf89db13e6272432d87a984a25eba3cfc0cd048a1e7c33880e72f5a567c54b479f95ae504c540474f87165f2a39ad84d12311c1636589be8b9f15449c54235940208d451985cf071e0e2c4de82af13f5173e5138235146628043c58705137a0abc1d289fb0b9e1c24397892910ba56fc500826d04d2) (ReplayFast.packedGroup 6 0x9b49918a890ad20b648fe854f15190a9e11a8673267624149aa883f128203941b880eb076a0da41b587b900c60c641538a3b11ba0a943c48a8c855b08d433980e501fa1f0c99d890526aa0dc407583b504da3e3c90092ab06d21e0c3dc8a9506320ab21b8c26b04da05dc8cd8371018608d44af80e501d629b4a808a5486e309b413581772336257c07582350592194453686732f9e29521b3d20b30f242e2157c20b04124af49dc8910854b08d4072808902ee0ed413682690ad6510cb7b94ac834708d427e84fb09e22a5453a9633150903ae044826d04d605dc8cd8235076a008c134801b034603ac52a8963152203943398281061e0a944cc8a9504b21e441258783265a2a242bd81ab0e1e593451d834706e103ae0d18235004609a400d80eb05020c3c4dc89811606092c33982af077a5d82075c1a30f0e09b4134828106ce03ac4a7824d067a5d8442b890f2ca2256cb4f94d312e103ae1b38281004609a400d80eb077b0cd41b8d55b054103ae12880eb04690d9e1408787046a09a44be89b501ca094419e83c510ae59442e28a4f00f60d1c1504365867a2102152c30f050209b4135817723362a3452a896313322a5441c82eb054a28ea175d64b0676594446942a5951a08d407285790ce60ed413682692d3e242454297e3152a4c1c35f8367119d0a06044826d0e6d068e0bb85bf0b8e1acc220862e811305dc0448281054a254c4e4829d034657344e084f10d66277c4f783392fed0a961408953054a08d44f58673139209441ee42a584da09ac0bb919b0502271411a8953139227ac0d189c1054a01ec14d95cd01321acc4e789ef0c32425a152c78b046a19cc128826905420cd41a994b506c60baa140c235050225f433982a504da09ac0bb919b12be067c3f98963029e1e2cc36885b10a61fb41b2812503b2030c164865127e10d96136826b02ee466c4af819f12760c2414d835306ca04b44a74365907e08d41da826d04d209ac8888ebb222e4404879913920060dac2ed805d054e2372152c2a5046a0a044be86730c224f2c4b142a5850209b4135817723361fca140c235054a0a0412280e502ee09b4135919b076a09a41b8969f06ca29b4571819f0afa17e43dc8853077917e613682692d3e17e457143bdaf960ef43c38335151e2c0a2fcc14302960cac1a689b487bb0abc9ea4371861e0a941408245059e293c581878706721b0448597ca86cb0914167430f8d6605da16cc79128590b3e9ea82d904690ab64848a3a85030a041c482a582ee2a443598a950f0629ec11a826b30de5cec40e41a384da00b4134801b03450a06136826b02ee466c016826900360a0451b81a3868e068a140c245050103ae33980ea850308d4136826b02ee466c52a8a6d0ce61acc538833901d70abcbb0408981d602244e4826d04d605dc8cd8a8d10922a4411a82810592030c3f985532c150a0611a86730ca20dc49b740eb84da09ac0bb919b01121fe4075823505020e2453686730fe60abc55786b314e10a06044826d04d605dc8cd823513d619cc3fc80eb0fe60abc55786b313dd03ae14080eb15190a060758a9101d60224136826b02ee466c51d87f304da09a4b4f8a8504d605dc8cd87e70f1208d41da80e5260e0d1c0efd397133103ae04482ad04da09ac0bb919b046a0ed413487f90af221243c680eb138a27044f583650ce65a1446788db11ba217435d96ed264903ae136826b02ee466c04487f90f1a212411a838914da19cc0758651274103ae136826b02ee466c04483890ff20b242a980c3046a29b4b0587f28113077c4148089138228ec1408a40811320a4136826b02ee466c04489c514aa09b4135817723360a0452e4089905221242bc82ad046a0ed41368269011246e41b480eb0ce60b3c54893d110b608940a4830f23760d4c4da40eb84da09a404491b9055a0dac1b48235105221242bc83b501d60a9416b883910462084112831d0ec10a964148849046a0394152865114f6254cc44897c854b09acb9d82c881d709b4134808923720b741568235054a20a4014826b003617e407280eb07ba037416443dd84d2456c12f8651058e0f74858803f0502251cae045f9a7a24cf416b4089855a08d4152882910920b2c44285f90d864f4442d826d22e208d413d88490af20ed412f82250292053418991f711ca194416390b7053a0a6c01f91ff206e176caf980890ff61f8c4a3879691cb09b48b892010bbe09ac16480c30f1a0a6c81b93f3011117e6136826b02ee466c4e487e70bf1221611a82cb059a15e41da836910722062424c2550492272241cc78d0f122a42414c9e7105208d4546897915f20394a804829957203344bc41df83be25e40ef8a8d13ce2ae4136826b02ee466c53482ad046a09a4066973b21620b3457c82af30d9077e0ef86c384da09ac0bb919b0d8629740cf89d48d8709b4135817723361f9c3c682190d864fcc9cd80cd08f60f723f3ca55033e27223f1c78d27e603341ee46c38d86067c4a946c384da09ac0bb919b138a0a0452a41df846a077c0728963046a077c072895303be0a0411a80e512d1077e0ef939b139217e65488a7b0f124f244b143dd84aa17e411a41df83be194411a837104aa0f742fcc37313d50f7611a855727e22af21b8c9c90aae29ea0efc9090af209b4134969f02ee08d41da826b0592)))) (q (q (ReplayFast.packedGroup 6 0x11261db85810f221c5c30243bd8d96524403a84db0d2e5b24abd431d8cf619e4016423598a2316a0efd5b517660e2c5da41a98606612a03fc92710a2248c459844880eb1b2cb4e402d8d6a1ab42e9402985ee0bfcadb40238112008c01483a7130900a60118089074a0e9c01489f3160e0c74562402981120e9c54b40238e4a01fc03a849b0352008c01481df15f100a611a877f04a615549e088d511f60c7c1de4023811200b4011802900362ae41d289d5280a3e6203ac1a901120e1c11a8075157a0e944f58a91019a1e049fa4075846a19cc0448387005a008c0148269003601d42c689d51f322a7412293cb27aa184430c885b15821f2c1aa95990f55163611a867301120e1ca58865b2f9e27220d4c089070e08d44b4897d0ce61df432d93530d1225d447f81a911e6257cae18561074a254a1dec089070e0e942e689ea863f1df432d9506863b1e2c0448387046a03349fa42df8f76549a16ed879302a4ef212fc7890d15077e11a867301120e1c57f865b2f9e2a320a7c0e512b903b62ab934480ff053c076858d00fe02241c380750f3e27520a7c07f0112053c1d589da829f08d407680e50b1a01fc3398089070e230c4e4878b2f9e5404be5885b11324f3423989d481db01fc03a895280ff08d42c68673131201fc4b6895f130e26143be819f046a03b42bf8089070e09b4134814f12c60f0c42d88531e464ceca82814305ae1aec18f833312b501fe04483a70b1a26240e1825f14aa2a5c54087e70afe1df43848245046a039433983b505ba26641a9807f03be210c3f88761063a519216ec57f046a039433983b505ba28ec1de8149152a1fc41aa807e85bb15fc11a80e5076a09b4134969f068e2a1403f814b0fe1097e04481c30b1a0e1c11a879f01ca19cc12f826927961e2cbe795012f9618442eb80c50192216c42987cb267620fc3d5935505ae01ec02e86350bee0a841aa834706a6253449c894914c22914a3282dd05be4b6249cc23501ca19cc3c58089070e5f2c429933b05ae216c3e587ab00ba4d5444c950101920314be7824504be15fc9fb93cd2c120f3449c819f033651d4a904939846a039404483872f96214c99d82d710b60ed4112898b132624e44c7498b8292052c310494d848a08d4072825f14e62b5c4a6930d1616294c4dd819f0afe1c2c1de49898732022249cc9392a09230e1d580888b9b15649cd8a908b1b01d45688987160e27ac11a86770afe163457781a914da1c240cf8a9112fa27ac12282350cee15fc0448387076a09b413487811186216c4298f2311ba050c35d89390666293a2c6c97d13d6091411a80e501120e1c1da85bf0b9a06843838a910f02230c2c688530286237435d89391286293a4c3c3a7011101d61d2808880e301d40384983819a4cba4c0c1bf0e420e64b6e4381837e1c84a7584bf070125fe2aa859092f73ab423286490e9525e612b9389040525de90c9217098a484a4b9c58726fd25c6078803092df087c0bf496b875206d42b498a492cf0ad435b85d292c3036c06c883892bb094c99c453f8e0e14fc46e88cf284525661308f1692af1554b2d48758496021c9ad8c208c470eac105462190ea25922d1c6230b461882302c6052fa92556981957a92a312acafc47358e6a11fa00ec01d2765040600e81008c4b0074312494f803a60424a5c01d308d1c6600e8718837b00740de466f803a19ba4a3c01d28a11b3600e86cc928b0074a044943803a3612178c01d05e1250600e971a927f0074b80493b803a5832499c01d29b504ce00e8132925f0074a354007803a001a485c01d26911aae00e86aa91cb00749994885803a4b12424c01d258520e600e92c68063007401845d3803a174a414c61929e11a0e30c86830eb61b9a0efc26d04d2077c51d434984da09a41a493968ff308cc54947f38efa51523f1c25107891d3e3c0874e8f4b1e04a7c47738ce6630a39bc07731091cce23698208d870954993468d8bca5e72303c6a5269517e62ed95f08ba30954c2d440782ba1e921cec39d2f110f762148e8a877b0eccb264371871a1cca187c2532cc90b3e12193b4855f090c34642ad8f0e58ea153c4212d350a963c093c285031a749c041a38c0e1dca0bbc1af2e7103ae0788406811303ac0d1896312d2022415689788113007411a81a312fa19cc4b4896301d602240bb85d10b7e17342e382590f2215ac99697db0502253c12697850ca249149dd82ae83470dc4075808902ee068c12882a7157a0b3c12c8791265a2bbc2bd81ab054a13c427e8ae31606150c56e42a5811205dc1538abd059e15ac128823501ca0ed44da830f0416030c16382a52e5e52b2187c9b5024a0ef41878b02877b094411a80e5076a1e1c19e8f772906021c0a58aab09da2b8a167c0eb15f20ab62a7939a854f094407582ce83472a44153825304962a340d18998854f08d4339826b14f60a9c1648651055a2a342a7936e855b0ab413582c90ca229ec1b880eb011205dc12c856b25824afc1048a8903320f7447e883f077a4c8a1eec2352a0e1e0c1878a94877b08d433980e5076a09b4134933b11261ee4482943b06322a0451d849b12120cac53a8a95066a5bd2156c0890af215ec54692c115110a9e53d823501ca05dc06182c701fa1f0c41f82ad0cb20ef415385790af62a3416c8a88877b0dc4075808902ee) (q (ReplayFast.packedGroup 6 0x29a25f0c03f00864242585cb0b2a712ecea6a98452a712c2ec2295d296130e3c6ae4b07845a080a582c7690ed6183a581c6bf2da92c067068d9f071e321257fcc831c160e3c6ce4afd8b92600a57dcafb15fa467423890a495fb11a423690aa95f742a48cc847723512be6114820292a7090c4a949518f0e254203fc54500fd2bde3bd8d5495cb0934572466f811219ba57ac24d2fc92bce2ef985884e31e1c13840298d3e00a2414c78310510bc636e82f08e3b19e438e46a78f0a4e421bdc6a706f52bc621d9790812f025c0498aef804600c24b9c27912e51a163be8684850b098c1424aed848651fa575c78130752ba601d92d694ef0f3453b4ae787663c4a2d9c5b3310d2b96339986a95c70994c024ae1836e5fc2499d6db12651e7e2fb879e95bb156c6524adb9b6e156c6cd4a5394a609a41954ad98ef650724a2d6db12892b5e6f48c0b067a364a569c33d06722f92504cbe1141106560ca84d295a3308c19b8d568b9b17346094acb9a76301419b8d8c95934cc4b2a4ac7837a08fa562c11d047d2b06560847508ee3a92560cfdf08f23a7255fd04508f2414255ec2f306f92abe557905a95770e246b94ab78aa2368255ac24f17e92ace5598ff708d63ff2559c47908da41ea558c0bb05711bb635f86ec9553153c5544aafa4c24644c2b9250955b046c4c74aab988e0e3c6934aa98aa2154c6434aa58efe51249e04aa3883a48f22c2c5850eed2a8605e84608e4706d43914a9d8a3e15b254bc24707892a563b5874a9527090ca004a91826e04fc018472384661fe40d98722877f1e1c1df4a8d827a04d40184a8baa5e4ad24b9c0ad12e507be99f81ee9513148c2b64a85a0a6484c0b9912e95030224104820b0096251a4c6c94713190dee1bd811d05ed1ae62f486b88c87190c0e74a7b8bd229b20dec1bd138129d6013954e94e7044c0a04a7185da5e92537c5811bfa151c64045818a9e1602536c6990d7128164f18a0514d7011c8504a69808a422236cc6d90c1d102636c840894cf14ec6504a658b6e170c35c4a63acd6141a272c07109ca08fa530c5572bb50cce0b286dd05da0cca52fc1df1781297603c894694b729646048bdd06722fca52cd557066e0cf469f4a5598162fcc5db96cd1805166697f85992dd62fd22ccc59925c9294e509832e94a3284c9fc4a4f80a65f42526c7830dd9292e2f2873d1315292605a8498948f0ce46584a458dba2502520c7691481290e4ef962e9483193c5094a3f8e42595a391c63d0e4528ee3509376947325cc4c249038d82240a51bca130eed28d651a8ffb08465d6a0f7c1ef122128d686790d508423fca519c12300611c6e31f871b0ba516162c286d90ba527de4fb8dbc881310243074a099a5e28246da4a2d849e2c52514c5070b42139c11f4a278e3e174a512d159228a108c80849e5885a2792510d4d5122126fe35093808b3326fc2cc4a1dae4a454250dd091213611ac84a4599867634a20fcc1f90b32097250bc6050829285650a9143201e107c8a44a15942a108c20e9006942b4014210913c94271b6c36b85d2942319243bb4a0da2fa461c20e917e8dff45f48c284cb21e11bd637a86ff0eed282619d8bf6940f32f419b8bd4940b01044f14a01a10e5904835841d20e50f7e80d8a0107be40c2500c41d083e40ca4d7c9af243927f60c2818d047d27a601289e9248527eebc190c493f32d7c19b8b7893ef34d419d8bfc93eb13844f949af935e49924f9c0830add27c6924912f13df131c92349ed846208ac10349eb83ee07b411f49e9a4a6108c82a48a184ae2282366c6cd1215279e39f869893cb583c2ca849909451396272841293c71764a3849e1a326108c80b49df830e064c11f49db99a62f2419e8cec93b3251c11f49d5876e0bcc4c4803093a32d645c2833916e5273641c84ea93930c2c54541678232059a4e3d52917c630924e2d4eb2a71270e6c683391a75078631981e086eb0dd41bb82c88a5714ac3fc46618e56198229ac7190a6906ee850918503a643c20c5c1bb036e00c2099c04f0306062c4c4813301ba07944b449c1817a11922f1c5e32a6526fe19b833d1a9126f6115940a93770ee40ac823e937356dc354471d88b21c74c1684988267008c4c4804f026603724dbc55f26c926d624693ae936710b42c749b180e601bc11f49afa276417c92a89ab0f5e1ff42fc91949357017c2108173006e02324d4d66b097d269e0f2823e933f02ec11f4941868e25024cec46308c219242994999900a57c22c3d7b10d7101c62c380708c0b161c30245838b0e160a4cac5872d7518f62c3863c9327161cc4a498f8b0e61f24c6c5871dd506262c381888d47161c351498b8b0e5f4a4c4c5872e111a862c386a08d33161c34c49878b0e5f5a4c2c587256125f62c397fe92eb161cb0f496d8b0e531a08dc587023524be2c3892e92d3161c96e40078b0e001a485c5871215258e2c38eee92bf161c97341138b0e044a3bbc5870eed08fe2c3823e92b7067c384948892a704b46aa43c1848e0e241e093a4800b004400280d0929b1ff4475957892931a5c17449398c4e174a47fcf0d10ed230e23c952c90bf107ca96484390225482261c35d10bd119e2618466846b08d463c47e780b61e6a3cfc0431e4d173619b8d448b1b16346fe85451c0d16362a8853b1c0116062a9853b18fd) (ReplayFast.packedGroup 6 0x151c70044bd897a06d48654b6f96de2dea0f9c6191b05079e0f981e712d11e562cf8794a5774944930841d24912ab627084df15594ace36081492cd94ac603684312c254ab612c82028b8b03942e2529f804645ac4a7503b883a40ea836d06d20f2107483152978e721cfc4c55285827e20e4919527184621262934c75726dd263609f898c8d131e0c34452638f0a1ba292dd25b18d6151c6e0525b8a861574638525588ee54b2558c25904124da455842ab86ba0aaa923d16b2d95491601d80451ffd48fe9198f0ca4772bf462885e9304a5d2424c522f86a652da90bc0d901b600c26dec7390e7e1abc91c4a6f84f202b46de45818b0229ba8fed3792491432e9bd84bd0b8614d2859d6790945387e118822b04052c2605c954e957756dc7168464846b08d455d8b0906b60e3411a4d599b1e379c1c78c749a9f1864bf04c9f993e0f12695c67311c5327eb288856986b5cd43bf87891c5125c6077897093e3046435149dd83a243f2495c6c12b5900be1aa829d05220bec14d82c5057e0b1c19a8305068e0d4c017841b011218ec28385090b3e1abc859801d0eea47f436c461d8f06254a017c63b011219d490b85e90e721abc8cd801d0bde47f40178507094224ec36c402f8e4a082c956865109da126c4ee91e721f200bc3ad861d13e224ac44a8f270d8234aa4f8d2572efd18766a78d590d96387a017c20b255a43e413787fd11d6327c4f888952196176c793861d0f061ba448b891310ba23ec0178689186a19cc0668b42993f43e410592ad1256495cad68d7d1e4e327a8f3d3b12b75327eb4491e70aba150c64f52178a121414216863b0bd2199c357873f0946456c91750b38bd2199c39c86af2476128253ac40b0db1277625d937714ea5a22495d2ad21f209bc3fd88010ffa4b4c42588eb072e38f49c7952d07c224ac95190b31e4e187490b89dd1e5d48ee49d8584a47325cc00e504fac0a413a919c1f503d208fa1e9c38b07a52efe5fd8c29071e2efa917c01d1276183a915c84118b947ce8f9854f0a76366290ec1d121d5485eaf4966f23a134ee3b58d3aa41f150c39a52018d424dea8ffd05b2492108c9304a87a40e47b493c8a8724e547f6216850708161282650c55b0aba150c6504abb9576364a8fbd1912a5a49228dbd1b72ec11a96adb86a906fe0df43529670a3e75a0c6cd51e7a4fe43ac236929c94df29bc2a1855d19352ade2a78ab6a3bb06d429851c3994a151464d51bb876a613a8dcc0cd01f546de9e28686a353423c2369132a3334c0c4b251698022618a8adc7690ede1dc42c249c18c8227024dcc9b92a692b1e3208491158d454e8c890f303a6428a8a8c0bf06f20ae28a4c46d08f24a825b7cb6f07122cea88bc2ed14e21da41bf50299b365e3c640499584f202b40fb81ed13622652324c649266126560fb81ed1329197e814865e91c32384835847b1fe5425684a8978a1d31c6429b49c3938637827efc05d0bee3f7a873cc47067231da85bcaa93132381a791cf23243142a685b90a8a18311642b750b99a6e361c19c8dc6a1530e9485450b782764252858ca1327d542a609d8978a12b036c06c884926f9267e05b899ea10f0cec68d4e83940228d423d84793151144620884130b823a0a259c5072cd6296a042c08509661442382cb9316d22d6c5c487051715264e26f8992a09f124411f50379b42352c19b8c188b9b17346cd50339b26302c19b8d40a0631e04b964ad195a236da622c163188940b623c9066949302bc5244c4581e25cfa4aac95507f92afe55f8fee970b2e1419e8b1697632ec46228bb50676319a042d227010a4112814d30507c5407605c823e9f5f3ebc80dd01b08ee11e491f501ba18e11d4861500f9b365dac7025007848a2c827fec90d0dcd3fee01d804720293fde912952d23093f7e9b9861c928b036c06c89449f9f262406e4fafa452489423d90bc9f33177cac392b49f1f1a8425d4f77856a5d1a7a3cbf101b93c8e9098475243936f609b800697e302d415b864e94bf30ec665838919b9044e079811283bf077c52f8bfd07122fc262ccc591b790e8e1a283a325691826bfe86089dd71d242bb426b84d63bac0164f178c6a618244dc67111352ab6556823e9e2725d42e94609acd61044b0b860906611b7e3bb86050dbd3c3600a98189ddf1d043bb4eeb8c8e192c4b14ed382320bda75fc6732eb13aeeadb9328980708fc08d8c029d4b5d841e28e3bae46389a533c3c70aa2299a6dece3b1ace0e346de4d7f90421f72643cd7f1b420e246434d579aae105a74eca3f05766112745cd7b1b3a0e2c70549f1a1f254b44f84d358bb617dca8545978b2e34d42ba4c358ce619c461a47238e46080a71ecd8521a607548484e3b98b2319a6c2c1d703a245026abc8150c092be61178af883f702240fd98289a931c642994a418ede290269fc48707f92b167d38504823304645624d3b8812239269ac7190eed309639c89730d5520ce9198833184a11a48604a1b9436287650e847308f244fa22fc64508bd2ab62958aac8ae70ee4442948d047e06bc2b94a1188ca19163228a109217074ca4d46b18d62242a628c5b72aa5313e74384791ee5309691990bc97c3011c5f04c098eae507a602c48d25e658aa51bc3b9146d300e29084c086ef0ddcaa582f697cb1b4c4994be3a5ea61fc7484a698082))) (q (ReplayFast.packedGroup 6 0x188e878917d0992460a0d1cec30d6604dc31180db0756022406c9443128206c418498bf057a26e499e4137a3023b0c1d58089026e068c55093ab01b229bc0f881e5125e0a829d5cec303460c04a5d83ab288604dc35981b1257e0b24a9c96a72ef64cf20d1c1b1094e110c0d153a18d6e1abc2e941a38ad206c41d58ec30d6607f4253842d0a0a3e9c0d1960f0591068e1d58089027e04dc0d884a312e207d40f491810932068c150539d8e8a082a612c78f18494e665908bf717a252d460f539581fa4f8c979539380620a2417b518188823c4a7a7ce271b6a2eaca5a8d109e2706c42534ec3836234b696c84a6960f08cc5834a8b8e821cec34c8f1293e3346cb618d2c8ad746042359188881f177c54541b1836215ac207862292cf2dd466a8d9f1b3a0dbc5fa440f93e2008c7a781b10b421e442b597550756572406d82070e96259c11889470932103c35b88e493e31284011842d0f2211047a781b10b4215ac1d486b731d262fc1038aa10e96510c3b288e504621c4c307894313e23b0a6f9c57d0af637ca9c0c6b30a0d4dfe96c84a09e9f06c42b583ab058e082a52ec30d1e9d06c652e81b10c824af42d0856b058e572a9becc01047d39d6210926694bb1acc1d580892d4e16842b5813b027e54249bf92bf25ae06c433386691cea36f452e4e75888601b43b1850694bb0eac2b585a101124b5c52e842d26f906c61d5856b0b424dfc10481b11cea1e443a5871328814dfe1d585a10ad6627409f813b0d6602243c881e501b229bc01882c72b922a843a594430d6e24bc03888e50c1e11049bec50726f331142504a5d81122972785c03f1e1609da9b8c67126e110fe21f92fe90eb04fc02a46b189fa129a134c279015a09a4358442787b6109a386d2fb0fbd144e33f870c86df03943398874835b0cf43c186bf0ce6039412583b5029615f4bb194b510ae216c42987db1166089446e817f29be029c289810d06de01f404081aca6e71df432d94d8a68f092c0438787067a5fbca74421b8d7e1c1c25594df116222cc45d88df04364d1a9b8c0e704960cf4bb1977f10b61f2c44c964701f94db66ef95db1b1d437e99090dea6d318d4158535f80825752534cbe114d12a6654c93e6a6b7573c3b94ab5956a366c1268c12956b095455a4e95874a2a02692cfcb1a4a3a524e6c6d113992a5674384771edd1d963b28a94a69b543497f534ba59603ea938c03929dd1296252845295771bec2208586935326a44dc40f380ce03ca36cc4dd0db10df655d927106f94d261d983af1a4d318653a87188a9315246305345a5b236c2175c78505d54cfe12280cd03b54cf628496e30a094ce6a0397a3286d4cde04593711d8d10665db838f17e5105620a84ed08313006270938097bb34e4600815317b94cce15b82c8a3b32ecc1644adb8c0a105a559cab315b529369c98a4c95c30bcc570452d893202f429687f8a3930294c0046eb8c321baa885d10b23b213248e44fa79f4e4bd2997c43727d14cb66f48d93067235024f7c4cb13dd4c9e150932384d201dc018471b81121c6a98fd2250a5e44a2983c279015a5eec9c489848a5b14b42325305acd65fa428053038e2a5a22980c57729d51d8e3b184ea945b1e745164aa18ece51ba292c525154145268a4847324e9119e23390d521de11d4875446788ce4a0c23b92a888cf11ec23c927e823f047c05e852908cd4bfe9f082a0898718d426152fb8c325f7a516d3590ba5046611f811906ed17462e88a2ca5e71744979824b16ed401e1219006a5e717445168bf6a5df2dd4aed8b8ca4af443423c908aa07f410c23a903e95b741ac83184731fe509ce4028272956f2adc56d4a2d84a628b27aac56d1ef63d5426e96b6976b495c5da52e7898e488a91cc44d19a938462bc857d0afe38421b8c56106e1294639f87390cce17a452890b10d3e48e2972c973051d2cd62a28b34995332742a28ca89aef1c243838d768e5b1dec3964a33928e28ca533ca652a7e43a21e3c3c714cd1b3633386cca5b34b649724629adfa5c9c4038628a3530e346ba42a98bb60aa430f4e25a35244ba089d6fd022605026ffce250c7514ee702853b1bfd4b969688dbd0c7609e40568e258df21bcc31e98368a9f153c2a1855b1c494a7e063807d12b12426484802ca387392494f4dbd84d236f21bbc0bb06ed30162188c0497cb0d2c5f24af5867a2bd253ac67b14e945463269150986b162461a4f778e3e3dda79bc53912210ef60a983bc90330ec440c4a2994523cda525c33b2ca127d611789f48a7f15ec29f42dd8bbe0b720f7c7830d0507ae0f581ee93ab1d0c525497b84da27522c3c5e50b0d259e05a897a8b97172c4b34aeb849a2baa533ca67238512f625e85bb26f5281e5038ce0a5bb42ec0eb81d521194b6621b802ea5af251c10452d188865da285dd11f2432074c85d4111822213aa8add2f50a0940764e0901d0c51120e2a784830b25297695b92bf14ba0822003c279015a001a3b1c76322b54b362ab92cc81d7024c144816101d54b1e12996b88e371c6c1c14a1382b2250e5098942a58b033461752c3a1ba43ac85598571ff1432e5b080cd17612dc614a966a8c4f189c14582a0965b53445968b7107122cf26d8d3e9005d309e6138bbd071e2fe2630d6f118b91526630854918d131862a585611b6115262a48c609c03) (q (ReplayFast.packedGroup 6 0x108c2ec8fb0a66b1b9499a52f9890e0fea0f0c473014a4ef40f0863308e63c2c2a693dea55756244435297884225327d8d63900162ba27c8c0b5004601248e19239109227aa4a6c05f007249c495a891b30ae253412587fb0f065444c04428796722db41c48b78811717dc02e803904ea1fec96982870ffa23ac40187b50bb6108c7d8808b2bba57b43c18f909ea71b9495545eb8bd654f278fc05f1e3e545a3b4d6b51ea612643b4982e847b08f43ba849898c331842c252399e363b6c033806913d542c613c80ad1c9201bc03989eaa0532e4458c8b752b722e227dac69d18013e9e9409085083e4a4a133c2672a493bbe0b0832a9aeb18d43958930948329049fc4d6b88821282550d88d01b907ee18281fb031e2a8264fd5831fc92a8664f80ad04f21dd411e82a105860b1c2f286fb0c5e161c3008aa1119a54620fdd88d25f207ec64f83e702e2030c13f87a30ffe23dc2f08775047a0ee40278d6b1f4e026c0368f0d060e04dc25384a124761264a9d829f1dde16646ba8f731ec23cb431a92f09ddf1dd43b880ad04f2183c3d187ff11ee1784370802d09de35f4318944d1dde13149788f829f4f02b413c8fa69ad7327c05682791ad63e9e15082c3058e2a8437d85869ad707ec0618c9f07ce09fc0b8823d009e026c76d806d026e128491d829f1ad61b846be84751ddf3ed4aa18fda9afb3ef4aa18fe49ad70ee46ba84751ee63ef46b58fe49aeb0ee47b78fb51fb635ae20e8a5a9a3f1bec2844c9f860a02b413c92d0990f550415c470b8efa1e2c1c9400980123b2a170c70b05c251f2629c28b216130962f4929696d3063cacb8f1b0a125b2c034806704b2269a490c5d71241275e12b8023073e532c9c680db1091264627f86b0923300fcb58461d83164daa309c55b2b85101e612866a82874f14643851304be101c1c493ed1afa050c5fa83872f2a1e0c30e84f105b2365c6cc86130a8e246433888bd1b2a243c24d87d79052361a30ec25f080e0e249f693d31af9144e12f84070712050c5fa93ed1afa4f1464383870112194496c9795268a361c3c186190a26347c36087d70dcd144e5ba86670cd2194485882792471101e9e28c87080e1acc6be4407880e35ac0a18beb25b2357cbca878b16d2097c1c384fb20524e442a988cf198a4cec9e844079abe050c5f59795278a321c1c38513080e347a289d79516d2357c19c870c880f0d4c20d86e116d2101c662861901ca425cacd97c4880f05640448e350d6e250a0a1c143066a101c12f824306aa35f42898347193e347a203c143068e1874bca414382d24fb4203814325b210564b38d868287097c09693ed1afa0cf420397950a2a4f1464386670cd20e1c04481430292250c68f4407a7da35f4289825f04864f1464383870d6e04b44a9958b1a3e101c1c4833d2a2235d417886dd0b821c4cac6841506ca40a2203c25f27da35f49e28c870a26254c68f958b0d5e1adc1c380892f2a101c145828911ca174c66a867313221054814855313ad105636e879105b21ddc7d386790829275e9c888cf26764f445ba49919abe097c6be8513278a321c1c38d970c26275a203d7951abe097c9f68d7d278a321c28989531a3e562c1c3966b080e55844c8853918a526463b294431321314e6be8d9704be04b49e28c87070e5b6425589d79b320b649f54991acd6365c198822f19aa19cc3098d990e2a3bbc40346138762151c4c845138f065e5212fcb3318ba0ebc62993c5190e0e1cbca878b27da35f412f8c810f22144c30982d918fe15ec38789d32b16347c4eb87130e9614e49e4899118fa1b743bb864705912646387857b1321275e9e28c870d6e3174bca93ed1afa097c6408513278a321c1c3861305b231fc2bd8c530e1e274c68f89d717722bd41788c7c93af3174bca93ed1afa097c6408513278a321c1c3861305b231fc2bd8c530e1e274c68f80891425274e3c583af06721b04a7f87de8c273174bca93ed1afa144c12893c5190e0e1c04486510cd2199cbbf8339067a347c5098bb884bf35f4599825f18d61864a338c3284bf0d945dc8b3318a6274c4eb93c52fc6233c46a88fb09ea31f435f825f0a2719cc619425f8af21e1c1d78d8104be175c30985128c3b347c9f68d7d0c3a31729f6d3c50d66321a9f5cc5d27a75e54814838716ea129c96c8cd50aa61a9c9e793d1ac160fdc9aa53c998664f1464393c90d6632129e4cc5d01862cccb1492c911aa094429c87872782165464053c5a78a5ca462e53c5871e617a22ad3bd10061efc3fd886d007e18cc052845527be035428595d0a7870d6ca9c53bf801a01f43e953b7831a06147e753b58e6e4f829d9c6012573179495c436d86da0ba273ecec72af23b3ca8b8e7d2ad54bc623a92f09f73012c0c79726916f10b4c4044d9916e08947dc84d8929b176caf9842112994ec62ed842100be49c29d5c4212af1105e30680770e6e10b420b47bd81464b3c3de88f72a4203541c69858817b02f45214a8b8bca1bec5459832a6cf205c4258394a3072844013898ea1674f4c3ef4a45885a142251cd0b3094d25164a292bf066127969e79354834702244b08af8826f068c9b381a3026e0eac39d87410d5e460476186b70d6602240d8850508860a8413c8973015a174c51c82c91c3e0adc15a971913c928e615080db01b207b40fb8a451471) (ReplayFast.packedGroup 6 0x296608381308a3705c405685e10772146c2f28a5d1ee61bec220862f0c023ef420f8a592bd9297695e81710df6178402392b50ff64b4c2208fa11c6a569c3008a95083e3da452e95372aea559254ac0ad0bc20ee4a9695ed14b2622c54a4a5d815a17bc3008a5d2955146e0b883b7277a230c3ff841b083e23dc76b95390bca1bec31785870c021c9428d8faa9daf194462792bd05913ac6122847926125894a9088bf30b2157c3be98e30fd64caa627c307189e073c14f829d02e202b47548e451dca01740b982c51e0e177423c81510836107c9d98ef0989f0b140b881cf257a0a7cabf822d04725edc14e83870c22313c78b82bb1d61313e2f080ad189e11e47388ed700ba0f6cab44f178bc209dc3ff88f710061efc3fd8811079202b445f8f171ce23b5c02e812b28f53c5e78b96252a422bcc33987090efa157c345935126b93ac60b88f411d62230c20d84cb0df654c479d52bd81864a760fd81ce960f0e1c5838142a533165491ac42d094d1dbe3b7859529ee124cbbb521d8b2a14044c88502a3af1cec3a08972a3571374ab04a978f162a5a8c1d12f229f44dc8a4c4c5226943960b7816b255d118605a848d01ba127cc2a8460a0f31234998503f88e64c2a7e7d03f2071393626e850681570d740559368974f2e9c0ea81d321992e9e90e92608dab04b40ef41af835e14a436a92bc967b108402f933694ff14749fd918293eb2cf42a38ba6937759fc40f4995a46e2acc0b98a1a869719cc16b417d869605f2261c59504023baa225c5d311ca18f43a5405b814617741e48635039a071401a89310cbe2364574877d10c203d440896250ce61a2c4838225020a016ca3d41ed8bbe130a04ec0b912e2118a008c9f508d611cc00690d51e7241e2006d54713ea11ac006927b1f9e41e404e804f2286012483480330bbe4ad43fd886d002e165400890e50ade02ac041940323de08c4b8c8a38802316543fd82610386452453f400d93ea11ac7e790792a8e02740279143009241a400c80330bbe4ad4319800d0ff61e6413083cd2ac213542ca84dd24da017c3cb844b14620fea006c7fb10da00440068109020e49ec904977b05f6142c91384572ad2121c20d94f6813b27d42358fcf2a8e05c483c85df0c66027401182bd23de02ac161924b229e070c0fe81ed03ee450c4b480431c9a265495a920902d21fec401869f10221f549b4813106b6040c17b8031015e26ea8a7c171263202c405789df132b05c4963409d932a3f3c2ef89f508d6551c8348039256a1fec4fa907910da165406e809d21c926567e785df13ea11acaa3906900724ad440187d50ff605c483c82610c66070c0fe82012286022492582bd23de02ac72692090d3e16548a481310206042493d82fb097e30044d484e112e226528a4c799079a05a40b98129244e1bf4a5b8505083610b426a926d00be1e5c22583faa1cb18cc2b7850b2ada115a83cc9f508d611bc93f84732a8e43aa7e7c9f508d6467c4fa84732a8e42b24fac9f521ca11ec94e86511e7245227aac0c704cd3ce621b954c9543166c3a0857693eb27d40b4954724ea11d494e8aa1229e01142ca8fcf038646ac3d187fb10061e643ea813107b61324006810325325dec34e95612d4e147c7aa84d509ea4a1c79c83fa9f9f551c93a8475253a27d4550914f22d6165426492990d3a4ddc601c4f5094d27d6aa3927508ea4a748eb8aa1229e46ac2ca87a30ff61e642bb825d0d6616547e392c720f21424282841b085a13544fa92871f9e300c02f92f92e0d475eaa3927508ea4a740fb81c31542453c0228fc70b2a4b1c83c83db0992300c94c869d23561e8c3fd88030f321f548eb850526ee1bf4081923502e604c28ebd29d1f8e4b1c83c823709aa1374943805f23ad4b1e2219238a3af0fec9908487132a475a601cfc709924a6434e8fb518052a8602781fd154207f40278fc7276d30060fb8c0113d51876044861c84cf0f3c13341e18bbe0782509c5d92e6d0d261a48a12826707ec099495f83f6257a127c551049d401e2189390957b0cd409b4a6987b229a222dc0ef08b506de0db8abc8ba34bcc1bbc5890ba109261249006823b04741bb49a783e207ec4d3523b84aa4b1a2cbc5970aed0ef61de94e0931b04ec4c64573803215ca40cc36910313a969928ea494531dc45144993932628ea746ce8d2475197e2ee865e93eb13b44fa453f8efe14fa96bc08925ad4b7626f956ea33346641fe50bb837e1c84ba34de1868e63b2187c0c3061d36c62b3839f0701093e127942292730ecc3bd86c10ec118ae31589389383090c12282471629144e96e90bb218607448944449a5b20b1c6d885131b0e37145bf878b0ca21124be5885911f6541c6724513874e04dc09d939c88930afc1d380890cd2144c9ac83a12b6e007411889c1094224ec24c8449094d1e363c687850f0e36323c6cde10f1a36429e4c253281e4e52988c3370a2921ee70593c910f62ffc6c38d371b7e092c98853c996ea2d1c5c48b5b171e0ebc9e44e0ba7a21e2c3c08e0aa7a336743be8da090f721ec6ce8cd51b2e34a41da93c890f70ebc43d8c15181e2f2c5ef93c98afa1b2c339951d27fd21eea6697ed1a8632cc3d587c70fb621ec45996e92ebd351e6ce8e090672351a9e2ca8d2945172621e851d0b9261ec260961d02354e46246962a9f63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c84782e722724b64897954d226e11dca969183083a1a749bb84dd22610b9e14f85eb225e0b1c84792d905ce11dcaa69136868b0a7c80142f781261bec612858685cf400c173841b083e44c430086fb1f410b9ea9690f285cb02243698a572dfe0a2c35a86ad144d0b76048819685570ed469540098bee002214bc091012a062a142cebb05910a0e27f84a684ff024c3a28dfe84730294319948084673d944d6422d94961f1c07e41fb81463c7a049c1fb306a024a108c5df2bd907ee21b809283e72704ba58bb4839f1b0493141718122025401840ad8bc2010495a880308f21ffc47b87bf0ff620441088eb1117d024e11c81f30126073c0fd8ea0812708e404981f3052e3c040b880c3008202b43d187fb10061ffc40887bf11ee09fcb958fe505763cf41088eb12a4d02b604982c502e2010406181f30472024c7808e39070e02b4b958fe5193e0bfc7ac81070f463e6426593df0ff61df441383032b663dc49ae830d123a0a0c17382e30ce61a44a8241f383e60c0c04941f3846607cc1198ee5045a39440b8827f1ee6230c9de841b083a1fec7b4886d00da55cc75b84c909963db47b784dd088a51749a08f6a84ff0b14049423381260b1413f82330b6a024c16182bb013205a405681710bb20f241db83b900820aac142818f05ba38c47838edf1d521a0433f80a30c6a39b417f8ee1061a0b941a186190dc634849af84cb2dae24c2172c0a3015a17dc1d68837107a2044a1a947b0faa1efc9b486910d2a018403181312aa2067c12292ae85bb08cc2da8171008202b404c809305860aac15d828502d209d4a9687fb1006200430c88110f7e20ec39482e505fe02b43948f2b05ba028c9b4952715320d12172c2ff1eb90aae0b8954d15810a1605685f70bb20ee4142861b0dc2351a142c8f111da201447b87a31e0e4c2476f423381260b1411c80ad04f20a84119817104fe01040568239050a1764049830705fe3aa4770830d05ca0aac778841d0f4e2592155c171086a0aac28342e581260c1c75480ad0bee05c4370823d0836107477895970556140cab0859521f10aae26e943c846705c411c827f015a09e415082852a5a106c2538239015a09e4150817104fe0a14a96841d083608b43b683b704660ee42cc86b309de40dc2ca959710f655842998d76850b030c23c8fcb15823c1c2ca8445088614243708d7c847b1764a39422d812601ec18185b4812708e40568279012601ec150802f0a35024e0b882390a360afc049802f058e0afc7728f711e5a3d84743804704ea1fec4088799104e4b6411695371eda1314aa68f6e845b028c0568f4506ba0aac31c82b11ed616b417284a104f6121c2468f69083a23020f9c1cf03f63a1a049c239052e05c40498f891e02011c95a87fb104e07cc11c8f0f02e107ce79e8335015a3d64a76830d06ba16b41724093866a146c0b885b5012608f413f818f066a0c2496c9537045a08cc0618203076e0ee433a869f05ee009c0f987450cce201c0a184651f8507ce1db8c5903e608d211ec23d01260cd42da80ad0bee146c328817107920edc1168233077213f413f818f01860104101868f2a6e1a7c17b86b3020619d462a923b1b065f8c75f88d5259203fc07080e305091a3e0c783350611024e19a85b50d1e09fc1849573018608b41198f0d0412024caa6468f866a16d428d83b707724b64acb9566850f110cacb423d84720cd428d80ad04f20edc3ba8767045a0ee43b8827f018608f4143868f0dc21a7c35982f70032008418087230542206c0568ee71232106c04d481b876e2cb2347c3b916c10a1ea9b827f01860cd40b883b7045a08cc1dc85b5031e080c347809913a219d45b78619050d1a3ea9b83b70d662cb433aceb909923e0a11ec51b047209fc19a823d0b6a063c18445b58472567211ec651015a0ee411e8f49061a2c445af8b57167e09341b9423d866a0ee45b085e9015a09e415092d92c5e030c04483b7045a08cc18486b3278a2cb403682092a6608f4a7b451b8472146c0b88fe5193e3e241db827f1e02030c23c82c927be54e43958fc70b6a3f6a28dc51b047202b413c82a102e2146c13f80c3076e0b24a9c8d25060a176433a84232bc254b44358ee71d523bd43e080a530c519d67228e531c821a3c730451b82e209fc1db80c3059254e4692851b0cea3e3228dc17104720a5c13f83b701860b24a9c851b1a4a2c1a347c1d11e15146e0618d250a363f94783952d083a56547de451b8a3619d67738f7f03c23e142dac59508a9146e14d8301015a063c33a851b2b063c047e38f7127be3c2c186872503860e342da467580963b847a8952d1e16106c0e195970281146e05685f700820f24131851b1dea0294319867507c624c49af8861071a21b43fb957d30021a3c77c850b270919d620e95951de1146e025952d083610740c7851b1e16070c321cf0d302d146eaa28faa84ff4a7432142398df6146c14e8ee504fe313c95e84412a9a569c77380ad04720edc11682330772082477e81d717625edcaba8ee1061a311c6258c43165630ac626835d26aa206cbe6427f84fe146e95e8643053a179428d8171015a0a7c72887a30ff64b4c37d86750836569c31786011cba25941868e4f2a6e55d473284c91c8119d6461952d1ce211dc33a8e68952b1904c454a5d8882553228dc29d0a35) (ReplayFast.packedGroup 6 0x26ec5798e9717663a02738ca5d1cee17a473889df0e8a1ce43a3873f1d3e02242628e9b289a1a74a8784df1d26112c3d38ea3083a1122738c9df0bd2297473b83d90e8a1ce43a3873f1d3e022423484c51d2e3a6c320988f289a54242c2867b0a522c2423188ed005e04dcb7e4e6d8c82289cc2e4a5d94ba3a7c1f684cb1d1d297652e83ed1d1d29762648e9b1cd229747514e698b2a1a7494c8e93083a546c438888304fe3a9c4dd8e9730e61474ab780270ada137c3a089629ccb070c2b14e618afe15f4c0349a780d2019c4d34e5d885a047a4d8ce6b08ea39ca059c0b5016626c2729c04f03fa3946508924694db285c8e18a6d032e124424f4e4fa77a3bb2722c57f0afa59ca720c47308f23e5a71cd5771cb5047e26e848d0826384408f85a100e138c613b8eec9c4b34dc67849b19e66607c7cb46a18d4226c49c284df0a3e1dc26ffcf150532396a6becfa30842396a6bbc06d302d355e21684dd077134de987951a9a571074a8d47218e425d3a692c49f30ea166c45f427384e621da690c04119e3177474c4c438afe15f402f841f07f526ee235980c817b02e405e48158bea15fc2be8065256a57d420047f98afe114caf388868a2f1d5c28b47c9810e1924a0a81788dbf15fc6ca85791b3615f46cb849b1b0e1b7c27789668dbf15f46cb857909e2366a2ddc9bb120901ce0398289023114c68be84792311065e2ca97c70b2a04ec01180db01b221240cb83a513da17aa0cbc2c30276036406d8023032e21242ca8257040e27b44a397a700f113962f593888823008c1a990a8832f165427d84f104ae065c11884951885065e27d84f10772167c09d81b104ae065c11f84e500e2081c0aa849312d214c41cf8974832f167c27d84f1036206cc0da8197082220543fc41978b3e06c424984fd125e124c09d822f04ae13ec2cf84f1036206cc0da897500da065c27e85bb0f920d3436f4c9f84a25ef2630c3a5271917ae0118095012217aa627c023092a01b42f54c4dae8a0232621c0710825309610f864898031f143f4933e976b0e9449f4b69874e5b142e5911696af192c2c1445f8ee21c5422f4b2b8efa5372583cecf00be57ba578c5a109c92b6e2ef93db256929fe389873d2881183ea21860f0895277685689dd2325024e0498a7e958f024c963444b8126112a2e4c0930b912b060498c00955b024c7694a8b81263ed253dc09318c129ce0498a729487024c5214a6d81263e4251dc09316d1289e0498c24942f024c91c4a1181264eda0f3c09303cd02f604980bc933f024c4cf49fd81262a2a4f5c09315b5279e0498a7a8233024c08c49df812637fa089c09302251b3604986cc93b3024c80e49d581262ab24dfc093250926c60499200931b024c4c649ad812648fa4c9c0932465263e0498ac69317024c4c949898126413a4c3c0931f1d261604989ea92eb024c6ab46df81261b7a4b4c0931475165e049859684d7024c135496381262842322c0930c89117e049845e8b0b024c2c2492f812629b2272c09309c9246604989d491db024c4fe48c18126277a45fc093142d1bd604986f49143024c4f3487b81262282423c093136101c604980708c0b024c30245838126160a31ec0930c7920f6049898e8313024c0c446a381261a8a41bc0931315206e04989888d43024c350469981261a623fcc093130d1fd604989848f4f024c4ba428181260a023bbc093125d1dd604989688ee3024c3bb423f812608fa3b6c093137d1d9e5ee8dc51b0e34dc9888bfe8e53024c9be4723a3fe47da356d2812a5a46ca348c05f02a11a3e98795148ceb024c4cf82b88c93092ca0d463f82e6040a0dcc4b9037118e6122824716e9186e2ca92ba8bd7024c12b89d88b6b050c081451b84b6203a288cde12e662a32256c35507320b92230ccb32d5233c221ac093085a58b424683b9093e192427284e30b3e1fe21dcc48d0a210ede04984dd05010eb61ae85df0e5618d41ca88471096204440082b100064ad21a2c0431cfd046e04985e531161d1496c974918a218fc4b18fa08207046c89781030bce44e2081d0f3023644bc081913b068a400c1db91370772423c9de81e10ff60eb4899879907ba44c41ffd3151d9d0ee608d912f075a505a1dbd54d075b046c21b912e868b046ca67912e8237046c8018293012644041e48103227643cc1d683b7226201942fd83452272230c847952d08ea11ac15e9137226644443d187fb0f3250d42e483ff095a44d21dbc11b200610c41d690f3008e040c89d85dd1186423c02487f507c611ac2309132868b046c1a243ad8236400c1d6829f22710eb620d90f30236400c14d83ad2a9a453c4d48308875b046c801841d22624ac420d8611008e553489b83ad2c56517436c9148875b121c24691332556040c89d8453057a423a08dd0f3075a44e42118103227657cca969429023644c21d6c3ad0882179437d862f0c02217c89843ad820644ec23a8a5d226d0b9e20f96928237040c89d811b225e0f7489984732a8e423a08dc103227611d42359137088a44ca081c2e7227243cc08190032be6200c43482c725b24fa4847912f2bc25fec7128a95226d040e04982e7227243cc2ed82c7211e0afc88880a304ca00fc96c8293256a44043fd8af1225e0f24aa683ad0206009cacb87970326460c032811b2262125407943ada1e6)) (q (ReplayFast.packedGroup 6 0x35542c18e048f4f07ec2468e370602047c3db84791f7e3f647af8697113e4bac6218e451ce60a4c79441fb9c6e0c043db811f00820f242bf857d0af2199494c8595093e2b346f7847925b2110c2208fbf1fb23d7c7a18fe71ce6043c0fd46f78c8260da355c38d2d6515ce71b85730d56111474846ab823e1edc2bf857b0afa383c7088deb0ace0f6c5538dca8ae71aac2b946f18afa15e41ed8df48d57106c71b848d1d2248722b9ce37091a3a442be85790ae616546e945739c6e12347488491091e0c0408f87b70af615f42bc849b15be37d49748e19173a4b6423c845b019a3efc7ec8f5f192a1a5c2b481f5113e2aec2b9877725d62972238c11f0f6e11e423b8fe0861b002cc0742758f6e047c020841d1c4907ae0668ba2823f047c1f281ea84d7246455d411f83d6106c3db8b811f3e047c7d185e5052a3c5413a8f9708e238c444388810f824bac7228f930c0218bc776826b007e2e5479989eb1f5109d67cf830d04ea0b147d4427584ea008c3554275852a3c543008f931c8a09d443b46ab8bca106c31786f70de21914016430d883602247bc86091f5211ec18646098bca190473695330dee1aac39c87a6861b37fc4658275900a393a08fc8c91f521edc08f88011c9d047e46389291f2e23247d48b811f3e07ac3db811f1cb60c347c98eed0bea175c23d857f0afa00fc13a88150ff6200c78a87990f7e55dc200890b1d810c364648fa917023e7c3db86090619047e308841b00f610847c99881023e3e6c2638ec1060a0a82494c7b7119224a47d448c997023e7c0f5841b0f6e232472d8035084239dc7c949ebabd6606a464c7b703d623247c98eed007e176c40a981c9193106c03692b113be1cfc39c89eb09c61dc2304ceed08f64ef440188c91bfe0c0c7bc430d97023e7c0f5841b0f6e3ea423d8dff1ef21824803830d0e7a1d0c30246098f6e2b2c7d4430d9ece15fc2bc848d3102401ca2e86091e2a29942778d4d05fe0c347a64b97891a01b46924b958ff23e5a5c0c22b03d52b2e7cb89298ff23bb234dc57b0afa324c6f980cd173508ae20d954c83d70fb411581eb0d36100c7c98443088235da34dc4a30f6e2b2c1f6822b03d61a6c2bf857b093606c496c8fa9139e384c6f6865b1c291a6e760857f0d36126c4948c7b025a13c460649298afe15ec4948c8b191e4b647d4847b0cb63e7c2b28c90925315fc0e981d1019a3e7c7bc8b970e924b64c138b988d3715fc2bc869b191a07443ac875303a615fc2bc8f9f1ef21d2470b8731125221749f38da28d3715e45c08c8103a6074434d8f9e9703008c2bd85791702326c65192d91f5211ec720865b1f3e123c22c8523194a1d0435b8584970315e40e981d1019a3e7c7bc8ba90e924b64c138bac83d708ac3db857d0af207ac5538c951bea03345ce4aa78afe15f424d8c891bd603345ca41eb84560fb42bf857b0afa07ac553849b0ace383a553c57b0afa15e470c85691bea387496c98271c3507ae11583ed15963e7c6d4820b0afe15f424d825925b237ac0f5820484572b2c3db857b0afa15e41158dd11ba636fc5c080cd18de273e2b381b504b20812115cacb07da3b043db857f0af615f41158aa71f3e074c6368c71139e31ac238847b1f2e3ea422c85e92a661cfc38a8e68954f1654115857907da2b2c76087b718e6074434dceeb1ef108ae56583ed1d8215ec2bc822b253216546ec856915763e8c7c9951b10ee20142fc8eec84570fb43db857f0af23e7c115869b1b9e12347cb84711b851a6e1f68f9f15961edc2bf857b04b208140da8dcd091a37042388f9684570fb47cf8acb0f6e15fc2bd822b036209641028231036a37346e08e8d08f63ea2115c3ed1f262b2cb0a87b70afe15ec2bc8dd91b9e2a9c34d81b52d7a08141158e7b0bd2179471f4e7b929624ec2e084990ec6142429385829b5314e410583870f6e1d7c2be85791bea11ec70d8b9d2f9e36a2738c805277a3bfa718c47108a12b2e3db8e3125322b2a718c7b71ce22b2c7188e7b1f523bb47cf847b277a200c4648dff060e3de273dcacb1c623bb401f8acb1c623e7c73bce771f3a3e5a73bc47108a2221c3e09865303539c63db842d159538c621483e695972b2c9dc8f929bff15ec2bc81d70e56158a565d3b9159617946ff8877100a39c47d48e311f2e1904a99988b0e721d1c39f80890f4e623cc1291e7091e22826ffce451cc237fa738d3b91c9d2b2e9dc8acb1c7f38fc7d44acb95964ee47d1951b1c6239c47cb4e3190e2220c43b88050afe15ec05284570b4a38c2738c6410bd215f4a99988b0e721d1c39f8f9f01123de40eb8e69894e12840d8848f0b0a31ba565d3b9159638fe7d1951b10ee20142eb8e309aef3e8ca8d8877100a396caf98eec95974b647d44a5daa36398473747b794ba39dc3db93b91d1d1ede7388ea71aee11d474f92991d262b2c71f803b1886107c43b87b7262e39c47538d7708ea3a7c2ca8e691d46110468f4e699aee39c475384751d3e4a647498acb1c7e310c43987a114ba39dc7348e9b06023a1434bc697021e12d2565cd771ce23a9c23a8e9f253216542358e9714ba39dc2bc8443031e0c14a958e8917c60f6c5654d779cfe2aec7518d772a5a39ea6bbca5d1cee106c20e84231d2635dc71f4e7f9ce21c947538a5d1cee0c1c1808e7b0f461fec3ff886d11ee) (q (ReplayFast.packedGroup 6 0x9d607785a10272116c08f85d92bc26244735841b083a3edc111c4dd28ba12541db41eb8b3e179455d84410df61c5441b41398b2a03be2bd8579027203bc64d87b703d637f210ac02f023e1edc7648ed90bba1cca077c215027215fc2be8579044603bc55c8df51bde129c13a869d0a3e15dc55084df0c121dc213ac5790afa37d42bf8def080613d46098e911a8a1d4c27989531c0903be3db80ef023d088e3db811f0af204e464080ef88f2085401783d9094e1bdc96c851d01dd088626f8770843b00bc3db81d103ae3b4210ac139005e1edc08f80410ebe15f42bc84a70946106c96c84711bea320470186df080608546788867118e08847688ec51bfe0872110c7b70ebe074c0e88fb7043b09d49e54215805e1edc76c81d31fc104e6017875d0af6085411187530afa15e409c820b070e08742388dfd1bea5af46098b8d0dbe0f0c42d87cb0c92370c2798e05201e38aa10ec02f02720b1410541399a5a04e425341fb883a3f9a09cc4a3005e047c1ec87b70af615f42bc81391c3237f423c86f71db2123c2b6873b0e821dc426f983c8273128c20d85390386047c3db875f0eb215f42bc856902721bdc6fa8e031c0e100c0fd8fcd0d0a176439941fb8f6e047c020857f0afa1774678873310c24d7c1868fac8273128c20d81c3005e1edc08f80410afe15f4246851d0272177423c8cf110c21e649af800b07f63b140afc4c91f6504e6017811f07b203bec1e8ed8818300bc08f8ed909963f82017c11f0f6e00bc0fd813908da11e47e680c125b2127a060c1fb005e04e422d87b7023e11b423c8fcd0e8a3dec2bb822101824b642b940c183fe02242f480c121d2102c3b440c18e8a17a40ff808914ce1b4434e851f127603bc4df877101820adc29141398a6e08840fd802f0afe15e46f78ab90272057c9e3821d0d3a182210ec2310afe15e46f7869d2a1e12620afc1fb0af20884017813927b235e40928759043a08543a98e070d3604e40fd8579157215fc6f78221005e4f943b5815f01de12620afc49d0a6d04e60fd8579157215fc6f786ab0aee03bc29b869d26f6045c0fd857f0af237bc55c82210a421aac2bb8139005e04944c984e902ca12646a2893b0d6a057a077c0f101de2a4209cc87b027225c2355c53703f615e455c857f1bde1a743a086a10c131adc49d4537844207ec01781250afe15e43048def0d561bc439d853704624a64b5a84988de3049401781fb044215e4355857f1bde18242bb92990ed11aaea0185791af21d6410e82150ea6557c8ee8e070d371aac6404221844215ec2bc81fb005e1bdc6fe42218af615e40fd869b183a049410a8221044637643e48ba28d3707ec2bd85790afa38643af875d0ea613dc71184f51bb25eac71041fb8d3607ec0cb802f0de21654278944d2abe04943ac821d042a1d4c2be944d2c3637eca0191a92d651bc6017859508b51a6e0fd81970f6e13c434d445b823e1edc23684771f8907ee017811f0afe15ec0fd841b09361bdc6f686f10afe15ec6f68c0d0eb208742b285671be2116c63d46f7823e1edc236847925b23f320fdc02f023e1edc0fd846d08ee16547e241fb8eb215ec10e81fb1b822ffc37b85670aca31ac22d8dc88def07ec2bd8dc1005e047c378d3d90f4e0c1c0a1952d1dd107ee092815b005e1edc3af821503f630542ca93d90f4e0c1c36f81432f0a3e043fc8ee883f7049410a822104461f240fd445b95d61b7a0fdc57d17120494110875306020c1497a8b5b0dbe0cdc119415b8af60854110822318221f245c5402f824a15ec10a8221044607ec017847102b6116c24d86f10dee2e2c60887c91b811bde0ad86f70f4f0c1c96046f783f600bc238815b08b6123424d86f10602047c78694a3060e61140a18f7d1dd2217c72a46f18ebe1d743a9857d09e213f46df8df72f5637e222dc02f02b60c1c31492c108b518a6a6a82c888b70c041839845005e056c16c81fb08e2116c09287590afe087410a87530de218a462f8da72f365aca378c7590afe087410a87531776306c0ef96b28c53056c18381fb005e11c416c857f1be207ec01784710eb215fc10e8aeb18f5116e2bf857d09e237aa0adc57902b615fc0fd802f08e237ba0adc1fb005e11c430483010af615e42478491091a056c22d95091d22354222dc609024a1d7410a82210ea615e46a28e9125ea149c294858311da0cd470288ef1825056e248848f03f600bc238815b2a12149c294845a82bf15e470282150ea6057a22dc125042a1d4c2bc858311da38140afcd551825056e246848f03f600bc2388609024a08543a985790c52116c0ad84eb0da238146aa8c031825056e0fd802f08e215e455c81250c120c2c08f83d9042a1d4c117822902b6057c3bb880718262aec6aa8e0509e61bf46e185cd010918a60fd802f08e215ec2bc8dfc8c1315f42bc8df4805f190429185e903f600bc34e937b2a120c1c293852901121614247970d16125d2400b88ed1d8618a2017c6410a464b6401745238bd21cfc335402f823e07ec291848f005e15cc32085e90dee1d1c39c80890b0915ce2be85790de2374a291c6410bd2479c335402f8c8217a408f83d9306e00bc01187910e7222842e986090b0a25cca5c938083f7165497481fb0922123c2b9812511da148c13f87a68a4715ec10a87530af237f46098d450a46) (ReplayFast.packedGroup 6 0x30608b804f01824de401840c1822e001c97b40038006030414f827c8183040409c841f000606bc20d80c102b63914438888313760a7c731415b853e392a060c6fb0bca030209cc1af03d63e5c080841b00060bdc7d4813915761bec2f280ef1f3e11bcc06888125d63914c0940ef8d3a00bc2ca84c329ee1cec3a0850101120eda001c101005e000c16381eb03f5000e0d781eb01de3e5c0ad887710e22014441800281df00bc08081af083a17740068fc9301a221c440880525d603bcaf88f02835f04e4080841b035e09f4328821d0532107420f8e6e853307ac6be421d95761a74017821d074e45ac26082d9094d09f6080841b03d609f47d48e5b05ee10847d1427d8202106c20e841f1cde0bdc73941af805e04e4080841b03d6470c10e827d035e07ee0fd8fa8835f00bc8e181af2c5a3ab432095710a4e148c24885830ee22304514427d827207ac13e802f0b923e7c8e181c300460af4161829b1dda3ccc7bc83ad1e9a04844d4806b129d09f60178139238608742238101083a177413e82bd05863c0c79f8f8b0c6a1e8c98992f08273040420d81eb027200bc7cd841d083e3f5473382f705323f6478e8e4510e2220c4dd8fc1043a470a08fc44314d9040609c81eb02023e6c08f8fc107de0c3477d43ef805e0b1c7ec430d88d626ec43f9610823f04e40f581011f3600bc77d811f1cce110c1638a6d1fb23f4413ac4752a59047e09c81eb02023e6c77d80470bc223fc621410183d6040408f8e5b1cc221dc402830d1f52561477640038afe15ec319845700063bb413a92b4876f24ec110430d858e00ba08fc10103d600bc221821500921a7406e811f0b42065c78d95972d7e1dd208fc11f005e0124221821501ba008c2bd857d0af2370c6f18dd3093e37642ad84e109723e7c4b88984823f00bc0248443042a3c4c06e4101805e04040248443042a037408f821da3022aea10ac0af0162290a08fc21d02023c0c2bf857b0afa1e8c3fd879910da39141fd83f9023e002c2d484cb08ae09f2080c21d061a11042538215043a0edca9f844105ee04040f5802f0b2a167c0d889b1188621dc40287a322d65b3c4c59654876f1bec186ca5d10ee20143d18f02843b0c34695879911d217d410a869d07de00bc024844300460872186cd2b10ee201418696211c8d0c366958871110621dc402802f2be60c3475584cb1dfe172413f8ef713763c22186cd2b10ee2014af98101005e030c7298eff08ea608c784421da6c61b8425384a12a7e06c449d8a4901b9040610e85d91a56008c080421d82720c3443988710f32231c44188612c223c0c10e96110af615e437d844115760bdc3928f090bba26ec2008e65076d1006b0883e300663bdcc05802e876f1d743a984d1115a24543738dc6843b15fc2bd98910b4a1774265844f04fa08740178fcd0b923f8213ec02f04fa3f22186cc431c8a0c34a968f0305323b72186ce4514ba0a5472542158baa16fc2f28215020239146958a5d1e06047cb08899910d5040601785790f322184b0888d93122391c755844312be3ee408081e51b8609643ba4215842a17942f4802f1fce003423a827d8b923f7210ac5e91a5621dc40282150f463c2210acd2b10ee20142358475042a1e8c77b42159a5621dc40285e90b721a74017962d0b924ca49988eff0a4e14a424885830e52168410a95f31361085622188c10a1107ae2f693bb005d04e601795470271056e7228f150afe3e8c76782931cb504e609c802f03d6056c08484c71f3e09f456382151cb621dc4398037100a1e8425a85a7256a3bb213ec13903d6056c01781090afe15f40b48eed04ea010c95a87d30ff6070c3cc886d113a02cc25a93190b56396c02f840084eb177c2ed8fa91f46087696c82f6842b1654017857d158e396c73095170836347c7d141eb827207ac34b889f25d6391478a8e390afe15f402f8e612a2e100420d8fa30bde4ae20f5c3011e99056e01795471d8104e626284c9095204e434b88a5113e201497580ee82730fbc09c841f188621dc402815b03d657cc75541eb83d600ba0adc02f02b607ae72983011ead056e2bd85791daa3ad476884411576179437d826d0b2a53dc39d87410ede15cc6ec871d0b0904e60f581390ff61e644368d2b02b504e60f581392b263b420f5c02f1c86394c735415b805e056c76a8ed108860bdc5368ed913763b220adc29f06023d6a09cc3010f463b8a077cd2b1c8a03bc14f811f9daa55dc79240ef988603bc737841d14b903be22082f71ce609f472340c18c0618ba017c0ef0b2a047c01784cb09923f4409c8fb701823f7420e951b10ee20142fc8efe8183047c01784cb09923f4409c8fb70f6e110437d8abb144e03040ad8e7110ed056e6218e451cd60a64790402f805e047c3db8ed108ee131476681391d8a07ac76a815b118a1e646218e451c860a6475741399cba04e20f5c11f0bb21edc020841d1a6e0f8a0adc02f023e3b443db847707b215ec2bc8abb0e4a158c10e83a71f0d04e609c802f023e056c7e284cb1d91056e07785a10f6e04e422d845110da2184017811f04ea3b442628ecd02b63b542ec95e10e66390c20d841d04463b120adc13908b603bc55d84410df607ac51397b3042a13c40ad42758272116c077811f0af6132c2648fd104ea3f7455d81eb03625ecc27896e518fd)))) (q (q (ReplayFast.packedGroup 6 0xf74890847721e2104c800851d07fe44b2209d12110be43c21ffc117211a230c20f841d082640021eec439225a43c408b908d22520f840f0912507ba448c9de87fb0f32179c89594cf07fe400221cd3e907c343c41f090010db2448421c912b0bb610ea36cc41b21e2045c8469255225110ee20d843908521b7a1f0c41b022e4234878851d087644b44619120822f551c890811722520b1c896841b08ea0b0c15e90f1223e443c0238d74822f0b1c8789547224244a489684750db2551c8909129098a449c37a83e12246045c0c9822287c30f8489546f5a25643c4aa39121225244b423a86f1a82240021f0c41d07c11b6695c860122460a7c42f90008d5b1cfc3b8451da5b2129cbc89121053e44ac28e82c5058e43c4a96841d224601b4356451daf224484163908d08ee553489444c3804616dc2e08c5288270a7c89543e1a25a43c4026952c823f4ac40368b97091a401c89484130db21314893404d809a44841f0847908d611d41ed908d224a44a494c811f0986448c80080890a3a44ac4a690f08a3b110428e404db06a17b496d90f108364eec02685df211a4004239912507ba179c36fd123129a44aa368c0410076011c7f546ad8b2a168454086ab8a26097a34dc0492ab51a5e5ec833d210d1a365f78d668d0b304423f8c0e8c5f052cb4a46098e761d043b8460385123bba2eaca072b4255222dfc55f1c1916e60d0819f1b32357c1768a3e84bf317412f8c7d0b721694bfb8b328b73317419a85a506720cf46248bb90b72320427d8c6b19062ccc2d28c330c32094407297c526b609e41c38a57028516e65998c832eae5f8c1c38143119e445c99d82a326aa30ca12fc5a518ba16e419e825f177116e62d285b9190250c462e45b998ba16942788bb9067a1e1c12683c50b7231ac97d8c828b7316942768c8118ba13d41b28bb88b4b16e419a922b0b4916e662e85b9177216942df8c49066e21022dfcc850b4a3174bab838705ca050a2dcc5a50b12129c27f8c848b57116432745a7a81a24da0bfc14b049a0cdc365914d10ae1f6c45998f902fd16966408c8519062ccc2d284f918d5169627e8bb9010e3174126878b2fda31241a78c330ce61eac1f892c904f2216454793d505da050a2bfc2db3089097e27b8c8509e20ce46408c490dba29c412f97568afb23b4539457ba5b20b22034c18f00ce01a44d6457984a238aa2b9d34b2d4915ae4be86f525ca0a822b1c5f520e114de3c38c9e8a6b191483c452b8ee21c644b141338ad645f2080c13302023b6a294c0392ee5149e06d80548a47262c4b4883d0a6a137c29540f3892203ca25bc7190a6612dc4a5407380de01ca290c04f022a001cbae451f85e20d24283451d8df61a3471a95a713f913a67d386ac89cb414c83381d52009138e8a0914508f64242270c4932e2d136683398b720c912e62d0825c80d70eac03542ab8bd65d0a035c06b06020becac982aa80d701ac180820a896b4b2cbf1433181ca4f22035c69f05f601ac09b42ab8112425409b406b8276095c1d49443317e27b4c74938710362ab4024893300d60cc2001c003055511c6001893888d3000c872405b8006016a10dc0030435116e00189d288af000c26c4451800646ea227c003103110ce00192ae8817000ca2344018006520a1f7c00315cd0ee600187e4876f000ca82430d800652b217bc00311bd0a6600187f0844b000c112427d80061ee210ec0030ec1081600188e683f7000c47141af800623720afc7430e7a1dc20add1b3099643fa09cc6af0c1103be1d4893e8183095c102961504621392059c069294501460d885088033138c1dc40038032000c017c4332765000e001802f00324b7c7c986fb088217940288fb71ca62aec76280ef02bd0146001801908820bdc028821d1f6501460018019005e4b7c2628f928033000c017801900a2551c7c94051800600647798fbb005e01447db8e531d8a13242fc8fb30ff609fc2e4886d04f90146001801900a2132c7624051800600640288fbb02b6108c779807b005e5134011952d08d211d47d68fbf25b202d40604051800600642628fb2803300640598fd500a24a642628fdc80334a6421680b300a200640ad807b005e108c0fd81af1f8a04e41638fe0835f108c26281ae83f7620415041af9f8204e41f740b38032056c03d81ae80a300640ad807b00a24a647cf80b31f3606be4d982a0816701447d1815b1dda131c76080b3022a3d3434b88a32be502ce0288ec1005e013c7d1815b1dda006403d95f30ff621b40599326803306bc37e805125320c147cf8ec10032131c7cd405180a200ba0d7c30525321bf400c81af0992131476841af9d9a132c7e84019885a00bc26e91ab0a02141c00c8027032e03720adc1af0006056c72f92991cd613142658e67093a390a0adc003005e056c0fd8ec52ae6063c4d38f0c83f707ec00181af02b63bcc01785f90ff621b42658fb7023e09fc13ecfad13763efa0adc02f0886056a111c443044507ee0d780031f7639bc94c806d1fba55cc2658ed4835f000c0fd94cf1f263bb4221806d035e55cc4438ec1100a17e47d141fb800600bc72f80511cb5056e10a8023022e10c4024815a83d702d460241af805e008c08b80490166056e4249319032e313c24f40518bda10a40284139947a21fc4dd411788625692080c9a72945) (q (ReplayFast.packedGroup 6 0x60699d823b0541057e33987c30f964cec48383210695006e0258053009e21d40af81250036005c00a8269151a07cc0c0859916c217545d890cb07fe03942ae80fd033e30020c0c3010302057c14a8335065a1b6c19a92d130ed09a61cc8181052a18440af804f04d204f419a81f314ae2d842ea89c72196039407e87c30f964cec48393550d0e0ae6151881c84d3060414a815f066a006c00b8015151a295c2cc4181827a06041608269066a012c150827902be049400d8017002a2a440f982d71302050c1bf85b72b520ae216bc0150036005c0c0815f15220b0413483350096014c16b814306fe15d42a4872286ff012c150828b00a6013c019801b002e1c941bf94412ede18c456d9017231627841e842d7802a006c00b8a91066a012c150826905160b5c2ba86af0b960e7216bc18102be09a419a96a1002a006c00b8a9104be0b5c16080530a0e106c96c943f1c1615248fb8b0115fe16e466a8da11b2e36641da8673160516e61c785b88a93097c2af85bf0a9216e619e8c1885af0604134815f066a049400d8017002a04f48078a9105ae5a8428242d784be050cbab82d6830304f4160833500960a84134828b00a6013c00d81810d5e0dfc16486b72212174c32e82c90c8e2af43579109122215bc25184a7085a1c7439486a083030b04134833500960a8413c815f00a6013c00b887503010c8e4ec8628830306044c085752b5218ec191418183e604940c08c59165a077c6c18783067a18043358673089a241432d88231ad231a43f6819f267d06060c0866b0b72492c23b90cc8cd715742ad8c6883030cd409281810c370c0497a418183e60602160c269066a012c150827902be014c02781250036005c00a8387058a0aec1d38a8d15220e6417e81f325ea14142db861b03030b04335868d10b6214c3f6933b030207749d280cd04322d041a58b6c8d1b0f0c9ea86968cd70dc43358bc119562bd464c466b8f020f0c42a885911e623ecae1831f18590dc6653833d17790b060f9860106e231a45978c6718ca03943bd82c086e30dc45fe8dbb1b562df40a5868c86e30dc45bc8db91aca03343bd895a86e30dc4a588b648c3707cc13c85391e6e119c4da84471d0616e4300873f2f82126c6b08c5f1b4e0dc46d245b98aba16e4372833d175e2c345de86d1178116e62ad8caa8b6f382c12f85b90b6e16fc19e855f183116e65fa8d5f1b4216e43848aec8b6f0f0c42d88530fda4cec0ee93a5043235ec1a58cc48b4b1654741456b87864f5471d42d79b3e59846af426982be09a416b432388ca244216bc01b002e00545468a9101db2d842ea8599138e2ec40768a0884d30cd402582a1002a0a3c30585c12e0609e40af804f002e09a416b94410d5a299216bc3870036005c00a8a8d15222d842ea8599138e2ec433980e505ae15744c1882284d30a3c53287910e2e4b920afc3350096014c02781250036005c00a86e104d21bec150828f1e2216dc2e0815f0cd60c8c27c84fd09de0c041838a9105922ecc32e85a50ece40dc2af861b071e1d0c66a415f802a012c150828f0d9e1704b81804f002e1e3c356815f25ca1c5ca20432380a6012c19a82690df615ac00a82a1051e17042db8f112e061b84027801b002e19ac5468a910ba2579415d8c870eb2129c279838108ca0f1c4888a39258616942e6903715fe037c1c781c906462fd469483b911b51d663708aaf094e160427983808ad7005402582a1051e014c02791d710ea15da134c6fb0096005437c82690ad6013c00b84ad0d660c1cb8c89df059109a602583350da60a84145876b04d2277c0278017095a0c1ca1782c88ea70aec558474397ea2dd46cb8d87049603940a587c88e7f363c5b98d930cb61cf63be844c8da3196c22644018aba2b721bfc6af00390b9e2f082e6856b0ad41bf41838da238bc80c8035214902ce0c180b2879b2f84852803d21e90546128840c824f075c12f403b80ba00ec2ec83c904c60294236935f15d257840a8824301ea218496987971d960534093819b080108e61e68238881b1e04c208e58806320e40188971081a286424c444b8d6e112a1b8c77d0cb60dc2332c6650c9a2622399c47b04bd026e0c78443009601a404d47298df21d04a9f4239806a175c11c4703a3ae299237ec29910420b52356c7390d591bde105938f04bd1bd691d838518c51bc636297e28d7b1af4381877b035e56c2297d31f0a5e4b9a006c00d22b11b7e5fa8c1516325eb460646d9808e4912022c0450086590a34bc7870f0238a2346c0cd296211440cf8d688c0333845a18cdf19c633546178cc10f060334b8a451d80864c6c046443b809225ea21cc7f5054106460218190886330d42c9441393ea157c59a43ff8d2e1a3208dc3b3075e0ec468d41178bbe3c2a026c04d2242045c89583ff225a147480090f10bb6046a1ffd0f1022e44ac2eb804d2242533c800811b887660d208bc04d0bce4482026c11b225643c4026912d0a3a40041ff908d022e44942369410822f01348968a95022d0ffe02682c72259046e026912d0236045a026c04d21e2045c1f0c22b2a590f762188b96823f2094102411787fe448c08b860107c24ae208bd129022e42341ee912108ee43c489586f107fe448c1ee912107c2047c28e912d2252045c84690f103c2449208fd881023d0ffe8948117211a) (ReplayFast.packedGroup 6 0x2fcc54c8be8814f04ec12b82dd12f20254337402b8932024c27540098f1600ac19b800910b25f2c0a58251075e039414c8363014d0026072878b2592208447d86490f560d2ca8387730cb20022053c02b089e043445787c7014d0436015878b0fb622cc05392c90f962164483861f2f95029e1d7825101ca052c227827d014e4cec1a5889304ca0cdc32496290f56032c03e84db2956203440592cf05624d5c2d793cd0026466408684d689b71b1c2fd84da8c3f0ebc12880e5029600ac227827d014e4cec1a583370f16541c18f877326d2205c409884b25c20e5476581c702f1113e3c587c310a623f4b1497cb2a0e0c7c06693672a4100ae072878b0ce609443ef977f296a327ca74802b10ae214c32c8087106a4cec1a585f70012187ca4888e9089e210a36fc0b7017e12620c9c193133e05c236dc6db2076410236dc41f0846483236bc6e30be63c9a368c0db01b22f92367d2ed0e9d1b3611288448d8b067c10146ad8a725062187c539061d1a8e072815f2c511a5e072824527ce0e3c343c85b04761f2ca4543f7a6760fdc16a46859b220e3c63b466b82da03fa034c069302d06960cb81a48b3b063c32144079e621e8ca7a914286db19a4333859d080e1432085c10b06d90dc61b88c6484432a74110438387062c1438d465789ea12fa1cdc39b14ae5b7c145871f12110f4e38483d28c6f22cc31746298ac2260a1dec29d16e10cee19d92b280eb524403a810f077910065548401216d0b5e12280cd05ad10ee14e84a122d6292435192f7061110461d29854859f2414a3b82d482470b3c10f895c809304ec84a40038822000c1a980910c0204ec0118bb50402485c09083088007065c20880230c020124048894700f618a46da80c316ee04ec12b80d9242e2124091806b08760bbc6db97351ac634bc38486c101f633740018db28c57008c8544629832e0a0a060c13b018118061d2813b15f2387c155430f81be0c3c70f42b98ce6208447d9355057236020c5c39905da3784b998603009e062c73c89328b9f2714a6a45cb91c2172a24ac42d092a12822e5cff9205a4212001c7cb000512f634f8aac88e712f48ee42af855e29c208bc473022d0aae1a982aa803310b400c42dd82ae0b721e6ca6907990ad638f82b48a531e2c34b406b9d8601aa261c0470a510d361a684c28b7f27bc8fe445588e611521bec79d06f9044e78681128b730f2c78f421b8a8a086a136c26d272514b6118852c8b6f0224516459d8cd21b322cdc9d50ed915d611b8a8a8a93013c50841e783ce3c32258c4b122ae450c262915489635ed426592a2893f207c9aa445b863e1fcc47e80c3267663521cec65b0ab60dfe604978486430e7436d86d70b950abe36d8b6884f715549a1420f84be157c7004203a7ce0e3ca2d82ae829b053460c8bf5041e0e2c5f58bcb070e09ec1018ab5182630544d089a50b221b1458c427b829a306410185511825083e1018b19029a30645fa85cf1825080e0a68c19034a097c5fa93e710aa23cc42d88990f960e3cbfc8b19041e09ec60a877d134226941018c0d0dbe19c43d489372c124f2c06486572ad617d43d784b10e61083e0a68c19034a157c12f41a597ea069458c420384f6126c5ff41a5982a2f2c12c827b17fe053460c83a5034a2fac384838b041e0a8c2bd80c3064106961d28bcb182a268c0d996351eee18ac1bf81770af6080c15182b30eee2a44a5a884703490dfe4d181b31eee58d431583a5182a2f2c33980d9057a5f640db8a830e02025c90b82ed108e2f7c150845b06aa305a13dc37f066a2fd458c8251182a053460c877d179619cc13d935b0d16425c1c3838b071e241c47e807b17d6097c3e5933b036658a4482935528da030c13c82a305426174164427b96322f2c072837f17ea094460a8619182e13bc2a480ff0f8e1f0c96488b3267621649aa93d504f60a8c1c3849f2b6e1a145ef45498c220dfc19a8c150c32305c2778c0f179619cc58c807b084215245ef93ff116a0a8441094848a932f2c1bf8335182a2c645fa823b093f053460c838b095a2faa1bfcc1516322fd40a68c190efa1f7c42d88590f9623ec5e595070f565f349958423182e0d541f6859506fe1cac912437f8fbe216c3e587ab00f608ea196c6190dce1d6c610414d8d662c641968137182a0dfc24f81430a4a05345e5449f893e0e9c1bf8449065a04dc12f82d91822151c0d08b19182a2fd43c593d71056214c061933b05920a8c9aa8bca86ff305c196813704be2fd460a854917d60dfcc364549982a2c6460b832d17ea14942cc870c8a4b1abcad1839d0db6172a24fcc13074e2c64196813717ea30544d089a52eae050c3788bca86ff216447d8c152f9a2f2a196cbf5182a0cd419681b104be2a5c42d87cb16320dfc061962917950dfe1d38b19268a0cd45fa8c1505920a8ca5a8bca865b2fd419a884118250c8624d86de84f72fd45f581430e9e2af460c414d8ce603945fa8251075e305c3c389a1134a16645ef87df296a53a464f845b10b6214c0518637006a4cec482827b011a1e6c3d6814d15c608920dec1bd1181014e0298a7280e3123424f852530ea16742cd8071117d0b5e32d8b2a85830f3c78c4215842a4c62057d319015e02c44608e490d3509a60728181a8ce5f8c3088181119d08ee07282510f165f2c9ad88530c22))) (q (ReplayFast.packedGroup 6 0x2b4081847908ea004486692610b921bc6264925e889f113c932464d89964982227d2d9094e1654163926103ba492c0568103219a2e9c105847704bd0796105873283bb60d40ee92d924c90776a67905d0852494c02f841b015a040cb909192815b07948c980ad219a029413f9261265e492c23b844f2a5902b616381e524ca02b40ee83d924c211d405f844f912a07c624e89e883cb0794a67924b01363ee493084c524bd079622781f103ca1dd4ab9444fa99e492c8c985e1219a01040e180a5057e09dc8f288030f7e549c23b809b24c110ae14d921a817f54b48c940ad9ca6029686681252326499405280ad23ca02fc32693b92496230c20d842b2ae601a401088952882113cbbd442b93d2111424e8894815b049405681dda772492a052d3bd0ffe23dc40187bf0ff621b42ef803f24b200440f080a50c663f5c2158453207e198cc008245034219c40ee87eb25c51ab626492a68bcf197c2d489e28a7f5c445c180cd038614fc1c48d591ade0abc0608c9f01ca33aa29fd711170603349fa8cea8a230334a2c444b8e1226da1d4c01d28861e44225414784a203940a3432f876a1bf2187c3010d6e0cba15cc5890f1a030419a89db19a65d5c5a28159070e0ae409d97430bd624fc03d830e8573334c1588c310712149466142b1870e08d4100ca57029f0a24077c0230a210306060814f14b60cd4077818121cd07f61d4806b0611055606182b881df07f40e180ef0182053c52d89d1066a42e410097672e225d9437885fd0b8e05520fec3a7018103be060814f14b614e40fe80ef21cd07f62ae90b881834cb44e8814f02aa039406090e727ce216c3e5838f04a20cd407f807b04765d9a0aaca4719d903060a78a5b0182296c19a825702760b7401181fd02aa0aaa0feca5b032e270c06f81fc82ab055490b414f99a6053c6c741fd93a2094c06182b12171053e52d83350ce6053c00181fd0302362c4e882531b22349c36093490a7e4cb20feca5b13a2094c339896b265a255c85c414f94b6274462d814f1aba0e642f3932d296242e20a7d34913a2349c6c886c10f0619cc39b8c5b033e0c4c3848d93074e1ab40a74181874e180449f806b03f9053e4e880e50ce636443c18d270d824d2419a873718b6067c189870f1b160b644e18553029e01ec0c0431381ca08142198825062624122f3cd910046363c3c18d2713a20cd42fe804918b6334c33986ad0bce207c41188b311ae1a9c6c684f105b2362423f8d8a8d5b1944c3784488bfb008c14b85fd21f5030619a8197014e030435689c28e6f09141288c5a837b02540de4731b1621ca69488423314d1c8e3d1826f1e6200fc86a471f96c62df419b8b268e371cdc9d74687866e53822dbd34505411586343932f22e60afc011916525b212841638487213e0104051871b15fa314416291710bd260dcc1285b70c6245d4ab185608e371a1c96c82c7213e129c0d8825f0e8a1d1c8bb81d722e11a1e34382c7213d1a1e96c82c50d0e45cc23b846d22ee2a548ba4687a68a293c18441478d0e5f2a0a2c145028e004a37dc19f04491bc66ae8d7106723472363d26915491a8e0a6812d04bd19be70188411b390f561c783d48cb305cc8344641a36642ac23c919c8c3f0cdc65f45ff8cb62a921deca5b077a141a2e2d1b3215e11dc8d041418022598a088c1412e4e044428243e98bae0fa4207410f821e25222ced42f0ee10cbe1978a53313e510cad4456181aa070c0a143d58ac20dfa1b6c1031436050a139cfaf25b23ebc41982bf0942121c246826b06da17fc1398477214242fc8628fef2bee1e8a139d0c3245a48f48f09185209a09cc767436d9f5e4dfc4198faf091a0a7c044836d07aa11dc289caa324590db67d782c510663ebc32092d9094e02f423292c1053e1234247802300f60db42ce851286db0db4c1b45138416144c5988c5b18ee171461845ff9066411491384a10bfe21dc40295f322f9022616390bd22fa0afc8ef82c524264b6404490450cde1fec40187990f7e187c1358659244d19beaec826b244d1966aa684a1106617fe243848d1d9e487a044c2c524260b1c85e82bf25b20a7c913829323be45f4aec88030f7e187c32c80890bd217fc13f88330942129c32080bd092216842cf846514f60a0426d4659809601a40c79817106658bc03384a70c8211942d092c114e517fe2f485ff2e91187e01f95eb2a9a48922ffc2c7217a4b6416292130e8a3b0c91281d704be20cc24784a088af115c48345fd85e61c5cb4081708bcf1c5c1d3826b054209e416982a32f1508064e880cd21ce316a0fec20103fa0c222e3c78b0d4514c629890a08b5f19cc4aa410d821a302a2abc22510460d2a297c3a50591147e2c484a687ef03943f18c9f07ee214a107cca1041d136e297804c8883057c07e443b8ce2136a022c04521e909ae22086fb04d6110495c85fd0b8e1bec71a85c313fa17fc9d9843b0a3e129c2cf85a11ad614b4103451f82760144532443b88824ae437d8a651ad6110495c86fb144e17f42e38e350b8627f49d985e50a3e129ca1f8791106e10ec53f86df0591136e3c1868a89af11042f390450bca1bec95c8e350b86171c2fe89fd209a129c2cf84c5099620dc497904b009a1c54a84444f86023a720ecc0f503b10d8e2ab98c485631dfc2aa94ae84cb1d343ab868a821b) (q (ReplayFast.packedGroup 6 0x46c17b83530a090ea61288b3685ef1acc08d83530a0e1abc1619345053a1adc148842d0f2216540e7c7650c1d046e1d481b109460ea414886b7053a29d408d8569036a12da08dc3a90362129c35786b707520a4414e8a7506ae18c41f0829b188a0d4c0d885d1068e0c14aa3804505f652ec359872505864d1419a841b0806292426089ed317e510c307849909d61de422384a90986102426f811b0b16234c467890f117227c40e78d67297a36ba08dc11b1b6636b46b18d2f1b6a2fdc66e870f0d82292c33982f689bf4d1419a95db09be344429d8e26881317449a2833523e6210420484df1a2214ee5d584e98ce60fda26fc33510824d14ad6958f0eb62d741fb8cb8898717449a28335098647cc29d88411a45130e274893115b64672260c60909ce137c293873e8813150c71040458db2130c02243a98982165435782c3268a130414e876507520a4453a8409094113069a282bd0d6e174c260873b0e8215bc2a3864f08b2128a2e9c139094513069a282c30eca0af4148829b22d60a74aa397790d5e1adc1828335094e128c20d84090ba6100c24383571e8e193c01984590982160487c84b1256a1d343fd87430f3249ac1fe91c68e9b40344a691468e875de487c84b109924ad483e92a528524a2a104d52d22da24c2021c04311f1008e0118208837b008c0de43a980460ea239fc02314651cde0118d488327008c0c94171804605c2239c02308e51cce01193a08317008c0c54031804600c2291c0230a4514ae011852a896f008c25b47198046485a307c0230c1d012601180488273008c09c46fd80462a4214bc023052d0276011809c8df7008c52046f780462a32378c0230ec51b6e01189cc8d8b008c528464d8046250a312c02312e1186e011898c8ba7008c69d45ab8046263a2cbc0230b2d16160118a368a8f008c2c2402d804600b218ec023063914fe0118960803b008c00e44a58046189222fc0230e31113e0119824888b008c4a3442b804625021f0c02312750f060118776877f008c4724373804622121abc0230ba50cce1c39849046909fe33c85aa84eb5cf466f41f187621bea012c1f120a60094997905e804b00947f8827520b611ec0f8905327721bda13ac1f11e72414a0f8c071202d024e96e809280e3009413583d91fe201c482d8477098a1bdca9681f120b101c6012826b014a0ccc4028ff107b2165413f905f1186113c20d807113d10096163905f202e551c8298025083609d4081837320b654b423590570b920d5a1b9c025083609d408195470996414a13ad54720a60b1c82f90171ca609d482d4025aa8e414c163905f202e09acaa6905b08ea54b426584c5004a040c24e905880e301c482b435789924162012d0552a8e0092199c5db2be609dc7f843218c12117c4884209809204da103c6db2412480c2109038800f0e9412c81b50ace001ca528206800f0e941048207313a001c4a242a58f0e4fd2121d1872a5a489a0edc25304961cdc6c6819717e501461218c071b1e0a941998de71b1e1e041218c07049a37142ad837306ae0f141e988571ade22cc028832103b60e6c69e84ef1baa36c423f8dda86af090c60381db0642363c1998de706e60934028965d0da60e6cac68d6f0da20e2c1f043338d660142190c3211bbe0144121833318ea363cb2e93a7095a35ba199cabd1bce154402881db1b1e59749cd838b073635ba121c99100a3090c6f28d8f0f0e014463a81db180e5c740968af5046601346ea81490c3634f2121c05118ea363c29f8dc480a301440cb824306430ccc6ef4243818201440cb81db04ae04ec0ac97a726090146b8e8de503b6301c0288de70a0e363c12695ad04861b041c58d3d2d4235ba121cc07077e0934ad688550eaa23cc9b2855b1b89076e6c7824303b60d5c60341db83b60a961d28c75074e0e646f386c51add090e0ed83a71bca0cd40ed83871b1e0efc42a88f31bce0e941cc8c75089635ba0edcd8f06a6301c1aa8de5054a379c21581b118ea4d1416c8ddb0342151c09682430f220cd4b88882f078208cc42d8d6f02921fb438b8d3d03b60c14c1a96811b8a0c844b18a1c8857377c19a83339082363a152c335054a377c2a8936c854b363c6e2855b06a6301c19a824d0f020f1442b885310aa4cec479837304b20d546f28af514960a946ea8d3d1ade0bb40b28333150625b413c82a301be0b4467543e1a58206c46ed8de70a8a10321b9cc75049a1e043928d590786216c5c186291b89084e1f092d9268a1944339844d2f862dcc58b821306e62b94bbf8b59170a0b943598b6707162e1a1f0d2d90f161df43c18d930d66364211cc26b054107761318238821b04345db40bf9512160a056c0ad2a8e428a056c43727724cbc8ca954d0186464410591530e6502961f0905d015a077490d934524ca464c052926107da492c23c9585017e20144f48595088a113c92c405b814611e42ee805b26bd02960ee921b0856040c05680c3014910ae1f686fc814b4d1405243e183ba10aa056d0cd03ba486c056830502060f84aa385c90de2492a1f0d26103ba486c18281032a8e1bf2056c0ad2a8e492a056d19303ba486c9a29265002202b408183e10c99113e43588871a42106c25241dd889e1cfc930919303ba492cac9952d253227a239fc0ad0206077437ec4cb2495113e22781dd2496) (ReplayFast.packedGroup 6 0x1cac8be803f1d66489c13b81e3100620043ff87bf109623dc06a8661013e1a04a74839685c3030cac9827322fa00fc04492292f92477a14ac2932379049ea6780f381e60fb4822403d83a600f4a9340f381e6414416380f320a234b409382950b2a413214ac0f320a217a469684cb098a0134825944d09de54fa093cfef01e6414469683d903621d143a3904d04e6049c01240f3852a4054170904d08ea0f64262904b01e61274042952c85c319441ec8381157e0b821c0c295119a412423582e187b20e04170429587b2013414a9045009a0eac265904c875741141c0846b20921724264904a870341141c0904b0992394c02643819ca603cc82285dd009a0eac1c09890852b3fbc82280410bba194455f84c90996412c82680f30d3a0eac1f188610f3221b41d984d509ba411c9909025052a40521d9c4bb2ade142c8e490488757106c042859509ba140430384e10b050e0643588050f464052170d01504720a567f7904511864ef43fd886d052a106c04298812ffa4d048244265908e1bf20c7c45320c5053eba89288828b19e4327408186a60202075c0c104e502062ca826b010215240c284fd04b603ac18380c1028a0c3c18095a9272e0b240a78674828b03ac27e808101820eac31d40eb860e03ac2a48185026a04f41f3818f09e2096c0cb92ff0b8227a451a873103ae167c12f8e830942189433d823f093214b42d5860b00f103ae1838135027a063c27880eb028a4f842db4145894218944ef86af0272113c24c40eb8a920f9c0c7819701d627a451a87310b4a049a075c18f09e24bfa040c13509e255842a483e704e6065c12f818f04d60c1c4bb814329d6020491298bb1fed02060eb89fb24b500d60a28d9703ba367c6ce82e1115e24343eb80350936106c01a80eb0362097c0a28d9703ba367c132814b05c222d447d8897259222c445d8d9d0f0618e43928a7914fa2dd46ca80e7126e4f34b0494d9087603f404083f50ca218cc30b80c3018a0f449ef930d0cc60e9c47a857b05b2137c2d98cd5054636640e481d70a2d0b860ee8d9f028a365c132803501d61afca6f84a905c260c43178d9885c306640a28d9704ca07746cf94df095236740a58169006a03ac0d8825f0c721afc5ba862f1b3215940df955f0a0e357c223849b07623654073889a84cb05340a28d97006a13ec6c381dd1b3e3354b198d9c81d7077401a858904ca097c001841516ea00d4132825f034a092c0ee81450b12000c6ce8d9f1b421dec6cb821b1b32159c0da83a530aa4b0409284732a2202d4a2685990dfa03ac4ce421b8ef61afc317821b00fe5fcc457867f1ff90b7e2b3838084cb36741328d8703ba367c0a28d972c663352132c1c31b4207746cf81451b2e00d42af82df09f6053409696d9095636644c08d5f04ca1fbc1c642df806a36840ee8d9f1a525bbc16f41dd806a0b8401a84fd16ea1acc6d081451b2e0534125814b1b3a382c0ee8d2907661b2c66a80e50ce619243e1933b04fa06bc1db935503321c046af82a32e8d077666a86d3069e56345ba86b3083605146cb814d1c1636740a580e50c921d0c3e187cb2676241c9aa834b2a0e0a8c13c865104723c6c09682c9074a097a0a2c03509de07746c381450dba2dd46cf83b929ce09e466a80e52f8a36721dcc1dd08290b7e27d814c84cb097c31c8d5f02864e8a0eec4ed0069051601a85891a5233540a280030362069416f8d87093636546ce8e0b077216640a4867716ea367c36085bb0496368407283b315ee593c19d81290d7a245448689130f9622640d788fb01fa50e413281dd29b10ee601a82e105bf00d42778b75006a05140d28087049606c46d08d291b3e1dec19d41459b3a097c6948035028a1acc6cf878309e2254c0a6414584be2dd466a80e51a5200d40a282df05c313e46c342df84be13c40a68149025a1d0a0a2ccd51b42382c6948d9f0d825bbc0a684f51b0e01f630c97972f9900d666a8d9b006a05345ba8a7d14f2367433980e5076a094cb4285631d7e519c25a88cf11b601f4040933b26aa241431a80a3028a2b8c16782de828b0ee413e8ecb028a2032167c0e5059d00d66ce867316ea03946cd825314f229f40b496850ac63afca3384b5119e175c253933b107e106c9aa89050bee017401a42cf833e066c16740358c6a028c01a808d0f361eb43d888110fee1ef417093688ec74f74b42875b14991d863e687e10c92087ca54475f8b4a285451a859504be074c39844e98f1613a23aec55d13051b164b985b68a2f145c197451193c2137a261c3990985112e1228510871b0e34225458d81b621d20c9c18703250e6e1a7839a8a9f4d14164418b868e062a26bc54f0b190eae9a286c483b709440ed40238756008a079c29d09ad02e605c80f28aeb04ec4eb4549827615222b0c56122f108a611485748eb3108473e43318b120cc23a9c58927911d3601c929e8e87092c3e4473f8e7229fa387c2bd0ea51b560e186d48deb108458346d9885a2bc2172c34f05c9086e3bd821a8c1f2d5c01645578cb62fe218bc3b5062a0c5c2ab44b5896a4f8a2c5c13d00a90ea68ce927f2cf649aa1c2c38524760ea437a4569897208fa2b1d8f12fc514ee5bb8b5d066e2c82275c91f0432631226fc0ad2315130eaf18f7706ad130697e8b28896f158c8414409abe650cc1f4411b8d66))))) (q (q (q (ReplayFast.packedGroup 6 0xe8696c84a10cd21c541d0848f2e0a0f821d0c7910d664b6438a8227094219a433393450d32151c6de930309220a8428381bd812206f2075d34501d61122009c07b009a004c2658512862f0bfc9cb4315a44e132c91e43138c8211ecb2942cf90364c6211ec2730d5507ee27d80808393271c3398b6101ca0ed40fd81c9077208f43e187cb2676241c1a5868b035e0c543718d32847b2d8412580e5138e192406092d90796116c2cc41fb849619cc07283b5043a34cc0fd86e30d16241c3e5866b044907ee12581fb08661f2c335421d8ce603941da83170625072655e8bb103e60e9c4e3867316c203941da8199033e0ffc1d082a326aa208c99d88210f9623f410e864901fa1a2c2f990cb0192072436b86e3047a137a0cecbb103e6271c3398b6101ca0ed419a869717f62f6c4cd8997079e1b04238819d08164b24410865301fa03fc06482ce879f271c3398b61076a2fec5ed86c106250f2e2ea8b61074e0ee44e383a5176252c42cc43b993ee2b4c6ad434f938e17543398b6101ca0ed4060834f036209642cc83cb05aa0ee4151824b04a25f644fb8bfb17b609dc380877b0d82102a1e5c67301ca208c99d87cb11fa1924610831f18510ee62cc81b30732271c2ea867316c2039419a82d5054606dc541893d01860ee43f989f68773030c38c87750b8d0d3e5d881f301820e644e385d50ce62d840728599219603f43e187c52676222c16a82a3069e0b243289686869f2d842ea80e5138e07cc2cc90cb01fa1f0c99d834b04f20cd476d823885630f64298813308ea23348c2429986962414b6341f1aad659bc125967b1d9e545cabc80e70d7e4b54bdf80fc82630a3c11c4037806e04c43e7956a83b30cf40a64155863a5e1a004c51f1bc6002460584fd0a3e378c0048c0b1b2607640aa80510f16065c5c380c119de0ac40a341d983b2364c5c380510fbe215c487878b0a3e378c0048c0b09e2375c27e86ed1bd107663088d93170e01443ef88532676076403d8155170e01440f882a083b3364c5c380510fbe216c3e587ab19dd06ae06691b9193e038407180010f3505560048353181500260aa800902d22b5c256903282ab00245c3824b02d201446b9815518f2364c56b9033046a61b442b885b10a61f6c99d834f025a375c0a581d92ebd05566b9851f1bc6002419a816915ae13bc6eb814b1b2640cc1d88b87049601441d2800719de377407281ab05324b240aa96288013364c0048de900a233bc3398b870fbe214c99d890504f2215c4878af51bae0edc1388d40876f0d1cb354009970e014467794b50a3e378c37084ef1bae00246e4434f970e01441a7966b03e309e4bf58cee83b31fb40cf81d903e10ece12683c510ae1f6c4b794e88757529c46a88fb259215643be867101ce5094b00848b126e5364064892084cb19c42d742278bca20da0f5d1a1241620b493e406b80d607ac2b294d50e920bdc2a7406b80d607ac2b294d503621d243a2822e83d701ac25392d1044e128c24883ab0c121acc0c482650a0a139c0f542658e921d14b07811b059108be16491c30471089e1328749044e08bc332874505910996b02822f094612444c283b280d71d0439d89730e660edc03581b10946117413282912aa9099697481f504c90ede3a0873b12e61ccc2ca83b3a182128a1d5c48f27f61594251438181ca092c1f743458dde27a450a873107be2804103832b83aa0eb2170c3bf0c9e0d5a14ac259292509de2ab8bfc83ff0534611865b183d07e61b9832a83d706242b441e389be463c264810283af0e1cc758142839b18242bb412781c603fa090d89d0e31000e5e38003185d04560ff88ed03f215f2084d8fb250d02be91391872482230c8624097aaf223a44788799100a545c99092b520250226180989f22b501068c483d9008214c450285a90cbd01960e887d50f7e45a4098406386a648640818309232260d413580a50bf2200c3da87fb0f324924264925d024246acab09251257613544d59321004a0a4c8e04061809a0f6426d84cb2356144a020c04114d500fe009829f01e5004e09380f3011248a48be8eb304c2025c0e180af217a00fc08a804d03a2074c0e692130576477c051806123f2041c9de87fb10061ffc43687bf11ee004c91092371fae114c985806314ee01949a74013a44a0f7490f83cb0026019414a4061824e03cc04b81c3015e42f408a804d03a60184911922530fe049c8be80f31d6602249148097038602bc85e80612446045402681d124260aec8ef863530ce4d841ad93bd0ffe23dc40187bf0ff621b496995350616073401f9221246e3f5c229930b00c625949a74061824e03cc8be8eb3011248a404b81c3015e42f408a804d03a207140e6922702120182031c0a30ff6200c408886d0f7e589422980d10cee169c4824061879e484c15d91df0c6a45f401f82611ec60a4c13b91bd30d21fec2fb87f728f61a4c03080630d99045609380f322fa02249148097038602bc85e809b244a09cc0eb92130576477c31a855f27bd025e09380f303c642f4ac982c324260af48ef8089245245f475992250e560eb48fc8293237a0b840f580b5243e025c0268345098e57c41ad92230ff62724a9a4097822a025c08042e1a42648a4912917d24420644180804c83c7049c07980c32b26489413982e10576484c09380892452) (ReplayFast.packedGroup 6 0x1dfc1d28b430f4a2d041d097dd013a095c09d86010aea0b7418480db12f50e865a1833507890aae1558d1507420f440c3c13b030d0f461558ce11a2a0e843619757066a17541c58ccf075f0bb4b998de10c061bf2155c2ab075e2f4c1b28cde875f0ebc1298725079b154413a86c685570e8409d83cd030f0d4c1e582ab030e18aa1e7c13b04ae05642f597ba879b337c1a9813b04ae094c1e68cbb02b25eec03d85eb01be10ba1e6c2530d820ce4ad743cb81be26f403d856287430e8461f8c3d185e0ebe1d782530efe5a5c2a888412eae1b1cbf088cf0dc61c9c33f81ae87430e84a0280348743501466f855904a60e7e32d86c686e72f5c5d79413029907d61c7855f081906760e4819c81373c3404d8305054207d4381828e83eb0c147198165011107a666c96f919c102de2ca83052a9a026c1508e530af607a40fa88470dfa0adc05b899f06e604ec09b850502ca0e0e532828e86e707a40fa8847013613cc30d862712110db6b9a8529186a36d21b1cd2d0592141435985712dfa0c0437c86f3308a5c642ce4233a99a382c119435fa3e254b48b74351a33a1a448d140818102129a190c4ef2b2a13e49f08305047108c61188321083613c4253432188361402118c26b04b6203c05e8a6506a60a8416e828e83432dcc5ac8b31066e08c20b0c1a1121905760ae81610e322be217cd2c5168505e6ab383088297052c096817884fb1654233410581ea09f40b581050fcd0bde1258c2530a10b7e2778db085b333845e382eb068e32ba143c9e52fc50a06b918db319ba292c24f42499a5a0b24729916b0ade00a41844231825a597c28a814b174107be9359067135649fa0d8d0af21c259a4b3d4177817a5e020b1c06b0aed04fe037828e813b2c5409f8b27013a2c340d88249029a058c5918b210b22236c42e8a6130da05dc19a80ed0a4a2c4a0bbc13f02ed06c605e813f164d05de3598b26827f02745868b15071e04fc58f81f3081a058e09f8b1f013a2c342a0854d164202f4593413f9646058c5938b0f013a2c3458a838f027e4fc20b1c0bd16421acc58a809d161a61c49d38b6113022c4a04ec14d013a2c840b18b27157a0d4458a4163829a027459085551646196c58a823111a223cc3d281631625027605e8b27013a13bc0bb409d964a0e94591814d0cb62c5404e81630ab659d45898923124a2b0c48788fb164207bc58b92d92de505de591813f163a05dc27c8281029905de0b18b130e12027458a83af16461df459286bf0e5e248c48e890f035e20a43388b1709362c6a0b1c09d16462c3c3398163029a05dc9a98b1e82ef06cc1cf946d0ace1c3cadb4163813a2c54a618b20827f196c0a6409d813a2c842e88b23029a255c3398b0e813b2c541c58b13070e2c8c12c814d0cb62c3c0b1809d29964b040bb813f163e18941af8b1a813b05340d9946d1646036c0d88625013a2c6c1af8721163d06c615e81b682c72c8c1c3838b16262c3c339814d0cb609641d7877d12da058c06d80d90a7e0dcc58e82df16221b2c58f87070815058e12c838b162625b45918673029a196c1c383af0efa1c949608b1f0e0e0d7c58d828702c6058458e81b116210a1e12c94cb0dfa5ccc15997310936528c2978c510bc60a3c2db4281962e0f6c2ad8b1516461df432d8281115622a4447892308fa16f4bf987a5088e0e1c58f984316250a0658e8b1707b6156c58a8b230cb6133426984a90956049458f8281111e24942de8387071e61545864281962e0f6c2ad8b151646196c39296af08fa030c22389cf28062c3459693f1161d08c65918b210ba225fa113ca451d21000627580e101c600040958a310f3507ee0668362834312ac0d041cf921e1b9a0d8c6cb0815068645788b905f1062624b867c82af0a0425f9561045208c4143884d087103c60728742803b1d1400e40eb81d643848a581290e9903aea8b932123b502f62ca801c81770684228401d874e007405e829d0f221d2c3888713287e1acc35b873305ee1cfc16480bb016e0a440e78189085a1b6453a8506817b0e9c00e943f0f221d2c0d880eb09e202f4b7e92f70e7d02f63c880eb09e20e9c00e943f0e960b640d880f10c2a5354a17801725b6244405e40f18f2203ac1d3801d0e9606c48b587130d6e0c2417893ac81d70e9c3c8801d0e961c4c0d880eb03f603c48b586b706120d249d640f181d6007427d8791074e1d2c389943f0eca0b24250825b0cea50bc0ab8187269a1b7a075c3a7003a50fc3c8874b036203acb7e92f714fd03ae1d3801d287e1e443a581b101d60c249d6802722d61cfa075c3a7003a1e443a58713036203ac72486b30a0e1a6c313873281d70e9c00e943f28861d943c8874b05b21acc0d883ed0a0e126cbd48321017b1a8c1b6401d8f220e8433380eb08ca4b641e5801d017a09ac39c86c481d71ce433483a725b212841e583e1003a0e849f48667268a194435987910362089c4b986050b0a151c24c898701be08c415f80f1058e16dc1c1957301d608f41e6807b0a0e05a425890f9079e0f4430c8b7b16a22dbc9f88b3a87a3351c5cf8ba516da2ce45af854b0e690f3e35992d927d203ac1d081b1079e351c56a8c9d192e312c9078c56879f176c96c93e90ca21acc0d8861907461e2c12880ff25921f2c42c89072f96541c0a18ad5187d0f2e33385c30e65)) (q (ReplayFast.packedGroup 6 0xb7c6588ce9066e13bc3ef977f19ce215c3ad863680ff038c03f80c9282609443c5839d071602c42568c2b2fda13f45d7407f8192094432d878b032e156c1ed839d071602c425682df2c6a13bc25d813b179e2f0c5e686cb00fe5fca09dc0c900ea1e2cbf68cb7196a12aca95989a81c701d435980c901c62d4c689800919f209449ea84fd10ae216c5eb87db0f96021c07d91b90186310417b81250b2a4ff2071c6b31a2633e403a86b300122d4c27e8bd7010e03243c5813b07b60eccbf68335197e1b4c003958d0da234342a180e2827701d4359800916a6021c0648c41019a0e248598153016101d627f84f900ea1acc064813b1a262f5c09186c302a712b430f413b86aa110c27984ff09f2032403a813b0c5a054c5e88cff054209e40c08cb905ca02c41c5874f10aa23cc3098cf283030cdc34395030fbd054e03a80c92fc6234c41a88b302761acc0918355088613cc27f862d095a0a8413c818117862f340a986cb08fe0c942bf8bce830303242a88251073e03243618337196501d63598b5309f22d34091835b09fe13cc04e8b49049e234c4598835095a2cfc19b8074827713e40c086b3027633ca0c0c3872ead04ee1c380c91a262d3432d82512f0a1d5c81840c98276345c05e8d0f01231acc06480908277061c61e83a50276061c61e818117a61e045a7825103f6345419e825504f602c4384838b15b215e42a286c11a12001c65d427b9a2a09ec0928af72a2232ecb548d0084f709642ca98e884ab06045e981fb1a2a0cf45a78251068e24ac65d41fb86aa061c61e813b04b206045e98b4f03f632ec25686d3016213e4ac6838b00a21b4404380251d2a13bca9541fb83022f4c3c08b4f03f65fb402841fb89f204ee0c38c3d03022f4c3928d0f0246095c2a8813a830f4f9c42d838f169e18a467a41818e4a264404d8d0f032e30f468a93e710aa23cc5a7825103ea0e344818d09199a260465d413babb60cdc1cd8cba82471624058812316a6345c671813b1882061c5eb86c3066e32fc2538c41013618b42c48d2d0da60d54ac686d10a5e110c150862702cb0554307413b96a60e24a10412381621c240918b4f16860e841c5827b168d048e12980b10e12154409182751549048e1c5938a813704ec04d40c5924a23ec491890f0d0502c60588ccf024604ec66580c5185a065c5e28ccd168233049a38cc3198a4dc424d8cc6818b2d04666812319a2031466041238162333c05e8ccb019300cc04140b18162331466680c919962d041298555073d032605e8cd1019230b40cb8bc5168233041288ccd198a196c2ad8123195a0cdc8a6977f10aa1d5c4799648824702f466880c9185a2d04662855b06aa065c5e286d32b1a13e43688cc3010e0f6c071c59504b24ff474a93b920cd03266608ccd16820316a098cc481631acc668409b84ae3462048c6b30001023600b801f05661872000c08302d20aac05e8d15145628bc0468c3f19ee154c3c480cd259a00040fd408d8302020e0418ce1011a020c1558253017a34b466f8bc7074e0bac16c8caf026e30bc282812d02ca1d8c026861101360c3a046c08319c22af419a808305561e1466f8c2f178e17542a9812d0a4a048c2758cc102da03d41d8963c8107020c5ea808d187e210419a85d50a4a4ea466740838106023655e884081070d945d782ab06ca2f4cbab86c307120cd4ad08525178900ce09d8181006630f466f86a711a6243c1388cbb055e4e9c666403382760e9c15597e30106234c46785531166243c04880332716280c4ff808d19b220a415c8099004a02c466082af056a0c046578e9d08fe336a058c55304a60ec40cf8be7273e03140648104811b0aac04884f501190246bf188db10ba234c48782530fbe58dc3758cd909ea334a019c38706a604ec15586af0d6e095418482b5016200cc00a8021012209b411c40b186a60c2409d818105561624696802702f20d341a497e1077e0adc30c861505722fc405a80b10cae27cc9c14033855600cc04c808d9a9e0ae2019c2ab02760e1c0418255056a0d4c18486af2fc62354964818102d21e1412982392fc2186437182b90cae13d41e5828f06160bbc13680330286112c96681fb043e038c04687ad0f661e6441d8ecf067e518c1c48cc887975f8430b86190aa61e142c48d2d0b82475ca2080c32a8e12d42b984eb21f2038cab442b586a60c2435b87170bfa0bccb40823927125d1c26182bd051a2bbcbf0858b0c3210dc15c4255870e0d4c18082551c5a17f415a86f704720a3439942558f0a0e1c0418553024a0c0435b83530b1234b41e58cc104aa13ac65680c30692180c30a82b70ded0f2ebf188d10fd20e240cf933f0069020e35b818106a6094c2c48d2d185e5f8412a8619185630c41a68159055e0d2404c83bf185a08e414480830dee0c3c18082b700d61bea041c09903020d4c2c49389061213d432b8c372bfe30e4041806b0a6506061a9818082770aac12b8ce31a2e0d945eb86c32eae0cd419c8cbf0402310409d83cb079d08061c3838904023342155cb5104ae2d4c5a182ab1652095459f83470a4a4e9c5a042ab9686095459f8347030204da12ac2550d820ce4ad6425785560e8412b8b46874309545a1425785562d3c4bf88db10ba095c59482ab27ce2d0a12bc2ab16a22d3c4bf88db10ba2344479865b0aaa) (q (ReplayFast.packedGroup 6 0x26040488cda8007000401a8007017a338c5a18275006616240018bc7019a01fc27d8cd280ff156c1ed96af09a622a44464075800e13e40008cd3013601fc0008075000d01fe3ec8001168600cc003807f0105026e04d85390002334c66f8035000e02f413a8ce30efa222c47996ad05f2159cbf98cda813700046698007168600cc27e8bc7010e026c66c807f0fb21f7444588a710fa00046698b43006a001c05e82750066338c501855b07b65ab421284cf08fa030c06580c707e612bcc1a844712b22bea04dc4ef000d02460008007017a338c2af8cd900664dd425596a3117901fe12580872d5500ce00380010066338403f84f919a501fe03f8001006a0f6c00380bd19c6156c13a803319c2049449388511122121406182f9139e096466d94cb0162614c041c4ef19b101fe0008035000e02f4671855b19be09d40198ce1024a1df4bf985bd19b60e1cc2a8c2f025a01d627e8bc68067000466f8007017a338c3be803319a6186413a8035018a156c39687550eae5e62019c001000e02f4671812519be13ec2768bc719b204b410d8c2f0822336a003c0070066024404d4033800200cc3598ce28067001c01987250732048a019c07f0186001c03a87250246095c3bf80011686094c1aa803303662644b1a946d156e2f1c13a8035094a093c24188d111aa111c44592c92d5a334c35a8357010601ec15e82a1036e0a3438c408381f2128c06f831d080a1262019c001000e01d403f8b4301861dfc617808300662f1a041c075000e000461794a711a622cc12b807f0e4a048c15e8001095a32bc85d8cdb09ee020a03fc00700ea01fc1bb872500020f3466f408388fe336203fc00700ea095c37087251a5a00040b4835902462d0c66f80a704a630bc16483ab19ae01fc17a83090d6a0de41f0858280ff000412b8c2f0e4a048c09e81350c4a13dc0c6857d19b206fca2f8cda80eb001c000809119c500ce2a9812d09d5001e66e800180ea001c0778083000201fc01980d51876287c5118b4d01c603243c5812714be0abc65c83390fbe215c42d890f0fda1f2c1568cf30aba06ac0cd812b267d049e0038075000201fc01980d518762d34128856b10b61d7467940ef800e01d4000807f0066035461d8b4d04a20d4c9f3838f10aa23cc07781f50abe0e3468380b113020e6465c8339243103be0038075000201fc01980c901aa30ec9f3885511e60e3c29c817f01621c942b88981120632e206ac07f06a60e943159593127d01fe00380e300ea01fc5e84007800e038c03a8bd5032e0352003c0ef01c613ec04e8129000e5fdc2768bcc800f038c04e812700ea0cd42ea8007179e15140a8838b027504a6071809d017a0dcc06440ef824e038c064812901de1c34375809d122e065c42e84c081df049c0718bc9168a076c0cb83532b5a03bc3608cb082530ce40938075019204a42ea80c1032e18640978c2a82530cd409380e3019204dc04e8bc90c3204bc5d78007179e15140948bcd0d7e0584414412f8f164f9c1c7812e826f0cd4093819701dd04be42b8855121e23cc3738755136d03be0778b29025e4f9a077c1370e9e03ba09bc0c90f16215c42c890f11f604bc1968c30825f2154479838d01df02c4176860301dd049e05e80e301921e2c5eb8b53032e0d4c1288c41024e002430c870d067232fc10093d52796215c3ad81ce824f02f407184fb17ad038e0718127017a2d4c03a8d19268e33bc57a84ed1a09049e071807502d201fc064800101065d8c42b890f025e30ec09b8347024d04be03a816900fe2d340648cf300025d8c42b87db067a033429b821f1525049e1388cb881c701d40b4807f01c633cc03a80e301920004bb1885911f6215c487833d0cb61a243ad964e81c703240718075024e504cb738cf6824f038c1268127025e0cf49a38af52b5a1b040a98181030e30c42768c36830f0d1c003418199d213b467e4153996a13b4658412f819209340b48075187e342c12c83a5036a159cc2a92c1313a0364537830519ee0f0415080070cb618442ea91b6824f0324071816900ea1e2c0938c3f025e175465e87df2fda216467688fb093633ec9b98cf6825f01d41a381291a0604bc09dc3af016104be367985282530d1cb5492f501620b6c1c598a10e9d049e2a280c9049a1e2c19e976315ea0f4c42a95ad016223cc36097f30cb61182071c24d00ea03243c58b51067a5b9c59480e316961c1c4a8854515b22d241c58b412d522d1c59f865b1496248cbf940e3874a6154092830515ee001c59f40d5817a01d40648b51187e3464a098cf680033444000809a8107026c689407f8106026a03ac07f00ea147a03fc07f00ea33940c0815300fe06940a980c9027601fc071878b2fda04a4058874f10b61f2c064813b010e1e2c0a997ed04a201fc071864901f6049c07080d505ee1f6c42b874f016204a61cd8cb281ab070c097812901aa1eec5058a0f0f2d054e0a9818180fe33ca0bfc70926b9054e09d807f0d66032412f84fd06e604ec12880e300ea4f9c09682032cbe215c10b819f066e1f6c0589851095a32c209dcb4700ff038c03f8b4d019201d45a2865b02762ca40cb809d0ab609341bf838b168212b459f833709de46dc0bf8b488277196c12383d480ff01d425380c901c6504c128865b00ea01fc618819717920e741c580b1095a) (ReplayFast.packedGroup 6 0x5a420388030f6a1a7c022800100522994147801500ae007c010826d005a49c407980c10cae4c042b883c709b262e4064402d800608c2014c2ff312e000c9c482390dc21bcc35a84f7097e02c40168029098615c41e385ef0e6201fa003c2ff002e000c11c8f110d3e000400380bd00c6299435c828f1c920b2425c8072819b101c0018025020602944f489af0a3a55a454294292429018e05e81f305fe09ac20388011096000c11c8279076a1b8435a84f909de12fc0318bdd0012014433980b1046a10640d080e5120a208c99d822511fa066418f84c32a5a17bc15482430cb2450a058c003004a040c05298572486132492740638df21bcc05e89e9142a165439881d50162132c03140b184f20d6c0148395082632a4395873c80c72cb40ef808709b1001e17f826b080e200442588030f6a1fec3cc8017000608e4788869f1a5a097400387250d665e04282841b09aa018c0589443019a0d6c1ca80d52a5a157407680f3009a48b418a812d2761035604181d509ca44f4a8b9142819b54d45568237267902c68eb824900e60a3a031c003004a0294a8b80ed2429001e12e8d2d04d6005c00182391e2200040038a65027e0a3c3fa84bd002a007c06e8374800f0bfcc4b80030472011437086f31462001c01680290ae21aa41e383a9254659ecc5e402985e600a40aa820c800f34b420387fd11d6000c0128103014a26bcc2b85a30d02490c90a80072a5a05cc13b402d800602ca00bc00304720a2c00b851b1a5a00b4399806300aa02c430a4063800608e414587330d6e0efc28d8d2d057a018c0a284a280c709ac00182392712146c0b4840710061ed4145804500d6018c20d86570e6e160445b808301921324806956b228d032683e956b2515020e8a081ef2449018e001851b094d00b617f826b000608e400b851b1a5a203c12082ed0002018c04d84010aee0a0c04180c3016a03348ff802c810734b41649539094e244420d81d70059018e17f80030b16030c20085770506033403186570191005e0018239064e005c15e8055013612e44cf4017802e0bfc0018239064e1a7c06a809b010602f46de861504ba206a041c6b901060b2206ac01700020bfc001823906520a2c176826b0d3e015416380d5017a5e0435b873301c61d9417084a30a0a100c22c8ac481c702f42e981cc81ab030c0f98003080e200441d830b019a009408186a313963c8c0b9809d06860a9419f40cd800602666c18c5901322cb2064c5bf020502e6248823e8167360c596826918a900b628c91f6802f000c11c828b02ca0bfc0018239051600b419486f90c7a0c9c14482ef05da0c2c16480170136020e25c881a802f09ac00080170106128c27c84a0810700b437c86450c7a1ad435986e1000608e420387fd11d6200441d8279008a0c740a285970e02117c29181c1041e136c2588341016613e40418aaf0e6208d2059c3b504ba08fc06f84a708360aa436b85a30be20d2c3c5811e81630adc04d40a7a3be48a4c3490bc81370ca4215409981ca03f43c1815e812b5564936406daa9a172a018d091228a61a488940038062026400180810063110c0184013806a004c7058b911c122c040a340318942000cac880670b4202ccb1795970202528c02581e70c86141c9609509064600c2033d4a300da019c059810103ce190c12c92c10646128418e849880070a6c001401383b200d2001c443299e129c001801309fa026c0cb84a1042a0a4c04a8309032e02f4053829705e651b40b88625306e5cc4159822e814f02f40bc80270c7656a4a20409b8612096c0cb80bd02b20bbc167863b03260b22009c29f094e000c04d82c3058a0e1c12d807b09fa1654030803f09b609cca968223002501860008197017a0304030865d2b5202e40de40619c1600d412f8d470c72051c9ad86191721000e253800300c2096406484a700060a4c14f80a72b2e298c0bc407d8f0601f2030c003053e129c0538edb00c237841a785950479018676d800300020a7c25380a72b2e02f4030863b0161031662c8b2d1b060dbc0ef40b1859254e432e406182860182001c00105260a7c25380a72b2e02f403d8387058a0e641d282c300c202c4001803e81630e1c531809080c302f47058035029a018419e8e09028e2e42053d597052603140538259016203240bc40b182ba05f2053c0a709de565cab0962f017a3b6c2ca80b129d6277c065ca2105910316250831d014e0a4c3c9962f058a0b0c35a85951222301428686f30a5502c63c980bd02f21b4c4ef865d0c8a5102053c2932b2e02f403d80a7016212b4062825901930a5450b94ca818b00d412f86a3009a040c1c79036816305e40be815d0d4616d2053c14d006a093405e8e0b09de0e1c1d283c304be1a8c42b82ff009a1f6c54783370296350a030c07b007e0184a96409b85260c5a030c59500c102464e383b907fe2d843be8709028e0672041c0bd0f2613bc4ba407f855212c203ad5a92a7e1bc2019d60b18a9001ebab81470a75000eaa6901a8003001c05e80011686337c6718033006a01d4670855b000601fc6698619010e0f6c21384d3114e21e203fc00100ea33840198003000e02f46718b4304962bdc65780350ab601fc617818719b613b40f4407f800e02f403a8001006a338c67080031686337c019824b15ee32bc16b80b12d52)))) (q (q (ReplayFast.packedGroup 6 0x30c400884b10061ed43cc85df268a0cd400c807103e2024c8e3920723da57b4aee95e906ba05bc06640938bbe1cac0ea839708120024274842d2bd24712038c0070006106c1a284a1094e125424684930b42166c543846f03aa47ac1d6920480330fb40619345066a000c28c807103e2490c00c853480e3106c7ce89e880870cd41aa835307da000c02297710ff64b4c41387ff11ee0194015806b052201c49a282bd0002010c29c85950cde4bbc274803480870fb4003806b005601940618003008a5dc43fe88eb10061ed43fd87990bbe4d1419a8043068a07c49359203065647a2021d7710ff620440038043240e47b4aeb81ed24e6355c93c40438bbe1cac0c8804315b647ac318907880e3177c00391bf1eea47ec7658f2f020e0c6c15e91e3261223e416686812b6608140d7885d121a56fc3748b7b2d621d845fd402b87da01ac08180070bbe0cd414e9143252e44f475e911900ca000c02297711002212c3fd882725a620441a982910056440c18c831b1e5e10b415e954d222645041d6863506ba2dac16682cb0e5627040e5840f0e161a54219406b85860196071835506a60fb400180452ee2200c181829d00d6024c26580710f7e1fec3cc829101da11e446181d130c60194069809f08360a741a3835306aa0cd400194b7017a03e4a98908281f3092c07f87c725921f6c42c944f019659dc69840ed9ff23fb42ca95310a0a106c21684d526423fd2049c0031fd2230c20d8a152a62141c1eb84dd201501ae0718303053a000c1f680452ee2200c43487bf06a60d5414880ed00d611e446195e1014a0744032808701a501ae265829d2ee21fec3cc835306aa01ac85a90eb0b2a54c4282841b085a135486f406b89965dc4401886906aa108ca148a3d099203c494c90d921b601ac34e8795012503c6871979f1aae4372076c00301da11e446195e108362854077d5310a0e137425840eda132022c84540e381c60fb40018ff3200a001c81c8303004a074408b90632a4603a65d9902e81c703a419a934507da000c02297710ff64b4c436880310d20c0c003829d0522038c07680a524120744a91811723de2ecc93a40ed866a4d141f68003008a5dc43fd92d310da200c4348303000e0a7414880e30f320d4c1aa80ed0b2a54c422a8505085a1354a8b92432406499ca918bb323d103b618183ed01da001c92492071b0a548c08b91ed176649ca076c3030a72074c0f240e9866a4d141f68003008a5dc43fd92d310da200c4348303053a0a4407187fd11d6200442587b50f32177c1a98355219243542a780e92a62434c71e872b03220e549e190d081d30fb419a841b085a07c486740e38bbe001c08191192122450ca9180e3252e444c99c913d08a644fc2468b0a81c73cbc88192572bc103760038003208641ecaeb903481ab00443958af3101247d2068cbb30a9d033e21493b4819b1c2c339845b07ee0e4a065c5290789032607280e901a102fe0288035296a2dfa058c6a3029a08cc01a402785920554013409587ca0302003c3ed000d009e16485830c1e0de4325828b2882009c0bc408d8ce60a6203fc67306821e2c346885326760d2c48282d304322cec364882a80e705dc11a402d80d627ca015d14322063b2c802400785f60c04003402996c2282413489c68043053438280f10ecd005e1948016800f1a7c00381fd00521ae401480070006149c17f823904d607f4015802d01b2008412c806305e606cc4238aee80c7096434f8179155a6274381813e8043001c0fe802905fe09ac015802d01b20af4001852704721a7c010826d15de53140d98f77050a01bc3b58a38804300841c1402d80060bfc11c8f1104d65de40038049080e200442587fb0f3209e40e180010592082c70f8af90546047408c85390e0656a49568241051e1424282836d00ae007c20d84d5019a51041ad8391005a0b44a1b80e501d20fec067891b1fe900b6411933b11ae214c9e08a091d4900aebbc800305fe001c0248527080e200c434823904f207f400082ef05da0c9c14483290136111438c8c61255a0b241058e1f0482625c284850506da0a8ca9c8539083610b474884a3005612a433682d3103e208c45488d7278213442669891132a02740ff844d183d00a600381fd13be0bfc35a80070de6000c293823904d6005c01482bd01b226e4016825909f2018c17998e921622bba031c1792a9a6272016c2ff000608e400385270de61ad400b8f110dc207f4024802901b21b6c20388030f6a0114281841b09460c742c1837b00b217bc79384b1312602fc016952d001a0044356402da2860254834402985fe000c29386f30d6a005c1648e1f023a0554956858322a228e200bc3270856193406c9332802b34b400e86b8800f0c040018239000e005405e825b09fa2994983401585fe09ac00b800304723c44003938902d200046968385002a1c9435986b7005a00a402c8703051a018ca96807305e602349b58aef057a162a039d53502f2201c8b580ca80c70bfc00182390d661adc02c87030e4a101c400884b00c60d6c9b58395057a38f2031c003080e200c3da82391e22020ca9a88070b01016614784c3004205e2014d779080e1ff447588030f6a000c0228025014a26bc066808f2ad60fa402c92430d02057c46180fc802b09ac6969779002e000c11c8f11000e) (q (ReplayFast.packedGroup 6 0x55a4047800b001e015c9df803d0dc20e8c11d93090b4647ba01ec24502e60ed4532828f06160cfc29493f52f9607140828852806300042ef800d0006001c11c826f0ffe23dc40187bf04f20c241c390bd23f2029c8ef80c9007a0dac98488f90696525c9ae402b87da0064006826b007201348a186d71d7a001c88c85df001a000c11c826f0ffe23dc40187bf04f20c2416182bb000200c4848911306d60324984834b0d0219fc08f401987da09ac008c01100321b8420d85df001a000c01c8007047209bc3ff88f706120e1c16182bb00024ed451a808507be1b240b9930904760e8a00cc03907da0044135841b0bbe00340018007047209bc3ff88f7100220ec40187bf0ff6204413c8309070e0b0c1d282bb074e00049da8085146a081c1ef80c90d925484a93803d26120dac1b488f92f8a091403f877d0439004620d800d0006001c1358239276a2852006c3050056000c1818025001a4d14808801900221e8c3fd879910220fb41aa82912056011c08d84c9099656a48409085087a0af406e40478b9601b494c85950946106c69f907280570c14148829d002217841e4800d268a001c015805d0186011c9088fe323b6456408395e92bda1324265892d049605ac95392a901c20c342e480a92541011e02e811b018600ac00882910f461ff447588030f6a1fec9698799008e1784006835306aa4d1419a81f100ca1324265806b25321654ba291d30ba20db498e8f2f285634d2035d2a5252610b472640658116443202ec29d00560044181829100321e8c40187b50ff61e6402383c9001a0fb41a98355268a001c02192990b2a5d146268505263a13540754043a68a0344488402b80320f6c008401980221e8c4018869001a0fb400196110032106c1a98355268a0a745008e4d21020c14a9884c907ad006600887a3100621a4b08800d07da0d4c1aa93452bc20a7420d800314023934a9892a7098a4aa2008d34507da000c006906b0072001c905829d05225de494191cb256a1fec3fe88110f324b4c41388eb1d963cbc18d83190032004406182c3057a49348f895d706ba0b341659277090207ac444889309123b3c6ab926e80234a0cbbc800320d600e47d280072416435c0088d350a1e57a433987830d1203dc07a840b120e1a54085822480334d141f68003001a41ac14891cb053a00e4bbc92b50ff60d4c00c82c3057a47c41829345000e482c001976f20d64a0c9698f2f05960b341ae8ecb0636209c02e80391f4a451408382e90b5a16c434a8ae302360534705846880330c141f6934500060034835829d2ef20a448e5805d21ae001c9059145020e29dc93b830301a10036182800c8023106c25384a10b4a123432e400d87da0d1c1a9835500060114bb88065001a00441818025023601ac00c846b00561324ad48a65008641dc83a87950b2a272c34e850515820624110404380060fb402297710ff60194006801102360d5414e8353068e0c0c012806b00320f6cad4846b005613243fe88eb0f32177c19a8007016a41e42319329090e611436a80430b9241fc81e906f0fa6284caa185f507f2165434085d110dd010e00183ed008a5dc43fd880310d20194006801102360a741aa8353068e0c0c012806b00320f6c235802b000e56a499498450daa02d4231848720f21ff4475880110961f543cc93451f9e420c83884b714b2550c1fc893515ea0e5a015c11b06a60d54001900d201202d4b1698830f2a16544e58771094614147bd81f709ce02e200cc34706a60d5419a814d1c1600d41d9824d16b60cec5c8401180060fb4006801120ce0114bb880650606009408d829d20d2001c81c8e5701861fec408834706a60d5419a8291204e0064015906301560af4817402b800641a42fb80072072177c130822b0b9234d48328655058100660a68e0b006a0934065885b10ba1f2c07d8b8f16b62e4c33f831b0e4e0812008c3ed000600348028303004a001c81c819103aa418c1d680e8801b0064032800307da0114bb8880310d21fec3cc835306aa0cd414e8291001a00ac08d804300e2004405a85c90456132488595a908c641e424383fd251901c6b08814d006a05bc04387d11721010e003800307da0114bb8880310d2019400c829d001a132c015811b06a60d543ca8043002258b425895a90452262c994916b03721044282404387da0d4c1aa9611083603bc394402b80320034265800307da0114bb8880310d2019414880c30ffa23ac3fd92d306aa108ca148a3d0056132408d95a900864a648e685c9239d010e8ea907923a10036003800307da0114bb8880310d2019400c82c3053a0d1c1a98355268a040c021911b023601ac8ab8071001a17248aa81ed057a4452038c35306aa3f4cb08406b8ffe23dc401886908ea1cac3309611029a2e4c6a58acf1c19010e00183ed008a5dc4401886900ca00641488355084650a40458a3d220a441c08d95a920f100ae2ef8ecb1e5e0844bba95dd0f3e03940b786810459006614e83ed00d600ac0328003008a5dc43fd881106a6006415e8007241202948f795d703da49d493d85c90d4a046c93f86d507590066003806502360fb4001829106a60d5400c85951396128c282856d0b1a036429f8c4503722bba00cc00100ca0af41f68003008a5dc43fd87fd11d601ac1488355000e010c08d87950056) (ReplayFast.packedGroup 6 0x4cec46b88530b263a947a79399149634ba018c353006202f41a383352b52000caa384ed017a165424d8ac9016100c618182c906a60d1c19a843705f6000c27680bd0b2a2eccb2a80b08057000c0f1401d80024e647ef8287013900665d99630802310646138619177d003e00184df232a11e4851400d81860024199838f16e6349c6c581490175002e0288b3109d2316a003c72b0411001601a8aff04be13a41c78b92800700340018239000a001c00580190611002e161800584d6004400680030542002c0038005003a1c8c3fd880310da21a4007841b0e36000c243848d15665844835818f1fe5003e002800d0006003c150401d801a000c1508007019e001600e83ed001a000c00580f3000e006c00285cb1566165497484a3092204548ec4005801a000c000802b003a0a841f687230ffa23ac40187bf0ff6209c717977904f2002c07980072a5a00d483590391fe6418483495790cfe59ec1f88339060e034c00282e307120092015c00b00060fb439187fb10da280451a841b1e6a41b400e8007060e476200ec3ed000e003418480030e46200c3da800b074a00ac00e85950b96097ca968ff3200a074c041401d80060fb4003800d06120e9401583a70e461ff447588030f7e38bcbbc800b0aee172c705952d1fe64184834801d2af100ae20d875f094d0076006800300160e9415d8001070a40bc06486c902be03fa005c00b002334b400e89de801709ac005400f800e4ed2005c00d00060a840058007082d002e135800b001a000c1508019001e00f40058307002209f40a0802b08cd004601e800b0022003c01c9779256a1fec023805f08ee015c02e83070ffa23ac3cc803105ce01945094031829e00c49494065aa864cd4767405f8016004401e800f00725de495a87fb008e015c02e87fd11d6200c3da8799000643bc87081b105ce284cab58ecf0dca515a023c7990072001c94190d724de017cb379517018e1354a26804680bb003400797790022002c09280af252e48c202bc00f002209ac20d800d000e000c15093b5140100f6135803d001e0044005803900ae003400182a12ef2001c161976f093a0af49da841b2a5a0d7c905835d03d5015e01c803d001e5de495a87fd11d6200c3da87fb0f32030c008800d00062804a969229250649bcb3793ab2ad63b3cb3d81750ce2039c7a9403d84d600f40078011001600e4006800700060a84bbc80770c1a4ad43fd8827060e1274bb780572a5a48a4905927d03d63d2c1ae842d2c260c2c8f8860f0181015e003800d00060a8420d93b4808f482c133927c807b003c13580110072003400182612ef2280495a952d0ff6200c3fe92291f4a435c93792830f321ed4475805f2cde4eacab58ecf2cf6545c07b80f50dae05b433884570d1100c605b859502c500ae05b81628023003400182390016004400cc04f14de3942008c00b000e0034008826b000608e400782c900322ecc488865d016e4a644e58aa10ade128c35786b70272475c350871d06ad006600c952d005610b400c952d00220b24151800b0002001c006826b000608e413c800f00725dc440187bf0ff61e64092803d01920b4440f88a91766134c0f097c1006100f601c97710ffa23ac40187b50bbe003400190cf21aa59bc9d5956b0d02039412584408057004416480190002001c006826b000608e413c800f00725dc440187b50ff621b43cc8051276a023441187cb005612842438453176600c693a8ecf24cd00ae86790d52cde03940ed80fc8033002c003800d002209ac0018239001e00e4bb887ff11ee177c20d93b513d200640278e53057a29bcc0587290e5603541b084212d8100660078007001a004413580030472106c9da82c9146a00641518007000200e4bb887fb10da108c20f933908a62ecc0844019801a000c003801104720b2401c977108364ed4007826b146a1fec4368f35176639d40844011860e002a007d3b9001700e40068003047209bc40187b504d6002c007802b0022132400c9241254e55644d99294803300ac007800d000e002c265803904de200c3da830900320b0c01840198056003c00680030472002c26484cb007209bc401886900320f643fe88eb0f6a1fec3cc846d007a011c4d988b72535011e00680072526053c9479555062100f62f080390eb20b9a018d0c721da26ac94c90e080230f64001841b08460044500402b801a000c0038239007209bc40188690016003c00c826b0ffa23ac3da87fb061245641618007223a17841ec87990072426c50d846d116e452c173805f1eaa1d6200cc3d904d6000cb0895e10836280451280118b1e1ab2007c00b001a000c003826b007208e413788030f6a0fb48a29283245226ac20b926e801700340038309058600e40068003000e002c007847908ea0044235823904de1fec3cc827906120f6413583a5074e00044e597c108ce3b3c07840118016003c0068003000e09ac01c823904de0c24161847907b2286c84c88b72852424a007c00b07b209ac01c826f100621a400896108017002c1f6800d0006001c1358039047209bc40187b50faa0c2416183a5074e0d9c00789cb04e624440b988b714b21574041400f9396138a005c26b07da006401585df001a000c01c8007047209bc3fe88eb0ffe23dc400883b06120e1c13082c305760e9c000803102e6))) (q (ReplayFast.packedGroup 6 0x27e46dd8db301ca1dfc3a94071813a2fe43f98bfc80df0eec037809d0e3e0cdc1c58b5480df171c1988d5280db4b6400c8007000a0a8418480272a8e13cc25f84f90d6615dc027406b89fe001e96c8443000d000e00180ac80cb000c31140638006591202fc0030dfd01760018a0c80af000c0dd405580061bba027c00321f101260019176808f000c8bf4045800645f2021c003230d01060019184807b000c850403b800645ea01cc003231100d600191668067000c8c7402d800646ba014c0032339008e001918c803b000c8c8400f8006137a006c0032361001e0028019001e001c00682a104f2000421b842d0b1a00742bd82a3004602dc95f80310b320a2496b82590111008e00180230f2a4ff42ca85050ba200a41138be3044258c4807866d08624f3c169401d800229bc06c8309013600a42ca829500c5003600e800109720034014830122b5003624d800c803b00b415e84370002007415e805506120a8405e86b70052141404d82b705e100b62bd802d0006394c0278437085a14f4b2a8033017a510c088403380260002016c57b00020c2401680bd0d6e141401482f10e2610b4251827f158900b615082790002030c0f980330316026401680258c7e0092019c9c716c22ec41dc85c7296200d2016c1f3013a039407e87c3267624141a5875106e22fe45f6838927e9001e0018001001e006420d800501e6461c00382a3057a428421b802c800f000c8c380f3054215ec061954722fa3fec216917f000e008c5378037094617441b684870dea039419880fd193e057c6d94007800615ecaa3917d1ff646248bd841b0066394c29e82b1000e4612019c0030af6551c8be8ffb2312459c31a841b00721c9405e8033126100e6001857b2a8e45ec01b80b32b6e15dc1e39184806f000c2ca86fe805b45f429880411f6252d401a400f800a006401684370a925de409a813d031a061422182a1009213ec2bd899f0dee4c8c037828d001e1abc35b87332212191c51c400f89f6110c0b4841b001d00b60018001000a110c00c804909f64e241848657005610dc01b82bd00723784059802d21f100e6001824921f100de22182a1086e0c2432b802b0002012427d857b0b160a8c01b8de10c4e0ca421582b70e66315459682871b0500de0018443054210dc18486572712012487c87032a260162019c13308ea058c8c2401988860e9c1838005070e00641d282c3086e13e427f825d0aee000c27984f909fe00c437f90f902ae189c01a90372986173200cc307000a0e941618001086e006400ec9cb003a004c018c0030626171200ec0030a6206ec12f4019aef205a427d841b085a003e0018577080219041a8901e801b006c089400585360d5400783532a62000c1aa8005060a00341059547001e0d4c148833500321444377922f0006082caa3801913da02f412c8295086a59541058121000212847458967188a13a48144019800662fc4f6820b0386014400084a7094209640908079188a1234b2a8a9f15362dfc6e381a5006a06b46df400f8006106c1aa800503860a4421b842d2ef20bec182804506a6003c8da902322c646848d3856121fe041c01b815b099605bc2ca850509aa000404b862115ca09949b78db50d125c8c5258900801f0cd41aa8005068e0d4c18282fb085a10dc20d800d0522003c29c85950a0a163426a81a30032128c4c2811b0ada06e43124019800600042e880452ef20b241518019006200e47f5909d214e007404b8621054e52d4b0582811b6900c600190ad204245848d28d210bf61a3a00cc00300021744022901922ba467c8b990f5232e4294131801d020e05ac04b82a701ea16e433f80a1065d003e1aa800506a610dc1829779085a106c00682910062082c4f698bf00f2003c0018305317e27b403c820b0186011417d8355066a1c6408d95a90a0a06e426b9329203e4674b2a8056801f0964090400d86aa0e94002c00300320014aa3800f06a60d1c19a82fb060a003428886ef02ee000caa3954d057a000406281b7235643e2006d54d0002002c01982bd018607cc039919b2176003452a40338006011c26f4019858600160078353066a0bec181953107da010c00180190a221bbc91a80bd000900c6001803d233d00661648001054602fa002c0050001003e001800f2a8e00c400c91a1060a00ec0ad4019800610b400795472ef2030c181803108360d4c1488335060a011400c803b007a00cc02b8fff0996407a019c00305f6030c23a80d70946046c8c8962d057a0df46c18b2d0066000202bc00322be2364b8785e710c2218c340879911d6015c8d184cb21ed015e76795171d8e039ca6997bf2729011e00181030996464201ec00321fa132c8d8403b823615da00cc0032a8e046c20085772339003e0018437060600c420d8353068e0a4419a82fb060a003c8da90af20463c148b191a1007647648d6400f800610b40c19779083607cc0238019001e00f47f5909d213e42248538263020e141426a86212a2e0a9c04b96990b720c6443b879908a2069c4278861019a236201ec1f308f2348401e8864801f000c1e48025020645c400790a322be041c1f1886128f600e200cc003214a137c87a81d10592006412f4047800642b44ee919f08f2097a01ec7bd0073000423c8d210bce21ac33986810f82032416a881f1046) (q (ReplayFast.packedGroup 5 0x5600c800509de00540118308802b0064277800f00060b0c16283a505fe00a4003801d0452627c35187668017001c00c80bd001e0024001800500f60a7c149802b001601a418384b3007e010c02080130bb20afc1638035007a09cc2af9478801700ac14980030032003c00285950015004e01d80410e5600e2005c00714c6002a007c3e5000a003c0098063005e009a009c007005a001400c800f002a02f413582a100aa004c03b96130b3e279a009c007000a006400b800100060a8402a93b500ee16542d0852100364b5c009401784d60a8402a858f00390056007802d00320004001800505860b141d2826b002700a405e8013004d003e0168019017a00040018005000e565c14f82932c5e005c01898172b2a01742d083c1001e141c3218a3b076e4b040d983b907fe271ca84877d0e120e2cb2c81c90d7601f45fd400f801e00540524031800e000c14f9597000a00c402e91ab00c900c600280170526001c0019597005a0064531834f02f1005e00380032c5e0a4c14f802d003202f40008005070e0e641d2801700960bf4aca81f90122017200bc00700060a7c00c83a507320e1c149802d017a00040028507076e024400b805c805b0064002800709de00ac13582a127c20152015c003000e00640338003000e006427795970b2a558402740298b2a00c2013c0f30086108c022401789ba0192001c003000e0202001c9910032001400b8309000613c4011c4bf003b16540274015883a008a005c0c100bd000e00385ed07d6001400b85ed00060c2434f826b0002001c31582a107ca0054a0b827900a20b24b038673054602f416983850f1a208c46b800b012a63b42c98d6c801700040028007009a00f40e8800a802f001c35880170033001c2534017874e0b0c1628387000a001c2788017053e0a4c17f946914ca4e5c21f801900c2017200cc0c1006d005e002825b05ba146c5328130800b4d1414e8004800f09ac003400d809a00e4022803500b600f2003c443002e4b6400282a10032001c27984f9289a003453780b705924adc0aa85cf1471003600b92d9000a001c00c84f3289a13e4150827900021acc03586e108363c340138301003a02cc1ad82e51d3a0a3c1e385710bde0124014800d005a4d8c418810e803b003c01984c50aee0072013c25d289a049496c83d92a8e014c00182c906c6037c05982a329d60b441e38194802f4b6400c800506121a7c1508001000e1acc03586b509e613e401384bf0ba2030caa3806d01b6005c25183e10b061c041bd8059051a059c38c8ae10056019403781dd156e01c403c807f0e3e17fc29d407f8ba21fcc1348ad080f3) (ReplayFast.packedGroup 4 0x3ed000e003c00c80bd0012000c002800b002a000400680170076006c28385870472004405b8a6f1e22004c95f85e900e9006e092805100121df40f98685083200446aa8aaa802f000400a800f0006001400380c100230c047ca400d860e000600a8019000a0034184826b05b6005c021803b000261543548064800300140268007003202f400780090002000c0f982350d0a0044c76801b071e071c5b983811a4d006e62d892b188d005e0058005002a001c006826b05420c2416d800f003202f400180c131da005c12c858d18c2026a00bc235004a0432006c0150016003c00083b50006001400382c305760b1400b8611077a0034079401780320b0c16280290576003c0029779002e011401e80350b2a028c02b935e802f003c0038015000603040d48506802b09ac00b8019002a0c84092800509de1b840058001000e003c0288673017a002400182a104f21bcc00e81f3003603cc02280430076011c7fd85d900e6106459e82e51a7205ec6bf8904803b09e40928793000e014405e8259016e163453792c125ae527400f828912c62f74109865d0041006e00a80032dfa4bdc00a800300325bf478680050002002c00b82a104f213bc0078125000e0144109802900362f943b34017860e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39679 : (runProg 6 (evenMask 217) (s39679,get4 s39679 0) p39679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6736,(R u1 Z3 1)⟩,⟨Z717,(R (R Z4326 u87 87) u96 96),Z7586,Z717⟩,⟨Z1791,Z5015,Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z5810 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z152,Z3663,Z6872,Z152⟩,⟨(R Z938 u20 20),(R Z4522 u96 96),Z7764,(R Z938 u20 20)⟩,⟨(R Z1947 u40 40),(R Z5161 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2870,Z6043,Z2870,Z2870⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3828,Z7057,(R (R Z379 u24 24) u40 40)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z4720,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5496 u87 87) u120 120),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3124,(R Z6222 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R Z4042 u72 72),(R Z7230 u82 82),(R Z591 u44 44)⟩,⟨Z1496,(R Z4862 u72 72),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5704,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z6503,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,(R Z6761 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z737 15),(R Z4354 u87 87),Z7644,(R u15 Z737 15)⟩,⟨Z1828,Z5052,Z1828,Z1828⟩,⟨(R Z2672 u20 20),(R Z5863 u120 120),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3703,(R Z6905 u82 82),(R u1 Z199 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4556 u102 102),Z7815,(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z5186,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u113 Z2952 113),Z6090,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7108,(R u65 Z452 65)⟩,⟨Z1364,(R Z4747 u72 72),Z1364,Z1364⟩,⟨Z2328,(R Z5595 u120 120),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6279,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4085 u102 102),(R Z7255 u82 82),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),(R Z4893 u72 72),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z5724 u96 96) u102 102),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3324,Z6558,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z6815,(R u1 Z42 1)⟩,⟨Z758,(R Z4434 u102 102),Z7685,Z758⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5101 u87 87),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2732 113),Z5958,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3739,Z6974,Z244⟩,⟨(R u86 Z1112 86),(R Z4614 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2134 u106 106),(R (R Z5443 u87 87) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z6131,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3931 u96 96),Z7133,(R Z507 u106 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4801 u72 72) u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2352,Z5616,Z2352,Z2352⟩,⟨(R u122 Z3215 122),Z6342,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z669,Z4138,Z7349,Z669⟩,⟨Z1629,Z4920,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z5756 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z6607,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z6839,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,Z7727,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5143 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2777 u22 22),Z5998,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z302 15),Z3769,Z7007,(R u15 Z302 15)⟩,⟨Z1254,Z4680,Z1254,Z1254⟩,⟨(R u108 Z2219 108),(R (R Z5462 u87 87) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3071,(R Z6182 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R Z4004 u72 72),(R Z7185 u82 82),(R u79 Z555 79)⟩,⟨Z1454,(R Z4836 u72 72),Z1454,Z1454⟩,⟨Z2368,(R Z5655 u96 96),Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z6450,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,Z4168,Z7430,Z696⟩,⟨(R u42 Z1729 42),Z4987,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2551 49),Z5784,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,Z6695,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z6740,(R u1 Z7 1)⟩,⟨Z721,(R Z4332 u87 87),Z7594,Z721⟩,⟨Z1799,Z5019,Z1799,Z1799⟩,⟨(R u113 Z2634 113),(R (R Z5814 u102 102) u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3671,(R Z6884 u82 82),(R Z162 u20 20)⟩,⟨(R u84 Z951 84),(R Z4534 u96 96),Z7774,(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),Z5166,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6055,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7064,(R u1 Z415 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4728 u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5500 u87 87) u120 120),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6227 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4052,(R Z7236 u82 82),(R u108 Z601 108)⟩,⟨Z1503,(R (R Z4870 u72 72) u102 102),Z1503,Z1503⟩,⟨Z2454,(R Z5711 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z6522,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6773,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R (R Z4360 u87 87) u120 120),Z7650,(R u79 Z743 79)⟩,⟨(R u104 Z1845 104),Z5056,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2688 84),(R Z5872 u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3710,(R Z6909 u82 82),(R u1 Z212 1)⟩,⟨Z1043,Z4576,Z7849,Z1043⟩,⟨Z2083,(R Z5191 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6102 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u42 Z463 42),Z3879,Z7114,(R u42 Z463 42)⟩,⟨Z1382,(R (R Z4753 u72 72) u87 87),Z1382,Z1382⟩,⟨Z2339,(R (R Z5599 u96 96) u102 102),Z2339,Z2339⟩,⟨Z3192,Z6287,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z633 15),Z4092,(R Z7268 u82 82),(R u15 Z633 15)⟩,⟨(R u90 Z1545 90),(R (R Z4898 u72 72) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),(R Z5739 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3335,Z6563,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,Z6821,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4448,Z7693,(R u15 Z762 15)⟩,⟨Z1873,(R Z5118 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z5966,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3747,Z6982,Z258⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4628,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2145 42),(R Z5448 u87 87),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3036 63),Z6139,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3943,Z7142,(R u15 Z518 15)⟩,⟨(R u90 Z1423 90),(R (R Z4807 u72 72) u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2356,(R Z5623 u102 102),Z2356,Z2356⟩,⟨(R u122 Z3222 122),Z6406,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z679,(R Z4146 u96 96),Z7359,Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4956 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z5760 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z6619,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z6845,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4498,Z7735,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,(R Z5147 u96 96),Z1929,Z1929⟩,⟨(R u86 Z2797 86),Z6014,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3793,Z7023,(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),Z4690,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R Z5468 u87 87),Z2230,Z2230⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6191 u82 82),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z565,(R (R Z4014 u72 72) u102 102),(R Z7191 u82 82),Z565⟩,⟨Z1464,(R (R Z4840 u72 72) u102 102),Z1464,Z1464⟩,⟨Z2384,(R Z5662 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6458,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4176,Z7444,Z704⟩,⟨(R Z1761 u102 102),Z4992,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5788,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3452,Z6713,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z6746,(R u1 Z12 1)⟩,⟨(R u15 Z727 15),(R (R Z4336 u87 87) u102 102),Z7630,(R u15 Z727 15)⟩,⟨Z1812,(R Z5024 u102 102),Z1812,Z1812⟩,⟨Z2647,Z5824,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z175 84),Z3677,Z6891,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4542 u96 96) u120 120),Z7791,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2007 104),Z5171,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6066,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7071,(R u65 Z434 65)⟩,⟨Z1345,(R Z4738 u72 72),Z1345,Z1345⟩,⟨Z2313,(R Z5504 u87 87),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z6250,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4072,(R Z7244 u82 82),(R u108 Z607 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z4874 u72 72) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2478 u40 40),(R Z5715 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z6534,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,Z6784,(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R Z4364 u87 87),Z7658,(R u79 Z748 79)⟩,⟨(R u104 Z1851 104),(R Z5092 u87 87),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,(R Z5887 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3718,Z6921,(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),Z4588,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2089 42),(R Z5433 u87 87),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u122 Z3002 122),Z6110,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z480 u26 26),Z3883,Z7119,(R Z480 u26 26)⟩,⟨Z1392,(R Z4758 u72 72),Z1392,Z1392⟩,⟨Z2343,(R (R Z5605 u96 96) u120 120),Z2343,Z2343⟩,⟨(R Z3200 u58 58),Z6310,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4106,(R Z7287 u82 82),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4908,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2521 49),(R Z5746 u96 96),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3353,Z6578,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z6827,(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R Z4460 u120 120),Z7701,(R u15 Z766 15)⟩,⟨Z1893,Z5128,Z1893,Z1893⟩,⟨Z2753,Z5982,Z2753,Z2753⟩⟩,⟨⟨(R Z270 u22 22),Z3759,Z6993,(R Z270 u22 22)⟩,⟨(R Z1150 u24 24),(R Z4638 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5453 u87 87),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u127 Z3050 127),Z6155,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3976 u72 72),Z7150,(R u15 Z530 15)⟩,⟨Z1430,(R (R Z4811 u72 72) u87 87),Z1430,Z1430⟩,⟨(R u42 Z2360 42),Z5643,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3234 63),Z6418,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4152,Z7366,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4962 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z5774,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,Z6659,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,Z6852,(R u65 Z127 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4506,Z7742,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1933,Z5152,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6022,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R Z7041 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R Z4700 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2275 108),(R (R Z5475 u87 87) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u122 Z3099 122),(R Z6198 u82 82),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z577,(R Z4026 u72 72),(R Z7216 u82 82),Z577⟩,⟨Z1470,(R Z4848 u72 72),Z1470,Z1470⟩,⟨(R Z2397 u106 106),Z5670,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),Z6482,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4184,Z7451,Z708⟩,⟨Z1770,Z5001,Z1770,Z1770⟩,⟨(R u49 Z2595 49),(R Z5795 u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z6720,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z6754 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R Z4348 u87 87),Z7639,(R u15 Z732 15)⟩,⟨Z1817,(R Z5028 u102 102),Z1817,Z1817⟩,⟨Z2664,Z5853,Z2664,Z2664⟩⟩,⟨⟨(R u84 Z187 84),Z3686,Z6898,(R u84 Z187 84)⟩,⟨(R u84 Z1006 84),(R Z4552 u96 96),Z7805,(R u84 Z1006 84)⟩,⟨Z2029,Z5182,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6078,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7097,(R u65 Z446 65)⟩,⟨Z1355,(R (R Z4742 u72 72) u102 102),Z1355,Z1355⟩,⟨Z2319,(R Z5508 u87 87),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6262,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4078 u96 96),(R Z7249 u82 82),Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4882 u72 72),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u108 Z2493 108),(R (R Z5720 u96 96) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3318,Z6546,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,Z6808,(R u1 Z38 1)⟩,⟨(R u79 Z752 79),Z4424,Z7674,(R u79 Z752 79)⟩,⟨(R u104 Z1856 104),(R Z5097 u87 87),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z5943,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z6961,(R u65 Z233 65)⟩,⟨(R Z1075 u87 87),(R Z4606 u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2122,(R Z5439 u87 87),Z2122,Z2122⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6126,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z496,(R Z3894 u72 72),Z7125,Z496⟩,⟨Z1401,(R (R Z4765 u72 72) u120 120),Z1401,Z1401⟩,⟨Z2348,Z5611,Z2348,Z2348⟩,⟨(R u122 Z3208 122),Z6326,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4114,Z7321,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4912 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z5750 u96 96) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3370,Z6590,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z6833,(R u1 Z89 1)⟩,⟨(R u79 Z788 79),Z4474,Z7709,(R u79 Z788 79)⟩,⟨Z1911,Z5136,Z1911,Z1911⟩,⟨Z2765,Z5990,Z2765,Z2765⟩⟩,⟨⟨(R u86 Z281 86),Z3763,Z7001,(R u86 Z281 86)⟩,⟨Z1155,Z4648,Z1155,Z1155⟩,⟨(R Z2212 u44 44),(R (R Z5458 u87 87) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z6163,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3992 u72 72) u87 87),Z7170,(R u79 Z544 79)⟩,⟨(R u84 Z1440 84),(R Z4828 u72 72),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2364,(R Z5650 u120 120),Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6438,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,(R Z4156 u102 102),Z7385,Z692⟩,⟨Z1712,Z4979,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z5779,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z6667,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3653,Z6860,Z139⟩,⟨Z917,(R (R Z4517 u96 96) u102 102),Z7755,Z917⟩,⟨Z1943,Z5156,Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z6034 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3817,(R Z7047 u82 82),(R Z375 u40 40)⟩,⟨(R u90 Z1317 90),(R Z4710 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2285 108),(R (R Z5480 u87 87) u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u122 (R u108 Z3109 108) 122),(R Z6210 u82 82),(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4034 u72 72),(R Z7225 u82 82),(R Z587 u44 44)⟩,⟨Z1491,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z6495,Z3264,Z3264⟩⟩,⟨⟨Z713,(R Z4320 u87 87),Z7568,Z713⟩,⟨Z1786,(R (R Z5009 u96 96) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2609 49),(R Z5805 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z6727,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z6737,(R u1 Z4 1)⟩,⟨Z718,(R (R Z4327 u87 87) u96 96),Z7588,Z718⟩,⟨Z1796,Z5016,Z1796,Z1796⟩,⟨(R u113 Z2624 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z154,Z3665,Z6878,Z154⟩,⟨(R Z939 u20 20),(R Z4524 u96 96),Z7766,(R Z939 u20 20)⟩,⟨(R Z1948 u40 40),(R (R Z5162 u102 102) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2880 u40 40),Z6050,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z406,Z3829,Z7058,Z406⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z4722 u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5497 u87 87),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R u63 Z3125 63),(R Z6223 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z593,(R Z4044 u72 72),(R Z7232 u82 82),Z593⟩,⟨Z1497,(R (R Z4865 u72 72) u120 120),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5706 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z6510,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,(R Z6762 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z739 15),(R Z4355 u87 87),Z7646,(R u15 Z739 15)⟩,⟨Z1834,Z5053,Z1834,Z1834⟩,⟨(R Z2673 u20 20),Z5864,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3704,(R Z6906 u82 82),(R u1 Z200 1)⟩,⟨Z1023,Z4568,Z7837,Z1023⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5187 u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u113 Z2953 113),Z6091,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3876,Z7109,Z455⟩,⟨Z1366,(R (R Z4748 u72 72) u120 120),Z1366,Z1366⟩,⟨Z2329,Z5596,Z2329,Z2329⟩,⟨Z3175,Z6282,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R Z4086 u102 102),(R Z7261 u82 82),(R u15 Z630 15)⟩,⟨Z1536,(R Z4894 u72 72),Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z5728 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z6559,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z6816,(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z4436 u102 102),Z7688,(R u15 Z759 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5115,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2733 113),Z5959,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3741,Z6978,Z247⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4616 u102 102),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2135,(R Z5444 u87 87),Z2135,Z2135⟩,⟨(R u63 Z3030 63),Z6134,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z512,Z3934,Z7134,Z512⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u42 Z2353 42),(R Z5619 u102 102),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u122 Z3216 122),Z6343,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z671,Z4140,Z7351,Z671⟩,⟨(R Z1630 u24 24),(R Z4953 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z5757 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z6614,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,Z6840,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,Z7728,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5144 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u22 22),Z5999,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3771,Z7012,(R u15 Z305 15)⟩,⟨(R Z1256 u26 26),(R Z4682 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2223 108),(R (R Z5463 u87 87) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3080,(R Z6183 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4006 u72 72) u96 96),(R Z7186 u82 82),(R u79 Z556 79)⟩,⟨Z1455,(R Z4837 u72 72),Z1455,Z1455⟩,⟨Z2372,(R Z5659 u96 96),Z2372,Z2372⟩,⟨(R u127 Z3249 127),Z6453,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4170,Z7434,Z697⟩,⟨Z1735,(R Z4988 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2568 113),Z5785,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3445,Z6701,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z6742,(R u1 Z8 1)⟩,⟨Z722,(R (R Z4333 u87 87) u102 102),Z7595,Z722⟩,⟨Z1808,Z5020,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z5815 u102 102) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3672,Z6885,(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R Z4536 u96 96),Z7783,(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),Z5167,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6058,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3854,Z7065,(R u1 Z423 1)⟩,⟨Z1341,Z4730,Z1341,Z1341⟩,⟨Z2295,(R Z5501 u87 87),Z2295,Z2295⟩,⟨(R u63 Z3137 63),Z6234,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z602,(R Z4062 u87 87),(R Z7238 u82 82),Z602⟩,⟨Z1504,(R (R Z4871 u72 72) u102 102),Z1504,Z1504⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5712 u96 96),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),Z6523,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z6777,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4361 u87 87),Z7654,(R u79 Z744 79)⟩,⟨(R u108 Z1846 108),(R Z5089 u87 87),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2689 84),Z5875,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3712,(R Z6913 u82 82),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R Z4578 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2084 42),Z5192,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 Z2992 122),(R Z6103 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u42 Z466 42),Z3880,Z7115,(R u42 Z466 42)⟩,⟨Z1388,(R Z4755 u72 72),Z1388,Z1388⟩,⟨Z2340,(R Z5602 u96 96),Z2340,Z2340⟩,⟨Z3197,Z6298,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4098,(R Z7269 u82 82),(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),(R Z4899 u72 72),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),(R Z5742 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,Z6570,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,Z6823,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4452,Z7694,(R u15 Z763 15)⟩,⟨Z1875,(R Z5124 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2744 113),Z5967,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z260,Z3749,Z6986,Z260⟩,⟨Z1141,Z4632,Z1141,Z1141⟩,⟨(R u42 Z2154 42),(R Z5450 u87 87),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3037 63),Z6146,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3963 u120 120),Z7143,(R u15 Z519 15)⟩,⟨(R u90 Z1424 90),(R (R Z4808 u72 72) u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2357,(R Z5624 u102 102),Z2357,Z2357⟩,⟨Z3227,Z6410,Z3227,Z3227⟩⟩,⟨⟨Z681,(R Z4147 u96 96),Z7360,Z681⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4957 u87 87) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z5762,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z6622,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z6846,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,Z7737,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R Z5148 u102 102),Z1930,Z1930⟩,⟨(R (R Z2800 u102 102) u120 120),Z6015,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z3794,Z7031,(R u15 Z317 15)⟩,⟨Z1261,Z4692,Z1261,Z1261⟩,⟨Z2241,(R (R Z5470 u87 87) u120 120),Z2241,Z2241⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6194 u82 82),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z567,(R (R Z4016 u72 72) u102 102),(R Z7192 u82 82),Z567⟩,⟨Z1465,(R Z4844 u72 72),Z1465,Z1465⟩,⟨Z2390,(R Z5663 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6462,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,(R Z4178 u120 120),Z7445,Z705⟩,⟨(R Z1762 u106 106),(R Z4993 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),(R Z5790 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z6714 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z6748 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R Z4338 u87 87),Z7633,(R u15 Z728 15)⟩,⟨Z1813,(R Z5025 u102 102),Z1813,Z1813⟩,⟨Z2652,(R Z5829 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u84 Z177 84),Z3680,Z6892,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4544 u96 96) u120 120),Z7792,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2009 104),Z5178,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),Z6067,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,Z7072,(R u65 Z437 65)⟩,⟨Z1349,(R Z4739 u72 72),Z1349,Z1349⟩,⟨Z2314,(R Z5505 u87 87),Z2314,Z2314⟩,⟨(R u127 Z3152 127),Z6254,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4074,(R Z7245 u82 82),(R u108 Z609 108)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z4875 u72 72) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5716 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),Z6535,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z6790,Z35⟩,⟨(R u79 Z749 79),(R Z4366 u87 87),Z7663,(R u79 Z749 79)⟩,⟨(R u108 Z1852 108),(R (R Z5093 u87 87) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2706 49),Z5891,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z6928,(R u65 Z226 65)⟩,⟨(R u86 Z1057 86),(R Z4592 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2099,(R (R Z5434 u87 87) u102 102),Z2099,Z2099⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6118,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z486,Z3884,Z7120,Z486⟩,⟨Z1393,(R (R Z4759 u72 72) u102 102),Z1393,Z1393⟩,⟨Z2344,(R Z5606 u96 96),Z2344,Z2344⟩,⟨Z3201,Z6311,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4108,(R Z7288 u82 82),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4909,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2522 49),(R (R Z5747 u96 96) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3355,Z6579,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z6829,(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4466,Z7702,(R u15 Z767 15)⟩,⟨Z1894,(R Z5129 u102 102),Z1894,Z1894⟩,⟨Z2755,Z5986,Z2755,Z2755⟩⟩,⟨⟨(R Z271 u22 22),Z3760,Z6997,(R Z271 u22 22)⟩,⟨(R Z1151 u24 24),(R Z4640 u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R Z5454 u87 87) u96 96),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u127 Z3051 127),Z6158,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3978 u72 72),Z7159,(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z4812 u72 72) u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u42 Z2361 42),(R Z5647 u120 120),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3235 63),Z6426,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,(R Z4153 u102 102),Z7368,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4963 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z5775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z6662,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z6854,(R u65 Z128 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4510,Z7744,(R (R Z887 u20 20) u22 22)⟩,⟨Z1934,Z5153,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z6023,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3809,(R Z7042 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1267 90),Z4704,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2276 108),(R (R Z5477 u87 87) u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u122 (R u108 Z3100 108) 122),(R Z6199 u82 82),(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨Z579,(R Z4028 u72 72),(R Z7217 u82 82),Z579⟩,⟨Z1471,(R (R Z4849 u72 72) u96 96),Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z5671,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),Z6486,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,Z4186,Z7458,Z709⟩,⟨Z1774,(R Z5002 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2596 49),(R Z5802 u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,Z6721,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z6755 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z733 15),(R Z4350 u87 87),Z7640,(R u15 Z733 15)⟩,⟨Z1818,Z5035,Z1818,Z1818⟩,⟨(R Z2669 u20 20),(R Z5857 u120 120),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z189 u72 72),Z3688,Z6899,(R Z189 u72 72)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4553 u102 102),Z7806,(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2061 104),Z5183,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6079,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7104,(R u65 Z447 65)⟩,⟨Z1356,(R Z4743 u72 72),Z1356,Z1356⟩,⟨Z2321,(R Z5587 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3163 127),Z6270,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4079 u96 96),(R Z7251 u82 82),(R u15 Z619 15)⟩,⟨(R u90 Z1532 90),(R Z4889 u72 72),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2494 104),(R (R Z5721 u96 96) u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3319,Z6547,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6809,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R Z4426 u96 96),Z7675,(R u79 Z753 79)⟩,⟨(R u104 Z1857 104),(R Z5098 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2724,Z5947,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z6971,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4608 u102 102),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5440 u87 87) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6127,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z497 90),(R Z3895 u72 72),Z7126,(R u90 Z497 90)⟩,⟨Z1404,(R Z4766 u72 72),Z1404,Z1404⟩,⟨(R u42 Z2349 42),Z5613,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u122 Z3209 122),Z6334,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4118,Z7332,(R u79 Z658 79)⟩,⟨Z1619,Z4913,Z1619,Z1619⟩,⟨(R u113 Z2527 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z6591,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z6835,(R u1 Z90 1)⟩,⟨(R u79 Z791 79),Z4476,Z7710,(R u79 Z791 79)⟩,⟨Z1912,(R Z5138 u96 96),Z1912,Z1912⟩,⟨Z2767,Z5991,Z2767,Z2767⟩⟩,⟨⟨(R u86 Z290 86),Z3764,Z7003,(R u86 Z290 86)⟩,⟨Z1235,Z4674,Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R (R Z5459 u87 87) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6170 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3998 u72 72),(R Z7177 u82 82),(R u79 Z545 79)⟩,⟨Z1447,(R (R Z4829 u72 72) u102 102),Z1447,Z1447⟩,⟨(R u42 Z2365 42),Z5652,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3241 63),Z6439,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,Z4158,Z7395,Z693⟩,⟨(R u42 Z1723 42),(R Z4980 u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2545 49),(R Z5780 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,Z6690,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z6861,Z141⟩,⟨Z934,(R (R Z4518 u96 96) u102 102),Z7756,Z934⟩,⟨Z1944,(R Z5157 u102 102),Z1944,Z1944⟩,⟨(R u127 Z2849 127),(R Z6035 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3823,(R Z7049 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z4712 u120 120),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u108 Z2286 108),(R Z5486 u87 87),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u122 (R u108 Z3111 108) 122),(R Z6211 u82 82),(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4036 u72 72),(R Z7227 u82 82),(R Z588 u44 44)⟩,⟨Z1492,(R (R Z4857 u72 72) u96 96),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5677 u102 102) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z6498,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R Z4322 u87 87),Z7578,Z714⟩,⟨Z1787,(R Z5010 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R Z5806 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6728,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z6738,(R u1 Z5 1)⟩,⟨Z719,(R (R Z4328 u87 87) u96 96),Z7589,Z719⟩,⟨Z1797,Z5017,Z1797,Z1797⟩,⟨(R u113 Z2632 113),(R Z5812 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z156,Z3668,Z6879,Z156⟩,⟨(R Z940 u20 20),(R Z4530 u96 96),Z7770,(R Z940 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5163 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2881 u24 24),Z6051,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z7059,(R u1 Z408 1)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z4724 u120 120),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5498 u87 87),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3126 63),(R Z6225 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4046 u72 72),(R Z7234 u82 82),(R u108 Z595 108)⟩,⟨Z1499,(R Z4866 u72 72),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5707,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z6518,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z6767,(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R Z4356 u87 87),Z7648,(R u15 Z741 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5054 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2682 84),Z5865,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R Z6907 u82 82),(R u1 Z201 1)⟩,⟨Z1037,Z4572,Z7838,Z1037⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5189,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u113 Z2955 113),Z6094,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z3877,Z7110,Z459⟩,⟨Z1367,(R Z4749 u72 72),Z1367,Z1367⟩,⟨Z2330,Z5597,Z2330,Z2330⟩,⟨Z3177,Z6283,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),(R Z4087 u102 102),(R Z7262 u82 82),(R u15 Z631 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z4895 u72 72) u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2510 49),(R (R Z5729 u96 96) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,Z6561,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z6819,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z4438,Z7689,(R u15 Z760 15)⟩,⟨(R u108 Z1864 108),(R Z5116 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2738 113),(R Z5962 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3742,Z6979,Z249⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4618 u102 102),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2141 42),(R (R Z5445 u87 87) u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3031 63),Z6135,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z3938 u102 102),Z7135,(R u15 Z513 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4803 u72 72) u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u42 Z2354 42),(R Z5621 u102 102),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u122 Z3220 122),Z6402,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z676,Z4142,Z7353,Z676⟩,⟨(R Z1631 u24 24),(R Z4954 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,Z6615,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z6842,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4492,Z7730,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z5145 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2779 u22 22),Z6006,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7013,(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),(R Z4684 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2224 108),(R (R Z5464 u87 87) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3089,(R Z6186 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4008 u72 72) u96 96),(R Z7189 u82 82),(R u79 Z557 79)⟩,⟨Z1456,(R (R Z4838 u72 72) u96 96),Z1456,Z1456⟩,⟨Z2377,(R (R Z5660 u96 96) u120 120),Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6454,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,Z4172,Z7441,Z702⟩,⟨(R (R Z1759 u102 102) u106 106),Z4990,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z5786 u120 120),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3446,Z6702,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z6744,(R u1 Z9 1)⟩,⟨Z723,(R (R Z4334 u87 87) u102 102),Z7602,Z723⟩,⟨Z1809,(R Z5021 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z5816 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3674,Z6889,(R Z165 u20 20)⟩,⟨(R u84 Z953 84),(R Z4538 u96 96),Z7784,(R u84 Z953 84)⟩,⟨(R u104 Z2004 104),Z5168,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6062,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z7066,(R u1 Z424 1)⟩,⟨Z1343,(R Z4733 u72 72),Z1343,Z1343⟩,⟨Z2303,(R Z5502 u87 87),Z2303,Z2303⟩,⟨(R u63 Z3139 63),Z6242,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4064 u87 87),(R Z7239 u82 82),(R u108 Z604 108)⟩,⟨Z1510,(R (R Z4872 u72 72) u102 102),Z1510,Z1510⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5713 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),Z6526,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z6782,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R Z4362 u87 87),Z7656,(R u79 Z745 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5090 u87 87),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u84 Z2693 84),Z5879,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z218,Z3713,(R Z6914 u82 82),Z218⟩,⟨(R Z1045 u22 22),(R Z4580 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2086 42),(R Z5431 u87 87),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6106,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u42 Z472 42),Z3881,Z7116,(R u42 Z472 42)⟩,⟨Z1389,(R Z4756 u72 72),Z1389,Z1389⟩,⟨Z2341,(R Z5603 u96 96),Z2341,Z2341⟩,⟨(R Z3198 u58 58),Z6302,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z643,Z4100,(R Z7270 u82 82),Z643⟩,⟨Z1553,(R Z4900 u72 72),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R Z5743 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z6571,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,Z6825,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z4456,Z7695,(R u15 Z764 15)⟩,⟨Z1887,Z5125,Z1887,Z1887⟩,⟨(R u113 Z2745 113),Z5970,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z262,Z3756,Z6989,Z262⟩,⟨Z1142,Z4633,Z1142,Z1142⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R Z5451 u87 87) u120 120),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R u127 Z3045 127),Z6147,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3971,Z7148,(R u15 Z524 15)⟩,⟨(R u84 Z1428 84),(R (R Z4809 u72 72) u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2358,Z5628,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6411,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R Z4148 u96 96),Z7362,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4960 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z5763,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z6623,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z6848,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4502 u120 120),Z7738,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z5149,Z1931,Z1931⟩,⟨Z2806,Z6018,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3795,Z7032,(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),Z4696,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2273 108),(R Z5471 u87 87),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3096 u44 44),(R Z6195 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z573,(R Z4018 u72 72),(R Z7194 u82 82),Z573⟩,⟨Z1466,(R (R Z4846 u72 72) u120 120),Z1466,Z1466⟩,⟨(R (R Z2395 u102 102) u106 106),Z5668,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z6470,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R Z4180 u120 120),Z7449,Z706⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z4999 u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z5791 u102 102),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3456,Z6715,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z6752 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z730 15),(R Z4340 u87 87),Z7634,(R u15 Z730 15)⟩,⟨Z1814,(R (R Z5026 u102 102) u120 120),Z1814,Z1814⟩,⟨Z2653,Z5831,Z2653,Z2653⟩⟩,⟨⟨(R u84 Z181 84),Z3682,Z6893,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4546 u96 96),Z7794,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2010 104),Z5179,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),Z6070,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7079,(R u65 Z440 65)⟩,⟨Z1350,(R (R Z4740 u72 72) u96 96),Z1350,Z1350⟩,⟨Z2316,(R (R Z5506 u87 87) u120 120),Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6255,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4076,(R Z7246 u82 82),(R u108 Z610 108)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4877 u72 72),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z5717 u96 96) u102 102),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6538,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6791,(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R Z4368 u87 87),Z7664,(R u79 Z750 79)⟩,⟨(R u108 Z1853 108),(R Z5094 u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2707 49),Z5915,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,Z6929,(R u65 Z227 65)⟩,⟨(R u86 Z1058 86),(R Z4600 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,(R Z5437 u87 87),Z2109,Z2109⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6119,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u90 Z488 90),Z3885,Z7122,(R u90 Z488 90)⟩,⟨Z1394,(R Z4763 u72 72),Z1394,Z1394⟩,⟨Z2345,(R Z5607 u96 96),Z2345,Z2345⟩,⟨(R Z3202 u58 58),Z6314,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4110 u120 120),(R Z7290 u82 82),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4910 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z5748 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z6586,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3615,Z6830,(R Z87 u82 82)⟩,⟨(R u15 Z768 15),(R Z4470 u96 96),Z7703,(R u15 Z768 15)⟩,⟨Z1896,Z5134,Z1896,Z1896⟩,⟨Z2756,Z5987,Z2756,Z2756⟩⟩,⟨⟨(R Z272 u22 22),Z3761,Z6998,(R Z272 u22 22)⟩,⟨(R Z1153 u24 24),Z4644,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R (R Z5455 u87 87) u96 96) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3980 u72 72),Z7160,(R u79 Z539 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z4826 u72 72),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2362,Z5648,Z2362,Z2362⟩,⟨(R u63 Z3237 63),Z6434,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4154 u102 102),Z7373,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4964 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z5776 u120 120),Z2541,Z2541⟩,⟨Z3418,Z6663,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z6857,(R u65 Z129 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4514 u96 96),Z7745,(R (R Z888 u20 20) u26 26)⟩,⟨Z1941,(R Z5154 u120 120),Z1941,Z1941⟩,⟨(R u63 Z2820 63),Z6030,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3810,(R Z7043 u82 82),Z354⟩,⟨(R u90 Z1268 90),Z4706,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2277 108),(R (R (R Z5478 u87 87) u102 102) u120 120),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3107 108),(R Z6202 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z582,(R Z4030 u72 72),(R Z7219 u82 82),Z582⟩,⟨Z1479,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1479,Z1479⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5674 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z6493,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4188,Z7465,Z710⟩,⟨Z1782,(R (R Z5003 u96 96) u102 102),Z1782,Z1782⟩,⟨(R u49 Z2597 49),(R Z5803 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z6722,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R Z6758 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),(R Z4352 u87 87),Z7641,(R u15 Z734 15)⟩,⟨Z1821,Z5047,Z1821,Z1821⟩,⟨(R Z2670 u20 20),Z5859,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z194,Z3697,(R Z6901 u82 82),Z194⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4554 u102 102),Z7812,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5184 u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6086,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7105,(R u65 Z449 65)⟩,⟨Z1357,(R Z4745 u72 72),Z1357,Z1357⟩,⟨Z2326,Z5588,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6271,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4080 u96 96),(R Z7253 u82 82),(R u15 Z620 15)⟩,⟨(R u90 Z1533 90),(R Z4890 u72 72),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2495 104),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3320,Z6554,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,Z6812,(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R Z4428 u96 96),Z7682,(R u79 Z754 79)⟩,⟨(R u108 Z1858 108),(R (R Z5099 u87 87) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2727 113),Z5954,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,Z6972,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4610 u102 102) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5441 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),Z6129,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z499 90),Z3902,Z7128,(R u90 Z499 90)⟩,⟨Z1413,(R Z4767 u72 72),Z1413,Z1413⟩,⟨Z2350,(R Z5614 u120 120),Z2350,Z2350⟩,⟨(R u122 Z3210 122),Z6338,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4130 u87 87),Z7333,(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z4918 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z5752 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z6594,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z6836,(R u1 Z91 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4478 u102 102),Z7719,(R (R Z810 u72 72) u96 96)⟩,⟨Z1913,(R (R Z5139 u96 96) u102 102),Z1913,Z1913⟩,⟨(R Z2775 u22 22),Z5994,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3765,Z7005,(R (R Z295 u72 72) u102 102)⟩,⟨Z1247,Z4676,Z1247,Z1247⟩,⟨(R u108 Z2217 108),(R (R Z5460 u87 87) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),(R Z6171 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4000 u72 72),(R Z7178 u82 82),(R u79 Z550 79)⟩,⟨Z1452,(R Z4834 u72 72),Z1452,Z1452⟩,⟨(R u42 Z2366 42),(R Z5653 u96 96),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3242 63),Z6442,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,Z4160,Z7412,Z694⟩,⟨(R u42 Z1726 42),Z4981,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2547 49),Z5782,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,Z6691,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3656,Z6870,Z146⟩,⟨Z935,(R (R Z4519 u96 96) u102 102),Z7757,Z935⟩,⟨(R Z1945 u40 40),(R Z5159 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6038,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3826,(R Z7050 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1320 90),Z4716,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2287 108),(R Z5494 u87 87),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u122 (R u108 Z3113 108) 122),(R Z6218 u82 82),(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4038 u72 72) u120 120),(R Z7228 u82 82),(R Z589 u44 44)⟩,⟨Z1494,(R (R Z4858 u72 72) u96 96),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5678 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z6499,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,(R Z4324 u87 87),Z7584,Z715⟩,⟨Z1788,(R Z5011 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2621 113),(R Z5807 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z6729,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z6739,(R u1 Z6 1)⟩,⟨Z720,(R Z4330 u87 87),Z7593,Z720⟩,⟨Z1798,(R Z5018 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2633 113),(R Z5813 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z159,Z3670,Z6881,Z159⟩,⟨(R Z941 u20 20),(R Z4532 u96 96),Z7773,(R Z941 u20 20)⟩,⟨Z1977,(R Z5164 u102 102),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6054,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,Z7060,(R u1 Z414 1)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z4726 u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5499 u87 87),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6226 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u72 72),(R Z7235 u82 82),(R u108 Z600 108)⟩,⟨Z1500,(R Z4867 u72 72),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5708 u96 96) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z6519,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6769,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R (R Z4358 u87 87) u120 120),Z7649,(R u79 Z742 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5055 u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u84 Z2683 84),(R Z5869 u120 120),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3708,(R Z6908 u82 82),(R u1 Z211 1)⟩,⟨Z1038,Z4574,Z7840,Z1038⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5190 u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u113 Z2956 113),Z6095,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,Z3878,Z7112,Z460⟩,⟨Z1381,(R Z4750 u72 72),Z1381,Z1381⟩,⟨Z2338,(R Z5598 u96 96),Z2338,Z2338⟩,⟨Z3186,Z6286,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z632 15),(R Z4088 u102 102),(R Z7263 u82 82),(R u15 Z632 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z4897 u72 72),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2511 49),(R Z5731 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z6562,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,Z6820,(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z4440,Z7691,(R u15 Z761 15)⟩,⟨Z1871,Z5117,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z5963 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z251,Z3746,Z6980,Z251⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4620 u102 102),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2143 42),(R Z5446 u87 87),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3035 63),Z6138,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3939 u102 102),Z7141,(R u15 Z517 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u42 Z2355 42),(R (R Z5622 u102 102) u120 120),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u122 Z3221 122),Z6403,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z677,Z4144,Z7358,Z677⟩,⟨Z1659,(R (R Z4955 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R Z5759 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,Z6618,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z6844,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,Z7733,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5146 u96 96),Z1923,Z1923⟩,⟨(R u86 Z2788 86),Z6007,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7014,(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z4688,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2225 108),(R Z5467 u87 87),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6190 u82 82),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z562,(R Z4012 u72 72),(R Z7190 u82 82),Z562⟩,⟨Z1457,(R Z4839 u72 72),Z1457,Z1457⟩,⟨Z2378,(R Z5661 u96 96),Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z6455,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z4174,Z7442,Z703⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z4991 u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2570 113),(R Z5787 u120 120),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z6703,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z6745,(R u1 Z11 1)⟩,⟨(R u15 Z726 15),(R (R Z4335 u87 87) u102 102),Z7608,(R u15 Z726 15)⟩,⟨Z1810,(R Z5023 u102 102),Z1810,Z1810⟩,⟨Z2645,Z5823,Z2645,Z2645⟩⟩,⟨⟨(R Z167 u20 20),Z3675,Z6890,(R Z167 u20 20)⟩,⟨(R Z969 u87 87),(R Z4540 u96 96),Z7785,(R Z969 u87 87)⟩,⟨(R u104 Z2006 104),(R Z5169 u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6063,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7070,(R u1 Z426 1)⟩,⟨Z1344,(R (R Z4736 u72 72) u87 87),Z1344,Z1344⟩,⟨Z2312,(R (R Z5503 u87 87) u120 120),Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6246,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4070,(R Z7242 u82 82),(R u108 Z606 108)⟩,⟨Z1516,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1516,Z1516⟩,⟨(R Z2477 u44 44),(R (R Z5714 u96 96) u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z6527,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z6783,(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R Z4363 u87 87),Z7657,(R u79 Z747 79)⟩,⟨(R u104 Z1850 104),(R (R Z5091 u87 87) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2694 u120 120),Z5883,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R Z6915 u82 82),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),Z4584,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2087 42),(R (R Z5432 u87 87) u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6107,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u42 Z474 42),Z3882,Z7118,(R u42 Z474 42)⟩,⟨Z1390,(R (R Z4757 u72 72) u96 96),Z1390,Z1390⟩,⟨Z2342,(R Z5604 u96 96),Z2342,Z2342⟩,⟨(R Z3199 u58 58),Z6306,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4104,(R Z7279 u82 82),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4906 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2519 49),(R Z5745 u96 96),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3352,Z6577,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,Z6826,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R Z4458 u120 120),Z7699,(R u15 Z765 15)⟩,⟨Z1892,(R Z5127 u96 96),Z1892,Z1892⟩,⟨Z2750,Z5978,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3758,Z6992,(R Z268 u22 22)⟩,⟨Z1145,Z4636,Z1145,Z1145⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z5452 u87 87),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u127 Z3049 127),Z6154,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3974 u72 72),Z7149,(R u15 Z525 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2359 42),(R Z5640 u120 120),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3233 63),Z6414,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z683,Z4150,Z7364,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4961 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z5764,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z6658,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z6850,(R u65 Z126 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4504 u120 120),Z7739,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1932,Z5151,Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z6019,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z7034,(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),(R Z4698 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2274 108),(R Z5472 u87 87),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6196 u82 82),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z576,(R Z4020 u72 72),(R Z7200 u82 82),Z576⟩,⟨Z1467,(R Z4847 u72 72),Z1467,Z1467⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5669 u120 120),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z6478,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,Z4182,Z7450,Z707⟩,⟨Z1765,Z5000,Z1765,Z1765⟩,⟨Z2594,(R Z5792 u102 102),Z2594,Z2594⟩,⟨Z3458,Z6719,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R Z6753 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R Z4346 u87 87),Z7637,(R u15 Z731 15)⟩,⟨Z1815,(R Z5027 u102 102),Z1815,Z1815⟩,⟨Z2658,Z5834,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z183 84),Z3684,Z6895,(R u84 Z183 84)⟩,⟨(R u84 Z1004 84),(R Z4550 u96 96),Z7804,(R u84 Z1004 84)⟩,⟨(R u104 Z2013 104),(R Z5180 u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2932 49),Z6071,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7096,(R u65 Z441 65)⟩,⟨Z1351,(R Z4741 u72 72),Z1351,Z1351⟩,⟨Z2318,(R (R Z5507 u87 87) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6258,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,(R Z4077 u96 96),(R Z7248 u82 82),Z612⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z4880 u72 72) u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u108 Z2492 108),(R (R Z5719 u96 96) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3317,Z6539,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z6807,(R u1 Z37 1)⟩,⟨(R u79 Z751 79),Z4422,Z7665,(R u79 Z751 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5096 u87 87),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2718 49),Z5939,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z6960,(R u65 Z232 65)⟩,⟨(R u86 Z1059 86),(R Z4604 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2121,(R Z5438 u87 87),Z2121,Z2121⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6122,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u90 Z491 90),Z3886,Z7124,(R u90 Z491 90)⟩,⟨Z1400,(R Z4764 u72 72),Z1400,Z1400⟩,⟨Z2347,(R Z5608 u102 102),Z2347,Z2347⟩,⟨(R Z3203 u58 58),Z6318,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4112 u120 120),Z7296,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4911,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5749 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z6587,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z6831,Z88⟩,⟨(R u79 Z785 79),(R Z4472 u96 96),Z7708,(R u79 Z785 79)⟩,⟨Z1897,(R Z5135 u120 120),Z1897,Z1897⟩,⟨Z2764,Z5989,Z2764,Z2764⟩⟩,⟨⟨(R Z273 u22 22),Z3762,Z6999,(R Z273 u22 22)⟩,⟨(R Z1154 u24 24),Z4646,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z5456 u87 87) u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3057 127),Z6162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z3990 u72 72) u87 87),Z7167,(R u79 Z543 79)⟩,⟨(R u90 Z1436 90),(R (R Z4827 u72 72) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2363,Z5649,Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z6435,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4155 u102 102),Z7374,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4965 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z5778,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z6666,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z6859,(R u65 Z130 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4516 u96 96),Z7746,(R (R Z889 u22 22) u26 26)⟩,⟨Z1942,Z5155,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6031,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3813,(R Z7044 u82 82),Z364⟩,⟨Z1287,Z4708,Z1287,Z1287⟩,⟨(R u108 Z2278 108),(R (R Z5479 u87 87) u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u122 Z3108 122),(R Z6203 u82 82),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z586,(R Z4032 u72 72),(R Z7223 u82 82),Z586⟩,⟨Z1490,(R (R Z4855 u72 72) u96 96),Z1490,Z1490⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5675 u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3263 127),Z6494,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,(R Z4318 u87 87),Z7567,Z712⟩,⟨Z1783,(R Z5008 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R (R Z5804 u102 102) u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6723,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z6760 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R Z4353 u87 87),Z7643,(R u15 Z735 15)⟩,⟨Z1822,(R Z5051 u120 120),Z1822,Z1822⟩,⟨(R Z2671 u20 20),(R Z5860 u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3699,(R Z6904 u82 82),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4555 u102 102),Z7813,(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5185,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6087,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7107,(R u65 Z450 65)⟩,⟨Z1361,(R Z4746 u72 72),Z1361,Z1361⟩,⟨Z2327,(R Z5589 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z6278,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4084,(R Z7254 u82 82),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R (R Z4891 u72 72) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z5723 u96 96) u102 102),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3321,Z6555,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z6814,(R u1 Z41 1)⟩,⟨(R u79 Z757 79),Z4432,Z7683,(R u79 Z757 79)⟩,⟨(R u108 Z1859 108),(R Z5100 u87 87),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2731 113),Z5955,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,Z6973,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4612 u102 102) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5442 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z6130,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3915 u87 87),Z7129,(R u90 Z502 90)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4800 u72 72) u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2351,Z5615,Z2351,Z2351⟩,⟨(R u122 Z3214 122),Z6339,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4132 u87 87),Z7343,(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z4919,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z5755 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z6595,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6837,(R u1 Z92 1)⟩,⟨Z811,(R Z4480 u102 102),Z7720,Z811⟩,⟨(R Z1918 u102 102),(R Z5140 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2776 u22 22),Z5995,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z300,Z3767,Z7006,Z300⟩,⟨Z1248,Z4678,Z1248,Z1248⟩,⟨(R u108 Z2218 108),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3068,(R Z6174 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R Z4002 u72 72),(R Z7179 u82 82),(R u79 Z551 79)⟩,⟨Z1453,(R (R Z4835 u72 72) u120 120),Z1453,Z1453⟩,⟨(R u42 Z2367 42),(R (R Z5654 u96 96) u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3244 63),Z6443,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z4166,Z7424,Z695⟩,⟨(R u42 Z1727 42),(R Z4982 u102 102),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2548 49),(R Z5783 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z6694,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z150,Z3661,Z6871,Z150⟩,⟨Z936,(R (R Z4520 u96 96) u102 102),Z7763,Z936⟩,⟨(R Z1946 u40 40),(R Z5160 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2860,Z6042,Z2860,Z2860⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,(R Z7051 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z4718,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u108 Z2288 108),(R Z5495 u87 87),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3116 108),(R Z6219 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4040 u72 72) u120 120),(R Z7229 u82 82),(R Z590 u44 44)⟩,⟨Z1495,(R (R Z4859 u72 72) u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z6502,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z716,(R (R Z4325 u87 87) u96 96),Z7585,Z716⟩,⟨Z1789,(R Z5012 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2622 113),(R Z5809 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z6731 u82 82),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39679 ok39679)
