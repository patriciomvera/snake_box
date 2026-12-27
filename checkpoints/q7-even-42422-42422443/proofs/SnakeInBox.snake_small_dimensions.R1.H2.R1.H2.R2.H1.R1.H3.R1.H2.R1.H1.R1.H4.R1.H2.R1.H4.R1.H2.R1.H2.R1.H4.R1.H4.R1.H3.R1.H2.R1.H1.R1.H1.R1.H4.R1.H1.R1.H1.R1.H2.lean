import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 134153975529546) (lf 57349)) (node (lf 11363716799950764785700) (lf 1116985074618302504) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1099000918584492112) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 981879287706239020) (lf 909834881834975288) (lf 11745222795)) (node (lf 106115557187757) (lf 9150666019036560490540) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 12819152934) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 936825693676175372) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 14631067738) (lf 1098981670956761148) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1116992771199696950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 15838576735) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 16375513124) (lf 8658034801) (lf 8658034801))) (node (node (lf 8633913991695749628042) (lf 10469408796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 14227767372) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 990895278490615868) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 114360618450986) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3252619) (lf 129757136912476) (lf 1597587)) (node (lf 35737953558569) (lf 819749693805723692) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916741) (lf 122604942458892) (lf 14295916741) (lf 14295916741)) (node (lf 112434528969722038816768052) (lf 134153237332056) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269907) (lf 138551552344116) (lf 1044946171204288568) (lf 1269907)) (node (lf 532543) (lf 864791188308672564) (lf 532543) (lf 532543)) (node (lf 138553297895580) (lf 860285396771553322) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1466531) (lf 774711497837576208) (lf 945863679793578052) (lf 1466531)) (node (lf 48933703852101) (lf 9298086856935755857978) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1004413779524010034) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 990895278289027108) (lf 3244301) (lf 3244301))) (node (node (lf 130304812884109) (lf 9298059818845317169180) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 117661569302606) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 1044942878508122180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 103366038880306) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13423149190) (lf 3539327) (lf 8117414167024857743410) (lf 13423149190)) (node (lf 103916399648923) (lf 837764093791649836) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882133) (lf 105015306240036) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 909804095509135372) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 12483584058) (lf 1044956066809086008) (lf 10537361547)) (node (lf 17181450430) (lf 109956263641140) (lf 17181450430) (lf 17181450430)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 936825694213242892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 981894675969933328) (lf 9002947967751213940810) (lf 100617059360903)) (node (lf 50033081294923) (lf 119859653066816) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 122608163455032) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 129749620555812) (lf 3490079) (lf 3490079))) (node (node (lf 131403384938639) (lf 774711499985092648) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 131955757547606) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 14764703800) (lf 3244369) (lf 3244369)))) (node (node (node (lf 24740957921293) (lf 13087506460) (lf 9002947954557074407474) (lf 24740957921293)) (node (lf 33539064504365) (lf 954857684640301100) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003542139083) (lf 122609505796132) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 103363488743436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832345243) (lf 1335372) (lf 8117459208518689669180) (lf 14832345243)) (node (lf 97926681115943859833552900) (lf 14362001460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 13959299135) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 1098969576328445988) (lf 2105535) (lf 2105535))) (node (node (lf 1400875) (lf 92369446043676) (lf 1098993765584666706) (lf 1400875)) (node (lf 8634058124478159274122) (lf 8855401035659521736776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052578913616040) (lf 129755190755384) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326251) (lf 801731996895559718) (lf 3326251) (lf 3326251))) (node (node (lf 133603213598867) (lf 7822239234749645635624) (lf 133603213598867) (lf 133603213598867)) (node (lf 102157552558725185994768402) (lf 127556167467103) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057856721) (lf 1044946177043005514) (lf 132507057856721) (lf 132507057856721)) (node (lf 3178845) (lf 114362363281476) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155655) (lf 3342701) (lf 127557308317776) (lf 155655)) (node (lf 65424633258023) (lf 9150539916047970631720) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 1004411577950584844) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 11678277678) (lf 990899676335603768) (lf 13892968591)) (node (lf 139100906021037) (lf 954858784151732270) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718491165) (lf 1004406082137194534) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 1044912086343680012) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 16107462768) (lf 9003056046445689634876) (lf 1564815)) (node (lf 8486466157489772093634) (lf 136351656640566) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 16376389748) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 945853783786012708) (lf 17249050865) (lf 17249050865))) (node (node (lf 59926403964965) (lf 7822257242551085383708) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468941) (lf 14362001484) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792233005) (lf 891820484734795844) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375425) (lf 134151828045866) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 134156257230956) (lf 4630814725)) (node (lf 66524816023605) (lf 94563100688428) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443482325) (lf 1044912086343999500) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320661) (lf 1062970465587028060) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 107214598144054) (lf 990906273405468728) (lf 14161436819)) (node (lf 1581247) (lf 1080963973643681844) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 882782498684698636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88255274378863047984037892) (lf 94561490010128) (lf 990899676335767620) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1004418177570586674) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 909834881834975268) (lf 3408145) (lf 3408145))) (node (node (lf 1062952877763674252) (lf 1116978477548535836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297806) (lf 136353267253326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 1099000917779185732) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 11946098738) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 1335312) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 102816351084699) (lf 7379562415175108132908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549287205854937160) (lf 105015977410596) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16712130803) (lf 1044912086343516172) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 927847087293972544) (lf 1099005860212703288) (lf 14698111123)) (node (lf 614467) (lf 116553870311476) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 12819333180) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 945832893468000268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 622608) (lf 1062960569982320714) (lf 8486285992611741450374)) (node (lf 99740291233317385855918146) (lf 954873077803089992) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789388457) (lf 122608834625592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 1099005860212703268) (lf 3227941) (lf 3227941))) (node (node (lf 1071961176664227982) (lf 9150359772062875484200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595529) (lf 136354072559706) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 1062958370959122502) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 107764756545596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 81000834017446539126980612) (lf 864783498371137576) (lf 8560280139982768406578) (lf 81000834017446539126980612)) (node (lf 68723570860077) (lf 1116987273641558060) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003407855771) (lf 6376063012) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 115458116829196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345229) (lf 13825761358) (lf 7748542341442337062972) (lf 14832345229)) (node (lf 125357748953282) (lf 16912449588) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 11945787428) (lf 2056383) (lf 2056383))) (node (node (lf 90068884532266470469812234) (lf 6862963500321660567580) (lf 1098999263142838360) (lf 90068884532266470469812234)) (node (lf 44535388921869) (lf 131954818023496) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 882808887433527356) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 990883183661088806) (lf 3506479) (lf 3506479))) (node (node (lf 1089973376418857106) (lf 102265856147496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410953392339) (lf 122604942032908) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 1099000918181838922) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3342685) (lf 127556503011396) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 120960372670546) (lf 1138823)) (node (lf 135801968418983) (lf 131952670539816) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076869) (lf 936853735249412108) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1225023080250851340) (lf 107214866432052) (lf 909835981346619448) (lf 1225023080250851340)) (node (lf 139101174472861) (lf 109962840309806) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733455517) (lf 1004418176765280294) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250203) (lf 7305757406889440149516) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 16912769148) (lf 7674755369545411149892) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 7822284280641524072506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 846774592856358962) (lf 15638257863) (lf 15638257863)) (node (lf 17248952513) (lf 114354578456612) (lf 17248952513) (lf 17248952513))) (node (node (lf 33538124849165) (lf 864776895462899740) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 1117012562409111628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623227781164) (lf 936856481008582724) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506497) (lf 945849385739550762) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3391869) (lf 909824986230226994) (lf 1368199)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 1098983321835044876) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 1099005865245966440) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1745053) (lf 13087719478) (lf 115454627168312) (lf 1745053)) (node (lf 1581121) (lf 954865381221548084) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 936842187357421610) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 7453376395475658784780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30239724216359) (lf 11677319184) (lf 9003002007648207601732) (lf 30239724216359)) (node (lf 14027399367) (lf 12885524544) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487820840) (lf 1004423675128807474) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 1098987168514752548) (lf 3522833) (lf 3522833))) (node (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 119860995244116) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 936857586962661446) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 134152364916786) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624254603) (lf 774708756574732316) (lf 7674755359649806499890) (lf 13624254603)) (node (lf 9224227824150620029082) (lf 9150449846254446313516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 122608700391460) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 8560036924712169029644) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 1116998271643877440) (lf 7748515319844572790844) (lf 8043618171440365453450)) (node (lf 1663171) (lf 954876376337989684) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 1062926485121859596) (lf 1007727) (lf 1007727))) (node (node (lf 31338833174565) (lf 1117009263874179088) (lf 990906273405534288) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1117002666804346952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 122609505796152) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 11140530214) (lf 3162407) (lf 3162407))) (node (node (lf 63225610018867) (lf 864783491727261736) (lf 63225610018867) (lf 63225610018867)) (node (lf 16107839694) (lf 138554572243056) (lf 16107839694) (lf 16107839694)) (node (lf 13577312605488510992464) (lf 936859779543466058) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3178841) (lf 115461338054716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10470137994) (lf 13087604776) (lf 936852081955274808) (lf 10470137994)) (node (lf 68723839311925) (lf 9150539918246993887276) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 122610311200804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284712) (lf 129751768203276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 14228414548) (lf 7748569363040101335100) (lf 270359)) (node (lf 47834057990151) (lf 7822284278442500816950) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 1826904) (lf 6778560549) (lf 6778560549)) (node (lf 1958111) (lf 13288128548) (lf 1958111) (lf 1958111))) (node (node (lf 102815948431499) (lf 94568469331996) (lf 102815948431499) (lf 102815948431499)) (node (lf 59929625469003) (lf 9298276015816687157320) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 909830485197799484) (lf 15906726059) (lf 15906726059)) (node (lf 3375413) (lf 8560136018197622521894) (lf 3375413) (lf 3375413))) (node (node (lf 33538661834789) (lf 7896071247040891846696) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410819158163) (lf 1004396184787566604) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011597586640) (lf 122609505861712) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3195235) (lf 13288276038) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 15570108504) (lf 1204363)) (node (lf 1107989974220161190) (lf 7084333445201925619756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330785989) (lf 945832893937762316) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 127550328922200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 117660831105076) (lf 1062958370958917688) (lf 1204243)) (node (lf 1135012671898730652) (lf 9150539919346505515054) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 121510666338460) (lf 1099000915765919782) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727732084829) (lf 846753701665669132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 352291) (lf 85765396856848) (lf 8707773037675025088580) (lf 352291)) (node (lf 57729259987013) (lf 9298059835337991585850) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 891817741525762098) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 134148203675684) (lf 3285391) (lf 3285391))) (node (node (lf 11068532865973856059404) (lf 9298023790048298139676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131405666967751) (lf 1117024657037197388) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 107758515585092) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 9002902914162754109482) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 1062947375842525234) (lf 13356032135)) (node (lf 94905178124558541550665770) (lf 7822239236948668891180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060220809414) (lf 122606955348004) (lf 122060220809414) (lf 122060220809414)) (node (lf 1135043461982863572) (lf 76969572335628) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 120952453791800) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 105558217064500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 990885382885965866) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 7748542315054057996300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 96218610196615) (lf 426000) (lf 936859779073704010) (lf 96218610196615)) (node (lf 15638012101) (lf 9298086860234290741312) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 1062972119552196658) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490077) (lf 1098992666072973348) (lf 3490077) (lf 3490077))) (node (node (lf 11142328850567594819598) (lf 774711498374479912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523123217) (lf 138552693194836) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194343) (lf 108858027212870) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 13556596792) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13624369291) (lf 837759151358033948) (lf 7748569357542543196210) (lf 13624369291)) (node (lf 35738222026805) (lf 109962706092076) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 7305676342096147333132) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239958042) (lf 116553870311459) (lf 8707746011679214305340) (lf 10478164998020239958042)) (node (lf 97926681115943860034904130) (lf 981901273039798324) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 14966898758) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 846767993437601828) (lf 2105595) (lf 2105595))) (node (node (lf 1333122668064743462) (lf 16643981328) (lf 9003056057440805912656) (lf 1333122668064743462)) (node (lf 1053962173398212802) (lf 116561655005256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9150666052579048063144) (lf 14965997624) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424553) (lf 11140792358) (lf 3424553) (lf 3424553))) (node (node (lf 92487031319405306755432466) (lf 11274715176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 122608163479612) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 111057050468426) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293529) (lf 129754989428796) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1171471) (lf 819749701120606252) (lf 1044938474622779448) (lf 1171471)) (node (lf 33538661785629) (lf 9150566939844758159404) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 129757338239012) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754200477928) (lf 846753699786588172) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 221199) (lf 14362632278) (lf 9002947960054632546364) (lf 221199)) (node (lf 98531217821732469624815622) (lf 7822320307239519846454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 15570821224) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 720932) (lf 2105473) (lf 2105473))) (node (node (lf 6862972516324592599178) (lf 864776894657495068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162629) (lf 13825065036) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1004418178241675324) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 9003056034351061729318) (lf 3424567) (lf 3424567))) (node (node (lf 64325524332597) (lf 109962437656616) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056162730178) (lf 860285394758287372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 1044949469739343952) (lf 7718199347) (lf 7718199347)) (node (lf 3178857) (lf 115462277578826) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 115462680232016) (lf 90117)) (node (lf 1499191) (lf 113260972589096) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 882782499154460684) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 115455096979538) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 11544059948) (lf 936856480001851448) (lf 13892706443)) (node (lf 106115557187741) (lf 9298276000423524368428) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556749) (lf 14966636582) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255135803) (lf 945832893065134092) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 14631329882) (lf 8707854098070271393852) (lf 1269903)) (node (lf 118210990497927) (lf 116560447045686) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 15839518828) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 97860293378084) (lf 8658034753) (lf 8658034753))) (node (node (lf 1417261) (lf 1134992876326256668) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 1117009263874179148) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 1004423675799896124) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 11409227818) (lf 3440955) (lf 3440955)))) (node (node (node (lf 873787397950750854) (lf 3408249) (lf 134155183489116) (lf 873787397950750854)) (node (lf 66524816023607) (lf 837764092583641132) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443416787) (lf 990896930777956364) (lf 16443416787) (lf 16443416787)) (node (lf 112434676543674628493180980) (lf 134155384815704) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1466515) (lf 878304194132918326) (lf 1062960569982206008) (lf 1466515)) (node (lf 516155) (lf 900819985864507444) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 7453367388276404027404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 92364077334544) (lf 8117513256112264724548) (lf 29140078370853)) (node (lf 57729796874309) (lf 116560715481146) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 936853737799548978) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293453) (lf 1044938474622779428) (lf 3293453) (lf 3293453))) (node (node (lf 103365704237196) (lf 927827290380402716) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405532684431) (lf 9150548944137946316878) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167084) (lf 1044942872669577284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162439) (lf 107764085456946) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 94568939094032) (lf 9002857882564526833714) (lf 1138699)) (node (lf 138001394393267) (lf 7822257251347178405932) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882121) (lf 122607492284452) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 936825693676011532) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 13087752250) (lf 1062970465587003448) (lf 12550643867)) (node (lf 1597507) (lf 954873077803057204) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1564728) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 8117504218126684389388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 13422362640) (lf 8707809069770579001418) (lf 127005875364007)) (node (lf 58829174317131) (lf 131954281152576) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 107764957872184) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 1044956066809085988) (lf 3522847) (lf 3522847))) (node (node (lf 855780147877691534) (lf 7822194198753371848744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843385361) (lf 136353804124246) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 1044943978019749958) (lf 16040911055) (lf 16040911055)) (node (lf 3260753) (lf 15570108472) (lf 3260753) (lf 3260753)))) (node (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 8117513246216660074546) (lf 42333143965709)) (node (lf 33539064504349) (lf 963864884029259820) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733373595) (lf 115455096930340) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528305946681) (lf 107761535320076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 1597516) (lf 8560181066288524214332) (lf 103914386186381)) (node (lf 125908377215173) (lf 14630469684) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 13960208464) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 11408850980) (lf 2056439) (lf 2056439))) (node (node (lf 32438747504683) (lf 9150341751067296202780) (lf 9003002015344788996178) (lf 32438747504683)) (node (lf 44535388921925) (lf 9150548940839411433544) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 129757338239032) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 6936777503711955402790) (lf 3391789) (lf 3391789))) (node (node (lf 837769598262853778) (lf 100066832859176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438002440724053245970) (lf 129755190755423) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347153) (lf 1044946171204460618) (lf 141303419347153) (lf 141303419347153)) (node (lf 3244381) (lf 115461874925636) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 129756331606096) (lf 155659)) (node (lf 93696104730989123407855638) (lf 117659019165736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 909832137485139980) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 1044950569250971730) (lf 16309182643) (lf 16309182643))) (node (node (lf 927837190347636870) (lf 13087653934) (lf 1044942872669356088) (lf 927837190347636870)) (node (lf 139100906021021) (lf 11677368366) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492372788973043788) (lf 1004410480183771174) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980598971) (lf 1062926485121597452) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 16107724912) (lf 7453376426261984362564) (lf 1826959)) (node (lf 7896134315035445444742) (lf 7379562422871689527354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 105015306289202) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 1098976173398310948) (lf 17249050817) (lf 17249050817))) (node (node (lf 33538124898317) (lf 102265050841116) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 1080981565829988428) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 1004411581708681284) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 801734195918815274) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3187075) (lf 846774590507515954) (lf 1105927)) (node (lf 66524279119913) (lf 954857684640104492) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443416773) (lf 1062954524816015372) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 1062972122370768988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286291) (lf 963877534855512118) (lf 1044949469739221048) (lf 1286291)) (node (lf 1564859) (lf 864793387331960884) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1004411579963850794) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 8117450174931155845132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414891845003001860) (lf 900814488306286608) (lf 1062957271447437380) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 122607492595762) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 945863679390810148) (lf 3440913) (lf 3440913))) (node (node (lf 1062952877763674252) (lf 1134992876326453276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125265038) (lf 9150666037728258162766) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399366828) (lf 909835989198389318) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3162443) (lf 120958225186866) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597722763) (lf 1597456) (lf 7674737345251296985138) (lf 9597722763)) (node (lf 138001260109995) (lf 864785691555921964) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691900403601495457864) (lf 122608163455012) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130791) (lf 1062926485121433612) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 981890282822516800) (lf 1099008059235991608) (lf 12550627467)) (node (lf 680003) (lf 117653516156980) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 12617244732) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 8707809035685718540300) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8486322021408760414342) (lf 136347495530512) (lf 1098989367538155594) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 963880277192048712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 111063492804664) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 1099008059235991588) (lf 3260709) (lf 3260709))) (node (node (lf 8781505959233624260750) (lf 95668786282536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773448) (lf 138553095848026) (lf 131955422773448) (lf 131955422773448)) (node (lf 1974385) (lf 1062972120894373958) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 108864268189756) (lf 3195219) (lf 3195219)))) (node (node (node (lf 81000834017453136196747268) (lf 107213658619944) (lf 9003001997752602951730) (lf 81000834017453136196747268)) (node (lf 68723570860061) (lf 1135001672419475500) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 14965997604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445145505848) (lf 9395961868) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832607389) (lf 13826023502) (lf 909830484728037436) (lf 14832607389)) (node (lf 125358554259650) (lf 837769591349788726) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 458788) (lf 2023663) (lf 2023663))) (node (node (lf 102816082665643) (lf 7084324429206577840156) (lf 1099008059235991640) (lf 102816082665643)) (node (lf 51132458688581) (lf 136352864600136) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 1004410481660166204) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 1062940778772758566) (lf 3162419) (lf 3162419))) (node (node (lf 33538930286643) (lf 7379562412976084877352) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092925651) (lf 1004393985764278284) (lf 133605092925651) (lf 133605092925651)) (node (lf 1085498367919587536) (lf 945870277333106768) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3318163) (lf 129755526299716) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 129756465823826) (lf 1204359)) (node (lf 104465887019174) (lf 136350717116456) (lf 104465887019174) (lf 104465887019174)) (node (lf 64327672078421) (lf 936825694683004940) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867061) (lf 120952655151192) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389081661512728588) (lf 105564055535668) (lf 936857579513495608) (lf 10035389081661512728588)) (node (lf 139100905906333) (lf 9150485876150976970798) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053766813) (lf 122606687289382) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 7453331359479384997900) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346513) (lf 16913031292) (lf 7748542345840383574084) (lf 4362346513)) (node (lf 1646665) (lf 105565599039546) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1004406082942500914) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 115454224302116) (lf 3162371) (lf 3162371))) (node (node (lf 59927477723173) (lf 7822284264148849655836) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 16107044940) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091627) (lf 1004417079266902084) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 990885382684344362) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3416479) (lf 945853783786061874) (lf 1630343)) (node (lf 33539064487979) (lf 7084369473998944649260) (lf 33539064487979) (lf 33539064487979)) (node (lf 65426915254355) (lf 1099000914021089292) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461525) (lf 1099008066416705644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14228357266) (lf 1116999922186387510) (lf 990907372917112888) (lf 14228357266)) (node (lf 11806208975238779568160) (lf 12482723892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 1004417077522071594) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 8707754992490189996044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 56628540203047) (lf 109955995041808) (lf 9003074065242245660740) (lf 56628540203047)) (node (lf 15638012103) (lf 1116998268757835840) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 1044940128856637490) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 945866977925742628) (lf 3375389) (lf 3375389))) (node (node (lf 61026049810471) (lf 119857237147676) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 9150566961834990714964) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1004417079401119814) (lf 7449927759) (lf 7449927759)) (node (lf 3293515) (lf 12616958008) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11476787339) (lf 89620667072540) (lf 7748542335944778924082) (lf 11476787339)) (node (lf 9224227824150619963546) (lf 9298023798844391161900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 108864469516324) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 93467883945996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 882808886963765308) (lf 1286173)) (node (lf 1728707) (lf 963883575726948404) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 14966882372) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 1098955282677694476) (lf 1007711) (lf 1007711))) (node (node (lf 57727112241189) (lf 14362001424) (lf 1044949469739286608) (lf 57727112241189)) (node (lf 129207314800843) (lf 1135017065582264392) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 115461539381304) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 103365233573926) (lf 3211559) (lf 3211559))) (node (node (lf 63225878454323) (lf 900812289283096616) (lf 63225878454323) (lf 63225878454323)) (node (lf 131955422773448) (lf 138555109113976) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577380161132323242064) (lf 1004417079669555274) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3211609) (lf 12617187388) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11543879818) (lf 1134999476013858856) (lf 945859281344233528) (lf 11543879818)) (node (lf 35738221912093) (lf 9298113870836938735660) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 127556167467044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 134149814779916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270351) (lf 14228676692) (lf 936852082492309564) (lf 270351)) (node (lf 98531217821735768226848834) (lf 105565330604086) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 14765514844) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 13556596772) (lf 1958079) (lf 1958079))) (node (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132458688525) (lf 954876376337989708) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 1004413780195098684) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 1044926379995103270) (lf 3391797) (lf 3391797))) (node (node (lf 64325524299827) (lf 105564391079976) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 12818939916) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 990906280049344592) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 120959567364166) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 15838576728) (lf 1335435)) (node (lf 35737953558581) (lf 7379481350381815316524) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206611) (lf 1004418175020449804) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 129755190755416) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570224147) (lf 1335348) (lf 1098987168514752568) (lf 5570224147)) (node (lf 9298023808194401632412) (lf 131953073193006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135028616763703452) (lf 12819185706) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558109) (lf 8117414146134136815628) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 417827) (lf 900805692213133328) (lf 936856480538820676) (lf 417827)) (node (lf 48933703852103) (lf 12482871354) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1004411580500721714) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 882808885621522468) (lf 3293443) (lf 3293443))) (node (node (lf 103915460059277) (lf 900805692481929244) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1135043453861691468) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 122608700555332) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227973) (lf 9002956957358282653738) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1098976173398360114) (lf 1384583)) (node (lf 94905178124558541550665754) (lf 100067101294636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254830145746) (lf 1564708) (lf 135254830145746) (lf 135254830145746)) (node (lf 1117027414004498644) (lf 846753699786424332) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 127550328864824) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 954868679756480564) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 1004423674591936554) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 909804096448970764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005338443943) (lf 900825483422728208) (lf 8117504252211544850506) (lf 127005338443943)) (node (lf 15638077641) (lf 116561118134336) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 1098983324385181746) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 1062964968028782628) (lf 3522845) (lf 3522845))) (node (node (lf 96218744414351) (lf 6715389554328785485864) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 9150666041026793046100) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 122608834773062) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 13959299128) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624500363) (lf 864780749122306076) (lf 936846584934170674) (lf 13624500363)) (node (lf 35738222026797) (lf 9150485875051465343020) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733439179) (lf 122609103093796) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 7748398199865981878284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 116561319460940) (lf 7453376421863937851452) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 14227767348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 13557555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 91265370996772) (lf 2105591) (lf 2105591))) (node (node (lf 1333122668064743460) (lf 756690502795198492) (lf 9003074071839315427408) (lf 1333122668064743460)) (node (lf 981897982089117834) (lf 9150539933640156676168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855486620552901755048) (lf 122610311200824) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162411) (lf 127554489745446) (lf 3162411) (lf 3162411))) (node (node (lf 102816619585683) (lf 1134999473396023336) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026216531) (lf 105015977697340) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192107217) (lf 122609103208522) (lf 132507192107217) (lf 132507192107217)) (node (lf 3391835) (lf 134153036005436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 3154255887) (lf 837764099630121004) (lf 1062952873400696888) (lf 3154255887)) (node (lf 68723570810925) (lf 131952938975276) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294557) (lf 134153237332004) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754200461544) (lf 882782497342423052) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 778267) (lf 14362894422) (lf 990895278289256508) (lf 778267)) (node (lf 118211393167559) (lf 109963377180726) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 15570108511) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 14764703780) (lf 8658067577) (lf 8658067577))) (node (node (lf 8633913991695816810658) (lf 900805692213329948) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 44535388872717) (lf 1080977167783411788) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 103360469073980) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 11408965674) (lf 3506487) (lf 3506487))) (node (node (lf 64325255864357) (lf 9150485872852442087464) (lf 64325255864357) (lf 64325255864357)) (node (lf 8043744303020015894674) (lf 105012756152332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 1062963868517261392) (lf 16577896691) (lf 16577896691)) (node (lf 3211625) (lf 13556711498) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 13959364688) (lf 155653)) (node (lf 31339772796967) (lf 9150512894450206359592) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076883) (lf 1004410478438940684) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 122609640079442) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 13087637548) (lf 945863679390810168) (lf 11745222791)) (node (lf 139101174472891) (lf 819750793317351470) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995575837) (lf 1004400584578973734) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599027) (lf 76971719983116) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 1117012567442522202) (lf 9003002003250161090620) (lf 1564827)) (node (lf 127008023109831) (lf 117659958689846) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986815079) (lf 16376127604) (lf 7986815079) (lf 7986815079)) (node (lf 8657969217) (lf 846774590507466788) (lf 8657969217) (lf 8657969217))) (node (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 1135023662652096588) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 1062952873400983612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 120957688315946) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 129757942218856) (lf 2483134469)) (node (lf 66524279136297) (lf 864785690750517292) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705007206597) (lf 990868890211549196) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 1044956072647655516) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1728659) (lf 864791194952532022) (lf 945870276460675128) (lf 1728659)) (node (lf 516151) (lf 954863182198259764) (lf 516151) (lf 516151)) (node (lf 778331) (lf 105014769418282) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 7674728317161321299980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88253503491431971867082756) (lf 11274616848) (lf 8707809066472044118084) (lf 88253503491431971867082756)) (node (lf 57730333745221) (lf 117660227125306) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 936846585403932722) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326221) (lf 1062952873400696868) (lf 3326221) (lf 3326221))) (node (node (lf 129754989961386) (lf 963856087936237596) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125297862) (lf 119860592590926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 1062957271447494724) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211591) (lf 114361155321906) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 100066497314832) (lf 7305793456577180106802) (lf 2885787659)) (node (lf 103916399583387) (lf 102266124582956) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 12818251812) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 945832893064970252) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 1098999263142838328) (lf 14698127515)) (node (lf 565315) (lf 13422362676) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 778296) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 8707800028486463782924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6715398561535624495238) (lf 1117002666804314128) (lf 9002956974950468698186) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 136352327729216) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803301) (lf 122608700391480) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 1098999263142838308) (lf 3178789) (lf 3178789))) (node (node (lf 1071961176664260774) (lf 7895981175048344272936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716465226540220488) (lf 138552827412566) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040911023) (lf 1044943972181205062) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 15838576696) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42334217707533) (lf 1135014318951071772) (lf 9002956961756329164850) (lf 42334217707533)) (node (lf 68723570860085) (lf 981879282807177260) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003407855819) (lf 122609640030244) (lf 138003407855819) (lf 138003407855819)) (node (lf 66527500640313) (lf 111060070252556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 138551552344140) (lf 8707755018878469062716) (lf 121506572230797)) (node (lf 1026937276696404162) (lf 16107044916) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258149) (lf 13959422032) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 846770192460890148) (lf 2056431) (lf 2056431))) (node (node (lf 58827831894059) (lf 9297915703657241051164) (lf 9003074072938827055186) (lf 58827831894059)) (node (lf 51132727140427) (lf 119860189937736) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742795) (lf 134153237332024) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 846767993437749286) (lf 3359023) (lf 3359023))) (node (node (lf 1089973376620322978) (lf 9150404808059149271080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020455122562727954) (lf 105012755988492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419314385) (lf 1062960569982378058) (lf 141303419314385) (lf 141303419314385)) (node (lf 3277149) (lf 13154058308) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 134154378182736) (lf 286739)) (node (lf 93696104730989123407757334) (lf 9150548923247225389096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 909804096918732812) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 1062964968028889170) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44532435656717) (lf 107214597963828) (lf 1062957271447273528) (lf 44532435656717)) (node (lf 106115557073053) (lf 7379562416274619760686) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121517887267174711324) (lf 1004413778718703654) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846315739) (lf 1098955282677432332) (lf 16846315739) (lf 16846315739))) (node (node (lf 122058542629006) (lf 16644333688) (lf 8707755023276515573828) (lf 122058542629006)) (node (lf 8486430125394151096454) (lf 864793388137316410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 122607492333618) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 103358120001572) (lf 17249018097) (lf 17249018097))) (node (node (lf 59927477723179) (lf 9297996768450533867548) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 1117010363385823308) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630434348) (lf 909834883244310596) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 891806189405798442) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 882803388063350834) (lf 4765048839)) (node (lf 66524816023593) (lf 11543150636) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098999269653364932) (lf 1062926485121916940) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1745043) (lf 981884785264377910) (lf 1062963868517138488) (lf 1745043)) (node (lf 1564855) (lf 900822184887795764) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 909820589593149482) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 8707745985290935238668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044026257412) (lf 11543085072) (lf 1098986069003272260) (lf 88255274414894044026257412)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 62129453998121) (lf 990896933328093234) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 1062957271447273508) (lf 3457297) (lf 3457297))) (node (node (lf 129754989961356) (lf 116558702215196) (lf 129754989961356) (lf 129754989961356)) (node (lf 8781650092016033906830) (lf 8043744303011894837332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 127555295051826) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403029131) (lf 131954482479120) (lf 8117459203021131530290) (lf 10403029131)) (node (lf 7010609527555859234970) (lf 7822284272944942678060) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1549304248486510664) (lf 107764957872164) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712130775) (lf 1098955282677268492) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 12886237248) (lf 7305793462074738245692) (lf 14698111115)) (node (lf 1614019) (lf 622644) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 14966816828) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 9002956940865608237068) (lf 1056879) (lf 1056879))) (node (node (lf 8486322024707295297670) (lf 13825064976) (lf 8707854105766852788298) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 981894675969966152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 122609103093816) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 6936741474914936373286) (lf 3309861) (lf 3309861))) (node (node (lf 1466419) (lf 819747494782468136) (lf 1466419) (lf 1466419)) (node (lf 14027440328) (lf 9298276025712291807322) (lf 14027440328) (lf 14027440328)) (node (lf 62129722695761) (lf 1098987173548294214) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 111063291478076) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95118293049483) (lf 981877088682983464) (lf 891816085010481208) (lf 95118293049483)) (node (lf 35738221977645) (lf 113261241024556) (lf 35738221977645) (lf 35738221977645)) (node (lf 8191345281055680184474) (lf 120959097602084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 120955675049996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 1117005970372755534) (lf 8117477222917199183932) (lf 121508719730829)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1564760) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 12616957988) (lf 2023647) (lf 2023647))) (node (node (lf 96218878664843) (lf 7379472334386467536924) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710789) (lf 138551887888456) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 891817742196850748) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 1098969576328593446) (lf 3195187) (lf 3195187))) (node (node (lf 31339638579237) (lf 864783492532666408) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211795902611) (lf 860280996711710732) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837136) (lf 1004418179583852624) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3514795) (lf 134153572876356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 134154512400466) (lf 1335431)) (node (lf 135252682399922) (lf 138549740404776) (lf 135252682399922) (lf 135252682399922)) (node (lf 64327403610181) (lf 1004417075508805644) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 122610311200856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225023081257508878) (lf 109964249595956) (lf 990900775847247928) (lf 1225023081257508878)) (node (lf 864795044787617948) (lf 11677564974) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139103053717661) (lf 1004423674323501094) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 7674692288364302270476) (lf 16846119099) (lf 16846119099))) (node (node (lf 303139) (lf 1135043458626453624) (lf 909834882774548548) (lf 303139)) (node (lf 44535120453701) (lf 9298023806540972556346) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 120952453529636) (lf 3187075) (lf 3187075))) (node (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 16643981388) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 945863680263340100) (lf 132507057873069) (lf 132507057873069)) (node (lf 3547567) (lf 1062942977796014122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 990889780730855474) (lf 11208351879)) (node (lf 32439015923739) (lf 7379517379178834346028) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 122606686879780) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 747674506507878412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 1062964968028782648) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 1135009369000722484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1004418177033715754) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 9002902897670079692812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120682653817520134) (lf 5100699664) (lf 8707773038774536716358) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 1135012667535753280) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 1044932977064927282) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 1062960569982205988) (lf 3391773) (lf 3391773))) (node (node (lf 11142112669538808283150) (lf 136349911810076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523155985) (lf 131955623329876) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 13153894456) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 107212853116956) (lf 8117477217419641045042) (lf 13624270987)) (node (lf 9224227823600260169882) (lf 900814488574951468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 108858027065380) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781975) (lf 6936741460621285212172) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 13423108168) (lf 8117450201319434911804) (lf 51131384569869)) (node (lf 1613893) (lf 981897974504865844) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 13289119814) (lf 1925283) (lf 1925283)) (node (lf 909407) (lf 8707854071681992327180) (lf 909407) (lf 909407))) (node (node (lf 57728185999399) (lf 14630469648) (lf 1098992666073038928) (lf 57728185999399)) (node (lf 120410416439435) (lf 113263120072776) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835670185) (lf 122609640030264) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309863) (lf 107763280150566) (lf 3309863) (lf 3309863))) (node (node (lf 63225878470707) (lf 92364077432872) (lf 63225878470707) (lf 63225878470707)) (node (lf 16107839688) (lf 9298276037806919712880) (lf 16107839688) (lf 16107839688)) (node (lf 13577380161132323209296) (lf 945866978798223434) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3227993) (lf 120958896275516) (lf 3227993) (lf 3227993)))) (node (node (node (lf 94568470126730) (lf 94568939159596) (lf 103359999082552) (lf 94568470126730)) (node (lf 68723839311917) (lf 117659287601196) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 127550328922148) (lf 1810525) (lf 1810525)) (node (lf 140754200477940) (lf 801717703244398604) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 778273) (lf 1135023667417153620) (lf 8560226102284798001212) (lf 778273)) (node (lf 98530627489893313900199942) (lf 9150449851752004452406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 14764728412) (lf 16443580645) (lf 16443580645)) (node (lf 1827007) (lf 13959299108) (lf 1827007) (lf 1827007))) (node (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 963883575726948428) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 936852082962071612) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 8560280133385698639910) (lf 3424565) (lf 3424565))) (node (node (lf 64324987412517) (lf 9150449844055423057960) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953375891) (lf 9396019212) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 990906273606893648) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 127556637229126) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 16375513176) (lf 1597579)) (node (lf 31339772813353) (lf 7822203208151649861676) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804051) (lf 105012756414476) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389300) (lf 129749620613208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570256915) (lf 1597492) (lf 945866977925742648) (lf 5570256915)) (node (lf 1135011022429847708) (lf 136351119769646) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 138553297944732) (lf 11409285162) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 8560136003903971360780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368227) (lf 10469212176) (lf 8117504248913009967172) (lf 1368227)) (node (lf 57729796874311) (lf 1135009369000869946) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 909832140035276850) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 936852081955274788) (lf 3318163) (lf 3318163))) (node (node (lf 130304812884139) (lf 8043681221830785957916) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 8043735292514105196622) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 990899676537126980) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260741) (lf 990885382684606506) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3408255) (lf 7231970451485188653106) (lf 1646727)) (node (lf 94905178124558541550600218) (lf 9150404810258172526636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135254830145734) (lf 778276) (lf 135254830145734) (lf 135254830145734)) (node (lf 1135041812513980628) (lf 882782497342259212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 129749620555832) (lf 6107389979)) (node (lf 12953567420) (lf 12885426228) (lf 12953567420) (lf 12953567420)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 8117477196528920117260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100616656707719) (lf 12885426192) (lf 8560226109981379395658) (lf 100616656707719)) (node (lf 1044949476249747652) (lf 9150539929242110165056) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404873) (lf 1099000916571226162) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359007) (lf 1098993765584617508) (lf 3359007) (lf 3359007))) (node (node (lf 131403384971431) (lf 6862963506918730334248) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 119861129461846) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 990900782491205702) (lf 16175194287) (lf 16175194287)) (node (lf 3178833) (lf 14093533240) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7453250302387237781643) (lf 900827138327379996) (lf 8117504239017405317170) (lf 7453250302387237781643)) (node (lf 35738222026781) (lf 9298059827641410191404) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 114362027737124) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 97865930522636) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 117660831105100) (lf 7674737350748855124028) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 1080980466318344244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 13556768842) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 990883183660941348) (lf 2105583) (lf 2105583))) (node (node (lf 15637749927) (lf 7084306414808068325404) (lf 990907372917162066) (lf 15637749927)) (node (lf 1053955576127045770) (lf 9298113886230101524552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150634525732254580904) (lf 127556167467064) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244331) (lf 129753513033766) (lf 3244331) (lf 3244331))) (node (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 107764958093380) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192074449) (lf 990902975072010314) (lf 132507192074449) (lf 132507192074449)) (node (lf 3490139) (lf 108864805060676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5301739535) (lf 864785697394393132) (lf 1098981670956531768) (lf 5301739535)) (node (lf 68723570810909) (lf 136350985551916) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605901) (lf 134155384815652) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 891789696731381772) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 1117010368419266646) (lf 1044938474623008828) (lf 188431)) (node (lf 127007486189767) (lf 9150485880549023481910) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 15571083368) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 15570108452) (lf 8658067569) (lf 8658067569))) (node (node (lf 8633859947400709554314) (lf 85767007666204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625501773) (lf 963886874261880908) (lf 59929625501773) (lf 59929625501773)) (node (lf 9224444023324234301610) (lf 122608163684412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 103365502009386) (lf 3277113) (lf 3277113))) (node (node (lf 64325524299813) (lf 981877083783921704) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929188018558074372242) (lf 860290892316508172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 1062972121565462608) (lf 16846332147) (lf 16846332147)) (node (lf 3260777) (lf 120959835799626) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90119) (lf 3260781) (lf 120960238452816) (lf 90119)) (node (lf 30239992635415) (lf 116559507521576) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 891789698409218060) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 107758045659192) (lf 13892706439)) (node (lf 103916399599773) (lf 900815587817979950) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 122606687027238) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 990868890009927692) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 1135026965952036954) (lf 8707908141265799938108) (lf 1826971)) (node (lf 118211393151111) (lf 9150566945342316298294) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 16375513183) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 891810587452260388) (lf 17249050873) (lf 17249050873))) (node (node (lf 24741897609229) (lf 837755297698627612) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 981902372551442508) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1099000917242314812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 134155988795496) (lf 4630618117)) (node (lf 35737953542185) (lf 900814488306352172) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804037) (lf 1044940126306500620) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028083) (lf 1044956066809110620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 900819991971561526) (lf 114355115524152) (lf 12013756563)) (node (lf 516143) (lf 12214255668) (lf 516143) (lf 516143)) (node (lf 778327) (lf 882798991828877354) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 7748515293456293724172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88255274414894044227608610) (lf 1116985074618007568) (lf 9002956971651933814852) (lf 88255274414894044227608610)) (node (lf 57730333810761) (lf 138550948364346) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273269289) (lf 945860937054306354) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375377) (lf 1098981670956531748) (lf 3375377) (lf 3375377))) (node (node (lf 129753983303820) (lf 10469605404) (lf 129753983303820) (lf 129753983303820)) (node (lf 8191291231262545068174) (lf 131955220676686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399415980) (lf 1062972120760156228) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260743) (lf 115460666966066) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 117660831105040) (lf 7748515314347014651954) (lf 5033271307)) (node (lf 138001394393243) (lf 9297996777246626889772) (lf 138001394393243) (lf 138001394393243)) (node (lf 12691900403601495457864) (lf 14965735460) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 7986667575) (lf 76971719819276) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 1062977062656868408) (lf 12550627475)) (node (lf 581699) (lf 1135017065582231604) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1826872) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 9002947933666353479692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707362447522) (lf 1135017065582231568) (lf 990902974870650954) (lf 8486322024707362447522)) (node (lf 58829979639883) (lf 138551351017536) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388489) (lf 108864469516344) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195173) (lf 1062977062656868388) (lf 3195173) (lf 3195173))) (node (node (lf 1071961176664260750) (lf 94569274638376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396576851988690042896) (lf 131956025983066) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040714415) (lf 1062958376529264710) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 16375513144) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42334217805837) (lf 774711505823563816) (lf 990889780731117618) (lf 42334217805837)) (node (lf 33539064438813) (lf 11543347244) (lf 33539064438813) (lf 33539064438813)) (node (lf 120410684874907) (lf 12818513956) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 114358605185036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684861581) (lf 963883583041880142) (lf 9002902924058358759484) (lf 12684861581)) (node (lf 116561655931074) (lf 16643981364) (lf 116561655931074) (lf 116561655931074)) (node (lf 7852630117) (lf 14094426194) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 945849385739436068) (lf 2056415) (lf 2056415))) (node (node (lf 90068884478223274941366282) (lf 774704901304713244) (lf 1062970465587003480) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 8855419050058031251528) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 134155384815672) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 909818389160460326) (lf 3408175) (lf 3408175))) (node (node (lf 1089971177395601554) (lf 7084387486198430908456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020456222074355730) (lf 76972189581324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445818464107210014928) (lf 1062972121162809418) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3293533) (lf 120959433146436) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 14093582418) (lf 77978150488493595035746308)) (node (lf 93696104730988573316399126) (lf 119858042454056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158341) (lf 1004413776973873164) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1062972121699680338) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 102265520603188) (lf 1098986069003108408) (lf 1224996691971784716)) (node (lf 139101174472877) (lf 105564793733166) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103053766869) (lf 1004417077253636134) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315707) (lf 7231970430594467725324) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 16644595832) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 7600923351756606799930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 860290894866645042) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 111055640920100) (lf 17249018049) (lf 17249018049))) (node (node (lf 59926403964941) (lf 7379562406379015110684) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 14630469708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 1004413780731969604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3473729) (lf 909820588183715882) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3375485) (lf 891810587452309554) (lf 1171591)) (node (lf 11511308765289750364200) (lf 1135001672419278892) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1761367) (lf 1062972117002059788) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 1062977062656868447) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474323) (lf 12215148598) (lf 1098992666072973368) (lf 14295474323)) (node (lf 1564847) (lf 102259682132020) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1004413778987139114) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 9002893890470824935436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 1116987273641295888) (lf 8707854102468317904964) (lf 1368103)) (node (lf 128107132035271) (lf 9298059838636526469184) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 990889780932476978) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 1098986069003108388) (lf 3490065) (lf 3490065))) (node (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 129754318340146) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476770955) (lf 756694358065217564) (lf 9002902918560800620594) (lf 11476770955)) (node (lf 9224227824150620029098) (lf 105564659515436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549304248486494280) (lf 107758515421220) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16712130743) (lf 747674507715854348) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 13087801408) (lf 7453367414664683094076) (lf 14698373275)) (node (lf 1630403) (lf 138546787221556) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 990868890010189836) (lf 1056863) (lf 1056863))) (node (node (lf 1384489) (lf 14227767312) (lf 8560235120479169036368) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 13422395464) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803273) (lf 114362027737144) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 97867675353126) (lf 3326245) (lf 3326245))) (node (node (lf 32439284441139) (lf 837761893560385576) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955422773448) (lf 136355548954736) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577380161132323242088) (lf 1099000917913403462) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 114361826410556) (lf 3277139) (lf 3277139)))) (node (node (node (lf 94568470126730) (lf 11275624488) (lf 909830483788398648) (lf 94568470126730)) (node (lf 35738221977629) (lf 116559775957036) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 120952655151140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 127552744914956) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282651873420) (lf 1135020368882270286) (lf 8707773033276978577468) (lf 990895282651873420)) (node (lf 47834058006599) (lf 864791189114060854) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 778328) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 13153894436) (lf 2023615) (lf 2023615))) (node (node (lf 129204361732267) (lf 7822194192156302082076) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 9150666034429723279432) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1004411581171810364) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 8117414160427787976742) (lf 3227955) (lf 3227955))) (node (node (lf 64325255864371) (lf 7822284270745919422504) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361361107) (lf 765688908842614796) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 114355585351760) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3162467) (lf 114362497499206) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 14764703832) (lf 1597575)) (node (lf 135252682399910) (lf 9298275998224501112872) (lf 135252682399910) (lf 135252682399910)) (node (lf 64327672045637) (lf 945860934504169484) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300533) (lf 127556167467096) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1225023081257508876) (lf 113262784528436) (lf 1044943972181000248) (lf 1225023081257508876)) (node (lf 1135012671898730668) (lf 116559910174766) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 138553297944788) (lf 1062972118746890278) (lf 138553297944788) (lf 138553297944788)) (node (lf 2072701) (lf 7748479264659274694668) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 756690501989793808) (lf 8117477227315245695044) (lf 319523)) (node (lf 48933166964805) (lf 900822185156345914) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 129749620293668) (lf 3219847) (lf 3219847))) (node (node (lf 59927477723149) (lf 9150449837458353291292) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300559) (lf 16912449612) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 1004418178778546244) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178821) (lf 8707709972986590625834) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 1044932977064607794) (lf 13355835527)) (node (lf 67623924949035) (lf 819749695282135084) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553951430) (lf 105014769303588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982863588) (lf 9395535884) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1098993765584617528) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 900825483422728244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 122606955724842) (lf 876647) (lf 876647)) (node (lf 141304224653501) (lf 7674755338759085572108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100617059377319) (lf 116553870114832) (lf 9002920943954426413126) (lf 100617059377319)) (node (lf 14027399365) (lf 113262583201856) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 1062947375842844722) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473693) (lf 1062963868517138468) (lf 3473693) (lf 3473693))) (node (node (lf 11142328850567594852366) (lf 138548935098396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434569) (lf 136353669906516) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 13288128568) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476885643) (lf 819744752848519196) (lf 9002920932959310135346) (lf 11476885643)) (node (lf 1548349) (lf 8043681230626878980140) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 122608834625572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7231889365801174908940) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020867438799962124) (lf 13423370312) (lf 8560172059089269456956) (lf 10478020867438799962124)) (node (lf 46734412161093) (lf 13825065012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 13288333382) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 11140382756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 57728185999397) (lf 16107044880) (lf 8707854109065387671632) (lf 57728185999397)) (node (lf 129206509461643) (lf 8043735289215570313288) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150666052579048063176) (lf 12818513976) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375401) (lf 114360350015526) (lf 3375401) (lf 3375401))) (node (node (lf 92487031301390908245950482) (lf 954855485616848936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 105015306608690) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188991568) (lf 1004418179181199434) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3277145) (lf 127555966140476) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11544002701) (lf 107213926858796) (lf 990895278289027128) (lf 11544002701)) (node (lf 68723839311901) (lf 119858310889516) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294605) (lf 129749620613156) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905708437736) (lf 9002812825677532119052) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 221207) (lf 981902379597906006) (lf 8707800054874742849596) (lf 221207)) (node (lf 98531217785703672605851654) (lf 900819986133090358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 14967079004) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 14093533220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 129205167055019) (lf 837755296490618908) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140421) (lf 981897974504865868) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 945859282216828988) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 8707908129171172032550) (lf 3359031) (lf 3359031))) (node (node (lf 33538930286629) (lf 9298023796645367906344) (lf 33538930286629) (lf 33538930286629)) (node (lf 133605092909203) (lf 14966423564) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 1044949475577888848) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 114362765934666) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 127558113624156) (lf 1335443)) (node (lf 66524279136309) (lf 95669054717996) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470319301) (lf 76972190007308) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582258228) (lf 129757338239064) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5570453523) (lf 138549404860468) (lf 990902974870536248) (lf 5570453523)) (node (lf 1135012671898615964) (lf 138550143057966) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1135028616763703452) (lf 14966669354) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329235005) (lf 8707709956493916209164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1400995) (lf 1116978477548142608) (lf 8707800059272789360708) (lf 1400995)) (node (lf 57730333745223) (lf 113262180548666) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 909824987639660594) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 103359999082532) (lf 3326211) (lf 3326211))) (node (node (lf 130303739125901) (lf 109961632350236) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 116562057658446) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 1004423676336767044) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293509) (lf 11945836594) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646761) (lf 3506559) (lf 7748479285549995622450) (lf 1646761)) (node (lf 103916399648939) (lf 7084387488397454164012) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106603593) (lf 1826852) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135043461982748884) (lf 891789696731217932) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 134148203937848) (lf 10537361555)) (node (lf 140750441922748) (lf 1135012667535654964) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 12819251250) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 8707773006888699510796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127005875314855) (lf 109956263641104) (lf 8707800062571324244042) (lf 127005875314855)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 105015977410616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408159) (lf 127550328864804) (lf 3408159) (lf 3408159))) (node (node (lf 131403384971407) (lf 7084324435803647606824) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 9150566962934502342742) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 990900776048754758) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 720952) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 10940022812) (lf 8560226096787239862322) (lf 1155085)) (node (lf 68723839311931) (lf 927836086473424940) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 114355585286180) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 9395699724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684861595) (lf 119857706909772) (lf 891816086218522684) (lf 12684861595)) (node (lf 97926681115941660810297348) (lf 981902372551442484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 14966931530) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 1062940778772611108) (lf 2105567) (lf 2105567))) (node (node (lf 15570641062) (lf 756690504405811228) (lf 1062964968028831826) (lf 15570641062)) (node (lf 1053962173196812426) (lf 117661166649416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579047833768) (lf 127550328922168) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309867) (lf 134151559610406) (lf 3309867) (lf 3309867))) (node (node (lf 133602945163411) (lf 819747496258879528) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020456222141603906) (lf 12818571352) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 1004423676739420234) (lf 141303419347177) (lf 141303419347177)) (node (lf 3539291) (lf 111063828348996) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5301985295) (lf 107213927055404) (lf 891820483057057848) (lf 5301985295)) (node (lf 68723570745373) (lf 138550008840236) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398229021) (lf 1004396186532397094) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 909804095509299212) (lf 8389615707) (lf 8389615707))) (node (node (lf 778255) (lf 1135024766928781398) (lf 1062952873400926268) (lf 778255)) (node (lf 113812943986823) (lf 12214435894) (lf 113812943986823) (lf 113812943986823)) (node (lf 1099008067021611204) (lf 15839256684) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 15838576676) (lf 8658067521) (lf 8658067521))) (node (node (lf 8633913990596238000266) (lf 981870486713958428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132727140365) (lf 981901273039798348) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 990896933999181884) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 107763548586026) (lf 3359035) (lf 3359035))) (node (node (lf 11363716799950966136882) (lf 11274911784) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8929206032956583854226) (lf 1004406080392364044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 1098992671106433104) (lf 16443662547) (lf 16443662547)) (node (lf 3309929) (lf 129755928952906) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p32507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471615691c4838f05140a58517038d4a8e05280b28e7f1cfc08052a189ea156494fc4cb0c6d1d6641387588ef3209c3bc529da52a188294dc5bd0bd14a66310929785be4a563cf881ca52700d49448148a52313ec175528f8b26166426d528d819a17c20e0c6f703820432945c0390a3a0c42944c0850102008a16fc2c505bd4a1e266801702914a16156864f04294a0e34484930d890ff616983fca50302e406c527f89e6157239dc7950e7549f6345824ea4f7110450552798a26157293bc5b90b6e136a109c2ad042549d605f8022904b209c41252738a261562938c6db0dc61b021fec60b07f949be384859d0d8549b62568655060210f21fec0a907f949ae168857b09b509461558250a4d3159c02284bd02ce1fdc3b0c7870ec1499e05283fea4cb4974930526398e231942028c6aa4c300c40a5525f895612b41fc525d8a36145c37b41d78236075a92dc1971c6d496616980a507f9495e3458250a3eb1c248fa525585a60ff28cec11d0a26051a3b2d19d0ec9494e03d81b884a70aac129525185561a2c129524f818603ba926c57b00b605fa925c6fb0c261a820e4c2af03910af615482bc831b394c730818d1ce149262718534a48f0714922c5c50b82136a921c43108950b6e16282daa48304640228168933724fc4cd806114a948ae0c7922aa47f48fc9208eab06da3b52920d23f24820dac756524186e248fe75f8ebd07063a8a91ec37f06f60da488b523b8dc61b6433c52398dfa1a8291bc2ab0bfa180412a523586e60dbc8975233804e48b2918c2ab0bfa1804127522f823201240b4522d89d20b82915c38709d2159c1628119008a009c0b4875b05c11e7e3f5879ea45313e435d863693eb14744fa522789e6144c90452258b620a9c03d81b6a4470a44910c70b057d1b2e03686cb006a008a90fc2c506f213a416e521da3361d1290dd2090e0e1bda90cc2cf095e12b418852178092059a3b5c82b0ed544ce89985850b0e2e5a899ca670b0629fa797cf2f09de13ac8994f2f9e5a139c797521589b6189c2d0521381521002105c2a504154846167803701120c420efc02303be0852907c05106b548363c4920b90761d9239ac8330e694826343868509b5052608e8148a40301441ae49f5823a27d289fd00b06da3fda160c2a90e1e0b0288fd13f223e4804888513fa27e0dbc1b68ec4a27f44fc1c38eb6a40f15dc1ae835900361a3426d520585520b0207cc0f90125480e34484930d8d48061ba836d1d490ea62578089075147fe028835ea3fb47f488f83851d8947f61c183891d49455e7619157070e44728fdc4f30ade16928fcc683017a08ea8fbc2ab0d2647d62db86f6a3e712ac15586950ded47c631786c4a3df182c05481e6970f114c1b28b86a3db17ec26d864b0c7547ae272812aa3d3142c01682f8a3cf16f42f651e587ae10b233dc68b0ded19de33d86db0ced478e38486c0a3c320143a451df8d3a0e242c751dd8e2a1e5a8edc6bf0b4d476608a8025032a04b28ebc5650b15475608a81fd030a04b28e9c567031e162a8e8c0e700dd473e365806ea39b091408651cb85ba47262c791c18f36201641088048eb747043ad51c781d201c238cc7191036188a8e2c659042942ee19190baa38704a4296858a8f571eac8e0c82b0f2d46fe094814f008146ee02691baa37b1eac4158744a377012c08651b98bbe176437b51b78c121a540f451b58cb210ea8d9c66d0cde1bda8d8c5bb0bd946b62de81c88be31a242374591809e01ba2c6c2d1235912ce2c884b30b1917ae2f586dd0be146be2b283710b1d46b62bd805b06b946ae25b8532a353028408643a98b8e0ea28d3c2af038d469625785c707591b2e06e810c8d931b2436c86caa13f048484f51a3895e0ea28d0c7550f531fac3d4519f8dae175441c919d907620323d1c82b0f551c5638a87a28ebb0b343ae519b90561d6a3fdc7a50f591f3e38c87ce8e2f1c5c3fd51998a6a12e430d476f89ee1dba3d2c7170f49465e32f8e72a32b163c8c9c7ab105620023d9c6fd0ba91d4e41687528edf0b3419a82e88ebb13f421582ea83870abc0e1471d8e3a1eca3a8c82b0ea11cb63b788210eb916ae408872c8b4f16ac26085a6857f0aa415f51918d120314237518f80f6025257ac5ed09e617ba4fac03902950ae615082b893cb028c0f3463f80c2023a31cc63f098618e24eec9dd0452086c11389e493bb277457a821d13e9277610f822b13b9463672981951f0d462e71b8eff031e3b8a8c4c11d037605e28c3c1951ce529168c3826d04b229128c3cb1304c2293a8c2c2611621460e8c18405082242128c1d087081642c284fc0a30c02079a840d08121120dbc84f508186e60e148405181a302428c1c39080a3030dd41b7908ca2ff0e1c867517d8dc21b7c8bcc0e10219410e08180ee9e4f43140fe8f14825304540944f0b823a132c0ee814c9e0b3c2c8bc8f051e4e07b48214f0ba2fa07e40f581f71e1545ee8bd81f903ee3c02782c1ef03f63c128bcd17922fb45f40f981fd1e0545f678c81f1207545ee77581fd1f8d45e6786902b03ea41f28bbcfd90b9a3f5a7d6cfaf0b9a3eb28bad0790b9a41ea1dbd17722ea2d3c1db8b78a2ef2e4c5b483b1877e0ec44a65175877a0ecc5aa51738dc21b7c01a810ca2e31b7c36c80cf08dd45be0cb818d1ca545b60c681931dc5) (ReplayFast.packedGroup 6 0x4bf416f534da016064c77a534b8b064c929a4c7090b3a479a98ed31d057d4c6605c9318817f02fc0608022a63309ac98c534784b64c223dcc7db0f71203640685d2a68b14b49565343818649429a0c6db0dc61b1a99fc72510114cf637f827526111ede7368e6306d639921c7c7b7071d4cee0b18f7ca6730dbc7f553378ca21bda99ac341266716d41c753318d1e0944997c6050ded06de2da81b6a65b009c035532ba6560e141b98fdea6573f9c1b78ffca65315e40c053278d26094a992c07b0b62496a991c5fb0c754b6e13b92daa6431c4415f531f80f6024a98ec16b0db21b74129810325d94c6e3728252a6331a0411e5317a3de094298ac57102f54c4e256810ca6231bfc986530f8e2217ba986c2b90d464c2e40d878aa613044c03292eea60f02ac0115305826e085a981c3e908754c060e181c90b8205fa97fc12b25fb1d3c3d052fba4161c9a22cc6830682116297cc71124094bde34a8472a5eb166c26d52f388e611c41f484a0a5e301ec977c2b9258e024a0f0c68f018e078412a52eb8b624baa976c16b234d4bae96688150ba54ba6351873b8e7620da973c0bd0d0608f22d5c0db0b56024a972c03102914b8e39c877a81f303e406d52e18a26052296fc4fb05c94b7696382b8a5b71bfc15c52d9818a11c296bc51d061d4b5605d84810cfe1162969d1e10b1d4b46067869508e14b3e17d83ab0dd610f22ebc23d02c2469a2e8c5d70d9a1742966c11125971c1415c46d18d461b442e952c9812a4b1e3978790a58b203c2ea52c39fce0dec73652c180a201d295fc3791cc54af63448470902b1e4c40a52bb9f7e10547da52b9a4d2010295bc7b70e4d4ad62de91a6a567171c8d352b180660102957c4f705c94ab604a87310ba916ae2d58736a5571f3c3ce52a98ec21d0a949cfc51ef63ed49158e5ea4d300bc086471b8e361d02932c4f30ab11fd608087f4a4b7024c2e987318e622052929c5bb0755491e2769298a46b13cc93952338b76179a916c2fb0879489e03e8094a42f16ec2f752159dde13b478052078b7a07128fec0a90c1607a28fac013016547c635084e70d45070615781c0a3d7046493441df855a077a8efc4f92429472e16291caa33313848cc41c7823a071a8eac2af248d463e08e9264a2af0474949484189ce477a41fd1fd22ad18fe087863e907b0dd491a483b870e48ca41cc68723e920ce0c9925a90630a9c929482d823a489a415c2c52459209e2b4921690431c442f6481189de47523f6c11523d51fae16892068fbb1c1c8f84125822a049215dc2a1057506de15381b682d304640b441678232059a1a8c2c906a11e56089918e85e70b1c17942f9858e0be2106c2a5041904d608b813483730a9c0dc41b5854e06d21a6c2c90699083e152820e84730a8c11c412b822a04aa093c115024d04b608a812c83b3046c0ec42b785420ada15ac2a105690ace15082b285bb0b1416e42d9858a0b62170c2c505c10f8e16583e285eb0b1c17a42f7858e0bda1efc2cb07bd0f9e16583e687c30b2c1f04459894a11621c7c4a9071d1cf63ca873c8f271e543c947318f2a1cc2080c7ed02011ce63f687388f771fb43dd47878fda1f72397c7ed0e5d003e3c3800e8e9f1e1c3a747258f0e1c9238dc7eb0e351f9e3f587e68fb31fac3ec47c58fd61f12391c7eb0e45203e408880e8eeb209c3ba481b906620c23edc8330fb51e0641987808ee720cc3b9476390661d8a3f9c83b0fe51c7e41d871e8f6f20ec3db477f90761dfa3bbc83b0eed202e405881a8fcb202c3f247d790161f5a3bec80b0ef91f8e41087e28f8320843e047af90421eba390c8210e411f4e41687d28f7f20b43df47ef90561fba389c82b0e251f2641587c88daf210436b47f7907a1b5a3fac83f0dad1fce41c86d6897b1fcc25e47f18fe212f23f7c7ef09791d0e3fb84bc8e831fd425e41018e82040239ec74302011c7e39e8100801f1c7c007471b8e36003a389c713001d4a9e21392a484770a8c11d423d854608f222bc4a508ad0e46254839086970b241a5434f85920d3a1a4c2c906910f9616583e4a5230b34948528d89564a3293ec2ab24f917c625585f0a4c30474930526b823e49aa92bc2ab24ad499e1699266a45f15a4917520f85a2483a909c60b242547fe16891fea3b313ac8ec51b7824246da8fcc2a323f148061689200a3d30b1c8f451ad855e46b28c8c4932321071615781c483970abc0e543ad895e0eb20bcc11f02f105f608f817c82f7047c0bd42eb85a20baa174c2cd05d111ae255846a85cf0b3417352a5859a0baa172c2cd05c90d86168836086b70b441ad435985a20d624f2c12113c90e9e25783a6874b12bc1d243ab895e0eaa10bc2ad042d0866156821887f30b4c1fc425585560952127c2ab049d0936155824c829704740a54147823a051a0a6c11d029905fe08f817ea313014c8c441e38242078a0f3c12103cd1006169840087f70b4c1fd4145823a0512187c2cf061d10f6256843c887712b421d4215855a08520f2c12103c907a609081e88303047c0c04311859e0c42186c2cf06190c26167830886170b3c185435d85a20d721afc2d106bd0ffe16983fe886f12b421b4439895a10e2239c4ab08e511be255846e88db12ac2364471895611c2945c2cf2515497e169925ea49b047c92651b5895a46d28f7c12123dd)) (q (ReplayFast.packedGroup 6 0x1d0437086ef0ce6355c573474183a22bac7108cf919aa333c3a08319005213e415682af02561d343a3879f0e2e0b7ca0284030cba18ec2659452986f134431b4aeb994a2bac6268d1503da350a575cca51c422bac6398c5318820c6461b8c44989317fc052842324a930de15582a903de07ac63d8c490d760a6414b80d301d6039c0c1819d18da2f9461b8385004e0b749b2941a95d7388415582ad055e0aa40148d1915d607c40f687411aca328469f8297030604a43a38717006205346ae8d470996501432e922899431aec69f4aeb994a388469d8aeb1a661d0465080291a4e04a2650c2ab0552060ca128ca1030a4fd46874d27863213e43a687470f3e1c5c16f94050806197431d86390bfe1ae4693840b1a59346665281f5197d339e9a7812a83a3074465f8ca585560ab415781e503c6132c009814c95d70aac1568d19284237320e8c1d119f112f6027818083a7011403441d19876333c710802903a2371c9f7814f1ac207b43f687470e2e50143328e1a83a3074466d945703a6159c64d41d383a2336c0e985f909791d0e38b8532897b12f43a0c14f27dd12f60148e21055a0abc018814d0992516c094874d0f3e3354673831905ba0e0c1c38cf328662fca0e9c029058a517408d82ab0e861d3c9f7814f0fda04a40f6818303122bac9268ca483a300a4162945d02360cfc1b6856515d6074c0e887410e8612f43cf874f100a470c16e545d855a0abc280945295d71ba415586f3055a0abc0c1945b099215f40a6801102f1074e1b680291c4204b43a6879f05ba0c6466a41d185560ab40e981d115d5516e15582af030606240bd8c9aa8b313240a6545785560abca2ac57b00b60602a27cc81055a0abca2784bf28a700c40a654518ace1fbaa27c2e919020ab4157944f007e0512a27c031190151362b4834ca89713241ae544985f20f8ca23c7cf0f4d511627781f50255510e1d88b55076a250a718c6e9020a107c212846e9c430ab41578e178a3a00e40a64d579aae38c471086611c2d38c633286631c61355e6ab8d5d0cbe3592a20c54f0ce150fe2b791fea87b13dc953543b808e50e63a6872300d550de9a7812ca86b141c179543388b647faa18c033061d50be0248569069d50b6023806a85371afc076829aa85713f4a15461d8e96202c30e52af86724abaa15c425254950a62b785a0a84f13cc9fc472d800600140b4872d03b1502e15582af2815509615582af2629508e0738294a84318040f2541f84ba2ad2a0ed33f00d5506e022806aa833014403847218e421d229fed3fd0255505e2ff941589ea18eaa09c0e9016550462ff86b90c79260e4bc897704be260aa07c65f15cd503635f8298a817013c0bc540989fa0b92a03c6e10dde19e2a02c3190a0e4922a01c5f9013e0f8aa00c6e10dde19d29ffc12d27fb1884405874aa7f71a5c0698298a7f30ce417453f789fa4a929fac6bb052d4fce4eb822115754fc62ff9266a7df0ab415793ed80620512585c5b10ba52ab65858ab704be2ab2585c26504e22c2a9f5c70525df044c97753e980520b649f3d2fd02514f9608f811d03894f8e38685510bd14cbe304932ea7c31a04351536d80464a249b653df80c6043c06d53dd89fa0ba29edc5b107861752999c07f26654f6621d93d78db61bac2f453d5864a49229e9c0cf0d2a11ba9e8c7070c5e19d231fc63f279f4b1c15d53cd81721a0411d5251851249429e5c28d057d45ce36e91730391083632380b504194f262959018a78f1de43c152e989124ba29e2c4f105bd4ba613592e8a2673bfc0ab90248e6f203c39b4bd197a244cc53d53c3890211ec5dc53c18c8a08329dfce6f032a3bf29dece5f032a3baa5e8d13317a216245c9514d906640928a4cef9203606547355117a47e20f488b8387229944ae8a48ed106de44aa9ddc5870b062a0a9dcc3e9086d4ede077924f018205fa9dac33b0abd4ece4ac83b517514ec615580c302194d5e04385bb26ad4ebe061825295eb1b64347869315ea136a9d6c95907762ea29d5c5c701120eaa9d4d2950c354e9e0c38c3aa74b3bb473081871ef94dfe05a937ea747096c973c16325cd4e869c38f04a73f013c9ce5363a6c60b729cec57102f94d0e1459342a7334e644ac539b8186495a9cccbcf07822e529cbc6010c754d2e0308e36a44b1a0c912480d821e1bf4031934a8ac31fcc406455f8abe12fc2b040f9821e1cbc39c80f8828302140a081c8a2e31b648b8538da71a03240f1539580a201ca9c9c4f90c6d4dbe2e3936ea71b47bc9c681e4a72319fc3515371a6e203629c7c9b509122e529c6c60908dd4e2e37191b704294e26109865303d147e60e791f8a70f028c0f15385a51207229c1c2d305a211b29b7c089039148960b1922526de08f29c0c60124514dfe323820aa6fb0ea492692b2a6f700ec9bcc0ad00454ade95b8094a6ef11c49bac10323454c1636d9304a6e71cec06d53718e721e129b7c7810ecd4ba605c868125d2036a9b6c16d234d4dae0e68214a62f040c2385171819e4c5c8b85369826208747a8531d85024c729b3c16b2567022495953658e4a1e829b1c53526c31c5c3cc535f8dd21b1a93ac4af0756043417f9274a6630aac998535da4d2008a9adc2fb074944fe89f8fe0a6b31304268863aa6af0bfc1d5535585f60cf29a9c2b901b64d4639c8790a69f) (ReplayFast.packedGroup 6 0x12bc6548caf196a32dc65d84e3004e0dbc229832529961e5c3d087990f361e8c3e487250e2e20146999453091a12dc25d8ca3197a0f7c30080a303d210c41298cab24524a2c61c865d18fe054c924409b884610ac20184ab0136035439f8d971b1e367c229883d171d1cfe67b82c510761e6c40287a10e4a1e5c3d18387004e33f426f8cdf091b011c2b28d33069e12340ca8c64891b011c68c40d58956379c7158e0f1b4e0dbc04ec453171d026e211842b0806017c67e81070956026c6288c7118ca316c2718027070a52c422980470f2e1e843ce87c90e4a1f94a298c430c02028c0f4823f01de312c06a806b091a09ec4bf409b89f233f4a6d84030856108c644805f020e12ac077809b1b2e363c6cf8d6b08a603544d9409b804a139404d82df29620c9470a409b804a13943cb87a10f461f24392874f17f604a40ab8d4d06de011c03587731b0635e4229860f1a9a514c1b78047069601ac1a780690976043c03e83e50136027439f877381aa356a39fc4a317b207fc3b9873e9913009427284ad095e0644a6e8d6b1b0635f46bc8d7308a652c43cb87510f461f246999453096e12ec68983e507be427c0048431040635bc94594831911537627c94db8d7651caa6cc4f117f546563009194a9af12ac257920e87c31c543e483e307c212e41a082f2a9ab12ac35c849c85ef00b428582f6a9a700cc90c525fa4be130c952430b895a12bc18554d1842e427a38cc7190f39313625f8c4c861700cc196830aa99f1ae42558429092d533627d92a6a9970dbc17054c989f6531e19b82e8a98b1084a5054c385c24bf45fd4d3b831e34eaa60c4ad095612bc1ad83590032134420054bf884e1262a5ec6df0dda19e2a5dc4ab095e016c2bd8360a9731af424d54b7895612bc1ac84c1254952d625684ab293552ce01493e705c152c61c282e0836f01fc0db54af8fa61e62a56c4fb05d152ae2568953095a12bc5d083b517114b1696282baa95312b42578ba117820eec4a952c5a58a1e3a985d30b0d41529e20184072942306aa52c0a50801528e2e585a2a94312b4255949ca93f17fc92f549d814a0feaa4dc2d32425526635f80eb09352fae604928b17d5525e25584af292b15bc1ac549380660c2a995c695019e094a986c6ff0cfe4c323dbd32b0f6d524608e815ea5af00e496b548f87920eaaa46c70d0cf119ee384867aa9174d842995489864a138ca43c66502aa14d2a42c1830b51520e0a981349a67011c1b98d32a9031444186547f847e4932a3bc00905f10f5e1eb847528ed51f60fe8191025951ee32f8446a8f31a24235547788d6114c1b98b7ea8eb114c5bf54738ae206742d454718ae21692a37c56f06b951b60c191faa8d7186c2c1852ea8cf15ec1af5463870217342c55461852606b2a2ec497018a1282a2dc497094250160628472a32b08fc0f44c2b808e15946154dc78ace063c9204d0f8d161b0a615c3750699309e18b8c1d870e0b7260bc659086d302e26084bf07260c34008835c97fb00cc1884bfb805204b25f6c0470aca0dd48ca834c83b3027c0f881d928c204b2003cbf9000e07b45fd4133a5560b82003c4f1005207440038423182e17e404f8bfb040a0544a314007800e2ff40058c230266343ca2e8411183904ce61186e9020a0cfc23893f1182e102c6e3400b85560aa4075945a800f501401484f1025a1d148cd876b0e9a1e7ca33813318162fb4a2b811f1a1e1e8c3a881d10dd21b8408286ef17f608140a8800b03ae12ec25c85f30bf204d460b800705a6499c2288471069e0db461584f90ae21ae457584db0b4214ec33c400b823e07440058009013e04d460b84b70a02142416985ff24ce309c22884f5069e136c1b685711855302e119922f1816307420884071846305c2ff946988b6499a099c02909e2501409687450ed61d343cf9467058a04cc01484f105be0b845f68d0f06da0dac1b18c2b1846304427c86b90ae216842f08c27064a3072a33c403084610a41708c17184617e404f836b03b208cc687429b83420aac154829aa8cb13bc2fb94638256075ca30c76b0e894d4e0889352a8bf066ca05545da8ba0aac1578ab11512058c515545d89e200a4162818328b9514e04f9452a8bb04b40998744a8b71af414c54538bf20f92a27c6b9284313e431e413383a2045c15582ad055e2a945588a8903aa04caa08c36d0aca163aa02c183030a064c5f69425185508be102822ea7eb15bc2d451e184be28928e1c4f9282120a63c988289c43202c4034e1b8e060aea6e6c277148d371e2298ad89b430e0c4154d6589a218d26b0c5670b153576008807298e713cc639416585560ab49c34133826605943f74d578cc218826a3c01900e1350e0ca81289a77159c4204d3388a60d3a696c1271a4f47842c54d158a0e173468a4d1980d612048d74d15863a14ca396c2330e59343e5f69457181532063fd834c98f704ac97e82dc83a3320463d81d099ab17848fd4ca583f604aa650c1ad034615c40c04c7b855a0abc0ae919c98e717842ab4c6da33605a2626c4c90b510746a2781d118da13942718c4c98db36842788c7283a3513c0e88c8098cf13242d04b0b89f218d426885a08ecb2c2c3b2883098a715bc9004aeb89f21ae431a474181a612820e8c1d10dc21bbc3a0867915d62b9c6398c450cca319a3a0c1d115d6))) (q (q (ReplayFast.packedGroup 6 0x336428382f107120e1c67b92a719a50bc616584ad095612bc5328a5f14c60f7417883db0e3532d621394b6960f003ca5d8c9e893706540c38cbc891b525c007c00f187e12340128cfd09ca045466f8d03032a2c1c1ba8565008e2f6424d8403084e10a465a4b079a8623660ab8cc6891b009467e84e5299a34ac66988d90f421d3c6988ccd03222c1c2468d0903e22df46604d3189565262583c19103fa123246cd4cd17b2533c67e8b071bae37a420788d89a5733f42018429299a00946698d0919e20c945ec8ceb09ca197c2fa929903f6331a46cc2df064a236268cc38d05ed32ee2558497093a100c06982e126ca01aa04dc09b0f3132d616487450e9a1e7ca658d971b520d1c2fa87ee893712ac3a687490e462014035858f01a61a5c24d4caf895e0f42654c4e50251328e3ce87d72485325e6e5928b192d325607584ab085252e2649c57102fd322e19283231be12f6620e94a0960f2c1c67e4bb38a12141c5d1cc352516315a5c6c32525312df63008904960f23641b7832505b92416214944e91b3366c6ed8e231c0a103ca654761866e0f5e25783cc822f1af431e400f801e0f5c08b876111b20dcc36f86ed0ce22e5246cc00f19fa1c7638e8b7d1c451d8667e8de911b21d8432f8dda91b31b7c37686708ec333f46ed94c51bae1d8446c8b6b063e0c2c6d748d9895a0ca46d7843117851d866e9837f172912ee25684af0a12141c646928b1b5d0d1e25684af0a12141c645928b1b15045e1eb800f19fa1b7c25686ed095e19c425d8d8f1b52366c209865f11b2322c1a38453022e365c189831f0ec2362c2658308868f322c25686ed09562ecc482842d2426345c10c8b07040a351208bc509022e197c27082c908a6365c3b083470be61fc438b853502a6314246ccda91b36197c20984e1059212b425584af2516362c283831f16d623642298d9705a6484c3b08d17068e17cc08d87ef102e18840fa8c5091b312b437684ab1766241421692130ec2132c01f821524c112ee376800f0dbe19c41eb8cfd171a12ec38ec6610cbe356225dc02709c62364a5887990e2e1c7425d4b91895a12bc649928b1b752e3667e8b8d0a12141c3894b8d99fa388c01384e311b252c43cc87170dda1b7c33884bb16fb19946b348d9882e1044711471d89c612e428485070e26236420b871c91b3009c25684ab095e0b4c90994a1080652c43ce880b0c4223649458d1b03ea315a46ccc8503ea30d2389c4ad095e32649458dce89770e1401384e3058a12b425587131bd2388c20894b10f2e1e8c25d88d905a6484c69e811b0fde2e441a3c4af068e2ea246cc4ab085a38442298bb28ec312b425594a4897712b425584bb0be634cca528e108e27009c271841729621e5c3ce880b0e261c762168bb68e27105c27182c5095a12ac1699213014a10042f984d10986186c31086970d3a1a7c389811503ea1fbc69c8d211a2634ac2b48325194614bc0ce94a28e27138c1628c5b18f231ac6218c4b064a046c29787ef0b9615a42d1819d18710f5e0078cfd095a12ac6ef8e2d09c20f5c20187130e3a367c3b08e0905a6484c6988e150bee0c9432f929903ea31c23b0cddf001e0f5c8f2871d99fa38b436f86ed298a38243388e150cbe1c7425684ab095e1cfe5df8ba306822e32389c403013a000400280271b3e53141858e091c2a37042fa8431063e51221ebc3d7004a31c21ebce2d294238242fa8cfd09c2377c023873f07ae4a446cf840f06de12b425584af16fa2dfc5b982e107ba0d1c38987968e7f52847048e2b06ea38b467e86df0dda19c470a84090cbe2e0a1ebc11518e1027625684af0a12141c64a928b1b81003e007875d0e7e02741eb8d9e8e271e8c164871306990f5e1b7802719fa138ca4f8e09008e0b2425684ab095e0f5c5be8b7f16e6236417083db07ba0d1c3cb87138e261fbc01582f119510f5ea4f8e09080e385204ec73f0dce02741eb8bd90ec12fee255847b171d2f66a4f84111c091d861b98b8087af102c1eb409d86e6527c255809d1b2d1d7e2b885a28e7f527c6eb8ddf1b1e102c1c28b808e3b10c41858dc0891b1394012812c81ab114ca29409b8e2e14ba007c40300be33f408581070856108c04d805d0e7e003c06a818f0ace12344bf8231248248ac3af8d971b1e367c38e8d32891b159c26f80450232108c215840319ee0e242468dd71b1e34842fc802705c21e5c3d087c917f512362468d9708a634cc3d887cf28a6345a246c389004e0b843cb87a10f361e8c39288050919003e67e84030856108c04d873f008a04643b08e151c12377c6cf82cb0ad2138c013836f05c21e5c3d0919b0f922f644bf8d31013e17e41f1800f0fde10c40158ca98a0248646e04bd9846249040c38c708ec333f4201842b0846026c39f80450232017c083810b00ba1b9c36f86ed0ec2375c6ed8d8f09c6009c1c282e10f2e1e843e48bd909762fec690860112fe094c644c67924512fee2118dd70596376c201809f07c6003c218802b1b5e486416784cf26f12f663e4919b0596011408c8bd912fe348404f85f907c6003c3f784310056140490c8dae97b308c4920818718b51d862b48bd91b2e114c69987b50f621d843e794531a2e25fc1189241030e31425ecc56906e6138c01382e10f2e1e8c6998cea92ff18043b9c0a303d11cfe37384ad020e) (ReplayFast.packedGroup 6 0xdd471e4e41870e0db4720536586de3a7a9abca6b1482097c5254a838c321854541533580660c3297fd48b05b91b2e08e86ca99230f0c6484d2d89d634b20ecc5f903b118fe089863ea5e34f949b64af58dca2bd28f5c18f23d5077e26b81de9803044c600400782ca001a25cc02909712c1e2738b0699cf138c6734c27804e309a975c1f528c94b6e26f94628ecb16c43b25299a77e4092406c3c11019498e38292eaa4bf044c978518fa7de463a6a6c50d1a9932162788c849a8700946a15249804e532a33dc2ab0cf549062849488a42713a4a085173810a45ca03fc07f2669116605e84589c5b13c47164e21831e38828e1c41b2385483613992cc97f712145fd51e58b76523a8e5c26b279920ee08892da858b0b1441d48278232209a8c8c19f273d43b621193f0a1ab0f249ab50cf89564642716c02905b938ae14b829f01860952710c0451c2b159c0b34e0f88b60d7a704d30102f1377e07580b29b9746a40594dc181060e9a6d7c6590879367e286850f0ded08be0a881ed045d360e27b93f89ac713dc174420b8c8a082a6adc04f0096469a6acc0c508dd355e26684c50aad35362b584f309b5352601b810c87630ec44a483b916f135066a08957077a25226a0c3c3077e2e4a09ec13d042d3006159920d1061001e0038c009a734cbc0f44d2b8fc61f32694cd2907060db48764d29a1aa0dc48674d1b894e2f0a68ac25904ba260265ac1cf03fd32ae2bd805b09260d7a648c07d259132262df84da872301f41dd85af0721321e02c846306bd321601494c299071b7437286c0981f1c1c33845d7816e040c2eb4beb86ce0e345bd4bcd9c2a106492f4aa58eba2a925d9c00f18352e8e0cf8072972310c4a014b6181ce013c0cd806e95ab4d849ea4aa585e20bb42908cd3181e045456a8aa5067a1bc436f84af0a4217a41e84aa58dda148436f867909c6303c5b08c6b1c3e35640148157172237c4552921e9723148465a4b618a4232d45b0866516d52d8637886df0a42179c2568d551ac6354421885cd16c12d8e01f8b62971b180431b4aa58f321c5c68a48d9a7e62a92293c4811361000600082de8a4b0ecc5014523895a12bc5d143dd85161b121a3c0a301650bc666c84af095a4a2c641409d809e01c2002c5090a0e001429388d9190d001629085010a12141ca698bb3000a12c4643852302ae14940fb8713080610ac2148d6f0c0225fc5c88347013a0bc411f832507ba32ac1c1818927d1236600281ed1765149e25684af1909149600285070a1214840078beb176607b40fb8d1b11b235ba291c00503f62eca25cc4b10972148c94c82df0a4a4bfa291c4b10972148c29393fc897712245e643e581d21262002c5070a122e445c68c91000a10142038409013a0d1ca158712800b14242838b8d1922321c2908bb302ae003c5f58b910cca1bb436f8679096212e42558ce7068e535c25d8d290e26322440b881f0f921d3c095800507ca114c04e80e9297d34a627e842b05ca00fc5044ce780520c946734b8d976614242838c871722199425884b915aa5314a508713068e100c0148b8c990b346c9458c84992312b42578c91251636da644c4b10972355a643c4ad095e35249458c8697d712b42578bea987f134426185a8977f00a46734bb3895a12bc5d94115822a30fa4fec04f02f90bc636f86ed1911045608a94cf19ed045608a800f17ee27f417884ab287e337a4fecad50dbe1bb433c8d5503da07dc69493811af1236605183e181ce02ca178c75d05e2114c67e84e5095e34ac19883d10b9623645df845319fa27f41b583471b36362c29984310ff20f8438a947693fb12ac01f89fc9a5712ac5b242f188a6003c3ae8bf7022a12ac1788b649a1b12b4257949285e312b4257833d25162ff46868cbd099213e437886df0d7606841784d0d8dda53425dfc40b177d32f665e81ed03ee344a65ecd4103e234325dfc4051b350456a5e8114868b102c1b59474868710c45df4115868a33f42728ad509f2003c255875d17ee50fc65e82c5005204ac3a2874d0f3e0b7416f8403299e18ec2f9811506d6102c6eb411589ca045404e8ddf06861fba65ec4ab287e2b546c78d97299e367c2298ae295ab108ca50434591b233f21a1c4ab095e0d141a18ad499771fe42974cb58de21b7c25785e90795303e18f83191b352fc65f894bb181d325e38a91e898e3046426f945094cb079c12a471b9bce114c70742f18bde168a007c00f292e0bc2246c41b293d0bc624682f1001e52ec67e8c39192e31c45328c51298a31946359263196a1c6c63e4cb589be197c2fa8d3b1c422c1a532cc6b14ca31f401383890ace063c02284df09560c9420891cb05ba48ac3cb87a104621f24392897f00d6310c24094531762108c6324c97a97630e42b3818f008a137c65a8c51004e0e1c6358325192d16062c0852e992f472c34b8cba960f1a7430d4a65858a105c69d91c110751c6e21594b6891b0bc463c43db8bea1882178c00f19fa123458382f107ba0f6ca608e0e87bb12b425785090a0e325a1edc3dd2976126c2728115095612bc1ed856306b10f76a5d849b004a13943a2812902ae358a1edc2cb23361fbc92085f90bea08c469c897f1c650bc65838567008a003ca5d848d0936009467e84e5022a017c0d384ab095e53041ad835919d6004426484c12432)) (q (ReplayFast.packedGroup 6 0x25744fb826b13cd5436a83950caa9306f4ab350aba1060c948554c2789d2309aa67c57f2a91350e2758d42a9131a34a6753fd8d1252221f5c65107d54e6e32c8216a68b14749fe516f85164e6a8b2c3c326892c067e18fb506323eda577d16f16d5277e4ef8b0115de2cca580c221045a2c02577c22515dd3d6e7ad81511df93dce8b289f88a1b17642864f3f82a63d4276dcf3f02ae055476d4f3f9e7e05447b9557387020d9c73f555d9f8a3ed41c38e5ea23f145426d4ebfa23e3afc1bc838106ce3a8a846d08d2aba0de41c08e7aaabb3a041c39082a11b42b4846837b1d15556e8948ecf06de451a76ec15502ae3b7278ccf6d02a63c62aa5c38506ee3a02813cf692182054c78a4e9faa7a198c33290269cab395474f518d86ee0d947ef518ba31655748c681871ce145beaa58b58a23305643ac878c9cab45bc72a4ebf9d7e0da41bd91189d7f3ab41b18ebe9cab556c71d81891ca9556e0ca955a8493015c12480a701a1446e88d9571870a3b02ab7cec122720dbc88d556d9dea4d3c7f0556b89e61692ab4c515073a4cd2ab3c0312aa53ade1b58eb6aacb11fc5d84c97992e1e5a63dc4f1005231eaa1bc029286d558e1bf83851fc11496508852513fd558677a900902a63d5a954c517028d209e2b492a9104d557e2b285671f1d277e50089ed0446277aaaed18b03124632aadc18f032e3b922e9c5d3259555664f989e30446284a40ac1571df1174e40a85d2a89b0124a26496f949a25bc12e8a42a51b4a34a37555789f653429a7d4d909e200a49a75555a9b24bf471655538a2e052290ad21509de13c47f655518bee188aaa7cf830312406aaa6d00b03123e02286c50d09e6156aaa5c44116bd45ae47083bd1211459650984431415457e8af8407082a45928afd16b081e457a969c19525a554963059524aa9313a479755459dea06547334ff5aa8a55247fa83171fd1552618f83251fb955167f88fe5063240627c3cf872a8954fe1b383791fbd45b68b6953f1fd20c547fa516d9fc23fbc18c90089f0f45b47c381851dfd551e0c5916f1f0d55167be8fd903123bb272bc1631cad3e5e745836921453a7674e81951e453a7e74f8f97030e3c92aa1c01b00e9550638282ba8e4313c439045d38e0a174aa9fc31d06463f72a9ecfbf2032198480e553b902a4b2a0e9c18703a5538e93e94e324ad12ee23f84baaa734c0c24e5531817211d4a9854cb8526480a91fc3eb2995082e2b9839506b103de10580f70475445e24786c0907b48fc88b883d07120e1488c553784ca2c32a9ac11f03451fde0e787f70f02472aa99c02d026954c69ef8b309333098c1328998aa5f073c59255178e06545a3edc4770fb554b61da8ba6a2ab42ac32f90aea2a7429c8a99154aa5715ac2d055298b3e136aa93c15f00760532a92c0a907fd548e00e8070a9471baca518c88aa430294216551f803601c2a8ecd4703d1546e3758436aa3315242cd85eaaa2f1bec5a34b0b8d722c2aa8ac4f90b4101760b8805caa271c1415b5511839e2bfaa87c703056d54364ca8b1304d62d1a9c7d38f17a543ae74c90eb06de434aa85c515062154262ba8180931b096413782711319541e68a8b27131609f45595505823e069aa81d503121d2bf61148afcaa0723ec22188d6a9e7184489854eb891212045c75351822209bca75935101ad231e12a8298912b15cc1ae485d918e21741378894a6031bcc37881bd037e4c028e6c6f30de253cc5b891ccaa03029c12081e2a9ff00dc18654fd839e4dfaa7dc057021953e628a9334a9ef0b4c166842ca9eb19fc24080bb0e7553ce2ba817aa99f1244a6754f18d7618f2a77c6dd0dd65102a76c50d0ab553ae088826f056d53a635c85a8a9cf4cac24c45c9899613442e447db8952116434187da8e77036439d924a92d325a44b3825d144525a6137825912d1539631b8f04a9c7032c0be5499890e5262a70c3990879537e08e812104311f6e3ed87f6a9bb14342ac5371a39609ac05c9370a9b714342ab54d18ad61692a51c2fb294532262e18c88a6cb43bc9b290d8a99f0fbc6ac54cb89b6530e16982cf086d52fe09082d30c16136a442c883110a136aa5ec229137129d653e844314e952e60e6860ca96317fc31d43eb87d610eaa52c6bd0c71528e1f58436a93f111459d4b7180a605f25aecb7116ba185456347b997361854567407f88b21ee403f54998d421cec06c548f8c322b9a11cc6810471454e3309152a91709dc4b8548989264b62a41c06312d951de01983a6a8eb0b5c2428eaaa8cb11c423580c924a9208e40d8822a6034c04086546380520b828c0d1811d1639ec1b68e7e825700a4095472180521c829fcc0a727f1514e3ed878a8e434f9c71641d3804a074c3908128a72302ec9b993909383018c4e05451883a504aa24d28b2422070a79ac30d010a070a796c0c101960a72725cf2d1c960dbc79a5411819e09529fec03902914c06081930103854fe612081e8a7e7073c10553f18dba1bac33c46698df6184c3345381a70228f410d8a50a7d3039c03b53cda38220aa3aac7550f5247a29cfc7970e2a0be2980c24500ae4c029c0c21f045228ca9b6c28503d13ca624a807694e728ac539861314e13a4e36e86eb0ce13a3e19980332901291e747827104b2291a747ca3f04ca294a720ce9306da3a3a71ece411e52) (q (ReplayFast.packedGroup 6 0x2d2e1be8d2a94bf12a41b395d7078a1efc3d642e3805613dc27d83af19de17ac17148038952129c5d08d1b0b761c342f342e394be341c32f802b1006173425484a705c62d3c5c58b7b2b562e62171cd07098200ac52f82e3100617341be836719ba33d4a1984a716d22f04196843894c71c54a1a8db8900713ec68047fd8fae1ff2226c65f094e11323e2c4a728f50b8e27d84a905c631dc5f385cd07020f143e187d7094e31a432f844c85c713ec26e87c5100613ec61684a5094e100c1718a630f920f7c60c8419184a0df45a583e91699298e20184a70fa251ec60f4803985a1734173832d180e307c3e3c507286a197c38a8cba8f8b13ec26e8d01095217341c08195078a1f1c3df87c50e9e200c3ff91d90b1612cc25b86130a5d297e01584f719f5295625484a714c629549aa8a5e8c33055c65244ff97da18648ec402b99a2341c01584ff17bd57f61bb8417175a57f416c55ff86ee38a2afec7990f7e3874afbc4a906f217341e24bdf97be1374afb837718de00a470986a3894e105432f86a305bd57de26e8bdf0f9f2eb467744ff8056341c5ef84dd09fe1f3c1bd95b68f9f13fc6838bdf09ba2f9cafb840f07be1f3c3ce82d906c63164afcc0e9283157de6838bdf005613fc5f384c109ba318ca198c5906c656de6348bad894e105432f82d90d4752bc22344ff805614846838bdf0986130426e802909fe57d4afc86a306c656dcafb81fd175a35de0d08d71286635daafbd5b703061a8c1b184dd005257d426195f7286d56de35183632b6e57ee0748076ab6f137401495f509862eb2351c4752b6e56e42e595fb09ba00a416e87a10e9e15fc36980f501fe1b3c0c1859f29b2023c0fe872910361a8c5cb55fb8b4e57ec03b8bf4abf712942498b8eabf313745ef80292bea130c1bd82dd0f2e1e8cae98cdd2bda33a2ae9c4a9094a574a5d6cc192bda30325cec415082e384a015cd0717be00aa5abc4a9094a129c5ab8b9d26aa2eb2af9c41d24cd00ae015837909ba57cc3cb8e2d05b2105463455f38f9257cc20783deabe700ac1bc87a32bae130c26e95f705b257cc3ce55f78806105420b8e131c0651a46ec55f38fca1f5c25384491b92384c7018dd92bdb1074a344dc9894a57a2015c4dd2bda00a4afa95f31c5a1e5c3d187152bee13cc706802b17c6131c26284a9094a128c052802300860d2c6f2805900aa0432015c4a9094e00ac01982f51b9157deaf68e191c5a1e743eb84a7082a1122af9c3772be557d620795f4abdb57b463a55f386f60d8caf955f585be4aac1ef55f3898257c42798c291c4e378ca198e0aabe338a46168de5286638321efc4a5094e17d41ef55ed89e631da5efcbdf2bda57be19183211c3157b65ef95eb9b460c9c6cc4d2b894a129c2fa840d2bd634ac1ef55eb894a1a74206848aabcf014401155e3881236625efccd109e6131c26284c309ba128c19083152bc6579c6dc8bdf18d23a3c01980292bca380caf582e10806105c9338e13014a117c0118083021957ae0198bdf098e131425187970f46575c6ec839f014a008c02c810cabcb1294253840f0bea579441555e98d3a122aaf3c4f31c39579695583deabc70de470e55e18f921f42aefd4352bbb1134aedc7d70f4d576602580512345575e25484a50aca0d22aeac40305cd50d625484a72869574e023834aa37f1d2c8df47e18f461f82ae8c0a50045573e326843aa583039c96055b7895238b4adb83c6ab7312a4adc41d78bf2075aae6c40b1909209e2b2834e8233046441355cba8862d3aae4c6270c5a3222ae3c2ad0c9e1bda97ac59525e957162b885a8a8cf016ca3355c180725702ae1c5450a76136a4b3c01b00e524a64b3892900ce24624b3c06300ca259aa41c0652905570628e830c825b487409655bf8caa10f2addc5bd235a56ec0e2548f899213042ae4b5d96ba25cc561861316b54ffe27793fe92e71844a4744bb94d212ec4b946078c0e180c37b55bd8ca21bdc5c2c607086d2e0e5c28ac90c262e0aaddc08102fd56e671695b7078953fea40851129fe00e48d655b78f821e6aadac5fd0bf61bdaad9c10f04fe018406d55b18d160952ad7c11304b60ae2ad6c4f30aad569e6638cc3237154a6325864909b542fe2cb9528a163044cad35087a16242fc2079086a55b044c03e87050b5e0eec95655ab8c9a48b2ad4c54f2919569e9e78094ab431504ad055a58c5e303aad1c355075956862a59208ab3f1c1c360559d86624ac2acdc01b06bd5666326843c9eb7407481184111fd93cfe79f8f5b02ae055476b55978a321bdaacacd9f0aad2c665568b18ab2702ac1579289017e0432ac8c1851f65563e9f28023251200c40e4558d823a072aac5c0150081174e08985d2ab13044c15c4b19965e096458c5185a79e024a6b2c4f91aca168a1fcc5ff07f1290e8c2958914560964521558984da096c5585185949a461455d5587ab0e289c524827114b9561eac38ab704ea2b1aac3c26d04f62cba96ed2dd012d561626594feab0712fc26485a2ab0301040178033075555fe1dd93ea9e7f3f0c79f8eea806f0c3c01b91a2a3c3288c8f08a2eaafb15dc1ac557b851e4882abcc6e50db217a2999c6d90dc619c28bbd1771f9d1eee2a2853b24111da60db93330f761da2abbc53f0a924822552caa519f955d62a8870d0bdd447e167911e93cf) (ReplayFast.packedGroup 6 0x1bac64494b926e1357e52a86151696129c1d78439175e357c1aa8dc09abf2eb430a84a708722e246af91e50f8d38661e089529abf129c47c88fb010e4de252ac615169600ac25184a7075e0b4c52a8e1911f22ebc1f883ef19120e941d5835508ce04249ae4a5585a62e2c30a8bad1696000c01584a705f60bf447c8baf07de136c1a98b89066629525c5c615175a2d2c01584a7075e0b34af88d5f17160bec17f88f9175e0fc41f7802319120d5404191a297170b342538e1911f22ebc1f883ef0832322463b83ab06aa2e2a70cc3f307d223c4acd4d5fabe22eb40018d070626129c19c8e191c160f7c3e587d3088e198c6af55f18056100c95255b78192008aa51d4a3082a104c2048d9d08b63652a51cd99081e105c701845b1c252e9e1e08ba68c2b12a42538ba1175a2d2c001802b294618545bc93170666368c52a837906f638bc6298c288c2b341c015800316962eb4a5184a9173e4bdc7478614a5ef4bdc70c461589522e7c68384a709522e84acc8ba90c2a2b5aa51c4a9094e2e8419692a5262f0fa421c4bad805612a45d68b55262e0ba4a6d531789522eb45aa94a300564c5aa51d335175b2d2c0158d0709460ebc5d682d30f820fa41f994a311aa2d64644959b086a0c1434684db06a6468c08486f7128656dc5b483c1169d56de25188390e1a2db43088b6aab3732241d283532b7e136aa6dd4db1b320c546dc54db86360c846c454a38f822eb45a583e900560b94a3dccef06423342a1bc6dd0b7619d4a6d54338a2250c25d6cbad0f814c5e28882e9262d2eb69ba83af08720c141678b4b005610ec371865123fe468c1a984db05d2235498b8439005610ec5a58353059e2eb41a551ff82060e7c2394b4b894a129c8ff8bbd08722d2c8dfd1bf16c94dd6375843aa6b7566c26d5317800638641908da2a5ef10546d151ff894a47fc5b292c1894a46fa8ffc4a5120212a45d284a7177a0b4c01583af169647fc5d883ed29460e941d58055171547fe68384a9094a2e942538bbd2b562f2430a8ae2a37f25548b5c3bf171d35de1e088e09977129c5e08ca5894e254c1e08b8898ef0e941d386e5262d318e235846d0dca4dd25f0c0cf25ed2f7e46a8bad90920efc4704a559bc60d8c6d149a5aa360e92346c68d0d22136a3eac5bb23451f3e0d092c08f8f254c1e08bc08f8b371418a8da28f8713b4afa47c1894e2e245af83bf12a51ef625185110a322f8437b47a996ca2e3c1de8bc68d4701641af444d8dd60e7421b43c7a2d623521a5c50f0ca2136a171c7090bd9000e68380030f8a1734270802b06961f3c52f83c705c611343518507286a1ea43ff852f0cbe1f546cc46a39b1236b41e2c41905d50b8e3e785cd09520df41e287bd0f861c543f282e31b92104c6dc444d89c2384c3e38dbe878f0d2c68380030f8a1a8c3e083c708991f3e18e83271b711f061be8d2b1c060c9c20987ce8697341c00187c50b9a12a4253834b0d460f1c226837d1a56380c193865f08260f143e084468d47129c6cc8d95064e197c20489a5088d11367098e07064e102452a434b9a0e000c2e68cef064e12a41a583c50f861f5c226434b80061734677832714be341c3e2837d07021a8c6c68d9d1806116c1a594328d4700ac35147d588324a923e2c5cd09c20c8c1bc95b92b6d0b8e18e9434800700ac1718003254a33bc683840300560ba419687c50fa210843ea4b8b810e008a5bdc4a9094e2e823e7c7d50fa21f146dc87cf1c051f5638a87c9286a0f7c6da47c18f821f525abc56d0ade11aa52ace131c0e1f144d2d5e107bd268e2b784da8f9f50d4a2383de8d470cb417443c780564a9a001c2e31a0e13846688003078e0dec35143c785c633440018d07078e103c1ef87cb0fa6113470e43c789c20f1c6f283630d472eb470e43c789c257f419f8e0d1c5257c422d834b89a257ca001cd0700060f1c1bd83770d4613841a58cdd00a21f3c4d18415238e384a4d1c1a10306269463789a31b0126962b78183286635dc63189a383fa50da3e7c4e12bea00a48e38c6e8d470d2c66e83af184a1a8c60c840f07be1f2c3e987c5183d1a8e290845b183e105420e8b56878f341c27087ce869713841b1834b033e0f1c16e87970f462d3464e43c7805230f21a5c4e106c60d2c1a4c0272ba61eac16e40039a0e000c1bd836317ea4e5427083490d4637621a4c02918b1000e290802b1a0e12a425383af14aa0d2400183c7078a172c2d294d10ade2e2c03b8b7b00c2266c4d1935b13492e2e25293fd171d2dee270834b975a307a001c4e1175a12a425287bd0f7e1e8c3cc82dd0006009c1a58dd9272a307a1a4cd0709c22eb401584a9094a16a42d385630ade172c1e287bd0f460d246ec4b4d89521294024856906a12d2e25484a5094e2ef417d8ba48fc313242d242e380560c4c191832705d23662015cd07005613dc27d82e30fc238bc1938e1c8fc30c4c27b84bf0fc2386418d8dc528620c4c25282e71696382c20c83e91c4e0df45c74b4b9696109c71347e186260c9c5bd8b4d05ce380c20184191bb2384c1b395d70fc237225bdc327063a0c4c26e8b7b169a31a41738db91c0600cc20184191c26307c1be8dc9032a00943f291be969b0c4c5a682e696f70c9c18e831305ce2dec5a6c42716992dee25f84c123fe0b9c70183e9286236e25a6c3271c26))))) (q (q (q (ReplayFast.packedGroup 6 0x13e427a87c50bf7357c5a743a385fa0ebc1d582fb078e0d4c1688bdf09b50bf60648003094a128c25383af177a23ec47c8baf175a0e8c5e2862b0d1218cc644937706a6136c2fd83ab05fa14643de8b5f0dee0c8c7188bdc8bf7129c47d88f901922ebc00183a3178a18cc31584a5177a0ebc5d6868919124ddc1a984db0946040c084839f08de367c3e0841f06790e8e25387c7175a03242538baf094a2ef400183af0bf626c447d88f90b760e8ca4480c510421a5c31b853b0bdd208634684db06a611c22fdc3af000616ec1d18697175a129c47c88fb01a617ec5e48bdb1a2218dc14c829d104217bc29d92f49a23129c6c0848917112f6e2538003094a2ef434b85bb01a617ec1d783a3175a23e447d92d123e60d4ca948636975b03242538baf094a2ef42478491178a26c45d68bc984fa2b825d6c0030192129c5d784a5177a123c24889b117122f1423a860f0da603ec36786a1100720d439c93df12a517ee25389b1178a12945de84a30bf656d457091f3055209f414c8bda8f8f1f1c5c4446387020dec6d2439d8bfa17fc6ac40c98192200c32e84030c72000a064c4a5094e0e745de88030cba100c00184a3075e1a245d68bc909261ae45c4846314aa03248d183a5021247fcada92551a8e4a9475f40c9894e12945de8b8914aa000c35c84030d1223e447d83af191217fc23980c928261d7475f4463894e0e741d78003100619742018bad17922e2435c846309ea48cc3e34463894a129c1ce8bbd0006200c32e8403175a2f242318b89092626c435c86890eba4e5c1288b2515c2098c6b483791b092f2625284a7177a1a2436384f9171234d44d884851b022f249e98b2504c62b825e4c40329612eb625380030d7a1aec5c493f70f89200e1ce84030006183c36984a5094603ec07a86cf094e2ef447d88f91a36200c4d88bad04ae52645e28c490d125724313862d0d7a17c4a32810506a647b437b4bad894e0e7440189b115c2346c2528bbd0006128c5d68bdb18922f2425284a7177a2c1484f8d11039e2c945ebc0cf0d2a09425e4c64f250a18043b980cf17c247cc1d0810c975b09bc5eb4803873a129c0018403094a2ef468d8d35178a03145708803175a18f45e4827117af0afc59f4bad894e18042fe928504a22c145928265039e3442401c403073a129c00184a5177a34d412b8bc90c7a17f4253839d1a36000c20184a3094a2ef447d88f91a6a200c12b8bc90c7a18049428b0515c250145c4835323da2eb45e085bb2b6a47cca978bd6975b129c70c4803894a129c5de80c51a36000c25183af0bfe0ff431e9285098213e427a880317822eb434a825104aa4ec4143808916e134d662490ce9793000c25383af09fa13e427a880317822f246d28d85189203ac706840b1c512f262e68cfa975b129c5928ae1160a07940e78d350b9a34da1cec39d175a12944aa8bc92b5645ac5b24bad873a100c00184a5075e19745d68b6505f64d6c991922c98eb4a9419e4bad873a4b021d1c4f909ea179a1cec39d0212128c00183a32b6a0ebc5b38be3074a0b4463a8bdf175a566a63ac39d07462d9c6e083af17c60e9422d83530caa193408484a3000656d497b8c7526b713f427a833ca5ef100c00191b1098e18ea8d8c2d100060ebc5a5959a85d7000c70983771b3213f41754dc187460e745b38be308712da65a7894307822da25f1c6e3086a47fa5b3c10909460ebc37b8b67059e0c141cf82fb00060ebc5ef868d09f213d452a85e71a822d3a5b3c43708ca0e921d1c39d0dd60e8c21e4b4b91aa13f43e2c7a90f89268e49283c114211efe25187a90f7e1bdc23087c59b3a0de471447bf97ba0de45f147a986ee0df46d245c386f256e21e3c5c3060a0eaa18ec7c506460c746c4439d80060f1c3d486eb073a17fc21d439d8dd6530c2018003087a0bec1ce94090b76000c2528dc1191213e427a8a551346357c3df8b4b16cd1ea61e38003075e468c1d58cbb05f60c143d44d5fabde57aa3d4c003080650246af857f094a0ebc8d887a8a3cb2e3c1de91b1178d370625289009abf0b4400189a309f215bc9ad49a38806369470e840724ce383246ac2d109f2268a1e3c40300060ebc1e391a307560b441a982fb060a2eb41728d5f1976136c66882d711a932ee2ff8cba9abf0ebc1d5830523460d4c168800318ea238426d8cbb8bf610ea63ac2d10bfe238426d4bad80060ebc27e84f909ea179c5c58bad1b32368c19385cd16d12eb600184fd09f22e2c27a83792bde2d3a5c5cda51c3a101c2088e0d08b638a21e3c003075e16ec9ba83c709fa13e427a8a5f08b60e74a6d833d16d22d3c5c595ff1b492e2e1bc8b4b8b9a368a1e3c00326ea17fc37594c30b7e170c1e384da94bf000c27e84f514aa2d2c3df8d8d1b32368c19385cd14bd1efeaf787bf2bae378c62c85cd2b711efe3d187970f5a1efcafb8e2d18e92d2e00184f91a01295600184f909fa29546f283631b490f1e2dd86eb245a0f1a52ac36706f2363230ac6db245900ae26584cf060a566a001cbad00561854683800317160ccc97b4615875e18546838b4b171600aca518bad074a1bac2dd922d197500ae5c58615175a2d2c01584a7075e29546af82cf05f60bfc17e88f9175e1a3421691ff08ea123c2488bc5136237041aa84a711f24de26e0c4a711f203d45f091a3164a) (ReplayFast.packedGroup 6 0x1c5c40b946aa2f31304a63516b826e0722335c4410cd5447e089827300c24b7276ad2c701213ab60878063264938c612e92cc9c3302e413580da9c0f12049c849998e1e0afa1d1c4c10745260e4c1898d133226126e0c2ab05520684a114d8581d650326afc45b21d9350615582a9053134d626584c30ab9349e0e7902a9a3712b499b4d11851e4c82652cf0515cd31de26185a098c713e42d240f389de51f204bcf7b1f3e08cc7d94091812203cc04b4c2d8dfe02ec2409352970701f4abf439180fa4adc1c8417982f205ec00c8b8297cb12fc265863c97c7099407b4bdf82f2014ca7d4831826201ec2d8883125f602525eec64f0cf12e0e26881e904291ee65c189730f712f6e1bf837d1d59075e04f81d697ab1bacab38216979315bc1af454d8a86153426d4007800e2f925e0c4d5098e16a25d6c6e3086d17ee1bc85fa974f065c71c4a6b974e29ac12f8a40974f09d412d8b1c97172084a824b6981d606b25b3c44515cd2d56052843a9697101c20a8ecc94bf13cc4d285a094ab4eec540858917a9269626484c10ab123e626684c50ab123c626784c70ab1208626a84c70b41200e26984c50b411f1e08f958c8f8b36bc9a2939a83ff08a4138861303fd1f062a8948c8f7f193c10b47bda4ee17a23d4c3931d1d1dc62758d271a851cee51b8a4b044629a230ac5090a6517f60ce94248bf70b5441f837b06ee3b522e2d1791b95170e85f86c28b1f08840988f5088c7159c2c7441b86760f321fac04f23a10e7635c86bb1d3503de10f81cf0d02184c07b8771196903de3bb877f01ed0c0e318862909b50bf615785c50ded032693b85ee80571444184400380560e74747802b095212945d284a71742000c3269303095200ac2538ba1000619342528ba505fa10ec1fa80b28007129c254802b174203240018303197618ea181c0c9005612a42528ba511d623a42538ba1073a106c180868d0606000c1d783e907d610ec36d86eb129a113423988d516f2179c5d3444d819a56da20dc4a900562d54a3d80c905d10e7601584a9094e2e8400185fd005612a406484a7174212945d28003262e566431d42fd85fa132c1ce42fd85fa12a401580c911d623a42538ba1000632ec26d43c7851a4c8217ec02b095212945d282fd0926124406480030747134431e439d895200ac00184a5174a0bf424980c9092218f218ec05506b90bf6001875d000600ac25484a5174a0e7406280c911d623a42538ba116f21f1417e926d28850bf634688d508e1032652f80c90626000c27a84f909fa130401584a924020bf45bc800309f213f423142fd985a30a45f38c030b9a170a175d3730d41032600184f509fa12fc01584a916aa4cd418e402b81920e8c00184f909fa00ac36d82fd0c2a0bac1e38b4f0f8a116c21d43c781920e8c01582fd0c2a29545a740c980560bf430a80c9074335045b440c980561b6c17e82eb0192000c981870d0e1218d217ec4a7005632945e087090056129c17e80c9194a2f04386863700050bf6175802b00061b4c07d84a709fa13e45c487c50f521ac45e282fd0c6212445e18ae1136209f4401924a85fb129c015800309f213f41d782eb07462d7c27a8b890f8a1ac419e8a55073e0d5447c88fb0dc21b7493a84a085d7129401584a7177a1b6c00190ed0875032606484a500561b6c00185ff094e2ef41e384368193000c2ff802b0dba1b6436d84a7075e0e8406493d31ab20bf420d843b05d62ebc4d884851c0e101c3ae8d9c883700ac00185ff0db6129c21d8b8885fb000c31586010db6129c1f58bc5171226c45708b25091234bc0e7821516090326015800308ea1ac406484910c520fac36980fb01ea129c5e289b115c22f0c13e873a819300ac00186b10db2032417e870d0c710e861d291ff23450bf62538bc1178a2ebc2ff84c309a22e24a2e85a10b0611cc3ae8b8a819300ac00185ff0db610ea015c003005632ec17e402b85fa000c1d7802b09fa13d41d180c914aa4d545a740c9875e000c01584f909ea48cc1d1841b07420bf422d843905f62da2015c3af05fa106c22680c9094600ac47883e908720bec5ef444d85a60b4416789a480573224015959b0d1a136c1a991a302122f8c37b441b87420bf40648003094a2ec420d83c708710e8617e8003094a0ebc1d08901089a17ec17d830516ca32ec46a91e48747000c27e83a28bf70bf400185fb0bfb17fc21c45fb894a0e8448082fd01922ec42268003087256fc20f88d50f8a2e3a226c4a50742240448182fd00060ebc2fd844d134a0e942ff8c888bf7129452a8b8e889b0e8425282fd078f0bec8df43a185fa032400183af0742318c63b85ff07d210d417d88f116b20f1c5b391a2878f000c2df911f28120e8e27a8d5e87430bf4064800309460e8c081810907420e7cada8b670dc6195423783e911e246c45c043a386a60bf400183af078e0e8c37186e50bfa0eac17d8bdf05a2000c26d88d509fa13d43df85fa87470ebc17e83c705a2032400184a3089a0e8c17d83ab2a360fa423388f117022d2c41043a38946000c17e844d075e0f1c1a982d101921f043de84db09fa0e8c3e28b808f7b032426387bc8f83128c00182fd089a0ebc1e380c909f223543dec8f105d20e8a226c5ff08de041422695b487470bf400184a3075e0fa42378105089a56d41d582fb0746)) (q (ReplayFast.packedGroup 6 0x22fc473889d120a44a48a3836d22ce01cc0d088bb21f52416a06890308ee23b605888f291cf22fc074885c917f217447182cd05a2228c45f80eb11d922fe16682d111c6228c44c8ef909ae22740fe8905106f0b3416888372259217647182cd05a20b4c45f898d085a548c44c8ddf1c3223b4473922110ba0cec33b953d22f62b9a473c4c509a60b4416985a12642239c4674e1985a60b3421684c509a60b4435f85a10bc64814477c8ef0531377e16682d11d8255bc88a83691d51263601080b2917f238c26b82cd05a222fca9188a3289e226245fc8bf11c5239e47388ef97c21272476c2cd05a243aa473d3c7131922668958899222a0dd475448c58582233a45fc01d059a0b4421480711147556c451911506e63aa245ec26f2442233a45dc1f7217122de0108dde916700748e3489986da2262454c0f702f9228e1b583851d7522661c38eba912f15941b6858a8f83193c3e0488d89e204a241bced306de452a3c2cfe506da3fea3bdc6e30db219d239ec453285d1cce285953288af1b8c36144338866115a37dc2cf05a2507a36bd48912250bae26b802103ce45ba07bc8cf01ee4be443092a7098a51ec00e84d307a2169403982ea8baf0cec1e945b380de462a175c2cd05a23afc47141d58b4a3afa07bc8cf0bae530ca5c931d109651ec07b807d11de22ec16081d5112e2f8c47640f7a9724c74425847501ee0756087847509ae008416081e903aa0b0c45988b7111a228c37d86130d0209ac175806311510b0e991821483ab008416882d3016e02ec05c88bf11464e2c23940f7a8f6075498e82d105a603dc05b80bb017222fc23986d92409075616782d3094e12a421c88e681ef4c74087873d0582075405a82c3298e0b04135890f01ee2272161c2cf05a610e445e41d5854a1c7c08087330ef61e140ea88c5112209f406c41d583aa228448a821f27e5075641b82a528f606bc161868104d6386498c91cb039e075444b8ae70df619149f091f10dae16cc8f5473d854a4c74087873d016a531c1609465113222f45f188fca98f519447f54b9a972135c26284d3099a2212a5cd2f910960184069801d00de131426985a3121639c42c294b8a987233c2eb94c310964be4a3d870b057e11d412b8285021e135c26284d3099a221447588c31216018403e83bb017216aaa61d57b119d23e64588c1711f5175e2eb884a90ff00fc47c45d7919e175c911887ea97b243c380890aa973161c472487f857a4be4262801d09a60b341688283051a05fc07385a3107a462c43f45d7919e007403885d6a93f3eac81181f51df5175ea4f88e32962175aa41c2d105a651e22ebc4c509a616a4401931d0b7a4c8412b88610bae230a9c1c3b511d5175ea3d88eb00c6043c16889130912520c3408ebd0e660d043bf89030bae4e0aa4fc2cd05a2527aa58c70b2409527e41e88e2a91321842408902a907018c70c53e184d64f82a3ec62f29ed51ee2e382cf05a202241d6546b859a0b4ca34d15d2252103c8b45465859e0b4c21c5443859a0b4c1ec912305ae238aa11c2d3088a10fc48795cf11f5507e2dd83a4a81b03149c153e7890611dc48351a5811246929efc4bf099614ec3de53d193ea4dba725c9bf297a272271ece3d1c954f1e13b8982931b260c4c6941ea777121c4d350afa15e3ce40fb90f8a723527c5a25377a5ae4dbca495375ab9e47f494253738d6a1aac37b5371aa7212829adc4f925f54d5630383fea6a7085c28c865928614cde36d821680bb032c02e53258b7653e28e8c56b0ada1bda88dd1d122360dfc7544c67897e319a94bc4f1252d44e62de9138a6471b6c90252fba48a136c2b891a68c1b1b6430652f78c9e4f4296ec7070cf130de2608c36a59b02a48da52c7807e4d12960c6790e0e18f2834c08320d14ade313862d09b54a9e14682bca52f00a494b47438e8e12dc3a15297a7ce0b7a5eec70f17b9343e3858d0ea11f4214204908e9d932d2c764840f1da549d628c864d062149b61bd802705b903b607685908c474a5c311524b88b61272916c70d019147fe38694ef0bdd07262b881c880d3011c03451e5876a2cda85ec3b51405429e8538379217944e638485ee9ed314247b440759ab601d2760cec1227147461bb9570a36306b402781a49d830d8c1b78ec0a27344e41bd8ebaa33b1b6c37585eea0d716740d241c9992605ec02981c8a0d30d5c8d14bbf89e22efa833c6b92a29418e2dd950aa0c3403480284151fc1417e1128aa0831b095caa3818c906720cc77f81911ce1417632c8218a0b70cdc020505988b6549282ac265039e47e49e3937ea0a31424a4342f9870e0be47d1504da90624aa825c1af1c4111862bb846106bd1fe61c995c08fe31514a9447a78996130c2ab458188c255f226ec14b233a00d48d342f987120be426e82e705d2109c27b906889bb0be4825838905ce1374213831f20cd137626f875d05ce109c210906b20ce003483142f9a0960e041ba838906260cdc82e9051254e109c3ae943d09ba130c830905f28d2416482d800d8862141c163865f081217d48d8800d00120be43d387150f4a202c3fc87f10b02186a825c38106ea0e24826833707020e241ba904b209b41548268c0b237e4172826d1bf2099415682a91bf884e0b9a605cc0b05d1412e196904aa36317d428384e70862197c1f187cb0f92) (q (ReplayFast.packedGroup 6 0xb4c166842d0c1e135c01082d117c211ac46181e9250a22c40e791cb0f061dd465a821d247615444384433805a05a4459887f1226227446e880310c223ec25384d700420b4416988ab0dfa10cc5f0846b118607a433e92851162191c3fb4433805a05a4459887f12261bf4455880310c2227413e82d3059a10b430788dd11f6129c36b8903017619fc91c8835105e1e1c21987f29167200c4c64169913a05a44878803005a135c26282cd05a622cc216863710c221c4a4188b7119e135c26294b10c6d22de481822b022209bca8787910e72386423f88e2916722dc47d487f805a51f2401c80311f600b4058940d11e600b416682d3087e240c44e88d707b200fc438887f0f7e4a1c07b8227230642ca43fc871005a0b4c458821d21660b341699182900702c447d88f30882243a3b2c2cd059e21fa016c8b30059185e8478415080e42da0ffd2430862027c2fc95e107c505a601f9502805b00b465188e30eca07fc4798441121e185c35c86bf120e23fc0b48b4b03e6227230bc1cd250a22c416882d3092e2f8446181cf113907fe65188e30eca02c40ff86bf1006127497c88fc83ff185c651889d01622184471802d02d207c40f981ff1c99185e30b8ca311c61d9401681cd0d721d94401891309ae0b34167889d2726153c942833d11620ebc1e4803f11d6212c160887100fa233c10e88ed8dfe42c230bcca3085e00b40e682d105a6235ca81942311e64a144588617113a073c4618be10162127230bc8d7284623cc65188e30eca1afc35a849502d20afc4308617119d237615082a701ee222a45ecbe11185175638285d4915716bc2d888a991d651ec4454765859a0b3c16988a90eca22f41ba88dd1d4d22a616782d3115222ac1b78ecb08623aca46ec4311d4122f616682cf05a20b4c47b4765870e0db43b248a9859a0b3c1699125086244323b2c2cf05a20b4c75884311d7100b6a3288fb11c600b416882d302d21d9445484030882125c487891317c2266445e88c2915322a44768860917b097c46747659152218424a8765116f1104479476585a200b4454886127fa125416682d311e6508c46b890f12060f644cc88cf116e242c45e884b0eca0dd41b68ea68ecb0f0408982d127fa240c1a088eb28f6222c03d85b10e0a135c010925b0eca0dbc09790450f7e079a45ec2cd05a20b4c82991131d720e1c20a914316fa2d2a45bc2cd059e0b44169854f067a0f2447583411ff122ae16782d105a6450c218913490ff21fc19e48a99156328c221844101a600b447988dd08a2238c24e816903fe22f445441ff80c6212a0b4c16903fe0dbc45b4ca3a8ca23ea5a5c2cd05a20b4c8a2836f224d241e16682cf080e1024218910e91ff0b341698b4b1d4e102475748a9803a134c16682d3115210c47228ea7269e060c139818501ee05f472d48a9803a134c16682cf1d4238fc9a78185030609cc4548e5891ef444c218910a916f0b3416782d3116d237616682cf05a20b4c4818be1091e230c471891304d605a40ff836f116f434421890cc91575194016890f11f62664467861703fe211e425806311c5185e137889c8a170f0475641ff859e0b4c74884311d2d05a616782d105a6436c21890e8805b519445b88f301d6218444e84290c2e22dc00b84cd03fe0ac407b8169029a135c01081e7059a0b3c16882d3108e198c7b0902d1cea40c481790331e0600b42858317194610c49cf484789ae00840f3903b11ba087c45541698042095c26b82d105a60b0c0f4936d02d223fc5f088f729ea043c42341ff81d6095c23a88cf04521c0c08882b70f1a1e443ba873903fe386471e88fd120d38f612b8475091e21844818e19822202ec06c46a18cfe1bfc35048fd85a20b4c5f084910531185e44e88b709ae008416882d301d6185c0f381e917c205a447e92f7093905a670c8168994713c4924416989ae00840f4823f04620b3416882d302d2328c21891451d9a3cf47cd8c6d224d328e16682cf05a244dc75a910f1e623e64636c04706de009427881870ad231b41704169859a0b3c1688169194613bc0fd90911cfa3e3483f80472492061c2b48c6d98da1e5a651c2cf1de105a626284d3059a0b44169843102d207ec7958f331c8a3b9c276922b24923cec3cb86bf233652149174169859a0b44169909d1e263a0c7c89085008e0dbc0c3856902d20c5c3ad8e2c8c2f227416782d30c2e3c1c21488dd03f63c2246ec2cf05a64194218904e8c2f227416682d10852185c35f88dd230238f40fd90571cee0dbc8244617913a23f42149285115622dc16682cf05a20b4c47f82c1119e086c81d902d1cea40c481790330c2e492418b8ca29e1340bc21890329e0f0b3c1698f0908623c1a822c2cd059e0b4c8238431208922de20188b69d833b0477c50dfaa9e3be2769c861223e212a760cf83030e39aa75dc1070ded3aa60ca8f1e826700a4278836b0266035270cc429116d1db677c81511eb104ae278812a8ea708140eb876d0ea61cca6efc315071a49b43d58c2a920b030c12648e7859a0b3c7fa48bfa1be0c6487e485d9f7e217416682cf1fea217445f84d700420b3c77c8ff109e200a4473814f02ba04a47ac8745005a142c3a88135040608140f38fa891cf0c4c00b804087cf129c25283e6917f0b347f248bb89e252ca42ec01d059a0b4477c88e310ba) (ReplayFast.packedGroup 6 0x4747a9826f113d04b6090811f049a030c15e812d0e5a216c1388852906f009ca0d472d857a048408f824d018604b413b883710f907662fc872d03b104b615e820910a204b4098884f10cd2146090811f049a030c127867d111211544528879115a215c088848110f504b608e8ed902423d8c08f8f4d049a030c127867d08aa08c415e812d109e214410e8f64909f048408f824d01861154434886d109e1bfc088886490f730b443d931090a3048408f824d0186214c08e811f02420934061845510a212747b74881a45e4874a6c485188aa1bee244848111bd04b643e8867110221441108481022230b437d930d004a07d4277812d1b8d2226090811d023e093c371821890f715fc02f81aa90eb048442cc11d04251f1e1108213115d16ce2d987c710f609e442c47c784c2098c42845b390ea223c13388528037060c00d811f0b65082610488890f8e22441e848859f4a08cc7c0420991121f1c4748891121216bc2548121023a047c9f281c31092221437586dd0dca01e408194df04aa22bc4608209240a2332104c2a50242047408f870502263e947c08f57046a081e11b820704121fd2448c11d023e481a445d5b1052919063208218910b212444487c7077623a243fcf6b218e054c78b41d58226075243bc893113e097c44747c78112171c3e3487189aa131c2d2811f12ce462a435c11f2749219608f81a5034615fc02f8e0690c3153c919485d8242047c144927c8d43120435048558242047c1438904909b017ca82484b851e211e08f906a906f547c0d14455819e1152417c7032161076e0ed82549047144c0ae9260902b15e44fe48038b5e0b423fbc5db0bc656d23efd27b140d1f6e5b6899f09022d923c9d2d726a51db62de8bd48df71bfc98582b48cff19fc8c68ffd06c63f9a33fcff7200e0dac7f046118c222cc41378acc8c2326444be8271135514a600b868f0d26570a26bc4150812448a269c4130822101489344cd88f6121c5e544c58222043c49e44558242047c34a82548867547ca9a43d988e611b434484a085d7005c04180872ba10b4e7328fdf070e3ffa168c70525890b3627985a083ab3244aa040f789da0b7a016c55102bd00863869440802f005c0168fbe802f00b42198016803b0f646754017802e00740ea884d0042154447380f6803b00b400e885d00e6238c0328e6a83ab172c07b8313098a007426982cd05a20f54471807303a903de00b803f11ad005e00b804101ee00842a7802d002e131400e84d3059a1334168885d2b5219dc0c1864f029601cc76d886b113253a445140f790e200b4169947b01ee212c475890b102a4ab2169c02d250e1db2167c70d0aa219ca151c6e50d8901fe2fa840f27fd0086471807f05a60a8c03f84c509ae008431d82ce85a70b341688fde859f0b441698ff905a2103c800407f8546008403f84750c22520c294407f80fe0b4416988bd1206115433f86fb079251ec151807f0042135c262801d09a6230c46b82d70f261a2c167849926860a2c0be863b24dd0b3e37d83c911ae0b3c00e82cd05a6510c47d8c1705d62184038884728e91e4e151890f0042135c26282cd0c6a125ca7989128f0f1a2c144926e8cff240c1a088ea8a5314a4241867f10c91d968408e868c8b1b8c362461188ee240a03fc2a311c6191424184d7098a008403f8635005a51ac4718645121e184426b84c5004201fc31a84a1005a03a441b467f88ea50349f3464580fe244a294c5290912121447a452991ca121c46d44599a5243bc86c836b220501fe03f82d3219e00844c642a3804223ca03fc9030a52008403f88e305460ebc487870309ae131426984cd10961e1c33f934711090a8e4878703004223cc23b84d7098a134c26686fb11d6116415187df0b6a1e4c4459349110a56bc425407f91c623cc23b80f71116191437d88eb00fe1fdc425464581ee222c00e823109a6060446788e308ee135c26282cd099a0ebc03f88eb0792212c46b8d1105ae221403980651cad14a622a88e285470a8c48780210c8a1f6c47940218042243a22ac02d098a007426982cd05a221740c185a500e62262010cca30042212c401802d10ba4be4467870301623b4a010c02d1216008422a88d7007e0cec9e4887088ab008406cc31307a90086010890b115652f4425880311ba03644818643094e0b44169876511ae355c294913d229e11548cf4803875e200c48583c30eca235a401c7f711c51b5e2dd85e881b3123ca4140218042245436b82b1005a21740c180d88daf228401688cf045221740c1826d01620a7c83a4021805a10cc01046699ef63bac0c38e5e804300b4010866904f62172334c01d09a619a407b817d119e095c43b826904fe224442a93af0db20afa334c27104ea21da010c02101b3233c00e84d301ee05f426280d925f2168a010c2b109ae131431b802105a20b4c3348be1100607a414c8f05113919a633480b10dad19a6016890f113a240c32282290c261a84411866890071244a0647f7875e1bec9c14645859e0b4c321864511f11e1e03e807b115119fe0168433830621720b4c26b2501036601690df10b900b6a32802d059a0b4c401816910c222cc216887f0c1e2274489827d08661b5c48180d90e7220d435088c481b302ec06c810f109510ce01681690866242c459887f1226200c430889d04fa)))) (q (q (ReplayFast.packedGroup 6 0x13c4014840f0c451156276841707061a7438c882a816f02dc33e82548037006c44d420987123faa0dbc06324bd058e3268674803721d400d8163036e0484104438f9f4a40340fa8ef4847338dc72e81f51ce508261028fb103f63ba20dbc121023a11520b1c12101273f1c77581f51f3d006e09682570412136426386fb02c608e404992290c6e2124486801b119a0e3c38181b6803704b442582910036220a049c0930b761544aba83c9182d0e3e104807b025a095c486888311c21c0c984423982c6024c00a886f113e01042dd854f0792174a0b1c4d9098e058c31e80b102c6131c26c8637025a0b0437f4163825a1aec0b1801b2a3e0e3a0b1c12d05261bec0b18871110d058e096829101a608e4096829302c51bfea8f8b8b053d1bee1d780930df61bfc2dd95750ba51bfe4848d7710911bee090811d0df621bc44f88f10cda08644578209023a4da237dc3af012616ec2e9870d0bde153cac045d3825a1364263922905c618da22acf4f1dae07d47af40939092024c47083b511d10e3ea8288828473082403d85b1025a095c08f88cd10be174c9f582930afe017c8c5888282c721c44214093825a024c424816311820a0442e86ff1221058e424809302c604b412b88e911062304466845512020e3c47041639092024c0b1812d0412220c460885f00c21154142810f263e2404488872901761bec39a95b28127024c42441b7909a497a049c16310be024c03188e082c704b43b48291122204b43b48283051a082412b88e91106230444d8163036e1d9c3c08239039e21d643a88ae8ed3212409682090dfe21f448888e905160a4c460888302c61da40db833f0ece4ff43c093a3120121f6096825704122324469828b052622e443e81630ed206dc19f876727fa1e0497388ca8dff04b412b82090dfe2332049c0b9021e082403d812d04ae024c394873501ad30b60318e66982f04740af958a8dff1bfc609d58918171e443978794978307ec5734ba389f253c25a5c4f50c792bd627985a281f3018c07c49ab8c560fbc216498d80c24bba366c05b0af605f21c7c07d02260194984834101261b341c7872692cf07a47824915825e49742898aa49227021c011490f809e2e8a485c423282d241e2a285290d1a0342123c24705311d5620e92588a73136c41c85568a6f1d5439944b18a7212c429b45158a2a565a00bc0172459241600b92fa9207005c9ad48ff802e4ada47ec017217d23ee00b93de91f3005c9c247f1802e1fc247bc0172ba1153600b854c8607005c18148f5802e579a2e1c0170b851a3600b868c8697005c1a547bd802e1ef2226c0170899032600b80c891e7005cac740bf802e02fa475c0172aed239e00b95a08f77005c3dd48e5802e54a2471c0172b25237e00b95c291bb005c97a48db802e322246bc0171a99234600b92f0919f005c98348c5802e4de2461c017248922f600b8af4916f005c9ae48b5802e4dea459c01722ad22c600b928e915b005c93b48ab802e4752365c0170d9520b600b882c9153005c90d48a7802e477a452c01723d9228600b92088047005c01144db802e136a44fc11d1e7d22762da8c0090c31c3443048998be20a62449c64d2919224637285ee911f393c0a98e88911b041475d46a184ee1a8226bc41309ad04ce20581328bab16c42ea488989d2377a2fdc3af0bf50d261b7834890f71a2488b461989ca18621d8c3b12b9508de980823683bf13640ef41db818e076a43cc029111921de2de916a81e700940794873822655022dfc5bf20d121b61948c0a90d7000c672486980063642433c0031bf121960018df490c7000c692485b800632c242bc00318bd214e0018c12909f000c6fd484780063742320c0031bd516ce0018dee8867005c0d7820925110a9e1319530846f15d48e641df8ca6077a11ac4852ac9081e95994488363553477a412d8412047c2d9884f2676220c0968847086604b491181b0836702f491241b1823e081c0d2857f034621240d88113119906c608e85b31ea6047c7be805f0362242438288cc836308240d881b3121235dc92d42078b66214c42b884f04120a9c090811d023e210c443887d00f616c4089870525963df47a98ccb0f1208d411b82070fe6190443c4857909e16cc104811f2675215672981851c6d16ce219812d244616ca428c3c100ca161c92d484f8242047c096927d118116ce090811f025a49f446088cd04b2226a219c4331106048408f812d24fa16ccaa1886a908b10549ff412d825a060c08f8bc11f0d1bee37d885e8e5b096410d8d26825b220c09684c709aa047c0d294910e5a213ca9a82bd108a547c42a8876908b136409084c729c91cb6096872d2922047c0d29535023a509c02f814f0412048400a84cf10a63ecc77681ed1ea63f2410294d90e8a1d443998fcb06660c3c7e9905d116a229c37f832124be2112396c12d057a21f4396811f034a214415e889311a6136426388d10c6e184c7ed485382423e82428c4c709aa5244427c5510b411f1e0018d748e5b0af443e82bd11a61f1c39688b88f8f54d442a951e8e5b0994449412d910604b439687c71222097c46047c7857a2332396c2bd119a244410486ff0e5a1e44397953500be212403d8113011d1cb6090811d056a1f1c437412d825a21cc44488b50242047c12680c310c6082409882bd11a6) (ReplayFast.packedGroup 6 0x3467b909f192a32f462181eb18950ade71181fb18d50a860fd8c42852307bc0f68c7c847b10c409194472805083e6ad802283b3144c2ad413d84660762091c43123d1044661a8c7918ae31445f48c6518d60b142188c96820315c435d819d0b4503c601293fe81af13bc0fa9550805b00b466040bd825613c497e9462817713b494e9462803b110c5d7400d803a02ec00680f116622b340918b1b04b2035c2558b8f08ea041c25780ef1af2483c09e401d817600741498100817700340918b1b01e22cc406b8acd09562e3c23a86e70dbe12bc33e835b134e044405e8b950c5e1b04a4a80ba817b096415084ad1712190c11487032a1e02f43c44123801a03c459880d7159a12ac5c7801d020e048c1ad89a70512494413794bb1af204f62298d728247003406b84ab171e007423a8107095e0a1c077920f017702ec67540d7801a035c59880f1803a1b7c15f93cb051e0d6a06bc00d296a03c458d8acd095a2e2415080d704b2048c5ca86430e0602f43c48767056d02f62558b8f017a1a0c2578b790216128c3bf87f3047a16bc2da816117264ad454a4123a96a035c00680f116362b3423a86e70dbe12b42558123172e04f436287dd07f104f6006801d159a52d40788b1b01ae048c5cb8259095e2de423a86e70dbe1bb4149867d134e18bc08886c10afe16745c985af0e0a544c3c795a5101e14842e7412389562e3c2568b8920aa4a1457f40f1803a1b9c083825105120a1c1ad40d7801a1bb410a8aff04362b3200ec00d003a2b3205dc45319bd00b6a4d8cea803b00b436f86e708ea0074360813c803b12b4624802d095600345c78a67003a02ec06b94bb093631e40c78c3881af1c6c0ca8290803b007401684ab001a2e3c53384af241e1c6c148819301ae114c0738d7881af039c6b940bb985e2fa460d818908a62fc200ec00d0cfa0d6c3178b95005a299c25584af01760074a5d920f231502ee211867c803b12ac0068b8f003a0a4497c84ab001a2e3c016871b14ce06544d380bb166208a43819350805b0034533801d095612bca4a80f109f20b3c37d820f1636098401684d10bfe16a435d862b2522035a016c123005a2bfa107c6e7020e45bc128947304a9048e3768214805b299c58d826109562e3c2568b890c8e02d48fc81cf0f06310c6898779024648a410789ff025e00b237dc2cf01e200344708a67003a1bd437386df020e1bb433e835b134e18ac35d88b104f2344c128891516360864a8842cf81e212ac2579495001a2e3c533801d0dce042c2568107293618044bf909f0522048c4ff8877059e0d6c4d386bb04f21ca4129919117fd0b3e00e810b10ee02c423a81070df62e8c9a1919101dd0a4662d845318c903c6078813d86b6040605886fa81e3003400e80f102024be459841018dda089c11489ff059e2e52078c00d09562e3c37386df08ea1b143c0825714ce0074085810101e204f4148828b16622c6c15986830f121dfc9d1823d152a058495a413d801a12b45c48101016a2bfc37386df08ea1b1400e85990b262384533813d13fe048c623413d82161bb497c8877042e04f409f8295042a3c2c26d4101801a12ac5c786e70dbe11d4362878104ae007439a89a725f22cc408881008e6b00343b48a670e6a27fc0918c7d082602c45c04781817602f44d3828b16351da60068a6718d6048c39a89fe8ecf044c4a44101854212bc5bc84a305661e44080807d12911cd601f84af07620f346a843cb9aba01021a1c0110081035e2558d731ad60d146bc401d801a00741a18a6704f20f2c2558b8f01762e4c5338b31241a04443c8873901ae1ca603089488df7003425585d7971e2e5c23c8b80803b175c00684ab171e12b45c480b1294200745c045d7801a269a1e5c6df24090d6e00684ab172e2e3c24089a686870034566411589a2130c2d2400d895e0d6c006811506860f2c6c783770bae374a1e5cd8302290d0e006835b095e0d941b5834307961cd437d434386d60d9408a8d830676364a08ac00d06b6337c1b2836b022a32bc6c94115801a337c1b2835b022a0d0c1858db2868712bc1a141158e52003466f835b095e04541a1c337079504561b28cfd0dbe1bb4a5683131be2045470086710cbe0d0ca628dec868712b4255845306851ca6394800d895612bca4b800d06b11ca61ad8caf0df51bfe27d85a486b71bfc1ad84af09560d6466f46ff86ca0dc41b586ff0e521d9c2f08d631b4d1d9e37886df0bda1cd6a568d928e531bfc1b583650de21b7c2f484af295a0f346c946ff8dfe0dac19b8cd28dff0dac1b286f10dbe1ca46c9435b8de21b7c1ad86ff0e6a0d941b58d930e5252b239ac35b0ade1bfc6e983771b1e52b437886df0e530ce42f746ff86b615bc66f91790dfd1c662fa85f71b2e52d468b46ff86d6334a1adc6df001a1bec1ad86ff1bce0dac6d346ff87060dc46c746fb8df60df41b88dd28df7379c1b28dfc86b7130426a84d10ede1ef2006c4c1099212ac25794c1241e0d6c37d801105d252dc90c83130dfe1c641be8389181230cc60a8c1b09ce0cd467e800d18411c6637d8c2f06fe37f419a800e8dff10ac37dc6fb1b4e0e2460246fb87060e14617467d895619f44d689a708ee26ca33ec4ab17f608d45c046238c9e1efc33c851325c90326a8c88ad019217b429f88dc8ba7020c04388c489b3)) (q (ReplayFast.packedGroup 6 0x359c38e83da82170c2c16384af1d1e042c18a83211b75042e08584af1d1e3362085c005058e00a49e287970ed61c540068cf729ae2f640858dd703ae32340918dda83af003467b8bd929ae375c08386f1023a00c441187130406075c69080a3041d042e00282c700524f143cb87a30e2a041c9a78183001a33dc074830b06c60e3468c944d0216164463f410b858e0014083934f03061bc40858713234e003467b80e90b210016163800509d213b40068cf701d2003467b8c7929aa31f2002d4d706160ebc163800d19ee123467e800519162f6420d8c5b05b21e5c38a84ad05e20e3417982a118d512b6163830b075e123467e8c8b08360b643cc8717000a31aca438c46891b0c2c16384af1d1e123418a8c56891b12bc74794d706160b1c08386f1091a208c38982030836315c62d867d05b20e343cb876b0f46075ca268c431872028c02788f2891b12bc7478c3518ae535c18582c70836316c16c91dd1a31106e18582c706c60de425584af18f2525462d43d7a17a24921a0c2c7061612b42578313062a0c84a498dba86170c2c1eb831306810f5e18583d71be20cec0068cf7001e30842918c6a87af0c2c1a0c3d71be10c2e246841b06820c2c2188ded001a2f6467b448d801a33dc5ec848d058e0d041858431062e003467b8c650a4703a41638107001a33dc255849900ee100c0c1934e891b0d041858431001a33dc0078bd918350d06163852319fa0c941788341091a1b7c62b43418a4633f417882c7064a3434198834118c21b7e163810702a62efa291c4af1d1e36cc20dc4af0835123616382d5001a33dc2da84070de90c2e16384ad062e1bec1858b5f091a0cec6e987352976525ca6b8713196637f460a81af1c421d6c613448d895a1b7c3768cfd091a535c2918baf0e7e19c45e1865f001e30ca39fc00d085233da246c2c7001a33dc256873f091a375c2038429175d1cfe67e86df095a1bb43388de90cbe2f0a39ac2c7062e1bec1858dd3191e525ca6b91e91bfa305438a8797184d1c4e018815d25c11bee08384ad095e2b4a291c2c705aa003467b85b5080e12345d94341858e0b540068cf70b6a101c2468dec86170c2c08384ad15950c2e08384ad09560d0456f42c7801a33dc36f84ad0dda12ac25786fb0a460c2c3b082c7292a4a446c1841919fa19c43898e011b66374c6f88ded0cbe10c439f471399e21b7c37d86ed0a46360c3388cfd095e52ac389865f0e534ecc5ca4713801a33dc29182c72522106418586fb0e26373a163c5231b061b7c37d86ed0ce2041c67e82c70ec21ca4a078e008e530b1c2918d830dbe1bec376867119fa12bc39485cd1c66197c9d64729858e148c6c186df0df61bb433886f10ec2179c67e830b095e2f3c32f8dcf1c662fac6f494c129521c4e2188e10858f148c6c18cfd000a1bc43b086df0bce0c2c37d800d095612bc5e68e231b76381470f8df1058e17d42e68beb1bb652eca6b8359196e30842b1818f0e25148e2918d9a8e2731c440092da8a4712b425787130626524c2918d8a8e37132c261855a8e332bec0988a908e271bec2da8da90e32041c389844f0fa6206431084ef18a11c4e37d8da90cc6351237dc00d19ee12ac3ae86fb180a10a41f246fb801e1d746cd800d19ee12346cb84af1d1e362c2188107095a2b8226cc5f509b11bd62468db68883110457046838986156233ec00d19ee2f6463245b5801a33dc2da8da9080e2f6470845b5801a33dc20a840917b2365a016c4ad095634242da85f70bea00b22e7c4cb0c7516d60838cd3248e3422291c107095a12bc56b82ef15c1128e01484f1062e0b7a24dc195070e1c82225c42528110fe627c810086b7101c94b42cf814603ac25142b7803205fa083c107198d08f618f823c85231f7c5094177992a3332083c2b70dda041c0978217059d041e15b8aa509ea0adc148814f001a33dc37a86e70dbe041c37682cf08523254a6f8215042e18049cb897f122a136c311817704a50ade36f92050522089c11586ed0dbe19d45a242a198ca10c4291429187f2003467b82a118fa07e462580eb06b6148c5ec8c650522028c36f84ad0dda0adc33a84310cc602cc506842718a20c5c5b142a187f20a44051800d19ee2f641ad86df095a07ec0fb8e1119321c4c6c380eb056e10c40598403084e36a42788029062e0b7c3ce87d708961c741148cfd02ba48144f8429185220a8469e43f986b62a9437682cf042e144ca6f84f5042a180426d800d19ee123437384ad020e0fe46358c650a4610a464a80a312fe2df42188c4b2826094c63c8be902e6065c0ae89c487f312b425786ed059e085c94582150c02003467b81f7093616d421483f88b6b003467b848d095a1af46be8d6f1af210c4505449b8dda0b3c10b835b02ba2a921fcc6df0dda18e45a5867886b71bb40978217059e0adc376812f042e0b3c148800d19ee2f641ad83f918ca31f4621840903f2198c0518c4b01d6126c62884a3884e02ca24dc4af1d1e315c18b81232bb6490a1fcc1fb1a110d6e376812f042e0b3c148800d19ee2f6467e800f0cca0fe40fd8c331c2234f407480a30166079c2018427099636a4a69832524820d6c6e743f999fa1994007800d19ee2f64376812f042e319463e8be91886102407480a30166079c21384cb18a2534c192924118ae0d6e3fe9242859f) (q (ReplayFast.packedGroup 6 0x34e6aac8ae7045a417a0c6c18d1ca9260e69c89829a7b326c67f8189187529ae0c18a6b161a09a459a4d3984e609fc1338b149a6304fc6894d298e121b0a693d01b03263be2692cc9b030a30ea690cef5030a3e0242ad3a510aa06440c58ee2864740641918fe49a1b060ca128d0c9a2f3ecc72f81911dd5344e2c9859911423232419c8331dda39840ca8fd89a2323fc7494d0d99364e9c5f94d098fbe0dec1b18e649a073dec7e2818f1cbd33f61938fe885f3397417c8fae99ef14fc2a985d90bc213cc00d84db076215bc8d14cf18ca60852675c4f30b51339621a81108afb15f426d4cdf89da13c4a678f4a99b313d433e8636820315c43af810111ca1adc33a4cd389e656b4ac186b70d5a1b7a565c4f315951a4e37586dd0ce91a3e34786930a99333696691c4998f1444adf4c6b855604440eb8c6a99831bbc21e4cbd8afa0d2a619cc330de132de712836b1bc132d66de836b1b551f060af803102be523437787c099670d8c75e4cb1891e17c2657c6952821328e38485e880432394010471d89f21c7431e4c9f8cfa4e4a64cc60724a9224636c8890992f00141874c958cfa18ec25f865a99231d6c0a24c8f8b261c242cc86ad191b194c0884c8b8dc6090c10a4035806a052a5efc01117bd322638385b498ff0c2c0a54c7d82220c2c329814a98f31b2c14f4c718ada31ae34784da98cb346c32a84da921b24345a24c6183c2095462fc69309b5195e742865f1d11194e32b865309b5316e3468c57889a11c22bbc577022131461929148989747bc21c4c4983920712623c57109b5310e08882550956196a61cc245186b015c6494c33848a0432617c6ad0d6e0442576caed043e2cb2613c8eb0d8d3086029808a980b301461091090cc643f2610c6610cca440260dcc1b21ae0c7c8664c1b862e0c948714c178b521a1426d4c1591ca19ca604c06700ca246a602d07d20f2197c83a4bff8df61bd42d44bfb80b251ba5fbc1f915cd2fc65e685a297d704bc0e884ab04221bec26d43d987b212625f4c7070d852f7e00988f2965f2f7c597898e97bf09d413989a097b303940864a758b321c2438e86a514e92b7e2838ade979b23941634bb38e0e19d25c5c6af0cf92d8e1d683d0965f09fc5974adf89c64bfa569c5c911ad27c62ec89f095971f842ab47c18aa21c3491d87c106160532552c17700e529d618584da9407523433b84f911c927c6096853f09e6177c1f284da938b02fc08649158146008a488c02f28ed243610f8af292133c048c39028920f4e045108a2504462b9a480d545201523c6226846e91d33bd473381911f9d238e36d86eb0bd90496a1c812491a71efc10b850f0aad23360d382450359232e374847091934ef47e248c1a7a65152034c02500d122e6aed8446916f1f5c223487590ea2b9a457c303005922a602c889f80aa043244dce671dea061c7c0488d8956079a444c013002a004429d890688d311a44464887a2320aea441c68d08e121f61558529022121d642f8ac490e3064c437c1911da1217e2218ae08e1f1c3c33a485d8196008a426c1110d820aac14c484b83ee07b47d0484994ea2962421c0cb1073031c011480f8cea19240f347fd924a0ee4501476782ee1d9c03880dd07b51fde27994288fbf398c7f083691fbd1f76a7c916c8f7b44fca9f8fff06c63faa3c7d2d724224b1a311c2ad02191706327870725ba19d42a0854b0aaa23fc16385c10c451e0e04183d28f030d2c21e476b82ea032c98d91a68ed308fc8fe4767803605dc46780708ec313c4a3141cb8866072a3adc03502191cfe21494128e7b0dac39e4719855e0ab438c81d08e6b015c0864005800a352228ac0050a2914e600285388e3b00143fb46fb800a474237bc00526a91bd600293728de300145ef42fd800a0bf22e2c0050b891bb600295bc8dcf001469c46df800a5652365c00511c5181e00286068cfb0014ada467b800a4ae22dac0052b8d148e0028dca895f00146cf44ad800a19ea255c005265d123600293b08837001445b43e5800a4cc21edc00524d1070600281c0869b00148e74341800a20e2185c00524b90bc6002918e85b7001436542c7800a22a2150c0052365083e00291b883af00148fb4177800a46ea091c0052351044600286f6821b0014086410b8526031424980ee805b239433a400f800a3524186400d8c060852002c4af001a33dc16382d50616001402f8027001e3a3c01681230afe315c5ec83151112042c90f8c5b02221e5ca5d87132336412c61c4123805a31e41a0802d095e00140078e8f058e0c2c1bd8027095652540858c5718d619f462d82db0862011c1c687970e2a1e8c17984b70699041e3319246805b0d04083802d19e1041e163830b000a0dec0838123190a0644666402d858e0c2c002837b020e048c6428183030e06540c88177193e340c002800f058e009c16a800d19ee1b9c37684f30ae21afc2d1802d1a12198cad34177801a05dc67b4123801a33dc5ec82c709e20c2c002837b004e041c1a082dd0f421d3ca6c91d90322048c64a8d7d080e35e2091c403001a33dc5ec82c705aa16d48af8d311af9001616380050246529c61041238806003467b84ab07c9042e163867d080e31aa002c30b075e0b1c083800d19ee2fdc00284f100522f640858cfd19161b7c5df93c5154a055c3ce880b1aaa) (ReplayFast.packedGroup 6 0xd62738c57306bd08267388e6304123f9a738ced907060e147384ed9a0420e1c7364e91a31608fc41942d39d220b4a752ceed252e3f226e5c4ed004e186c94a80f699fb1aec910432399fa0c8a2e4c70b1b9515de2e4867c8ae715cc2bb4e77830639da1fdc45b07f530de61b951486e73a941b991109da70e8ca8a4ecd806255247664ed18d524cca766c5b518fd3b2e317867699fb3b2c67e8fe09d970c84762c32520113b0e31682c69c7338e40f44ebd934a55aa732ce830d990da675e8e6506d239c2732c38106ce399275ece671fee0dd48054ebb9cbe0e047e24eb99c8e4e621b4c3691ffd3ad67338ff706e6401a73dd0811cf53abe757908b062e425a759c8a70ced3ac62cf8c149d5f0c7c192907e8cd719ac5244ead8726512c99a4ea78e0e1b12751c33116c53a866608c64991b0ab46464e579f6a3bac72b934e9d2f1c1c0164e9597ae519a748ce91267239c2748c36d1d211c069e893aa8a171c042854e9186ea398a744cfe51cd60e1c80d4e87a56649348d24e4580523912742c4c90982156a741d3ab0b192e4e4a48b7907762e4a73ec82313ea0cf273bc6cd23151a0e26586829cb7102c8b04e599b0619da72acf5b1caa3f9420b90169caf4aec7e34a518e0e294272ac41508263f9a729cd0d185e2152727c4f30ab61324ab54e4d8986168a723ce9f2a7a3f0c32f8fc69c8b009c71b4c7b9dda31ec7e44d6b828223423f0c4bf0fc10c567dd8fb51ea23edc7bd83151f7131dea8a8571034526362688c76840f4d1428e82068137138c04d82de92d33ee472f836f1f6921f6386887c8b830ab42e0490584e62632481c01b12090d9600d890286c70ebc1b2419b833625a218ac31506c525de36d8d6a833709b44bb40ed833603b23c7c51d0f1d2b4e2ec8ad2801b182c00649ab891e26aa47cd3e511f122ae00d88aa9c03380466141e58c1207923b5c0810ed5390e01493c49c830cb49584c39833a30e271fc3332865106622d841909820d7c00c84c307fd389600d80229bfb16642c9801b09b50c2e097830a8ee31baca1b42c9832a1dc208cc2c90231147e2cd801b11ba22b428f4d099bfa26b23efcd090fbe3fdc1b78e66828747140a194be9a4f349c7e94e239dde3fac0ca8e628afb006c2be473580a61cd2659d01b1fca3e0c9158e6a96670d0c03849ed9c46389413882771301216642c8cf093ab0d9489d8ec306de44721b2c3651965265e4cb89d50452374450049d593da08ac599499793aa374455c49799ba225e411589969c7b38f473892bf1ccd38f671e8fe1070e402a71ec38106f63faa57bcaf71f7538e60d3823f035938ce78892972105389655e827d1329388e4db8b4704de2ba257ec4730eaa220a576caed04362bf270fcb95159a08a45984af79f8a0de47da437f9aea2bdc1bf8e7a9c33181c21d4e119bfa26dc24189ac9c0f2f3447f94009c0b0a240c040a7814e0432700c1d102a230ea68accff070e2fca00ec01d176d2f8e386867486370c6c84183172125299600c80cb14c91bb6376843c96a73eec58bcfb506f6397a376c6ef0dd92bde6ba90889317262c57b8abd04c62c4a57bcd1504de2aca4c5c9951a2a262a560cac116a22c5c5a98be315ed37f62428489177127a64f18a1513b2284c5f189e89bf72ee4591825f167535b688d8ecf22a20dec8944d11862e35b238cc71913f115f6456857c91f71c2447d85e90b6e34426d3c0570301279ea8389e69967369c91e8cb29bf3292452d8229144d28d652d8a49044628d26fbce8f2b3137d632692dc9a3723ac08848b18b321c2445888a11a3537ce61f80169a631c2409781d1023a34c2632cc65022137c652391e09bdf1c2436348299052293a6f6c5bd255135ae08e86e30ca60bc26b3c8e5181d29464728c150d4a044251cc22b1ba229420f2c24303c928766b58d671fe20c547f2458f947229342c78a1c9bd71d6c0a44de99dda32147e44de7853e3eca51dca3b0262287a6f0c54f233a56a26efc54f23fd376e1358a3e9baf19f4a0a4dd394de29642228a7c9ba3089c1168ae69b9b09746e64dcf8d1634a26e5c689022136f637286c69053522c53f466b94ba09dc4b642b58c861c0c15a88290cd5366e6cd8f0d1db205547914d9b9b36055c0a88f709b771c0c15a4cbd8dc632f26dbc62327f2084a445c88b053d36ce329851e86370c8418d907e9b5704bc0a3830b83a20c2a6d4c515192d099e58882671325369e88e923d1d55367e5e6927e9b373d940a990789b2f113423648cb820a232a6c9c26712f125de12d827312ed364612980c7111a093a339c44d0d45005e386919d002e13e4339436586fe0d941bb8ea288f72e3c5c0847b134d363e33e86349b170e141bd8df29b0f0c841928df68ddb1bb4adf84da9afb0c8485d4c6b8ca231aa6bcc6550a3d35de0a88f789aeb552c854837b1d0d223e4478e389ae716f4ab34d6f9ce63c040c38f889ad73fbc7f08317200934e677a8f5702a23eea4eec9dd1a71359e190831b1fb9346609688ff0d8506467628f37032243da438ce4710e23a620c9ce4303263a52640c1fb177d01267b590990092428a1b1c363009315a4024838d190234626aec123004521be87f886f1e81355eab98f969aab06447454d518326065473c4d4d89b23ef26a2cd451c8135265f98cff032a30ea6a2c37522fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117276bc01b007a1d9c0868ed700452f2ea758bcaa077042437991a2a0634ebca73502d924e280280cc03100813ffe87990f50cbe43e2194c32907a93d8e1d493451ec53ff648988db23453fe62e991a29fc7465c7374f5fa93a03147af4fdf8ba60eaa5b1c13911a10ca61948b629f6f23440a64f9b9fae197c7ed4c1b80362634a148251076522fe60d88bf21a53e6606f83da848f04244ab824719913e5e48983aa9f1b3bec45d8fe69f130aac0f1416d82da070a762c5251eb50c8e1918ec4848f0a6415582469b870c9418b8dc28c3b18740934ec5a00a3b147f04f79922623d41d34f718766338a791c6af1e453cd619883d4915722ac70b4247821a091c0884401885a548420048aba56622acae084bf1e6913668068fe109b2400a663ccc72b3256b25e5cb9708fe2f2a7b7c7b717013dae35286af0dbd3d966679297187512162428ada838710cc0e14ed780ae068a4b1ced7269e3d52285c50b13fd249e4b18063124d1176303845c9b4f03bc9278da688ef4acca3391a4846b11dc11a4b1195762c4413189929ec70e9c1d280872aa53d7e92c949d0996220a5c9cf010e423fb2455d2b32b8222acac281c287670ecc5c94f5b9dea1c847f04f4d9e9a4b0c8034f4daac6398c1bb8e669e9710147f14e79825e05140e88e7923e93cce21991a69cb710ec3778f40961b0154a3749d5a4624e4a4abc2a9055654321d9c9d5129a0ecc4ab49138106244a4c8cab91322098c5864d7991b635e270cc3ab01062f22151c6dd0545142e4b089251422272c2858a128c8b1b6c3224bc3a51a525221fc445087e2f0a6bcc3051af123f618588fc9ab3321c70c4ce581ee13b49d44b2781c2043222ed5f308ba339426b4ac7895e4992304d38713ca18249d744d78c0e4962206c40d09ad134e8db8d58881b134c563841708192b1e2698e5b225920fe7998acc88f72b1c41f827104b22c9a11ac23508f53d0621d8f378db63cda563cac71579135ea3484d72262101c8b1448593021214566447788f611dc24289b29e7b03142364f3b936e11e44d94d099a122e0279bc6e30dd63192799c47715c53cc69278772803b00745774f2b80c60242399d1a10e653c8e31586a50a2a23f2789c6e30dd61bbc6324d87999e361c67646a38ade1a8a206c40d22413c2e28a84da9c972b3441cc83915c926d64ac8063136928e651c8e4a913b2cc454a8949113a2de216ec2dd0b15310625f84c909961dcc67841eb83d607dc62046d78dae17aa239c68d08e51b5e36b83cc9e130f2490b4ca5a7ae085a414c21713b90efe1df89fe84ff09fc4144b09925a018c4b849a9929201844d3494b9352252a13fcb09168e09fc4ca4b0984ea09cc4db4aa7a7762e5a486cc051949088e4868ae7157a088c5534a0b972a110c5c448b79a8e02ca1f2c3e5141622da007c8a10d850016002810d001e020c011490d921a086c1148b0895db277466144b3a79a12ca551caed15ce2a8c1118ab6916f0f9445b4a3d945229a41148a4a843f087c51e8ae7044a2882619cb7118653c1e0bb806e9e07028c373499b9812266a4d4c06113512cbe72f83851f8119ae597866a98133024826402b80560c3c00880871792468a613c01b184d23ae47591e2966b192c59a4e19872e0432685cc4503e2342a5ebc9f304e228524afd1a304a2021c187492397ae125a48bc91712be0184491487d8e1a006c43e86e6877f0efc49247fd8ffa27e216ed1c105b935d69d7932b2af929ae5359356961f09a413a8b0e98d7006ca2a8c6b24d50f5e1eb89fe9ad7185c843434b998e136c1a58e18965b16f46b549a3934627e2505c17309b51e163c2901a94130e0459849eb8b7a23e24e9cb2d13d6274c11489fa806f00dc015444195ce110456d49ef9f6645ec72b49e1a4d60f9492649d7861637aa184d5c1061126fe72a8a08937b2f6c57349bb937e26ec4dc872d137927264f089ef0436275a4d1ca0b087e281a1a6c9a313fd013e027940b0699087e4e489bb043e26e24f1c9e3043e284a596cdd1165a08ac55b4a399ba228e45124d5590663a4414a4bdba2f62f6c6ba8fda947b08ac10e8a3c9aa312bc26d4ba78ca6085a184d39b0612146410b491780ce019448b4b358c9a0c3a45bd32709b5137628984dc8af315d42bc82a08203047c080461f8c3e2cd46aa8f168c4b1e7432f88b68c3f2cd46a88ba6896b189425a861e8caf195c7464eb783fa41c2755c1fb1df13a76337866d058e19f45a54e7981be1d6a0c9c077032539368da89f5087107be0f78ee89aeb07ec7764bdba2f63eca59ace791e1a065483d437f86fe35d48414839878224e2128c8db0749093e127825102ea20e258ec9ad167609745914b19aa6e2cd2563cab304be2ba2556c25904e22c72438ce9d220d21be2688e4c907f2c4c1328b468bf72ab458c8ac6832721bc0c988708a6f10c429b4373907e17ec1b949d5878254b21c0d1e512790dce5ed912f07023aaa1b1c36313aa3adc1b94ea98df60b3211ac2351359064e0cb8ea8832306440c98195032e3c72078c5f701e13b9e35786a519193ade1c28eb698c3113423940c7818e3182771c68d08dd038e071810c970f10c45c34e7f9c8e2b9a73dc4bf253d029e053802286f3406c7f2837920091d9684087651cf60dac73f4edb89f21bec35285a286b315cc1ac4ed989a2) (ReplayFast.packedGroup 6 0x26fa121c05d007a3cfc010819d04850bf69728c4127d9090e63383d1256605220f0ce47124e399a010c05d0036166c2ce859503c20a1c0108243174e3cfc50189e8848700f44bb95a91cf62e34678814a8043078402e803d050e16542cd801b00420bf45d340218b3a078402e801b00420a1c4f481e100ba00f4143801b1e7e090c17ec6cb18824b92121c6cb27d907862ce805d033a006c97c829904864674ad4803d05fa48a40f0885d246d0bf601e805d04864674ad488910b3a4be414c85950b3606840ce801b07020bf4196851f0eda076c7cb83d70a831564509451f9122467497c801b13ba071c28f81e11f760f5c2dd8f9685fb4674ad4889125f20bf45d38e4713ba2d4c500438180ba06740d0859d25f20a64121919d2b5200f4448825700363cfc6b982fd065a071c0ed8f331f2e15042e3899712f237441c08c2c8b8f3cfc0978e471cbe26d444e45419c8e25620e3c2ab038e052c08184cb13ca095217ec33d1cfa4d140ed8b2c8487167402e92f905320aac2ca859b0342060c189801b0bc6176c1e482fd00420cdc2a082430ca62774723902d1cbd090e14c82ab022247cc121957d093a02bc67889dd0ec9150614c82ab1e7e25dc08891f3048612740578cf1090b27747e042fd8bb6178c38e8679193d091e23780ae80bb00fc02e875d0036017412384f90b2e1a94357848505fa1a0c91082af0b3a150431d89dd1716171c1e883b31f751506123805d003613e42cb86a50d5e121417e859d055e2b1c6ba8f2326de0f4419e42fd91fe239417e4485848e165c02e84f90036121400d805d048e1a0c01f85408d071abc352859709f233c45d3860111f91506123957b0b3a017435786a509f236ac2a089dd0c763bac7d986010d063e7c79f81f113b1150602e82470d5e1a946d5957b0b3a060c189840313ba3bac6618ac71e7e4a5c3ae8fb4890b23fc472854125b908f67a9823d1f95091e242805d1da6017424282bd186e18a427c801b136e319c26d856b01621d9c37786e1048d26de2428c7700b926ce19d815e890b017424289b30a9e18e24d9c4850b2a017400d8a030c71121601f801b00ba4c844d9853d0a9e177c2ec88dd0cfa02c424249b38036017401e93210b2a13e45018e7b171a33c44ee814b1f663cfc5eb89d8815f2f2c4d389b708fa26ca02ec0af00ba167419a48af82264f3c04743e5929e0ed45cf405d915e4c84057805d007e0f9401e801b090a1d9c45b81a2890b0ab44ab89dd1a7d0f96058805c83bf15644f78ae680bb22bc2cd803f007a4c842ca80af00361214825853d0bbe0ccc2ec88dd0f02077c467806d00b9077e05980190142028c0ef83e51e0a27742208eb080bb006c0558f9700b91216457859b007e00f49908595015e006c2f083c9090a233c036805c890b1284242405d8346163401e801b01561b2c46780bf1842017476b86231c024e844ec4e9797d633c2638c0ab05b522be0578334890b02cc0518484815f006c4578021015e165c2cf87070cf122de39a88c4815f19dc45b84f30a8226346cf9429115e0c4c19c81a30306100c63880af1a8d31c600d8ffd17b60eccab648b7867619da457c01b115e165c2cf8e96915f22bc00d80210cee1dec2798541131a4a44a148d9f034622dc96c93af24ce1dcc2068f0515b522be00d88af0043166c2ca8020915f517424b8c67131a006c457867709e62bf4ad58df6915f1fdc33b467991ca19e42a088ae890b3c146788ae7090a27748224acf9e4241040f6907683f331c456781f903ee3d1282bd3a120a63c1415584aa939f273c4ed825f13a1109621286b91da53ac6a8690749d5b155433b4d758c561a9435788fc88f32b6c574847915c51d963b28f150e424222689c5970d6a3ac253ac2ad1a2506162c98a74827b061409e4d0b9d6e48fa523c58d1ae907ae0f58d0a818f0cc4756401f803e031a13dc27b148d3526141924e8b930aa42e44d0f88525292686c2851a1d15d66868d48837f15d40df4915824224526cfc11f188d14362868d9e98870aac6214afd8d1a2bf264ac6db19291f062a887c08b57043c2d54cbd8dd632f2689c7091a25005e00b85ea94eb047453a47dd86261f725f5c12117d504f60f8813c8b8704b42e1414382864e6a68cc7071a313cee79d89aca0ab29fc53b848112e13d7e7af84c324b1414e4f28f0485ff0bfc7cb418b9f9e399c0c58f808c1702a43058f1c962b096c4c44125804a04924c2c0bf01dd098613c819b04c2261213dc26d04c209ec58a504f815e008a26cc4d91de911fe23f8970a09b15c4a719314a09341245334d219a423f3a19ac335007e3af4825cbdb1cfd364e0cd8aab1b2628925e4c061145124660328918837f06fc5b8489f8d46227c5e4483f907e2b6a824c92d078229ea793c48d0ee53c762198f139186469a788c433120522164428fce85b704bc0e882da959f3c840fd910495732b3c55c825f155d3ade36d8f1293df3adc85781f903f63c7219ac2bd0669269619783ac8ab3454c4f79154866b00fc00d855909f62f6c57383351c8e277493989a5174d3ade8578eb71e210cd65738e4b1c8e0cd47dd49ef8cc619948ac4559807e27bc5ed8ae71c8e13cc2ac92730a1e085a4f7c03f13ba0c4c0c189ee98e33c9c83b425398e2094a823cc672852316a822d0c52172197c860445d883a)) (q (ReplayFast.packedGroup 6 0x2e9c9118fbb143a2a8a2a3cef5201a485430e43c7801e0a4c2a3859f00ba0f1a2a3c54705261d9c0748aac88af1b6c22b45478526151c27981ac8ab700840d64547801e518401083c7a9da0f541d08ce30ab507ae46c89c881cb0a4c36480e90359003e6c1859d0526003c37985bd179a16ec0d680e500da022c086400f8e120a4c00785e9035a03a4613400f95b21254651870929960f1c149800f098615142a384f51b9e34a437181eb042a29ec0f441eb93ba130c53d83ff1f7e10ec00e400f95b21254651870929960f1c149812d0306173c450800f191a07aa007c709052604b41e394cb19462b6424a85cf001e13449ac8c110a9e0abc15580e9068632820f5c709025a003c47f84db1bae15744ee85ff0c02333c1898d3f188a354c0f59555269e101c19d90a68b9f04b426484cb0a76143c2e785130a7a12b45d38a7b274227741ff8d6b15b52b666518709052604b43648aad0d8e13d433e87bb016218ea558c01b0f7655e2544c6c1167a1a1c342854c836728ac49b8a8915b22b740d98ab097774cfc41b4b3da6661b024dec02528762e6a486d41b267e118a46fc8df2665131e263890d07a9131e48689bd07a23cd423b89bd121a0f441578089098e043401e844c937f409c76e89be9533100c6c549bd921a169c2bf83af09e613e427d890d1aa219dc166833504ae26f454c86b724092a6633b8e551c8e2a6459e8bbb24c626ba4dec4f309f213ec4868677059a0f44263842d1b560aac175803d137936ae27c84f30cee24346a883350d6e481414a4d8ba4aa10326bac03f07a935466a884f909e619dc48683d5059a13ec7238e5501622eda6a8c90d0b4d26f608680cb1ab92436279859909f613e44de8d5125f224326a8c6771aa203ac7238e55176d35465ed86771cfd243633b8347053e09fc48649bd816213cc27c86770b323544990827f180a26f26a8c59925f20a7a6a2d2f9052d2e2e38484f50d4a164c2ec8b8b1aa131d68f793d327190b9663a82e49a274dbca7f4cdf86624b5a64ac12f03a204747614c778bc255aa631c2af0e12044425688a1027656ea15bc56f18c5078e8c58e91056e078a2ead53b0ba9312e7da88bb1dd5310e7da8eeb1f823f1c20b88ba8ab7157c2cf855b0a1e1c1c08886a50ce930de8c190892166101c85c4bcd8dba36f2577c4f3179a56b221fc5530aa2007600e843f15dd2e6e0128128973305fc0be843309190ea61d491a507924dda53dc013008129562ed88b0811700bc045460d8db618321dece73070e3fb2131ca5914ce0ef453d426194aa2e6c2c28b988337066c13082631b25294e6ed8a52986b10d428c86030cb515de9508b4b0cde15da491d16f124530b636e86e50d85120e2418a66938713ac9698d428b1f163c4e14c239f963f2418b8fd298374b0433b4c1196961a9c1504483890629ba5ebc833186a2152187c515061d2f163d3941495e31ae468948d991b2089c10e8af0868b3f447ea8fc9068a3f32541c26f145525ce4b98a83145d2e1666f8f2e96a732540884253825a094a596cbb704522cea1aec05906b92c66113821d1465173e25f85ce962f04b44508ea695a74ddc23b436d86da22ea556c6e126bd25b6556896d04de2922556c26d04f2263a53fc213042a146e28d92e492d744cc7e24263947e098c4b54a5f893a100251dcd4526c9280637186d91db509861308d92937f26fc8134899a7a6226230dc4e10c3511fe53b847f14cd04f62b3813c8c37197c30d49e98dd21b0a4dfcf4302a23dd2293c8331091110e3ed938f08862f142938bbc936f2ab458c49b591c610f24bcca3b138d249e437942091fb2a943ef43ed87da10ea477cdaf1895227635c82cc911b413442a485d8e1a10923f5c5990b2636cc53a476d9a4a33223b2c13726dd0b6627182d88cf3362c6118377182118de7c4888c8907120c53f4559a002408c22990148a831bec78541c5a56a00d40e2450b89f230fc31b4425a0c617ba166c6bf06690a4601085a6851f004c17f41e1a0c255b2010c03f0041071e75b8b851d41008602e801b004213cc0e3859d051e1aec2cb86b70d5a00b4279801b29ba2b1c6468aec838f008402e8313067200f419d833303c2153c16081c68487070c56941c789e606840ce818300360b34a14952b183615b41d281c71a721f7c76241c7838e1c4a0f0c02106660cec02e803d067213cc0d0819d03060c4c00d8a5f0b2a14f42ef85d925f2136c3c08243070227740f082911f7d0e0674b8ba683c3100c00d89dd03c238cc08483ab07ad090e00d878109b64be470084ab0cfa33c44118d3913ba07847e38b170f71078633e860701623f7c21688c511de0a6406587eb1885008602e81a1033a15fc00d802104860a4c35d85970512167c6b3838125660f441d985590a3e078450043818036142c17e8f3e84870e0402e8541048619dc27c803d004206840c1801b069a50a47698679084a411c05880af200d19e618985c78fbe3d6a2a0c3810cee4fc401084f928523b4c00d83d10ba63a8a121c05d0042067479f82430b8e147a0edce5f1dd63dec7dc8c6d1f69071e3658f330532076c0e343818cf20e040108c37069a150233cc05d0702147c79f8021033a171e63383b325664b9228fd0091dea055c7dd438184860cdc02e8021033a15fc61b83d12566142c72380eb0162) (ReplayFast.packedGroup 6 0x92c0259043050e352400d8913115200443658497268602c426c8df7255e3d7c0f1877b0a521a3c2bb41e38556006c5328e2b0996134426186010c0a1034349887d17e20b4c0f18a6089b319dc91d923714c9125e15580c30156092c029810c8497006c20d41e781d6092c0f342c780a6022a126c0c30c120932125c0ab01860aac00d87bf0c461d6c219891318421c4c91d93ae83cf02c4055801b03ce244c24641e7803603ac1558a471246427c0f386090d26132c2618605058e092a1d4d09f101d092e8f7824b28b50e061d281bf074d09c69f88a5084bf15bc37f40a78242515c02d80a684bb264412e898704b225f212ec25d04de2aba09dc2af0b26166400d85db18c63cdc9bb85e325664dbc56983a91d0e04ec06789e1051637f435f82850c062262107d33522d903260e486790bc2177c2ec84f30036083c2ca80c90c0e3d042ef85e10392006c10780c90bb2097c13886790c0e19f42a983b11b0610b421f900484e3097c33c85d90bbe17840e4801b041e032430385950a7e154c2798e3f0076507c3398ee30b8d097e2ec85e10036083c2ce827104be38fc7cb80ab015a128212fc25f0cf222a4a374271841e16542ec85df0cf217840e4801b0192181c2798f4084bf17840e4853f0bb213cc107859d0cf2177c00d80c90c0e006c12f868d08e6516c06688b484bf12740588496841f09c40e4853f0aa2154c33c85e10bbe1764279801b0bf6097c10783810cb600dc30384ab0cfa30fca0f86970762360c50e838f09b10e0633c801b09e6072429f825f041e17ec13885510aa6178479b85710b7e507c1d892f91b06208c1c08a1d146a0c522dfc679003613cc0e4853f04be083c79b85df0bb222c42fd82710aa2178461a8d831d1e16fc34a87191b1e103433f8b808e3307242a886790bbe176464f842c8d2b006c45a945a8bf7072429f85530cf217842ef85d909e6006c2b785fb249a1b3445e8c6526ee39922fdc4f30392154c33c85d90bbe006c29f856f09b6181c33e82e90bc2097c2d48c650b8e26ac86780770bf610fc760840d1ada29822fdc4f30ade16a433c85d90bbe006c0e4853f09b6181c2f0855304be31942e390cf00ee19f413885510d7e321c4f893a1264221d46c98855120e41d22e3c02b0b033864a4a427184e2006c2ec81c90a7e29d42a986790bc213cc12f85a9187e083c2b785710cb2257c32c85510aa60ec41c0884920090e0644d93e91a4109c60e4853f0bbe1764279801b0b2a0e020e4c01b09e60724010853d04be4be401e858110460ccc19c82710a9e19e42f085df0bb227742e38b8b1bfa1afc30384ab1f8210b44788093107d171e2d494730ade0c522c0c271039214f4010854f0cf217842ef85d909e6006c6478339066600f497c83810ade15c414f86cb154a4b943ef899706290d2e79b843684e3072419c81c900424c8429e854f062619e42f085df0bb209c42b785710b260d2a1bbc729141208b41eb434b99b20d2c47e899686972f6c7758e572b223dea138d3210bbe1764279801b0b52136c1c086971716181c2558f0513ba3f1c7758d4d1f69097e2b68c16839319e42f085df0bb213cc00d81c90b2a1c64371825f0a2223743468607087600aa12fc34b0cf207242ca87191b0617842ec825f0fe2177c15f425f869619e40e485950e3216740c18d830bc217644168581033e097c1d295d9287e118434a85fb1f9e3f247ea8377169d097e1d892011fc23f3c77a8f811fee2db4595825f04e222022c0cd83039219e42ca8719069617842c085e10bb2171a416c5e10bb21fc60d085810b8f0eac1d2805508c23d345a74581969e1f7c2c08f4c869719e40e485951b0617842ef85d909e6006c50e834b1c7d07262f084f30b8e16a433c87190d5620b434585d90392006c28685110d0a1b8c3448b8b1b06177c2d4801b14f60d0c1e586ed1ce20d8c7298401153229822e3cd830cf217842ef85d909e6006c26484d10ade15c437d948f0c9e193426e8e3f12be0f2c1d8889b1a7228742e347198bbe13cc00d820f095e1fc42ae46798e32153c33c884585520ab457647198bc219e46718ced0bb2211438c83211c82333a422cce302120eac1d846798bc233b408485530aa219e4a128ce319ee27a42ba8d251b82332233cc53f0aa2154c2f0801b0306237433c85f319da52b46678d4f18ba00a44e883171b6238fc65d8dff03f6198c42249d1855a0aa455146798b3a006c29f88dd0aa2154c2f08ced0556042415686ef0bb20ec41d5903b13a2333c1908e3f006610ec1f583f707e623d424b8679158127a642483eb1ba5274627982e89393006c7ef49a586664ac24aec337237d256e4ad827d04ee27424adc95b04e2257246cced510e522860239213267e4cb2072c0e50c3b0084a5645e791865422072c75d01c9173e3648b2722fa27a22a6c7090bcd151e6168ca280bb03a4364400f8526017400785470d910f1e4d291a2801f0f1c01f84f500ba0f1c149812d001e1c1c2a188a10d8e151e074805d28c1003e00780b1178901761e3800f052604b42cf85970a8e1abc352805d07aa0e842a68ce30dbd1536313854c8a8f003c149805d07420f544f785cf05260f1c09685970d2e003c0a7805d07aa0e846b1865d0a9a17cc0c185468b9f003c149805d1ac656b4288851307420f542cb859f025a))) (q (q (ReplayFast.packedGroup 6 0x5840048ccf0552002c700876d18762fcc43c80450e9a1c8c99680d30ff9063e01d802282d313a40c78bbb1ac104a643c8c3a801333e466782af00162fcc0138c3b0aea380427881290e9a1c8c0b48cff08aa032464d82c503a620dc0878008858b333c1c2836f19e6336c35f87f68013380400585751876333c3908009064233b2004ccf9055e05a467f84551936002c5f98ccf187613c470080270aea04a43a68723106e034c0648165197e095c15582a9053200242ea86bb188505a66678c3b09e238040058bf3004e15d40948749100a0aac15782a9070e05a464d945519b626f49fd921282d313c401381290e9a1e7c162849b070e1d2440287230e8a466c0e98169106d002615582a91b09001e0058007187600240fd8c308e6f4904676400983a214246678165000e30ec01487ed00161d146188bf90ea20814004446389c64d8a003c00b000d05a6087838723a638846e3883708c6121c37e81690e6e4f6a2eac1d1040a07b415682af05522a1455085d515510ed65c48953076a2e822fbc5f719c90e9e48983a68b93172412e480f9d2a49323fec2ab04ba33223f8c7110cb514d67d98bdb1dda25fc4254201a6d6080209acbdf00810026975800902691066283831f0a69045e3008116878b10641e2413d89d604f23e7c0a3068e1dcc0758a4712263c9a3dec0c91405179e08f85e68efb13a444b42ff80162a9200ac01505fd05de00581768ecf0f24430474b8106568a399c2d50f791c660a584cb023a12fc78981448057144401546ff91b6257a37bc4f51d391bce0c18d548a1b13cc28642dd89d20b72377c2ab1b2104060ce81008c17048430546e980363c72370c0c9198d1b060058f068d3f133c62040378a2200da127c12d049d1a569f78ecc8cf313e47734671936e2ae217bc73305ed196e2f780c90bd918262dd83cc8c0b1cd40be45fd825a26122fdc131039e3d3a2efc4212545137648b89711382248226ac4c728e1127e4ad89f713b609bc4b244558ae206742fe8c32839300fc2798455093e0724ab58ebd29a215b43838c8909e65344a3884dd09aa38044ff44d5aad615b426a84f329a23af48fd81150222193471f833b04a20ecc69c89fe893f11540e48e4e88ab00845a741b5a41606d2221cfb31fae055c776440b89f64fd21b6cb6b0e062caa1a8c1ad1c0a069a194cbd928310a6e0f68fb0845f0e4c629420b8ade116c707820b00320ffc37b84c30d6a178ca1441f3975a5012084c15f0616549a063d1c517d64e6a024d0ad00923e5204ec09d1e963f9204ec40b0822403a039c767001733b4039809d1876031c14d945f199e002cafc8d3d1a0a380467f8cdb082a0db2082c0a528a102760058d05020a01cc04e8cce820b30ec0058d0502ca32fc06380e900e6333c01482ab0552380466494450e96202c06b86972a19031e0398165199e002c7008c3b0052341465f8cf3082e07d4a2285f7017a1d2c22a836b101633fc66d80d70f9e1a7c664409d882a33b2039ce0100e6002c154809d1a0a1ba415586e1055a03a407386c519924e1c4e781f3197d01ce03986f30212506403883292bb23dc204ec03f295a027400582e719da1ba437986e1020a1bbc1548421084e10ec360846f0162255c42684431afd027600586e10dde19c427b855505d101ce039809d00e6002c37082ad0dde0aa43388aec80e71bcc3708073019217b4676800b2802269419d8cc11c023dca039c0c72816053c00586f30dc219e469e85ed0ede333c61d8b8510f21d24039880500a208ba063c14f0cf2060c00586f30dc217b43b78ccf18762e1443c8749100a031c117c5cb19b6225c67f40c7a832515c07381a48017330c063800b055a0aa4a0389dc818f031c00589a51982360c61d8ccf19da0ab484f86f30212380411783ab06a2153c2928ce286a31ff46a78d2303da2762117c2ab05520cec4d180b10c5e35044f38d1113f1031e422800b8016502c156909f03a20aac0638cc3193632fc6648233040a349451840c7a816041415480e7111502760e8812f02bd002e0a78183007e4f746678c3b0016100c21485df117633b4192809d1b0e370c65b8051018d02760c1803f27ba333c61d814f0016100c45d8ced0bbe0c5c21184290dde10ec0588e3f283232d2005c1d1025e057c01d801b007e4f74667814f030630ec43c874b0efa0ab484f86f302121bbc005822f06a257641d588f701390d4667681d10dde17ea117cced00760d44465822f21da0f4c7478439087d0d4600d9419015623d2117c6f302121bbc46583ad21da027621d8e3e801713d401f93dd199e053c0c18c3b10f21d2c3be87450f460ab484f81d1001603a4afc8605013a471c0d280430d7219e41e785a11616127c1c585630cba11441a88d4b045e3472302cced03a21bcc08486ef234617ee747843d003a10fc32e83b71a4608bc6a745df880610ac7b245bfa5a24ca496c4577a8b2060223dcefb1cda0654810427b89f22e2c7b5427583c611ea134c27b04d22afc517825b156909a634b8df104d209d455545299fea2d3a26cca67125a0ed4536447d942a11f44ff41e7808e50720f1c0b10156030c155801b03ce092c008810d0d9622a402592d103c61efc942864f03ba1c4ca928c1b0cee46d425f84fd0f1e1edc6f58ff5092f00fc5a741e38556030c08681e70156) (ReplayFast.packedGroup 6 0x33ec2e587470e2e13bc662866102ae12c429882d70971103e43583cf0726335c677841509450c66a56840f19a1001e277802503060c6467a94ad19a2001c207c22f29b1001e43587450e9a1e8c3cf95d305c23374201840f000e33a218cc3190c3b52b46684319882e3214117c1fb198906866538d8d1ad227144084003834221ac001802107a907a625293fd1761068600185a700ee21449ca93fc8007243c683886b0bc2327467d80030c3a068461e8cd1199600a440887450e2a1e8c5a68cdd045e335c18c94348007000c9ca8cdc800721ac48780771a0e4fa4665932103d20f24a568cd10bc233ec64e805f0006129407f86cf169a1ec440589cf171e2d944aa8a7716820b5c136897d267a198425a49cf90d6243c03b93e919964c842f19283265609a20f4c4a9094a314c5368ba527fa4cac0f449cd8bc226923fdd4350ff62d324e2d1bd1699270e25483c9004229b2428c6d5094a03d407f86cf171e29dc4aa8851178d1df661591930ef927062748c1c936f05cc0d549ab9dfe38dc1c38eee934b0cec1ea49a3807a233a4c8cd831e7d261e34e841301ad261606284cd11020e6c0f9454d80360ebc2a683b32092244c8d18cab0319260e055916f26863c9c0298b9892fb044c8c2497b886604324b6c01b0c09259600d802f12bf020c467495b803600ec30240e381c606924abc0b105cd1c6e38d864917c524de2cc85930fed248645488f6922f10e417583ac921b148479f4903856225bc1398b1491fb1bf497446f58dce1bd247cc613219109ee35d812d04f523d66c1803102bd223e49b8add15762e0c568420b8416223a0a8c8f502a2055c7bb420b841605440ab8e5091eb3d1c0aa8ede841739240aa8e34800f001c105424b800e092a194c007065109c6003827084f7001c13d48a9800e22a2465c0071f311cd600387348697001c1a548bd800e295245dc00715dd0c3e003830e916f001c5a94541800e1502458c0071bd5227e00388b69133001c44f4897800e2b1a26bc00709ad1176003845c9117001c5934881800e356243ec0071e0521d60038dd6800b001c0024861800e275a426c0071d511bde00386f6908b001c64c4579800e15e241fc0071401038e00380e28ae7001c2b94359800e0d6241bc007116120b60038c2e8e3b001c38e47fd800e31923fbc00714a11fb60038da88ed7001c6ae475b800e325a387c007193d1bee0038cd28deb001c63f46f1800e32420c2c00703091b9e003875a8dbf001c5ff4515800e145229cc0070a7119f600386fa8cf7001c37a4675800e1bc22e2c0070b8918f600386e68c0f001c36f456b800e181a291c0070cf9145e003867a8a1b001c29144cd800e4c4a257c007095d12ae00384aa8837001c20d43db800e0f6a1a0c00706810a8600382a08247001c0914111800e0442086c0070219096e0038c7c83d32c3c590825b1671077679d93c3099a2ec20c0c0070e6a06020ebd18b138d059679f89c680df01bc32792dd000e006c03785c103ae1efc327851302ca15443dd83410a1a34620b2c7bf003601bc2e0870703ae4a140f487bf0a261c1c942801b03ba1a2c2da88d71a320574742406f82ca4a14037897e82cb059433b41e9800e057453d81e90dce35cc38d416583ae26640378269250a47f49ba865d17b63f4c7ed8eed1fa213bc20485f50c4220743cf8d831c7e3f24611802901ed01be0eb89990f7e078c13f81650a2e19dc3898d8317b61dac7e98fdb1f9201bc20a88330e9237a228bd28503ba1efc00d85170ad618f446187128c7b001c2898c5f054115ae28b87bf00624a140ee863d02ca075c4cc81e304fe3f5c77684431fa615ac2158fc88ad7001c201801b064a4a5c45b8f868a2f078c9428631068d059694281dd0f7e006c33a851702ca15ac27c84da8ceb19d491d85b50e1a169a33ad28503ba075c3df801b0a2613cc26d8d9f264e040c481871283af193c0eb92dd17ba1db20ebc2c1250a19d430087730c9e19d433787bf0a264a14300801b09ea136c0f18c8b03ae0a7c2da85c102ba53b233ac64f0e1e19d4383876d853e078c14b4751930625c46e68a528e933f6473083871f911cfe2b880210b511cde010840a8e47131c2d44609800e1cd46ae4605800e27120b6c01902d917565b188f88aeb001c2ce87091a3617a22a3c5bb0cb51156311871887033cfc0a7901886f719dc75c432184122e02162ce17236a4a2a157c0a30e7d0ab6798834685574eac3668380831306246b042a992da289c55b827312f509de003860483a716742a341d1804a13ac486416591ae3a4a094d0d321fe126c78f406ba36201c40d64045a012141c7f7400b9d7e2d3a004c60907a9001e661800919f2360c00340098012059465f400983a208140aa8521025e0ab461d815f03da2732003c1d10012330c0aa8007199e009c02f800903a2330c0aa8c3b0aea32a43a387170e6d0026005806b008a002466782ab055e2fcc1b78cdb28aa068a035c04500d633e4094800b17e504a6667836f06f6336c66a8ce280d7002c0228d15199d01160228009199e0aac1578cc91936515466d806b262a502c0bd8cff17e6158c274819705560aa47008c3b137a270c13b8dda80d70abc155945519b6333c0c1800b17e6009c02381d301a601ac391874d199e380409441d399920aac154825c808b)) (q (ReplayFast.packedGroup 6 0xb643e782e085eb38342038e1c85c3000484f897f05b20ab216fc0f717ea0e1c1c28e2885b3000425284a70852108c9e991b517790ab64bf8601068e0ab414581e30c7108be21185ff174501a66ec80691c3907a627a85e5054212bc2ae40ff87260f32034c4a918561e8c40087b50e9e1c9436a80f501fe1b3c27581951a8601a48b291d683431ae414840f799a21d74000409f8bf2027c1f34007864a138c16f40038ada0a82000c00100e62fd2000c0031a0e000442781a110ca215c2d980f70c82104c00387e90fca1f9c3a78807103a03cc69d89870f8e216c3b488628343000c6838001109e16cc42b81a110d2105401384e7070e0b843d0874f00be146442380f70c8247640fa841d045d068607b8641078a211c42b84a918561ed4392837501ee1904012819505b250b207bc0f710d20684432842701ee21a42d9840907be1f2c3e984a705ce0c4c22441a1871234aa07bc02705e9000e68380f70342009c1c395e519d207a40d08d0701ee139c1c3874500060c7c1a4841d1692376401384e7070e0b843d0874f0e8a0c5c6d692b118b2053c0ca88788693129422d841d16fd0c7e01384e7070e0b843ce87e5000e1e843a78797233631bc8ec80f303ea360469791fd0ed208c46e38cb88343334400181a10633108417341a199a20c640f480f70006341c0d08dd507be1f343f18007237e37720d0ccd103d203dc00184a710da0d24173843917120e2418f8dbf1a0e384c3b781a0863f129c248831e834306847134349894a129c5de886d08710c7e4d8806312a50c660f48d0701ee000c66891bf06ea12a461587b10fca372467a42d981a6177a0f4c0031a0e100c0f482d9173a0b9c6ce42d9880603dc0018d0706320c7c8df80a506923634af682d907f6180c21e43498952313c61587b50e9e139c0ca84fe863f105418f8387004e0b5420184e7095212945c794a31bb230ac3da872517da50b434b8740863f06546344319abaa128c01384151c060bd61c395e485e7129c5c441e99a0e000c209841708060b9c6cc41a1894e0c7c32f88b9286903de0008d008007000400183371b4a009c70e80011a0e0bd40d04003866e000a003c3891b91000e19d8d0709ce03dc0c183130952129425381e91b46009c0018007070e27041a48dc50f2e1e6c6f18715100a0bcc25b88411c4e116c5c741e98626341c0f48027000e270417a8a630f2d07a66838313094e0cc46c48d99286a197caee40f783d2000407b83371b4903de0f480f7066e0cec6d140f7866203da16cc39329463b64af640f79a0e07a416c865f062612a425383191b120dac22387d10f461f2461583df1b5a36d41e280f7071236fa1b5cd070812104c6da8dbf078a36b462a8375032a299a18cc2d90cbe0c4c25395de85b30cdc6cc41e9862600046838027000e07a417a8e1d1b72103c4e041e980060c4c68384ed0692000425281e9082a2e7470e8dd908b60e1c5c741e98006000407b838703430cec71740f7894e03dc1e4885117120fa45c040f7895212942538b7516ee0fa45b9400780060c4c68384ed0692009c00084a9094a0cbc0f480f703421e747178de30fca0e1c6e48393000e389a0f4c0011a0e12a42528415173a38746ec845b070e0e4c5bb41a19a0e13b41a48027000212a425280f706321e7470e8dd90fca0e1c6e483931c26001e22d8b7680070c4c68380270f86000470689c10f2e1c540018db5065e382c17a8e0280070c4ca1a833b1c1500060018bf51a0e001c00081e90342000c16c836b0ade117426385a488bb12a44e183c916f201944a6436b9a0e07a40d084ed00020c4c1a48cdc85b3214c27683130692211c2b780270f86190416c88670b660bd620a831885b355ac675853d0e1237f42ec856a83d3532443541a1800221a419d8d990006300c6838da30cbe001c33b8a7d12b201945ca40018ebe52b400380031a0e1464263800119a213b45ce8745183e30941b581a1185217840f4876117cd07a625287970f3a1e8c3f28b4d0e9a122a0d0c4a70cbe0c9422394af05b100060038d07000652b43af8519098e187440b845d10221b7c30d8001180636640d081e9081236542b587550caa1b846cf8da30ff6329a0d0cd99063e368c2f091db09aa068462741e98952129c0f48ca7169a1ec43d687d70f4a111ca1a82f30cba368c2808c7283d315c44cd85a9092a07a2000c61b0a32131c27687ab183e105418b8001169a2fbc08f85710a61000625484a70f5a1e8c3d2879700020bd228cc85310d214642d9461b9b1236e4603851989da10543a2445da95a33440038817098e204468380030ebe117436f85190f56307c60c8ec907be186c3e686970f5e30fc5a68d9f17dd205e2f186b50b4d20462ed94d08c37341c20a80030bea0f7c3e488170c36273461447ab89da1d1420a8cee8ebf52b430e80031a0e30344238d8d004e376420a8319139a378a18cc4a706311d365f786970ebd1876435856f000e31dc68384c70b4a33ec67785e30cbe006c60a8b6b064a18723a2c36f2ba61eac924462580362392298cc07094a129c60f831716ca2d645af8eb7277112e61928e128947578c6ca440fa3ba50d218cc3250c4a03da003c003000e341a117d05910c5068601281a0800f30f4117886b0042060ca568cd117ea001c1b78cdd06321d343cf840f0bc2) (q (ReplayFast.packedGroup 6 0x42c0928053024e05e40ba84f30a222c5c042417582f205d400895d90bf905e61d583a5272a410a0bac01b02be385c96b803911ee46d2093c13907a90496085813900a6053c06981270d164d0c1458ea723224e743668bdb00860cd41e983b71d6a3bd447481251ccd049e08593150272014c0a78697022a0f441d9900d02ea100c3b982d71dea3e9427780d7103e1d3c0938d2101ce226a0bac13907a2042c91183b3200e4c547c0900d022a4a447f0841705ae290c77a888f030e28aa09cc01b00a605d405880ab0272320c151827b0bb616ec2cc92a507c20d8c3ee849682eb032447541398e12014c32d803f079a25944ad410b821605e40298293054602ac2ea410b82f205d409c810b0d9105d60bc801b01864d0c0ba831122e6233a09cc13902f20a8c085c0df021504e6029801b189204e436543118d160f7217ac70715110bce19a8555181d065e75f8ff71f9e3f848058e67032e22820bcc0e1021702ac4bd408581922b2a029c10b02f2021417a80eb05e6014c00d80ab0162244c9488b0d0f6e299a17ac2f3010a014c0bc810b2446410c5ed8493299a0b84514889912d10216029810b244602140f3ca3905c201bc1884085a446042c7e38053015602c47df896d0b8a00444658031054619147e0821711e6104c2c74053810a037c0868085051605e4073810b00a619a405581e680a7014c64941e7810a0a2c0f381790d6e21f435680df01d6488c058843310c2084c0f589dd02c62114948840c810b05e40858243021a0bfc00d88550ae2014c5b88085119d090e06e80c317ad079e08581e7054657ec24a8855037e17120f3c0df021a037c07386e50dba1bac0bc810b0036488c0df81c10cd2085c4ee80ab181e244c12141c1838221820bcc05d021605e44198bdb145905e602e810b24461a5c069828b01d605e417a870714723bac7e38fc51f82397c01284ef071207447bd924d1f72079c8d742f582f203ac64192710516042c911887d05ea0b8410a83119632271a17ac10b051603ac0bc8c8310fa024c516417981d649c406f828b00ba042c00d9223231623245d989dd0c4605e404286ca85e7042c17f42e1944a26e451c822100de2882085c073021602ac149800f03a6006c1ea83d10042244c2e7410b81560a4c00781d30036042c170891312da04342e786a312210b861d982dfa01a3f3c7dd86771c8e2fda0c5c18b0fbe2214520405d81ce017216cca4b043628da16bc773071d053608181bb029a15dc92b8be4856f15bc010840b19d60cf415b839f067a00cc00d867302190ade010840b0ade33ac19e8033189a0d7458684cd062109ee2dd88a9112909ae5b6899f090e2d62119c5930f7907ce2038fd081f713d429184da81ef004c06e800481eb19940ab93d48007000c35d80f5025a235a001c82118ce000a07ac27b0d4a0a82001c8d709ea56b400184da800301cc000409fa0323cfa034cb0914cd000643580f717ea0004254809f05ae01a41b7838705b237945be84f90d72347c25080eb124635c407a83cd163e1cfc1198cac81eb0b5c04f806905b200045fa80f706de0e1c6f286b928ba128415b886b01ea0b841e4829081eb03ac09684f9238611cc18281f280d3000403485ff05ae496415b809f10d612a45bc8b8105e64b4407a92bd27fa040c13583ad01f610d42e4426b8bfe496437594e081f7040c2548b7900020eb421a82fb08d22d3c38386b3172a11146bd40f5856e027c17992d116360b5c5c080010c1e1b4c07d80f50d9e2e5c135800100d217fc16b9259014a12a45bc88e1056e031416f42f3800201a42ff82d724b202942548b7911c20adc22f82df92261332034c2d7056e027c5fa800105e62e0416f82f50d7212a45bc95cf08722e5417d8069169d0bd604f82b705ae2e0416f84a916f20bcc435945b09421a444c242df97c22c6c000860f0da603ec07a86cf28f23cf45cb826b84d6269a16bc2b7013e0004253842908460b6423586e326062e2215bc09f0002129415b842905b22e3a15bc2d7094a12a45d2809f10d60f2415b8b8e85af12945d880f716ca0b5c5c74069888a01a463442d981ee2fd41b783851bb90ade07b8bf500020dbc1c383851bca06846ee409f813e0adc16f84a916f221ac1cb800105b243b4233810c85b321ac1c9809f056e0b7c21c82f2856f027c16c886b17ea000427c856f056e108c17a845d0192006c18f80ff06950c7e07b8bf5094e2e245af83850972389a17ac00110d615bc19784f9094a129ca8a86bb0d4a2f0c09683950cf21ff45de80010d76129c9e9920515c22c14592872d167d0ade000886b0ade0cbc27c82b70bfe4964876822f08ca04b475b854108790ade000886b0ade0cbc04f831f05ea0f2401082b6865f13e435785e30b410bd607b886b0002027c18f839505c215bc27c82f50d761a9409687fc85c3129c1708b5e85eb21ac000856f09f20bd218fc56f09f22f0c17ac71d0b41027e04f80011abe10a443580f717ea1294253831f17122ef45d782e1070e0d4c5af83c920ce0bd218fc86b013e0e4c0008d5f0871027e16c80011abe027c21c8b7a813f000443580f717ea12a41e68b79065e0e1c04f86b90ade1174a8a426b84d6526204fcbf501ee009c7068d371c3a38bc04f84072556001a170c4a717120b5c5d742d98002048484f860112fe) (ReplayFast.packedGroup 6 0xec44f88c502ee069c02940518b96406c77c80511f7e34b40fd81ed03ee40747d48fd301522e32008c0e50a92154c064814f0036172c008901b1df213ac02880e31a5a162c404874f1f7e21e40fd8fe527ba4072071c5630aca159c7fd8f8300b61e0472d803311ed014609c91488023154c02880e301ee004400c9481010603fc20185530a920ba40ae80e50aa203240a7801b00e6227c0a48cbd02c903fe00d8605016503de07180510a92154c064801b01ee10ec4718cbd079a0c1c1cd860881ef038c00d80f70066233a07bc53f0aa615442a480e3254610d400d83eb07d2107446280b10a720c1c05783cd0762401a071c0e30aa603240d4843c81c7014400d85bb122d01462a48553019214fc00d80ff00a21e0421e84d111c650649ca80e30799014607f80510036032407b8393060e238c5aa802281ef03fc00d853f0aa60c3407b941881ff05742a485510aa6032429f801b01fe344c73b8175034e374c68581c700220d5ca4041c7803622d20d4c3cd11c505d62a4853f0036016c935857b1cb60fcc1af40ff8a92006c07f857b0f0103fe07285510aa603240a7801b2316069c6e98403016210e448585df262e10747c688eb20a903962a485530192006c03982e9041238f416981d301fe179407281a92bda10e2072c0c90aa61524174807305a605740e8936f1cee38f42f281d3038e154421f8849015a05d407241d180e6154c06483cd03a1074e0398553019217740e8cd631c79038e935839701c5071e2a485530192071c17483790f0a3f9480d83cd07060e5c1949016838f15242a980c905d23a220e1d2f9053106fe35e806a835313440e3417b801e01da0bac4ab1c71059697c8073042e462c0d3873a82932324625413d98120b2209cc18302ea164486f40e59b06057420185490aa203242a9853f029e38f416985e50bba1ea44d5955d05f207b41698e3d079a0e2c9b78e7702722efc4b1820501c904e61698e7715ce28b40d38c6b10be3a22045c8db011504865418a4c815304f4317840301521aec09c875d024225fc118823f050a3a4401f8a39252502a635986bb0d5202a4316909f0b6a05240b28139034d059684f806f01510526300823f232a00642f340a9a13e02a4319813d801e0d1a054c75d0d76180431d897f047e08c40908403015204e4748884919650486144897e815319640bd8daf236a47f435e8601015204841ff956925a1048630086b30d5236bc28a865902f6048431988db266904e60078139051201da09cc601001e5472092c30b0291042e03d897c8183006c4564053a3162122007c0b1012e042c0078053003602ac06084930d7a1ac435380e11116504ca1588330866244c43081250dd603a40b24125801e025c1ac82d314cd030600780ab012e014c91180d302720ab48b7813d03522f3482180ef018a03048768125276e38242648c9526b104964198697024a28b45228fd91dda39847be838903a106a68b780970216003c029922304ae1acc354817b01be07042d68237038608648c581e7138e06a45128a19147e17ec51941a9925a25e46008a1e827b014c09c82ad22de003c08580ab012e1b6c37186eb268203a406f810d0866218433a8f3f03ad025e04b800f05fd025e02986bb0d72042c007922301de493c060824312fe324c0f380971f66291451141259df640448108f851faa04f47d5410b8272014c08586b90d760492000c0010fe9065e00085608317000438f418780021fca0bdc6b30d5204420bcd18b01ce3e1a0bacd2701ce4522085c10b0273037405581770495049e39a8b988217042c02980b1055a45bc00781270d661aa406f8139231605d411b80e882eb057c8c4810c8273049c06f80530d521acc05580b10216053c007801b02721bac074815f19460c2c01f93dd0836043445482630f06020c107883d1eb504e609380df00a6042c05882ad0156003c00d9223042a00fc9ee841b115208249fe8a2914c20b648768c36824f042c092c03b0bf9042e007805300361a5c06984950d7a1ac4353810b106602ac3ae80e1024a0444074854d27ae00fc2e2841b11521e0c0cb4125892a003c02986eb024a01bc10a93590c02260c4bf4125801e0384029875d01561af424a801b213e45bc01f85c50836002448981bf09b222a40c5410b801e57ea074c2a110e903967aa82f71fb9021624a9358801f003c039946080bb57e471e400f801e006c2cb859f04e2167401083a1001e0f540728fbb00a6006c341922306462a8a029c01b00ba0a4c00781d300a6165c010859f1ace0e841ea81de80a7014c02e8293001e074c072869701a61b2422b8c0f00e606a46558eb91aea065a02ec05d00a6021401f91be810b021402e80eb17b5021602e80e901d6042c092812709a20214516817b10a90216268810b0109049e07480eb0ee64d0c655812710660b4c5144127a68615c44c14125945a2234419408584ee4d0a02ec125010a017400d805305ea488c09c83d10766402c7dd90071cce24041c48a3c824b021436488cb01be05d2042c053024a021406f812702be1b9c0bac01b12be0432093c0850d5a1adc0928139003613cc25781270df6534441688bb0c9a19242b783d50dfd049e279813929a20c4c04280e7024a04e400d91fb078e021c041904f25221edc0e440858272014c32282f30546))))) (q (q (q (ReplayFast.packedGroup 6 0x41c0ec800303c107667dd8c81177e40340f6842302aa3e92083c4f3019205740ec4101829e076469c40038192000a02ec41d047a017427994cd0192041c0f080730201078600d8a1d00663a3c3b882eb1242468a080d005201a3eec3318ef503f641840f08b5b11d2040444d4107a01a3bd47dd81fb003653347f0802920c213cc80283130042320408381e12bf634e42f9889b0a26311a02ec41d00ba4abc7f0405d847a403477a8fbb03f6029480282d5082a013c02e8732809f02f4642814f1a72060c48081b10a2622cc027423d814a3bd42ff8d5f09ea08f43ae8fe10606011a11ec5ff083a2bac064823c86072874747801b1ff9011e6af8ff72016159439990ed08a238b43cb87a3069e010c02391c71ccd083e107896e85f301cc7a640078c1e3f848029061000e197c56a42f78a22059217ac40324ce103211bc6a5046d01fe014807e85e70c5c5c892ab1c850b66192905126c2001a166c8a911890b1601e884284f7006c08cc5d30fa9026e7fe86e905890196031806512e100de2e887311e5500ae01b802b0d7e04b4578809b0d6a1aac35c8119006e008404d83a11f7500de04d802b006e1ae433b800f04f6266c03b8657128a2dbc5a883c107aa3a0213dc6b9005619dc04d82cc82c7269c48c897081371afc35c86ab24de00dc00780770136266c72f409b81361afc35c802b025a08cc35a833702c5026e35f86b9005604b411986b50136058e2f78fbb1c8e16ec394409b813617cc35f86b90d5649bc0078077005600dc35a86970bb615ac6b58fb51f8e397c7238dca81371afc35c86ab24de003c03b802b006e37f42808fbf0b963f0c7da8fc71cbe391c20a8027013500ae064802a81b313144ca402b8056227401581890d6a1aac25784f30d7e04b435c85550d26058c70385b50ae215bc6c192611c7e0c52015c0c907aa00ac6c186b50d5612bc2798165006e1ae4349816309ae35ac5ac402b8d6a1aac25784f302ca00dc35c848f083a3efc34981630056171c1d283b1214a424c2188b5e806f1ad43558313006e0364279827a81b30c4c06c859f05b20ba416b42d981b20c4c7df82d929923aba16cc6ab0d7e1ae435a85150b860b64328943085b3167433d8399079d036618980d9295a0b5e7df90ab1afa0c9c84540d9806e0c4c35f812d01b216642ed859301ee19ec75b8fbf1a2e212201bc2d7062600dc2f083d4806f1ae4349831305b24b7c35a86ab095e13cc35f812d0cf6381c3268fbf0ade00dc18d42d9862652b424786b506261ae47df869302c603241ea831300560c6a16bc6b90ced0b2613f8de68587003cac342ad8db61b8c37593af0c79022e00d88c301150a8e08e803120b6057403988c9066e0c6417393dd0cee3efc44f81a707aa4f64424429b8062076404092e08007000c3d3862713190a2e26484c102c909ee257816484bf008412f95570749099e2f5889108d611bc081925317f5098e23e8a0e84bb0ba425f943084ab16941e8856f2349083e4818266834307ec14d4189834205b44d2867682db227414841658aba00442ab414184ba3f5209cc7351e650206008820f0db61794040843d1d1e0ccc0b24081802202046c1820f0bca03242de85cb1c7e4eac50e81391f6a3bac7dd8fc515ee13c4716879b100a06247bd8141119213620a0cbdf003601042c88d5b134504e62de808117be083c38487110192006c365829f027220cc2c88f8682730044040820f0e22079a040c1410022083c2f2870101021c2438886db038a16f400d8bdf10463a3c903816d087a05ac44f88f708821b2c09c86390c1a0a648294141841e1b6c2de814102720852040cfbf041e1c2438886db019200442de801b17be095404086cb053e349c0f34255838a20a2040c5bd17be083c36d801b104608543658255010223141a342558b7a2f7c00d86cb041e1c2438880c925da0a64035420f8192479c00885bd067604d20e2c1c50a9e00440ba41c58e1a16f400d929b041e07141318254838b09ec2de801b0e1a4a6c33b948d0a4618c41b2864f010222d40e242859fa60c947e4427b8e1a4a6c00d84c90f7909c601f83cc84c70e8c33b425580361ef2121cebf134d08fe2758195137908f635c866f0cda21320bdc17b0b4d08de3578110843352fc42c41e9802207a20e2c70d0bd207142b883031829083e49b88fa83cb0794a8086f4840b0bfc42a41df9fae3f447d0823d1fa5077635386b10221075e00885ea83a71a3c91d41d19e3243220e3cf6102a640da0aac3fd273647ba0a2c1551dc1046636282cd07a903be0778119240a1c2c250411981d60af2077c0310082006c08c86050d96268c05f82fd00960a0c077411980620d1c08c8a7f028904661a380310082006c0d781c711ee1dac72681030376022416182c1240a0af493086d90e1613242808be504aa11bc14e81dd06c2060c01081d122d245748a38f9d22ce17d4273811883a3527c22041c7868e00c439a808105861c620d4cd490d3d05d62de813482cb16ecac0413981462342085c671068903fe216856b080103de2ce809700ed039601783ac81c72a44085894280a7282c5a7405196ce2b6a008c01102ba03942a485510aa6032429f814f003650c4029901b1df23d647df8ff100a215947fd88a90076245447b8fa9201e07b43a940538aa2154c064801b087e) (ReplayFast.packedGroup 6 0x13443008cf085370efc4fc428f9aee3d22033cbc912690196032892f00ce247a133c3cd000509961e8800284bf360c11dc22f0476097c00185eb27321d74723425f866e01cc9ee8e4705d2130c17393dd045e08ec4ab80ad04be2b9c0498e390de629a212fd2f907a908f65538d08847753243ae823b0192391c1178b9484771d74117894900060e84148800f134e0084148800f00ee000c9cc83b32092097c030832b1fc639aa117c75d1cb1080e1d9832d04bd07e614b800f052907be2c188fc83d3138c16c409d813a404480b84071fcd07862ee81e883b32be4594821b1585070e1e983b70005024e04981a103de3c020d8c29f059220cc0f340f187aa034600881b10e361a4c386804100621efc958959907b603241a18a7b1b0618dc0ec8403016203c40e1887b01a208c412287871a1a462c0f081e70125078617092928387297c06781c281e300446c181b10e3615140ec80b10806010401887bf0d2629ec3868637003600b43bd80c90cba266482b86c301e209fc4db950c81e3004473080f100d6079c0b18067159903c683e8f0d2056187c07841d9808200bc958959907b629ec8fa85c50186232c54c896715b506c6008804107b603242a2853b0e1a19b40d884d10af215cc1a0857d111202c41d141b18a761c3400d80fb0b7617740d5c3b10005065e2fa840908620f8a0c8c01b074d05be3bd812b24750596007862f0165016638686d68047244c0118059234504e600d828f059a3fe2099c4a111e104b625f84cb0c96306a095c5430ded045e13f829f0135016602c810c820f0f945c0402b80560a42082c01b118a02b409c41018d02073c132823a81db25cc53940bba2063c840ca8e9a8137026c6c180bb085619da05dc09b01da0cdc05d842b1b0630142f59177179d03b605d809b084e10ac36480ed1b0630142108101006600c447a84391b36281450b8a0d13f60bbc87390e50d3a4382080cd83013610ac6028427084202ec02086c9025a02c401d80e5118a227c0bb8ae71b2e06ac0c684bb03f102f605e8fd281db026c076832d066e04b401e80ad059a0e9a076c09b025a03b46c182e90982130c27e80ad0ba6043433b8c0515ce259c06580cf10860d7c02240ed8012358c07680f58742000a076c0bb0bd5039601d82cc817702eca5640bd9f6619947eb40bb8136039420f942b025a53241968021017a02ec7e98339233a099c21b949500063f347e58fd5170e3f42072c12d013653241968021017a02ec7e9833901ca03b47cd872881db53246ef80bc817716ec05d40e5817a172c7e9832d01360ce418994c921ea43747ff90f90a0e138429787ff0fb2100c210924321e102f6a64832d04be0ecc00140bba1aa507c7cb840b0ade160433983f11961026e948807305ce4abc95284fd0cee301419683370136060c0c6819105561ca204dc2e7255e4a9427e8677180a0cdc8bb85eb035a2a0203fc0210fee168a02ec4f502c9013e0d68526808f4534438404580660392003c15d0535000e00180071dea4014804900d0cbe3eec33b8bc0800f1d74001851f008e3bd47f08323252e060c003934d036224041fa8fce800f013c8038fe1008e3bd400183231c861e6438b879d101600a428f9009200a33842bf8045201a001c32f85030a0a4664258869b0d32065a022c4f9008e3bd47f080030646147c5df8e430f321c5c014900909ca40147dd82d90cca03d40f681f7020e3d5c2588501008a3e947e7811d0b96028c30083f911aa026a027c0471fc23bd400183230a3e2efc72187a10e9e00a4804804f1f7618640f6900d16fa3e92027c00306463f840238ef5252e4d340d8890101da3f3a023c0031dea40140278fe120c20c8c2088407200e400c023804f20c240147f08407200610448e19006809f100c802804f200e104c9fb900c809f017480180030a3e013a02ed00508121d74806404f878a3fdca668ef50006402427281050bbe399c480836901a626f2001d0050006400c0278407080a01fc7f0404f8006400c77a900500ba401c7dd80bb009e40342fa84ef0cc6188440e881f1b061e7c3a78fe11c8604ac1898a1d029e4ac2027cef50006400c80284f5009e3e9405e8fe105e63fbc2888e3f0666573c0b240bd80ba401c21492ae809f3bd402e90071f7602ec3ae80a316fa0abc7f08e3d009d02ee0fd81ed03ee40347d28fcf09ea10a408b407fa87a401a02ecfbb00ba13d46c1800320063bd4802807f03da07dc7d28fcf0146180484f91950dd2080c8da87131c7e3d5c69c8fef143a14da03fcd831fc2000c8018ef5017601fc480934d03622d847e7407f819251b403f40bb88ea0be4ae6407f80ba13d46c18fe108ea000c8018ef51fee19fc09980bd1f4a34e405186010a263c44389405d9dea360c7f084750006400c802900d0bea3eec0fd866300fe02ec0c18f4d272a19fa001cef5200a0174803800320163eec0b781d9201a104c331869d096a20743cf81e102023f820f0c0291b4107662ff8423014a2d2c00780b282df07ec0f681f7201a3e947e784230bfe02a45a540038006040621092ae80073eec06484f300ba401c77a90051fc2104400183130202144c083814f1cfa48d43899285043201bc0b7860a820f32045df900d03ee08bc7e741019dea34e40ec4003a00a01748038fe1082203242798ef50202)) (q (ReplayFast.packedGroup 6 0x36c23a80911606086c0e791f9176231d47cf40919c621e243bf8adb0f2204045dc872f0b822d641e18090820302e48e58101039a4a1458141e3929e2ed410281e2816f073405b41e3976a0b044a7820d152e078c4d68b3b0e0a084c03e8b9f223e4d9c53742139676044c5da81e3135a2b6c13792c9259508360f189ad1676253c0898adb04de302c965420587822e020f9c063170106ae1e681aa83df252c53441db914a08da0e5d2d125b20a520e1c0050bbd052e2848462827f132c09f814a837b292452e930d14ad06ce4c789a1261a26720d4c5db0005068e1428fd6833f2bcc3238b3e82f313dc19582f682eb0eec91341718bd6008404f829b0005050e9a289f525ae050c8da41599c8e1dcc0498ae682ab391c5b5413188720eac2e9801c8057269400183a1007a0ccc1d989a5003600140ac83a1007e0d344d281311b0600ac0aa9399045620e20aac3a1134a0ecc19981310036360c2a58e3d004205542d241599a8e3de2015d08d00560dfa098c171074200fc1a6817515fe04c4112822127320b04598413182e20e8401f834d02ea2bfc4d283b306664eac54a8131003614840ac87570eee08345c4843905d64b3a0bac171074200fc4d283b306664eac389801b04262f540518f9682e326940014163800a02ca075c33b01d5055626084d10ade0942093c005068d042e7e981f31f91000605c8681000103d619385cd16dd03b624480f880cf058c494806681cf01cc07840e19c2208f206fc10f00c607ba062c03d0599030e41d945325a902fe460946681773cfc058ce47142502ae1b8882680db0ecc1324005800a4a9c05d40058176001401080de800b001406180bb0162037c0368175018901b605d80ab000a02fc03680e1020610cc459869f0de102c605582d90162037e05d806d18e202ac0d381ad01be1cd412540b180da001405880e7037a04d2073c06d0176038663881a3000a037c3738454816302ec0368c710186001405880c50346037c3118e78818b0674062406d800a038403680df0a2d01b6070806d01bb0f5407a406d80da038405581cb017e02ec00285170686037465040e180da02ec01081a501ce069a036c0bb015601b44bd80dd01be0382075c0f10abd03862ad89eb26de070a036c0c3017e02ec058806d01ce037c0ce800f01c24a94260818081c302fc05880e107460602070c0bf28aa20f407084d10301038605f9455015602c43b980e107fe1cd42df40e188da10342eb949f159101b605f9455018602ec05880c501c201b425e85bf001e1304268926707464a94085845905ea37ea070c0bb018606b4062c19f0ae2369a061c0bb000a038406180210a2d030e05d80ab0162504c5b440bf818602ec05580bf01760a1c05581a3049a0b6c15640bf82e2092a05dc005015602c400d800b001e02ec0f1848d0866244c05f80c5058e05e2062c63901da079c7e340bf85060af205dc00b015602ec08684330cea05e40558005017e02ec0868433001e0a5c0d480eb01620314093863901da25e47b64127817e003c160829681d74e2410b40c5817e02ac00280bb021a10cc007829703520b049029337043d02fe00280ab017604342198675001e002c15e82691f6605e40f340bb81be0af406f80e1001e001405882690176079c24190768177031406f80dd01c2003c00580ab0162063409384d10746259c23c80ba801706cc05f800b000a02ac06f810d0866003c00d891301d6560c57a85a311623cfc29284c7000503ae05f800b000a02ac06f810d0866003c0758c4d116103ae05880bf00160014055800f1a8a078c31c92f90366039c075801b03b60554269820513ba079c5d38d6f09f622643db87b8840b3f04334848283b718e46578093042611e424241a981be039c0758005016239e40d488b0836702c49488205016202fc00580eb0156037c08684330036003c264856f0982220c1d184d104ae0bd40ed82830ee6024c0d941db816202fc00580df09a203ac00d84c90ade1304441800f07460bd407382970462078c17481da840b02c400280bf001603ac06f801b001e13242b784c111060e8c26880e725f2351411881e325220bd43db899703b502fe0558571024d002e15e8205000a079c058800f1f6609a40f189d501da3f1a002c0050016039c15e400b800a0af4058800b007e0b9a005c0ab01be092c07580b1000a488c0058639254e4be40a780d3003600fc08688a90f06244c1b183b70b4e1ee48ad91411e7208fc763400b8582001617082af016219dc09693f105de4f8c05580b1003600fc01d940900e602fc4678605000a22a43c18a1d00150bbe15782e1016204b433b800f0746006c3de88a685d32cb456d42ad8156084c156821685c300fc05882af001e00ec00d896d0156244c17083091b5e00747df8639203a3a7c7558ae685c301e431c82e116ba2a8c7e342e184463efc9c882e1176e2e7c4a79517077242c2170c44517522f4c4ac83b911d90abe01f82ae85b3006c48981c2855f0abc00880f4855f00441ea412982523a620e5c5bd03950aae137826d12e10a3e96f840c81e30cec078423f86ea08fa12ec40705e505a61c381688297133c0a540d18a9e034200ac32d04b9004e009801483a307143e0415182a221fa0a5c4bf1af1047e08f889e828b074414781570289047608e84cb0296) (q (ReplayFast.packedGroup 6 0xcfc987801b0afe00b403a805a805b1f6c061802d1cd9021e1d88014803b1bb400e407587560bac098405b8206259417f82eb0ba6266c2f8826b1d9d007e00d859d019200541d7800d11220ec42dd83ab003e021c4b282eb0ba604ca016c66b011a06cc03081bc803f00541d7800d0b761604a0f401580064be400a83c9003e52b4007801b046616742c985990bc616ec00686ed00b6044436f882d095a08dc3428689005a03fc11a820f003a43ea02dc01f0b26000c2f1800d0036166400a85bb0dda0f24a56800f01ee1784119859d00b625dc79f8f730071016e00f85930b32006c32986e30006178c00a83c90bc2167409d810880733fd44cd8e6a803f00542dd800d003e0eb4041810300060f242f0801b122e259417585d300e252b41ec871d051e19dc5c0801d1145007e00a80030792178400694ad1fea005400183c90ade006c3de85e30bc216ec3878154802b000c00f85db002a131c2f186df0192006c01c85930fee1ae405d827112ed00e600a8005098e1c8c61f8c4d0ade0f34006801b007a128424e9317089a2bf200fc039002a09c41e6803d003e22a4a37401fa5f2131ca6485e30bb6032400d801f0b261fdc07b87b700b625dc12d8185095a1a140ac405b81ee003c2ed800d00363cfc3f584dd13be397a00fc5e325f2131ca6485db0192003400d85cb0e4631342b68c5b003e3cfc1318fe7203e3bec014805b00e61eda00fcc4d18b6571417892e517d61b2c7998075003e1edc5358146807300e4189800d019252b48b640398bc2532401c405b9fe62b7c7f34039801a3fd200ac02104cd0036002805b001a02f46268bfd001a00e405e8c4d00b603241e490d510ba467400a84f9017600fc1038f6324c208543c780a6802b00e402d80bd002a03241e4811926420034626807706261cfc2d4856f0faa040c12987510fbe14d42218c7a817b02f4384803901920cc42f740bd80b600cc831405b8072003408c80c90036224c18082fb00b620dc0d49221001e1ca426c8a09017a09b4139898080b70014006803905f60c0408c8c3f0192224c990850b04fe30143948ae705be414c2ed85e3098e031a01cd2b1019200e418485bb02864e6c32c813f236a016c698817c82874b5c0c4405b80720c2466691b500360bac0c788a90fa900e608c800d0036062428e803925ae570470b88ab0b7602242b888370e461f549be805b0b76006c41b87230cb603248ce819326e245c41af400d8192050c0af85950042166c00d851d00724b5cae088dd0b76003472d83f71f6d003600691b48287006c2ca87bd02324c84010859b0b3a03240a18f3f1426001424f80bc823303240b7817f02e205fc0ce816f0192006c8ce8003291a4be40d88f3f01764ac427c801b056e30fc1eb81190c6906c60198c79268906760bf816f0192006c38482330d7600cc21285ef227202ec3e28dec82ff00fc0b780c903124b5c0bf919d0875064e4b2860482df03240b7959d19be057a0b7d59d0bc6176c0648193105a19f4198818902fe46d40b787228327195400d865111ba22f439185710192196419888ab02bd0626064815e82ff10d4064801b0a3a00e4ae085bb105a05f43f8817f05d6181414f417f8b3605bc2ca821882fb16ec00d85e30ad619f446e872282df057c0ce88aa8177057c05d416587420ebc10140c3923624ec4a380c3128105360b2833902990596a158676829b360c2258676828f0a640578fd4822f18ac4374101a6de05f207dc68d11e1011e30f8665008d022e5978fb480cf006c45483970ed50066a58802b14f64ac428b8103008200c400280b30032019c33b80ba80cf108c31586b302ca18cc35484391b6e181c4ee8fbf1e7e3dca00cca7b008200c4958801927ba05942af83d5074245b4ab089f880330e8401583d505bd005e00286c1003601bc4cc909f0032100c211862f0c5209fc03385a703a21ef40e280d1002e5674264814703bd019e0028999003218bc13f842b0d82006c41981b101ca28ec5334019800a2664360801b00ce04040d880051332019c08b80b3014a573c050801923ea01bc84f86c1003600fc0c44067800a02cc05280a100321434037909f13321b0400d86270c5a495c045819b01f61ae40ed8b57046a0e74567806681f70014360806f213e14348fa80b3003202840a6899924ae066c0c680fb029e079c7d940fb80360014360806f213e14348fa80b30032028405295cf0c4e18b4045814d031a266492b819b01361c1c4dd803f025605bc07d87ed117d053692b817f029a324c2bc8f3f02be20cc4e3418984fe2f941d1875b0202308c07d827702fe074c127410187461ef449340fb831a2962073c18907a902fe74180be81b7060c0c9404f801e1262016ca99014a1032012c02b009e00940168313002234d406084f7264a2872027c0c9004a0b8a016c0c9004a1c242f6801b0a76151438483130b6e013c016408180361eec150404f91fe0172012c0250626003c0088b32804b0c4c073876f0102013c14585e10022172c34b834306a24be40be918b03ce3efc7e28e5f2aba3ed47758fc7004a1054259404f83c21aa438485dd01ce0a2c00d80fb0a22143c00884f524f2178491086ed042e27740278fbe812300145da894f0582078c59189ad163a07cc56d8b3b1c621e243bf87910e7202e44a781130036) (ReplayFast.packedGroup 6 0x3401586770042015c05886771e7e391ca588ae717b6024c35b86ad03f209040f282110381015e010801e801702fc010800d01c2039ca64800b013a3954876883f007a03d4069400b801602fc070802100fe015c756833b1c8e2eda02bc057067619dc7238951135e29c450980612696397c0ab8e6e80ff008407084c7017e003441f807f1aca1abc07f814f112e00f41988f3f04aa049207fc0bf007e281a03fc021001a02fc07094c9098e015c073833b27e201fc2b78f6e8017008400540e1801a000c1d9800300ce02fc010800d05221f84007807701c21f7c7a6856f23f603fc0b640e18006038401080bf001a0a44007807720920454033831303920cf417d89a91cc639ac20392591cd103860068bb517020f044a740bf801a0372010c00d0042037205ec2c10ed9004e1e480128107003419989b4802716ec009800d0ece020c4e481790059020e00992af0059004e2a38709000a16ec00980bd0106576403840bd800a128405f849c810716ec00985470e1200140068373134e03843888083017a3f52070c00501c22f2c05fc0a706aa09ea05ec0050c21020e05e85470e221c2436c85bb002602fc04187d50b76004c2a386d90e121c4405e88a9017f001448a8e250142231a05ec00d0b76004c2a38709000a17ac09c83330e6a507c05e84a1017d040601f80dc803b044c48e401b8036007207dc01b01f503fe00d8eb2818b006c06240fd803604aa072c01b01c9008e00d802280ff006c03f40f780360b1207ac01b1241038e00d88de81a7006c62b40cd80363182065c01b1b2d032600d82fc818f006c7cb40c38036170205ec01b11ed02ee00d88e6815f006c46d40a78036231204ac587170101365ab84f9001a169200ac015009a3fd2047c1a302163a92042c42300f702940b1407986ee000a02dc2270452284a00ac1d116d6003403d805b0df2074405d82b1002a250c08982bb0f1a1de4042807901fa46b443b812f27822bea042c0bb001a01ec02d86f903a20ac400a811305761e4439780110bd60ebc04a407b814e074405d82b1002a01ec12b80c90f221cbc4a18795152101ee006807b035a017c0eb83af03a202ec158801505620db4071407b8176030c00680c71f0e074405d82b1002a03243c58763018e02f402f8161102a27f40cc807b00ee0214057407b83a202ec158801501921e44397805f02262a4403d808e819336ec15981131289031e05e805f03a202ec4958a5b14361c0c053925e81870ac4ac3800f055102f605d82b1017a0b0c05e80d301760034061818d1256044c0e882b1002a296c70d87892416286c03d8011029e172c7eb80c709ca39845cd87470e2e14cc30a85030371031e00685cb1dca3c9404d8e3b02d23c6a05ec00d0186063405d82b105523bb400880bb05620aa47eb814f0b9613947308b9b0e8e02f438b91ab018d030e05d82b10022053c2e580c305523f5c77684e51cc202f46a18743018f172c09e4085801a37bc0428d288187034c05d82b1001e561c77680bb0562561c366814f1cc202f411f8fcc817b00347ec40bba5f22caa057c93f125616244a340a780220ebc016408d801a4f5a043d2e329f901d675d823a80df3bf47808eff1df2197c07a4027804e052a033c00d02c9015e006817a80130044026800900ce097c29440098036003400893d703ae00242ba81ab009a00ec00284a1093a1d2c462404d80224c9402b804d00dd015e008800d194501360d5800d009a0e4c0eb404d8076001400d804d0942127422693030dc64bca026c1ab060a01340088087264a00e400d800d00ae0b9c2e991a300ea0a8c0af407585ce4be4008800d27ae549c1f685d5120d015e0d58305010e00ec97c800500ae269c008807500360034abc8fc118ae2f2a03ac0110036003400a957918ae02bc7f39017064a407a02bc04d00224c9401d8005001a20f403b8d471f6e057a026c1ab00224c9497c8039000a006c0068793194600b41cd8393199a063c03a810d009a015c0d3407580ee0a7c08680cd0196415424e87510282026c41e406fa5ae057a01cc075007201bc04692f913b901d60538074807300e4053815e80df00e4053800d194900e60398031001a00e48c5811f05cd00e600680bb2316060c037870d014e0034abc80390d2902ee04680a7001a4be494c8e2318a20052053c0112032029c068828b00220d0c0c1800d035604048c540a78022060c1e5408d83060bfc00688c880cf06ac2dd800d03ae006c01d807300ce0eb441e85d305cd021e03980d100eb003402c4039801a016c0089579021100b600685ea803f00342d340159546007c4e9801500720044982929a802b00b41b6807b00ea00545958905000a267a00ac01513a501d64e9801f00ea0ebc0eb4075965600b403d836d1546274c008801f1bf24f5c10b812f1826095c3ca81a50e4e05840da405b80224a6a01cca8d152608a4543402d927625141148932802b0ebc00f81d6801b00b400f8015075e0034064833d007213ec17287290856391a01cc01f004200541d7801b046637ca016c01f002a0ebc00685bb283e03242f787090e6e0cf200fc015075e003400d80c9003e4674a4680870b76507c1d585ef0e12102c4b28077005a492c0988038805b032400a83af233a5234043800d0b760eac4b2941f003e17bc384840b22da)))) (q (q (ReplayFast.packedGroup 6 0xac3ae801380e6004c004833706f6000a009ce470cee01340228013142646fc173803b00161084072811f01962b9c8c581a714f207ec2ac4045801201140018efd00ce00442e68eeb1e02198433b8ef900de0cb40248efb06fa08ea024c0091de23c040018427176a102477b83c5014a3bcc0c8838d1755011619b8045237e3bea022cefd1e0219dc0e18ef71df2102477586610bea002c0088b0710321c5c2708337002601cc509841902be38dc77887f907123bcc2b284531a661ec43f295e8808306b4004803900162f440084039807200240158eca8073002406e8313001600440078077008200e40228049004208ac049804b1212015423f82cf204501561de8b92809707ec3318ef8809339cc0fd8e36808b01dc72f8021001200ac723404180161b24794800f008220cc03440419ce639840fe8e368073123c01c800b0d9100e6005887b0e1607e40678689091e072c02083ef07e200e465789e50c4601541254041891e4f4ca5881f880732f6c344848f007211c40e58c390e1621ea01cd47f012500be00480dc805b0024080401b80122ba42c18ae4802b13a48e4882a80233bfc80d80111fd6360c81280152052197c1178bc11f89005680d80110eba3faa008c01120520054203808520250056004802b1f8a00448148eff005240944b581e9064a339c7ae929703ee07b401881831fb23ebc05489150036012c796810c80233f1400480151eba105477f80290021005620a8031002a0c4c192804102ba409200ac0091dfe3f1400a8c80802307a4008401b9d2225fa00ac02b12d5004e6c18380802300ac812400d80560026016801b00e60034008833705a60024008802d06760234ad492f900260ebc5988b7912922e544ff807d045a0052016d2f9005a001400e80090022004c00183d7005e2cc418985210a9e00e439480530e06386c3c68759104a056c71687a10e9e020c4a48b79076a01f432188af0cce03cc15a8011002600e40178b310006153c3948703000a007470d878d104a1484747800907ae221c12f800d0eb2056c1898053010625241da86430cce01cc00d824316f201f431f95550c2600f4014812f0b96041c259811f009100be00880130006006c0398009001a355c1bb8de10021006e00d80110b1a01cc00681a700b2011419b802f00e60034aae8a66808b00bc004804525f2079a02cc02d005e0cec00184d9008b16340068073034d00e6008807300120cec0688078805f00bc039800d231500be2c6801b8026004200acb95105e2522008c009008200c400680111e7e005402c80b0802b0044004804100624ac49ee8f3f00123fd44fc40118012010497c834300e600340688d83002201742dc81ab008a560400d81e1132e1184104401180e603441458d830012010453d802f06864ac400681ab0b760114063835f021a0204233842d00d900260088009007e0052004c011011a038401f8009002200e453e93dd1c8d002601f800880cb005c0324075800a265200fc183003d006e157801a80e33c544df872080370cec02982d5001601d403880f101d623242e585dd0bca06ac1c58e5f2aba3f143be8b811f7202741c9828b09ea006c7df409d80a602747e3407186760d0c002807080eb01cc77580eb25f200142e5800b1192100c02982d5005201d4aae8fc509661a5c164407581d6177419d80f10516002c0d381350302233428b40539f6a01360268003015e014c6c1800b00e9014e02980052831014e0298fb8818306bc11880c880a70d9c12f404d815e01346c1815f1b060cdc9ee8677009a3efc8df80731c82014a05dcf671e1e054c8504053863210e40298f7304160e244df40af80163f1204ec4151f7d02066438881063a0432036c40d0641008e06380330045019600580192b3e02ec7684025802e009433b4019802e002c5f486850d0e4ccc07180bb01b9005e313862d002e030401593f0802f005c3178707010203f407480bb0031005e00b80650c4e18bc6fa93f724b2027200bc0170d7a01940a680850215005e313862d002e0304057806c802f1af400b8707057d024635c81be802f1a9c00787070c5a1af400b81031315005e35e801680cb18b4317800f0e0e0b0406c80ff012203ec35e806501ce264c588827902060482032c0fb0d7a03643838091022218bc160800b054216d4313800f0c9a04547df865d00ca49648fa814d205641cc08481ff20da2cd493a8f09176a45d41989070822b053408a41098626042208ac1eb007e00ec0ec8109861e22fa07dc0d90e0e024431782c10b6a03fc07d8b3b04362c0a07dc62d01b2024438381110c96003c317864d00161b1c054862724b247d407d86250ac60a8408490c1206a430c85984df1f7e143478a811527ee422208ac5f90596046c1928e4304ba1e5c84a87ef0f1e3da2084c00f0c5e08d2073c0e702060aaa048c62f0c4e18b40608090820716d408886ef02e6189207fc62f15b503d60738b1081b318bc06c809081cf0964137898881c3360ca4640d9801a2ac2069c00d28e1025e04b9202817f55740a4407f854e24f2032c0a307510186261811c80af060c130404da9920a8a00ec4c5003a0362010c06503dd002e05f803f0042007c0108057001a002c08b84f9001e33f435d86b900c2367c03b885503ce108c7e0804d08fd018600687e080af) (ReplayFast.packedGroup 6 0xccabd8a9e804b0b040074019844e0052007c0490016004400785831529003e54f8a95000224c408983c1004a006412b92cb0f22006412b800f005e24c44ba80f908ea0192012c00f12ea000449881130e0a272c6e882bb0f221cbc1e08f2a80373fa41c38e6e800300d44f9893d009601d40008b2b0a5a009401c8b46800301d400b8a4f127a00d40138a09166e01f40008b470032019412b828908ea2c4c05c80370b55000600a802700ea005c52789f30052006c579821d0001006e03a827d004e2cdc50484c5127a00d44f9864f0012006c29081570cee489c307872b0eea080200dc04b0b5e131449e87b30036204a014c075004e2cdc50484c5009624f40148daf05da0e42014c9f315e60874004400195e60a9449e804b0dfa2cdc03e85af098a2cfc0cf80b500022c4c05a82a5127a2cdc03e804b0b5e282491388310e561c9c54787790316061c0b580b726fd009e00a8075002e293c01a89f32b562cfc0138b470032030c032828915e62c4c10e808700fd009e01a802700ea012c49e8b310dfa0f042c18489005100e65988033878200ca01acb45009600d44f9852b166224f403a807300c6000c02c8e6e806f018c5984035809624f41e08b308067160c01b402b801a3cfa014c0ed102620d43684023807e01b200dc72f02e9005600a801b004655ec574402380364a9c4c08acd009a24e440680df15164c74559401b805e2b34005801b157a24e4089804d0e0a00ac15c87910e5e2b34034802305263cac4c04023809a2af43828acd004601a449c8019044637444ec8029000a2a2c0db898080572af40118257005600646e8803f13b100ae566800b0037006c00840298eca04dc00189b30355009e12b801904ea27b2011c05305aa008c0048ac5004e2b6c0058029014e047c0bb8d03034e28b2014cfbf00a60b5400480330076013c757402780122b14201802700a23efa013c05305aa008e0048005158a0b0455e8025004624e40268abd10e61e2c40d8ac503aa2b5c5748981160248ec33b82d70c1e0e4c3508ae3006602140664023927201340348521000a2604087880315ae0b442d88a8b011216b408688d90142017c0788022802b005c51640098056014c0058313007e00f400b80091e2e390c94b934f0f2e466c00a90cb03ea40e40938915018a007c0218177214600347ca8e8b02a215a463680c102cd0056189802b00a6002c0048f171c861e5c3d18085216a0054062801f0852428c7ca873d2185005600580090626014c0158f17010a42d472187970f92005c94b80051f7e0d1c28690391722500c84c842f06661e3c0a840099dd6014c01e802b05aa3efc00583130052390c3ce87d70012029c062801f02ee4604681955f2aaa1c8416e8015004e0034227852b11f1009e015803d0012029c0bb805305aa002c06291810052007c681955f002a0c4c39080431c861e743eb87970f921e8c8cd8005007e0214214800d134e00d40308027021a03dc3b980c9035e38547c78f931f1603547c840278d2e02b401f88b3004e39ea01ac07101761204055402780563efc189865d089d0026189800b00a600ac002812702c61434050800900e600e401a800d004d00d6721879b100a0b5431c8d0f0d2e011492b92210c3e484c8c0955501ea41ba013c03f00a60b5400583130cba4a140968035004d00e6015805305aa022c5c040098056058c04c812700f6002403983130056014c72187970f923efc01c82390936011c85b8fb104ba500c84d842f06661e3c0a24047862600ac0298e430f2e1f247df81f5206617d40cb83e3205e10bc199878f038d00e6721879d10161e843a7934f23b2161473a80d71d1900ae02982d51f7e100c015807b0c2d00ae0298fbf080e02147de40279e7e3f0c7a8955d004e397a00fc03d023d005e0398183005600e400f80bd0072004402b8017121245240088663277900e60178313002e002c48491490022003c34b80390cba0b0411786f31c46019c20a8e450bed00e60068017001624248a4801103064efc32f8055000601ac023803915cd01ae00b8909229210542098e2312ba11ea015c00b1065005e0c180171066215427c80d2802f060c005806b000a0a7c35e80170056387c464406b800a462c0c194b10582481414e86391a1e1b641228423048e11ea033cee9032a3972023c095001100ae0158208803b0014023806700da007449289f312c22854032801908ea095c965879101f227fa023c9ff00da002c2c18010808b1ac435e806f012e5064006806f002e1ac435e8097008a1ae403b800300aa01ac02380da80ef1ae435e81ac80df519c35e86b9034a519c022806f00d6000a037c6bd0d723e1a004c009176901b60048a1080af002402b406b80124122034c0091c95019e004834c80bb0024469405980124ed202ac0092731013e004855e809b0024572404b80122d0a024c0091535011600483d5001e011435e86b9009601dc00688331e7e0122025c00f0121012601f89c6808b01140ee8049091e00241e8839307aa11dc01f851a80931ac402281dd0d7a1ae4a15804f012e012402582110099012e35e86b12856013c04b80490d72012c026c06b101d012e00483d10726011435380170d6223bc45b40498d4e1af435c90311f0e0694910807703361d24533404580120e541e8402b8012)) (q (ReplayFast.packedGroup 4 0x40fc1ad903c8023003400393dd000e02140028003002e005400d808f109607c47cf4007800a000c7828014800b000c00b8015003600440938403085600141898009252e07dc7e4400580220214093842912fe4f4c00580a30006001c17f8177000a0694124824a800f004484f801309ea001c02e4013824e10ac201800b010a000c00b8015003602fc0fb808e8023049c039800b0006010400a4003802a006c00882d51b06002c009801f066e000c02981ed1f5a008a00fc01100260b5400a93dd0342014a009c1270856360c0094011802200bc1898015001207b40d08085002e006c7d18fa906b63e9a008c02f0626005c00a801b024e100c94b80111fda07ec00440118036005c0178313024e100c94b80a3001600444bf919504623dfc00f80731cc5007e275801700362e6c90e8dc68037053c00f8001002e009c039800b004a0c4c0048157044e00440068fe90036555200fc14f003e055c48680092031007e160814f003e013c04f401f801a053c03980151e7e007c73782c1001200141158020803f002c2ad828d0502069c064801f016606ec0914027802a08bc4c882d5029e00c482d800300a608ac02a4025829e4064015400f801e00b44e5400f801e2a740a78024801f01240a7852b001e005c50f400f952a003c953893112ea) (q (ReplayFast.packedGroup 2 0xbc00680010582002400a8001007e00f415e920505021b6c0028f3f042e278a002d2050dba001c00580ee80030014004803f0002006400e40058012005401f8004801704140074007835e0322001c0031dd5001602d8000800701cc0028003002e005400d8007010a002c0088313001207dc0f6809b0252) (ReplayFast.packedGroup 1 0x2e000401682c1002a000c002822b000d00060168017000600040f340078002271a002ca7d0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32507 : (runProg 6 (evenMask 217) (s32507,get4 s32507 0) p32507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h74 h76 h82 h88 h90 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u76 (R u74 (R u68 Z593 68) 74) 76)
  have u80 := (R u76 (R u74 (R u68 Z602 68) 74) 76)
  have u92 := (R u76 (R u74 (R u68 Z605 68) 74) 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R (R Z7545 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z1313 u10 10),(R Z5283 u102 102),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6652,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4294,(R Z7644 u92 92),(R u79 Z340 79)⟩,⟨Z1528,Z5415,Z1528,Z1528⟩,⟨Z2358,(R (R Z6238 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R Z6975 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4694 u48 48) u112 112),(R Z7726 u108 108),(R u15 Z741 15)⟩,⟨Z1799,(R Z5623 u102 102),Z1799,Z1799⟩,⟨Z2594,(R (R Z6395 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1075,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1075,Z1075⟩,⟨Z1940,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1940,Z1940⟩,⟨Z2755,Z6519,Z2755,Z2755⟩,⟨Z3591,(R (R Z7404 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7562 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1399,(R Z5327 u90 90),Z1399,Z1399⟩,⟨(R u74 Z2171 74),(R Z6084 u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2989,(R Z6686 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4420 u90 90),(R Z7664 u92 92),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6298,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3200,Z6992,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4768 u72 72),(R Z7754 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1829,Z5686,Z1829,Z1829⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3375,(R Z7244 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z1122,Z5156,Z1122,Z1122⟩,⟨Z2019,(R (R Z5824 u48 48) u112 112),Z2019,Z2019⟩,⟨(R Z2800 u102 102),Z6558,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3641,(R (R Z7490 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3886,Z7584,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1479,(R Z5354 u102 102),Z1479,Z1479⟩,⟨Z2245,(R Z6182 u82 82),Z2245,Z2245⟩,⟨Z3018,(R Z6909 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4498 u48 48) u112 112),(R Z7682 u92 92),(R u79 Z646 79)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R Z5542 u90 90) u102 102),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2526 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,(R Z7017 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z960,(R Z4863 u72 72),Z7802,Z960⟩,⟨Z1873,(R (R Z5743 u48 48) u112 112),Z1873,Z1873⟩,⟨Z2681,(R Z6452 u92 92),Z2681,Z2681⟩,⟨Z3465,(R (R Z7285 u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1174,(R Z5199 u102 102),Z1174,Z1174⟩,⟨Z2046,(R (R Z5857 u48 48) u112 112),Z2046,Z2046⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4176 u48 48) u112 112),Z7617,Z261⟩,⟨Z1505,(R Z5383 u102 102),Z1505,Z1505⟩,⟨Z2329,(R Z6208 u82 82),Z2329,Z2329⟩,⟨Z3086,(R (R Z6948 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z704 74),(R (R (R Z4606 u48 48) u102 102) u112 112),Z7701,(R u74 Z704 74)⟩,⟨Z1737,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2543 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z7187 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1023,(R (R Z5069 u48 48) u112 112),(R Z7836 u108 108),Z1023⟩,⟨Z1923,Z5776,Z1923,Z1923⟩,⟨Z2699,(R Z6486 u92 92),Z2699,Z2699⟩,⟨Z3525,(R Z7320 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z1280,Z5240,Z1280,Z1280⟩,⟨Z2105,Z5943,Z2105,Z2105⟩,⟨Z2897,Z6618,Z2897,Z2897⟩,⟨Z3742,(R (R Z7524 u24 24) u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R (R Z7549 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨Z2139,Z6068,Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4354 u48 48) u112 112),(R Z7648 u92 92),(R u79 Z346 79)⟩,⟨Z1535,(R Z5424 u90 90),Z1535,Z1535⟩,⟨Z2368,Z6252,Z2368,Z2368⟩,⟨(R u127 Z3153 127),(R Z6979 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4710 u48 48) u112 112),Z7731,(R u79 Z754 79)⟩,⟨Z1812,(R (R Z5648 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R Z7221 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1083,Z5131,Z1083,Z1083⟩,⟨Z1944,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1944,Z1944⟩,⟨Z2773,Z6535,Z2773,Z2773⟩,⟨Z3614,(R (R Z7410 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R (R Z7566 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1407,(R (R Z5331 u90 90) u102 102),Z1407,Z1407⟩,⟨(R u74 Z2181 74),Z6091,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2994,Z6695,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R Z4436 u102 102),(R Z7669 u92 92),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6312,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R Z6996 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z887,(R (R Z4785 u72 72) u90 90),(R Z7759 u108 108),Z887⟩,⟨Z1845,Z5710,Z1845,Z1845⟩,⟨Z2664,Z6428,Z2664,Z2664⟩,⟨Z3393,(R Z7249 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z1126 u88 88),(R Z5163 u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2027,(R (R Z5833 u48 48) u112 112),Z2027,Z2027⟩,⟨(R Z2804 u102 102),Z6568,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3649,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4034 u48 48) u72 72) u112 112),Z7596,(R u1 Z213 1)⟩,⟨Z1490,Z5363,Z1490,Z1490⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6190 u82 82),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3045 127),(R Z6914 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4522,(R Z7686 u92 92),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5552 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3228,(R Z7022 u108 108),Z3228,Z3228⟩⟩,⟨⟨Z966,(R (R (R (R Z4872 u48 48) u72 72) u102 102) u112 112),(R Z7810 u108 108),Z966⟩,⟨Z1892,(R Z5754 u102 102),Z1892,Z1892⟩,⟨Z2686,(R Z6460 u92 92),Z2686,Z2686⟩,⟨Z3491,(R Z7291 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z1180 u88 88),Z5206,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2062,(R (R Z5864 u48 48) u112 112),Z2062,Z2062⟩,⟨Z2855,Z6595,Z2855,Z2855⟩,⟨Z3697,(R (R Z7512 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z270,Z4210,Z7627,Z270⟩,⟨Z1509,(R Z5388 u102 102),Z1509,Z1509⟩,⟨Z2340,(R (R Z6215 u82 82) u108 108),Z2340,Z2340⟩,⟨Z3094,(R (R Z6953 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4634 u48 48) u112 112),Z7706,(R u74 Z715 74)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R (R Z5583 u48 48) u90 90) u112 112),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u49 Z2547 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1048,Z5076,(R Z7845 u108 108),Z1048⟩,⟨Z1928,(R (R Z5783 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u49 Z2719 49),Z6495,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7339 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R Z1286 u90 90),(R (R Z5254 u48 48) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2110,(R Z6036 u82 82),Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6628,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3749,(R (R Z7528 u24 24) u88 88),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R (R Z7553 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1382,(R (R Z5307 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2147,Z6074,Z2147,Z2147⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4376 u90 90),(R Z7652 u92 92),(R (R Z376 u4 4) u24 24)⟩,⟨Z1542,(R (R Z5469 u48 48) u112 112),Z1542,Z1542⟩,⟨Z2381,Z6272,Z2381,Z2381⟩,⟨(R u127 Z3164 127),Z6983,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4718 u48 48) u112 112),Z7741,(R u15 Z761 15)⟩,⟨Z1817,Z5656,Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z6407,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3299 127),(R (R Z7231 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1093,(R Z5139 u102 102),Z1093,Z1093⟩,⟨Z2002,(R Z5809 u102 102),Z2002,Z2002⟩,⟨Z2779,Z6543,Z2779,Z2779⟩,⟨Z3618,(R Z7428 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R Z7570 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨Z2191,Z6098,Z2191,Z2191⟩,⟨Z3005,Z6706,Z3005,Z3005⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R (R Z4456 u48 48) u112 112),(R (R Z7673 u92 92) u108 108),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1606,(R Z5525 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2509 49),Z6323,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,Z7001,Z3215,Z3215⟩⟩,⟨⟨Z922,(R (R (R Z4809 u48 48) u72 72) u112 112),Z7765,Z922⟩,⟨(R u68 Z1851 68),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,Z6436,Z2669,Z2669⟩,⟨Z3399,(R Z7264 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z1141,(R (R Z5179 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2031,(R (R Z5843 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u63 Z2815 63),Z6574,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,(R (R Z7500 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,Z7605,(R u65 Z227 65)⟩,⟨Z1496,Z5371,Z1496,Z1496⟩,⟨Z2295,(R Z6196 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z6929,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4546,Z7691,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5559 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z7029 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z972,(R Z4887 u72 72),(R Z7823 u108 108),Z972⟩,⟨Z1897,(R Z5759 u102 102),Z1897,Z1897⟩,⟨Z2691,(R Z6468 u92 92),Z2691,Z2691⟩,⟨Z3498,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1239,(R Z5224 u90 90),Z1239,Z1239⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5870 u48 48) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2882 u24 24),Z6603,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3725,(R (R Z7516 u24 24) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R Z4240 u48 48) u112 112),(R Z7636 u92 92),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1513,Z5401,Z1513,Z1513⟩,⟨Z2345,(R Z6220 u82 82),Z2345,Z2345⟩,⟨(R Z3118 u108 108),(R (R Z6957 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4658 u48 48) u112 112),Z7712,(R u15 Z727 15)⟩,⟨Z1783,Z5601,Z1783,Z1783⟩,⟨(R u49 Z2551 49),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1057,(R (R Z5084 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1932,Z5788,Z1932,Z1932⟩,⟨(R u113 Z2733 113),Z6503,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3563,Z7350,Z3563,Z3563⟩⟩,⟨⟨Z1293,Z5262,Z1293,Z1293⟩,⟨Z2116,Z6044,Z2116,Z2116⟩,⟨(R Z2911 u88 88),(R Z6636 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3767,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R Z1393 u75 75),Z5316,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2167,Z6079,Z2167,Z2167⟩,⟨Z2984,(R Z6679 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z406,(R Z4400 u90 90),(R Z7658 u92 92),Z406⟩,⟨(R Z1549 u90 90),Z5492,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6292,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3183,(R Z6987 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4754 u72 72) u90 90),Z7746,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z6414,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,(R (R Z7237 u82 82) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z1100 u24 24),Z5147,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2009,(R Z5814 u102 102),Z2009,Z2009⟩,⟨Z2790,(R Z6551 u108 108),Z2790,Z2790⟩,⟨Z3633,Z7460,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7576 u92 92),(R u65 Z130 65)⟩,⟨Z1469,Z5345,Z1469,Z1469⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6176 u82 82),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R Z3014 u90 90),(R (R Z6905 u82 82) u92 92),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R (R Z7678 u92 92) u108 108),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R Z5533 u90 90) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2515 49),Z6335,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z7010,Z3220,Z3220⟩⟩,⟨⟨Z949,(R (R (R (R Z4822 u48 48) u72 72) u90 90) u112 112),(R Z7798 u108 108),Z949⟩,⟨(R u68 Z1860 68),Z5731,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z6444,Z2673,Z2673⟩,⟨Z3456,(R Z7277 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5194 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2037,(R (R Z5849 u48 48) u112 112),Z2037,Z2037⟩,⟨(R u127 Z2837 127),(R Z6583 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,Z7612,(R u65 Z238 65)⟩,⟨Z1501,(R (R Z5378 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6937,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4593 u102 102),Z7695,(R Z694 u10 10)⟩,⟨Z1733,(R Z5567 u90 90),Z1733,Z1733⟩,⟨(R u113 Z2538 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R Z7177 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R (R (R Z4899 u48 48) u72 72) u112 112),Z7831,(R (R Z995 u4 4) u24 24)⟩,⟨(R Z1918 u102 102),(R (R Z5770 u48 48) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2695,(R (R Z6476 u92 92) u108 108),Z2695,Z2695⟩,⟨Z3510,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z1260,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1260,Z1260⟩,⟨Z2084,Z5910,Z2084,Z2084⟩,⟨Z2886,(R Z6611 u108 108),Z2886,Z2886⟩,⟨Z3730,(R (R Z7520 u24 24) u88 88),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z300,Z4262,(R Z7640 u92 92),Z300⟩,⟨Z1517,Z5410,Z1517,Z1517⟩,⟨Z2354,(R Z6228 u82 82),Z2354,Z2354⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6971 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4678 u48 48) u112 112),Z7717,(R u15 Z732 15)⟩,⟨Z1789,Z5610,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z1070,(R Z5104 u90 90),Z1070,Z1070⟩,⟨Z1936,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1936,Z1936⟩,⟨(R u113 Z2744 113),Z6512,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7396,Z3575,Z3575⟩⟩,⟨⟨Z1301,(R (R Z5273 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2130,Z6050,Z2130,Z2130⟩,⟨(R u49 Z2932 49),Z6643,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3793,(R (R Z7540 u24 24) u88 88),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R (R Z7546 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z1341,(R (R Z5288 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2136,Z6063,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6655 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4298 u48 48) u112 112),(R Z7645 u92 92),(R u79 Z341 79)⟩,⟨Z1529,Z5417,Z1529,Z1529⟩,⟨Z2365,(R (R Z6240 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u63 Z3140 63),(R Z6976 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4696 u48 48) u112 112),Z7728,(R u79 Z748 79)⟩,⟨Z1800,(R (R Z5634 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1076,(R Z5114 u90 90),Z1076,Z1076⟩,⟨Z1941,(R Z5800 u102 102),Z1941,Z1941⟩,⟨Z2767,Z6520,Z2767,Z2767⟩,⟨Z3593,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3859,(R (R Z7563 u24 24) u88 88),(R (R u65 Z34 65) u66 66)⟩,⟨Z1401,(R Z5328 u90 90),Z1401,Z1401⟩,⟨(R u74 Z2172 74),Z6086,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2990,(R Z6688 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4424,(R Z7665 u92 92),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5511 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3201,Z6993,Z3201,Z3201⟩⟩,⟨⟨Z875,(R (R Z4775 u72 72) u102 102),Z7755,Z875⟩,⟨Z1830,(R (R Z5689 u48 48) u112 112),Z1830,Z1830⟩,⟨Z2655,Z6422,Z2655,Z2655⟩,⟨Z3378,(R Z7245 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z5157 u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2022,Z5826,Z2022,Z2022⟩,⟨Z2801,Z6559,Z2801,Z2801⟩,⟨Z3642,(R (R Z7491 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,(R Z3986 u72 72),Z7587,Z194⟩,⟨Z1480,Z5356,Z1480,Z1480⟩,⟨Z2250,(R Z6184 u82 82),Z2250,Z2250⟩,⟨(R u63 Z3024 63),(R Z6910 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4500 u48 48) u112 112),(R Z7683 u92 92),(R u79 Z647 79)⟩,⟨Z1659,(R Z5544 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,Z7018,Z3225,Z3225⟩⟩,⟨⟨Z961,(R (R (R Z4864 u48 48) u72 72) u112 112),Z7806,Z961⟩,⟨Z1874,(R (R Z5747 u48 48) u112 112),Z1874,Z1874⟩,⟨Z2682,(R Z6454 u92 92),Z2682,Z2682⟩,⟨Z3467,(R Z7287 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z1176 u88 88),Z5201,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2049,(R (R Z5858 u48 48) u112 112),Z2049,Z2049⟩,⟨(R u127 Z2849 127),Z6590,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3692,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z262,Z4186,Z7619,Z262⟩,⟨Z1506,(R Z5384 u102 102),Z1506,Z1506⟩,⟨Z2330,(R Z6211 u82 82),Z2330,Z2330⟩,⟨Z3087,(R (R Z6949 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z705,(R (R (R Z4608 u48 48) u102 102) u112 112),Z7702,Z705⟩,⟨Z1752,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1752,Z1752⟩,⟨(R u49 Z2544 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1025,Z5071,Z7839,Z1025⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨Z2700,(R Z6488 u92 92),Z2700,Z2700⟩,⟨Z3528,Z7321,Z3528,Z3528⟩⟩,⟨⟨(R Z1282 u90 90),(R (R Z5243 u48 48) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2107,Z5947,Z2107,Z2107⟩,⟨Z2899,Z6619,Z2899,Z2899⟩,⟨Z3745,(R (R Z7525 u24 24) u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R (R Z7550 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z1364,(R (R Z5299 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2141,Z6070,Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z6663,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4356 u48 48) u112 112),(R Z7649 u92 92),(R Z349 u72 72)⟩,⟨Z1536,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1536,Z1536⟩,⟨(R Z2369 u48 48),Z6256,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3154 127),(R Z6980 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4712 u48 48) u112 112),Z7733,(R u79 Z755 79)⟩,⟨Z1813,Z5653,Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R Z6402 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),(R Z7226 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1084,(R (R Z5134 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1977,(R Z5804 u102 102),Z1977,Z1977⟩,⟨Z2776,Z6536,Z2776,Z2776⟩,⟨Z3615,(R Z7411 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7567 u92 92),Z88⟩,⟨Z1409,(R Z5333 u90 90),Z1409,Z1409⟩,⟨(R u74 Z2182 74),Z6094,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2997,Z6696,Z2997,Z2997⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4448,(R Z7670 u92 92),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5521 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6316,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩,⟨⟨Z888,(R Z4789 u72 72),(R Z7761 u108 108),Z888⟩,⟨Z1847,(R (R Z5713 u48 48) u112 112),Z1847,Z1847⟩,⟨Z2665,(R Z6432 u108 108),Z2665,Z2665⟩,⟨Z3394,(R Z7251 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z1127 u82 82),(R Z5164 u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2028,Z5835,Z2028,Z2028⟩,⟨(R Z2805 u102 102),Z6570,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3661,(R (R Z7497 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4036 u48 48) u72 72) u112 112),Z7598,(R u65 Z221 65)⟩,⟨Z1491,(R Z5364 u102 102),Z1491,Z1491⟩,⟨(R Z2266 u12 12),(R Z6192 u82 82),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3049 127),(R Z6915 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4534,(R Z7687 u92 92),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5553 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3229,Z7025,Z3229,Z3229⟩⟩,⟨⟨Z967,(R (R Z4874 u72 72) u102 102),(R Z7811 u108 108),Z967⟩,⟨Z1893,(R Z5755 u102 102),Z1893,Z1893⟩,⟨Z2687,(R Z6462 u92 92),Z2687,Z2687⟩,⟨Z3493,(R Z7292 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z1181,(R (R Z5218 u48 48) u112 112),Z1181,Z1181⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5865 u48 48) u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2859,Z6596,Z2859,Z2859⟩,⟨Z3699,(R (R Z7513 u24 24) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z272,(R Z4220 u102 102),Z7629,Z272⟩,⟨Z1510,(R Z5389 u102 102),Z1510,Z1510⟩,⟨Z2342,(R (R Z6216 u82 82) u108 108),Z2342,Z2342⟩,⟨Z3096,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4636 u48 48) u112 112),(R Z7707 u108 108),(R u74 Z716 74)⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5589 u102 102),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u49 Z2548 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1051,Z5077,(R Z7848 u108 108),Z1051⟩,⟨Z1929,(R (R Z5784 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u113 Z2727 113),Z6496,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7341 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z1289,Z5258,Z1289,Z1289⟩,⟨Z2112,Z6040,Z2112,Z2112⟩,⟨(R Z2908 u88 88),Z6631,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3756,(R (R Z7529 u24 24) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R (R Z7555 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5308 u48 48) u112 112),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2148,Z6075,Z2148,Z2148⟩,⟨Z2978,(R Z6675 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z377 u24 24),(R Z4378 u90 90),(R Z7653 u92 92),(R Z377 u24 24)⟩,⟨Z1546,Z5471,Z1546,Z1546⟩,⟨Z2384,(R Z6276 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3165 127),Z6984,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4720 u48 48) u112 112),Z7742,(R u15 Z766 15)⟩,⟨Z1818,(R (R Z5659 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u113 Z2624 113),Z6408,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,(R (R Z7232 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z1094,Z5141,Z1094,Z1094⟩,⟨Z2004,(R (R (R Z5811 u48 48) u102 102) u112 112),Z2004,Z2004⟩,⟨Z2781,Z6544,Z2781,Z2781⟩,⟨Z3619,(R Z7430 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R Z7572 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1452,Z5341,Z1452,Z1452⟩,⟨Z2192,Z6100,Z2192,Z2192⟩,⟨Z3008,Z6712,Z3008,Z3008⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z4464,(R Z7674 u92 92),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R Z1627 u24 24),(R (R (R Z5528 u48 48) u90 90) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),Z6324,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,Z7007,Z3216,Z3216⟩⟩,⟨⟨Z935,(R (R Z4816 u72 72) u90 90),Z7768,Z935⟩,⟨(R u68 Z1854 68),(R Z5723 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z6438,Z2670,Z2670⟩,⟨Z3451,(R Z7266 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z1142,(R (R Z5183 u48 48) u112 112),Z1142,Z1142⟩,⟨Z2033,Z5845,Z2033,Z2033⟩,⟨(R u63 Z2823 63),Z6576,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3668,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u90 90),Z7606,(R u65 Z232 65)⟩,⟨Z1497,Z5372,Z1497,Z1497⟩,⟨Z2300,(R Z6198 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4550,(R Z7692 u108 108),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R Z7030 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z974,(R (R (R Z4890 u48 48) u72 72) u112 112),(R Z7824 u108 108),Z974⟩,⟨Z1911,(R Z5760 u102 102),Z1911,Z1911⟩,⟨Z2692,(R Z6470 u92 92),Z2692,Z2692⟩,⟨Z3500,(R (R Z7309 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1242,(R Z5225 u90 90),Z1242,Z1242⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z5871 u48 48) u112 112),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R Z2883 u24 24),Z6604,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3726,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z4250,(R Z7637 u92 92),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1514,Z5402,Z1514,Z1514⟩,⟨Z2347,(R Z6222 u82 82),Z2347,Z2347⟩,⟨(R Z3119 u92 92),(R (R Z6958 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4660 u48 48) u112 112),(R Z7713 u108 108),(R u15 Z728 15)⟩,⟨Z1786,(R (R Z5604 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u113 Z2568 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1058,Z5086,Z1058,Z1058⟩,⟨Z1933,(R Z5789 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2738 113),Z6504,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3564,(R Z7389 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1295,(R (R Z5264 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2121,(R (R Z6046 u24 24) u88 88),Z2121,Z2121⟩,⟨Z2912,Z6638,Z2912,Z2912⟩,⟨Z3769,(R (R Z7535 u24 24) u88 88),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨Z2168,Z6080,Z2168,Z2168⟩,⟨Z2986,(R Z6682 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4406 u48 48) u90 90) u112 112),(R Z7659 u92 92),(R u1 Z421 1)⟩,⟨Z1550,(R (R Z5503 u48 48) u112 112),Z1550,Z1550⟩,⟨(R Z2397 u112 112),(R (R Z6294 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3189,Z6988,Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4758 u72 72),(R Z7749 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1823,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1823,Z1823⟩,⟨(R u113 Z2635 113),Z6416,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R Z7238 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z1110,(R Z5148 u102 102),Z1110,Z1110⟩,⟨Z2010,(R Z5816 u102 102),Z2010,Z2010⟩,⟨Z2792,(R Z6552 u108 108),Z2792,Z2792⟩,⟨Z3635,Z7478,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3881,(R Z7577 u92 92),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1470,(R (R Z5348 u48 48) u112 112),Z1470,Z1470⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R Z3015 u90 90),(R Z6906 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R (R Z7679 u92 92) u108 108),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5535 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),Z6336,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,(R Z7011 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z950,(R Z4849 u72 72),Z7799,Z950⟩,⟨(R u68 Z1863 68),(R (R Z5734 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,Z6446,Z2678,Z2678⟩,⟨Z3458,(R Z7281 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z1167,Z5195,Z1167,Z1167⟩,⟨Z2040,Z5850,Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R Z6584 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R (R (R Z7505 u24 24) u88 88) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4146,(R Z7613 u108 108),(R u65 Z239 65)⟩,⟨Z1502,Z5380,Z1502,Z1502⟩,⟨Z2326,(R Z6204 u82 82),Z2326,Z2326⟩,⟨Z3068,Z6940,Z3068,Z3068⟩⟩,⟨⟨Z695,(R Z4596 u102 102),Z7697,Z695⟩,⟨Z1734,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2540 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z5059 u90 90),Z7832,(R (R Z996 u4 4) u24 24)⟩,⟨(R Z1919 u102 102),Z5772,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2696,(R Z6480 u92 92),Z2696,Z2696⟩,⟨Z3517,(R (R Z7317 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1273,(R Z5234 u90 90),Z1273,Z1273⟩,⟨Z2095,Z5911,Z2095,Z2095⟩,⟨Z2888,(R Z6612 u108 108),Z2888,Z2888⟩,⟨Z3735,(R (R Z7521 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4266,(R Z7641 u92 92),(R u15 Z308 15)⟩,⟨Z1518,(R (R Z5412 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2355,(R Z6230 u82 82),Z2355,Z2355⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6972 u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4680 u48 48) u112 112),(R Z7723 u108 108),(R u15 Z734 15)⟩,⟨Z1796,(R (R Z5613 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1071,(R Z5105 u90 90),Z1071,Z1071⟩,⟨Z1937,(R Z5793 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R Z6515 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z1303,Z5275,Z1303,Z1303⟩,⟨Z2131,(R Z6054 u92 92),Z2131,Z2131⟩,⟨(R u113 Z2940 113),Z6647,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3794,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u1 Z5 1)⟩,⟨Z1343,Z5290,Z1343,Z1343⟩,⟨Z2137,Z6064,Z2137,Z2137⟩,⟨(R u113 Z2953 113),(R Z6656 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4300 u48 48) u112 112),(R Z7646 u92 92),(R u79 Z343 79)⟩,⟨Z1530,(R Z5418 u90 90),Z1530,Z1530⟩,⟨Z2366,Z6244,Z2366,Z2366⟩,⟨(R u127 Z3151 127),(R (R Z6977 u92 92) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4704,Z7729,(R u79 Z749 79)⟩,⟨Z1808,(R (R Z5639 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2596 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3273 63),(R Z7216 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1081,Z5127,Z1081,Z1081⟩,⟨Z1942,(R Z5801 u102 102),Z1942,Z1942⟩,⟨Z2768,Z6527,Z2768,Z2768⟩,⟨Z3595,(R (R Z7407 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7564 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1403,(R Z5329 u90 90),Z1403,Z1403⟩,⟨Z2179,Z6087,Z2179,Z2179⟩,⟨Z2991,Z6690,Z2991,Z2991⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4426,(R Z7667 u92 92),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5514 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6302 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6994,Z3208,Z3208⟩⟩,⟨⟨Z885,(R (R (R Z4780 u48 48) u72 72) u112 112),Z7757,Z885⟩,⟨Z1832,(R (R Z5694 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2656,Z6423,Z2656,Z2656⟩,⟨Z3380,(R Z7246 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5159 u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2024,(R (R Z5828 u48 48) u112 112),Z2024,Z2024⟩,⟨(R Z2802 u102 102),Z6563,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3644,(R (R Z7494 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3998 u72 72),Z7588,(R u1 Z200 1)⟩,⟨Z1481,(R (R Z5359 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2256,(R (R Z6186 u82 82) u92 92),Z2256,Z2256⟩,⟨(R u63 Z3025 63),(R Z6911 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R Z7684 u92 92),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3226,Z7020,Z3226,Z3226⟩⟩,⟨⟨Z964,(R Z4866 u72 72),Z7807,Z964⟩,⟨Z1879,(R (R Z5748 u48 48) u112 112),Z1879,Z1879⟩,⟨Z2684,(R Z6456 u92 92),Z2684,Z2684⟩,⟨Z3488,(R Z7289 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z1177 u88 88),Z5202,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2051 u48 48),(R (R Z5859 u48 48) u112 112),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z2850 127),Z6591,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z263,Z4188,Z7622,Z263⟩,⟨Z1507,(R Z5385 u102 102),Z1507,Z1507⟩,⟨Z2338,(R Z6212 u82 82),Z2338,Z2338⟩,⟨Z3091,(R (R Z6951 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z706,(R Z4620 u102 102),Z7703,Z706⟩,⟨(R Z1759 u102 102),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2545 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R Z7191 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1038,Z5072,Z7842,Z1038⟩,⟨Z1926,(R (R Z5779 u48 48) u112 112),Z1926,Z1926⟩,⟨(R u49 Z2706 49),(R Z6490 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7332 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z1283 u90 90),Z5245,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2108,(R Z6034 u82 82),Z2108,Z2108⟩,⟨Z2902,Z6623,Z2902,Z2902⟩,⟨Z3746,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R (R Z7551 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z1366,Z5301,Z1366,Z1366⟩,⟨Z2142,Z6071,Z2142,Z2142⟩,⟨Z2961,Z6667,Z2961,Z2961⟩⟩,⟨⟨Z368,(R Z4372 u90 90),(R Z7650 u92 92),Z368⟩,⟨Z1540,Z5454,Z1540,Z1540⟩,⟨Z2373,Z6264,Z2373,Z2373⟩,⟨(R u127 Z3162 127),(R Z6981 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R Z4714 u48 48) u112 112),Z7739,(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1814,(R Z5654 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R Z6404 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1085,Z5137,Z1085,Z1085⟩,⟨Z1978,(R Z5805 u102 102),Z1978,Z1978⟩,⟨Z2777,Z6539,Z2777,Z2777⟩,⟨Z3616,(R Z7425 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R Z7568 u92 92),(R u1 Z104 1)⟩,⟨Z1412,(R (R (R Z5336 u48 48) u90 90) u112 112),Z1412,Z1412⟩,⟨(R Z2183 u108 108),Z6095,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4450,(R Z7671 u92 92),(R u76 (R u74 Z489 74) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5522 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6319,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z6999,Z3212,Z3212⟩⟩,⟨⟨Z889,(R (R (R Z4795 u48 48) u72 72) u112 112),(R Z7762 u108 108),Z889⟩,⟨(R u68 Z1848 68),Z5715,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6434,Z2666,Z2666⟩,⟨Z3395,(R Z7255 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R Z5174 u48 48) u112 112),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2029,Z5838,Z2029,Z2029⟩,⟨Z2806,Z6571,Z2806,Z2806⟩,⟨Z3663,(R (R Z7498 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4040 u72 72),Z7601,(R u65 Z225 65)⟩,⟨Z1494,Z5366,Z1494,Z1494⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6194 u82 82),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 Z3050 127),(R Z6916 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4538 u48 48) u112 112),Z7688,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),Z7026,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z969,(R (R (R Z4879 u48 48) u72 72) u112 112),Z7813,Z969⟩,⟨Z1894,(R Z5756 u102 102),Z1894,Z1894⟩,⟨Z2688,(R Z6464 u92 92),Z2688,Z2688⟩,⟨Z3495,Z7296,Z3495,Z3495⟩⟩,⟨⟨Z1235,(R Z5222 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z5868,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2871,Z6598,Z2871,Z2871⟩,⟨Z3701,(R (R Z7514 u24 24) u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z281,Z4234,(R Z7634 u92 92),Z281⟩,⟨Z1511,(R (R Z5393 u48 48) u112 112),Z1511,Z1511⟩,⟨Z2343,(R Z6218 u82 82),Z2343,Z2343⟩,⟨Z3099,(R (R Z6955 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z717,Z4644,Z7708,Z717⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1052,Z5078,Z1052,Z1052⟩,⟨Z1930,(R (R Z5785 u48 48) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z6498,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,(R Z7342 u92 92),Z3555,Z3555⟩⟩,⟨⟨Z1290,(R Z5259 u102 102),Z1290,Z1290⟩,⟨Z2113,Z6042,Z2113,Z2113⟩,⟨(R Z2909 u88 88),Z6632,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3763,(R (R Z7530 u24 24) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R (R Z7556 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5309 u48 48) u112 112),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2150,Z6076,Z2150,Z2150⟩,⟨Z2981,(R Z6676 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4384 u90 90),(R Z7656 u92 92),(R (R Z378 u4 4) u24 24)⟩,⟨(R Z1547 u90 90),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2393,Z6280,Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z6985,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4732,(R Z7743 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R (R Z7234 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z1095,(R (R Z5144 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2006,(R (R (R Z5812 u48 48) u102 102) u112 112),Z2006,Z2006⟩,⟨Z2783,Z6547,Z2783,Z2783⟩,⟨Z3620,(R Z7432 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R Z7574 u92 92),(R u65 Z126 65)⟩,⟨Z1464,Z5342,Z1464,Z1464⟩,⟨Z2229,(R Z6172 u82 82),Z2229,Z2229⟩,⟨Z3012,(R Z6901 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R Z7676 u92 92),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R Z5531 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),Z6328,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3217,Z7008,Z3217,Z3217⟩⟩,⟨⟨Z941,(R (R (R Z4817 u72 72) u90 90) u102 102),Z7774,Z941⟩,⟨Z1856,(R Z5724 u102 102),Z1856,Z1856⟩,⟨Z2671,Z6439,Z2671,Z2671⟩,⟨Z3452,(R Z7270 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z1150 u24 24),(R (R Z5188 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2034,(R (R Z5847 u48 48) u112 112),Z2034,Z2034⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u90 90),Z7608,(R u65 Z233 65)⟩,⟨Z1499,(R Z5373 u102 102),Z1499,Z1499⟩,⟨Z2312,(R Z6199 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3061 127),Z6935,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,(R (R Z4574 u48 48) u112 112),Z7693,Z691⟩,⟨Z1712,(R Z5561 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3244 63),Z7032,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z979,(R (R (R Z4894 u48 48) u72 72) u112 112),(R Z7826 u108 108),Z979⟩,⟨Z1912,(R (R Z5764 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2693,(R Z6472 u92 92),Z2693,Z2693⟩,⟨Z3505,(R (R Z7310 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1248,(R (R Z5226 u90 90) u102 102),Z1248,Z1248⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5872,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R Z2884 u24 24),Z6607,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3727,(R (R Z7518 u24 24) u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4258 u90 90),(R (R Z7638 u92 92) u108 108),(R (R Z298 u66 66) u102 102)⟩,⟨Z1515,(R (R Z5404 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2348,(R Z6223 u82 82),Z2348,Z2348⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6959 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4672,Z7715,(R u15 Z730 15)⟩,⟨Z1787,Z5606,Z1787,Z1787⟩,⟨(R u113 Z2569 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3262 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z1063,(R (R Z5098 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1934,(R Z5790 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2739 113),Z6507,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,Z7392,Z3566,Z3566⟩⟩,⟨⟨Z1297,Z5266,Z1297,Z1297⟩,⟨Z2122,(R (R Z6047 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6639,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,(R (R Z7536 u24 24) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z1396,Z5320,Z1396,Z1396⟩,⟨(R u74 Z2169 74),(R Z6082 u108 108),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2987,(R Z6683 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4408 u48 48) u90 90) u112 112),(R Z7661 u92 92),(R u1 Z424 1)⟩,⟨(R Z1551 u90 90),(R (R Z5504 u48 48) u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6295 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3194,Z6989,Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4764 u48 48) u72 72) u112 112),Z7750,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1824,(R Z5679 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2636 113),Z6418,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R Z7241 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z1111,Z5152,Z1111,Z1111⟩,⟨Z2015,Z5818,Z2015,Z2015⟩,⟨Z2794,Z6555,Z2794,Z2794⟩,⟨Z3637,(R Z7479 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3882,Z7578,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1471,Z5350,Z1471,Z1471⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R (R Z6179 u24 24) u82 82) u88 88),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R Z3016 u90 90),(R Z6907 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R (R Z7680 u92 92) u108 108),(R u15 Z634 15)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z5538 u48 48) u90 90) u112 112),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z6344,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3222,Z7012,Z3222,Z3222⟩⟩,⟨⟨Z951,(R (R (R Z4855 u48 48) u72 72) u112 112),Z7800,Z951⟩,⟨(R Z1865 u108 108),Z5736,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2679,Z6448,Z2679,Z2679⟩,⟨Z3460,(R Z7282 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z1168,Z5196,Z1168,Z1168⟩,⟨Z2042,(R (R Z5853 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u127 Z2841 127),Z6586,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3689,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z244,Z4152,Z7614,Z244⟩,⟨Z1503,Z5381,Z1503,Z1503⟩,⟨Z2327,(R Z6206 u82 82),Z2327,Z2327⟩,⟨Z3071,(R (R Z6946 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z702 74),(R Z4600 u102 102),Z7698,(R u74 Z702 74)⟩,⟨Z1735,(R Z5569 u90 90),Z1735,Z1735⟩,⟨Z2541,(R (R Z6371 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7184 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u68 Z1006 68),Z5062,(R Z7833 u108 108),(R u68 Z1006 68)⟩,⟨(R Z1920 u102 102),Z5773,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2697,(R Z6482 u92 92),Z2697,Z2697⟩,⟨Z3521,(R (R Z7318 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z1274,Z5236,Z1274,Z1274⟩,⟨Z2096,Z5915,Z2096,Z2096⟩,⟨Z2891,Z6615,Z2891,Z2891⟩,⟨Z3739,(R (R Z7522 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4270,(R Z7642 u92 92),(R u15 Z309 15)⟩,⟨Z1519,(R (R Z5413 u48 48) u112 112),Z1519,Z1519⟩,⟨Z2356,(R Z6232 u82 82),Z2356,Z2356⟩,⟨Z3124,(R Z6973 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R Z7724 u108 108),(R u15 Z735 15)⟩,⟨Z1797,Z5615,Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1072,(R (R Z5106 u90 90) u102 102),Z1072,Z1072⟩,⟨Z1938,(R Z5796 u102 102),Z1938,Z1938⟩,⟨Z2750,(R Z6516 u108 108),Z2750,Z2750⟩,⟨Z3585,(R (R Z7400 u24 24) u88 88),Z3585,Z3585⟩⟩,⟨⟨Z1306,(R Z5280 u102 102),Z1306,Z1306⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,⟨(R u113 Z2943 113),Z6648,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3797,(R (R Z7542 u24 24) u88 88),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R (R Z7548 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z1355,(R (R Z5294 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2138,Z6067,Z2138,Z2138⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R (R Z7647 u92 92) u108 108),(R u79 Z344 79)⟩,⟨Z1534,(R Z5421 u90 90),Z1534,Z1534⟩,⟨Z2367,(R Z6248 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z6978 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4708,Z7730,(R u79 Z750 79)⟩,⟨Z1809,Z5645,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R Z7218 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1082,(R Z5129 u102 102),Z1082,Z1082⟩,⟨Z1943,(R Z5802 u102 102),Z1943,Z1943⟩,⟨Z2769,Z6532,Z2769,Z2769⟩,⟨Z3613,(R (R Z7409 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7565 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1405,(R Z5330 u90 90),Z1405,Z1405⟩,⟨(R u74 Z2180 74),Z6090,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2992,Z6691,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4430,(R (R Z7668 u92 92) u108 108),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6311,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z6995,Z3209,Z3209⟩⟩,⟨⟨Z886,(R Z4782 u72 72),Z7758,Z886⟩,⟨Z1835,(R (R Z5704 u48 48) u112 112),Z1835,Z1835⟩,⟨Z2657,Z6426,Z2657,Z2657⟩,⟨Z3392,(R Z7247 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5161 u48 48) u102 102) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2025,(R (R Z5832 u48 48) u112 112),Z2025,Z2025⟩,⟨(R Z2803 u102 102),Z6564,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3647,(R (R Z7495 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4028 u72 72),Z7591,(R u1 Z201 1)⟩,⟨Z1483,Z5362,Z1483,Z1483⟩,⟨(R Z2263 u48 48),(R (R Z6188 u82 82) u92 92),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4516,(R Z7685 u92 92),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5550 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3227,Z7021,Z3227,Z3227⟩⟩,⟨⟨Z965,(R Z4867 u72 72),(R Z7808 u108 108),Z965⟩,⟨Z1885,(R (R Z5749 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2685,(R Z6458 u92 92),Z2685,Z2685⟩,⟨Z3489,(R Z7290 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z5204 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2052 u48 48),(R (R Z5863 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z2852 127),Z6594,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z267,Z4190,(R Z7623 u108 108),Z267⟩,⟨Z1508,(R (R (R Z5386 u48 48) u102 102) u112 112),Z1508,Z1508⟩,⟨Z2339,(R (R Z6214 u82 82) u108 108),Z2339,Z2339⟩,⟨Z3093,(R (R Z6952 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z714 74),Z4628,Z7704,(R u74 Z714 74)⟩,⟨(R (R Z1760 u66 66) u102 102),(R (R (R Z5582 u48 48) u90 90) u112 112),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨(R u49 Z2546 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R Z7196 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1046,(R Z5074 u90 90),(R Z7844 u108 108),Z1046⟩,⟨Z1927,Z5780,Z1927,Z1927⟩,⟨(R u49 Z2707 49),(R Z6492 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7335 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R Z1285 u90 90),Z5247,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2109,(R Z6035 u82 82),Z2109,Z2109⟩,⟨Z2906,Z6624,Z2906,Z2906⟩,⟨Z3747,(R (R Z7527 u24 24) u88 88),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z1367,(R (R Z5303 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2144,Z6072,Z2144,Z2144⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4374 u90 90),(R Z7651 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1541,(R (R Z5460 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2380,Z6268,Z2380,Z2380⟩,⟨(R u127 Z3163 127),Z6982,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4716 u48 48) u112 112),Z7740,(R u15 Z760 15)⟩,⟨Z1815,Z5655,Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z6406,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1086,Z5138,Z1086,Z1086⟩,⟨Z2001,(R (R (R Z5807 u48 48) u102 102) u112 112),Z2001,Z2001⟩,⟨Z2778,Z6540,Z2778,Z2778⟩,⟨Z3617,(R Z7426 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R Z7569 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1418 u12 12),(R Z5339 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨Z3003,Z6703,Z3003,Z3003⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4454 u48 48) u112 112),(R Z7672 u92 92),(R u74 Z492 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5523 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6320,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z7000,Z3214,Z3214⟩⟩,⟨⟨Z917,(R Z4797 u72 72),Z7764,Z917⟩,⟨Z1850,Z5716,Z1850,Z1850⟩,⟨Z2668,Z6435,Z2668,Z2668⟩,⟨Z3397,(R Z7256 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z1129,Z5176,Z1129,Z1129⟩,⟨Z2030,(R (R Z5839 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R (R Z7499 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,Z7604,(R u65 Z226 65)⟩,⟨Z1495,(R (R Z5369 u48 48) u112 112),Z1495,Z1495⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6195 u82 82),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3051 127),(R Z6920 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4540 u48 48) u112 112),Z7689,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5558 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),(R Z7027 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z970,(R (R (R Z4885 u48 48) u72 72) u112 112),Z7820,Z970⟩,⟨Z1896,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1896,Z1896⟩,⟨Z2690,(R Z6466 u92 92),Z2690,Z2690⟩,⟨Z3496,(R (R Z7307 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1236,(R Z5223 u90 90),Z1236,Z1236⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5869 u48 48) u112 112),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2881 u24 24),Z6600,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,(R (R Z7515 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z4238 u48 48) u112 112),(R Z7635 u92 92),(R (R Z294 u66 66) u72 72)⟩,⟨Z1512,(R (R Z5399 u48 48) u112 112),Z1512,Z1512⟩,⟨Z2344,(R Z6219 u82 82),Z2344,Z2344⟩,⟨Z3108,(R (R Z6956 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z721 u80 80),Z4648,Z7710,(R Z721 u80 80)⟩,⟨Z1770,(R Z5599 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2550 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z1053,Z5081,Z1053,Z1053⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R u113 Z2732 113),Z6500,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3557,Z7349,Z3557,Z3557⟩⟩,⟨⟨Z1292,Z5261,Z1292,Z1292⟩,⟨Z2115,Z6043,Z2115,Z2115⟩,⟨(R Z2910 u88 88),(R Z6635 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3765,(R (R Z7532 u24 24) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5312,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2153,Z6078,Z2153,Z2153⟩,⟨Z2983,(R Z6678 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4392 u90 90),(R Z7657 u92 92),(R (R Z379 u4 4) u24 24)⟩,⟨(R Z1548 u90 90),(R (R Z5490 u48 48) u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6288,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3177,Z6986,Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4751 u72 72),Z7744,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1820,(R Z5663 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,(R (R Z7236 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z1096,Z5146,Z1096,Z1096⟩,⟨Z2007,(R (R (R Z5813 u48 48) u102 102) u112 112),Z2007,Z2007⟩,⟨Z2788,Z6548,Z2788,Z2788⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R Z7575 u92 92),(R u65 Z127 65)⟩,⟨Z1465,(R Z5343 u102 102),Z1465,Z1465⟩,⟨(R Z2236 u108 108),(R Z6174 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3013 u90 90),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,Z4468,(R Z7677 u92 92),Z618⟩,⟨Z1629,(R Z5532 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2514 49),(R Z6332 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3218,Z7009,Z3218,Z3218⟩⟩,⟨⟨Z948,(R (R Z4819 u72 72) u90 90),Z7775,Z948⟩,⟨(R u68 Z1857 68),(R (R Z5728 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z6443,Z2672,Z2672⟩,⟨Z3455,(R Z7276 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5189 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2036,(R (R Z5848 u48 48) u112 112),Z2036,Z2036⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,Z7611,(R u65 Z237 65)⟩,⟨Z1500,Z5377,Z1500,Z1500⟩,⟨Z2318,(R Z6200 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6936,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4576 u48 48) u112 112),Z7694,(R Z692 u10 10)⟩,⟨Z1723,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2537 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z985,(R (R (R Z4898 u48 48) u72 72) u112 112),Z7828,Z985⟩,⟨Z1913,Z5769,Z1913,Z1913⟩,⟨Z2694,(R (R Z6474 u92 92) u108 108),Z2694,Z2694⟩,⟨Z3508,(R (R Z7313 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨Z1259,(R Z5228 u90 90),Z1259,Z1259⟩,⟨Z2083,Z5903,Z2083,Z2083⟩,⟨(R Z2885 u24 24),Z6608,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3729,(R (R Z7519 u24 24) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),(R Z4260 u90 90),(R Z7639 u92 92),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1516,(R (R Z5408 u48 48) u112 112),Z1516,Z1516⟩,⟨Z2353,(R Z6227 u82 82),Z2353,Z2353⟩,⟨(R (R Z3121 u92 92) u108 108),Z6970,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,Z7716,(R u15 Z731 15)⟩,⟨Z1788,(R Z5608 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2570 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z1064,(R Z5103 u90 90),Z1064,Z1064⟩,⟨Z1935,(R Z5791 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2743 113),Z6511,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩,⟨⟨Z1299,Z5267,Z1299,Z1299⟩,⟨Z2125,(R (R Z6048 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z6642,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,(R (R Z7539 u24 24) u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R (R Z7561 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1398,(R (R Z5323 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2170,(R Z6083 u108 108),Z2170,Z2170⟩,⟨Z2988,(R Z6684 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z426 1),(R Z4418 u90 90),(R Z7663 u92 92),(R u1 Z426 1)⟩,⟨(R Z1552 u90 90),(R (R Z5505 u48 48) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2399 u102 102),(R (R Z6296 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3196,Z6990,Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4766 u72 72),Z7752,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,(R (R Z5683 u48 48) u112 112),Z1826,Z1826⟩,⟨Z2645,Z6419,Z2645,Z2645⟩,⟨Z3327,(R (R Z7243 u82 82) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1112,(R (R Z5153 u48 48) u112 112),Z1112,Z1112⟩,⟨Z2016,(R (R Z5819 u48 48) u112 112),Z2016,Z2016⟩,⟨Z2797,Z6556,Z2797,Z2797⟩,⟨Z3639,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3885,Z7582,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1478,Z5352,Z1478,Z1478⟩,⟨Z2244,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2244,Z2244⟩,⟨(R Z3017 u90 90),(R Z6908 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R (R Z7681 u92 92) u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5541 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3223,Z7014,Z3223,Z3223⟩⟩,⟨⟨Z952,(R (R Z4859 u72 72) u102 102),Z7801,Z952⟩,⟨Z1871,(R (R Z5739 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2680,(R Z6450 u92 92),Z2680,Z2680⟩,⟨Z3462,(R (R Z7284 u82 82) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1171,Z5197,Z1171,Z1171⟩,⟨Z2043,Z5855,Z2043,Z2043⟩,⟨(R u127 Z2846 127),Z6587,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R (R (R (R Z7507 u24 24) u88 88) u92 92) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4174 u48 48) u112 112),Z7615,Z247⟩,⟨Z1504,(R Z5382 u102 102),Z1504,Z1504⟩,⟨Z2328,(R Z6207 u82 82),Z2328,Z2328⟩,⟨Z3085,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u74 Z703 74),(R Z4602 u102 102),(R Z7700 u108 108),(R u74 Z703 74)⟩,⟨Z1736,(R Z5572 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2542 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R Z7186 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5064 u102 102),(R Z7835 u108 108),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z1922 u102 102),(R (R Z5775 u48 48) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2698,(R Z6483 u92 92),Z2698,Z2698⟩,⟨Z3524,(R (R Z7319 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z1277,(R Z5238 u102 102),Z1277,Z1277⟩,⟨Z2104,(R Z5935 u108 108),Z2104,Z2104⟩,⟨Z2896,Z6616,Z2896,Z2896⟩,⟨Z3741,(R (R Z7523 u24 24) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4280 u102 102),(R Z7643 u92 92),(R u15 Z320 15)⟩,⟨Z1520,(R (R Z5414 u48 48) u112 112),Z1520,Z1520⟩,⟨Z2357,Z6236,Z2357,Z2357⟩,⟨(R u63 Z3127 63),(R Z6974 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R Z7725 u108 108),(R u15 Z739 15)⟩,⟨Z1798,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1798,Z1798⟩,⟨(R Z2593 u82 82),(R (R Z6394 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z1074,(R Z5110 u90 90),Z1074,Z1074⟩,⟨Z1939,(R Z5797 u102 102),Z1939,Z1939⟩,⟨Z2753,Z6518,Z2753,Z2753⟩,⟨Z3589,(R (R Z7401 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z1311 u10 10),(R (R (R Z5281 u48 48) u102 102) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2134,Z6060,Z2134,Z2134⟩,⟨(R u113 Z2946 113),Z6650,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3799,(R (R Z7544 u24 24) u88 88),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32507 ok32507)
