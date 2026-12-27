import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s27110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939662352) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 8043681219631762702360) (lf 12282290311) (lf 12282290311)) (node (lf 925769) (lf 105015977410596) (lf 925769) (lf 925769)) (node (lf 8121147479) (lf 972870983906312228) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 927843788759089210) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 9298140883638609985564) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 15839518828) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872513899808129212) (lf 8707836071577133973542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893331) (lf 83567178874896) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 9298167921729048674362) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 972888576092618760) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 129754989428796) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682645) (lf 1008919572671741968) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028745) (lf 123152819290196) (lf 7047028745) (lf 7047028745)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863)) (lf 3318163))) (node (node (node (lf 1597579) (lf 89620399128600) (lf 1597579) (lf 1597579)) (node (lf 1548459) (lf 9298122867041077215256) (lf 1548459) (lf 1548459)) (node (lf 133605092909203) (lf 12819152934) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 990895278289027108) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 963880284506996808) (lf 85771370446980) (lf 85771370446980)) (node (lf 1515703) (lf 138546787123246) (lf 1515703) (lf 1515703)) (node (lf 136904298930377) (lf 990873288056143880) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056431) (lf 7305793456577180106802) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846101) (lf 85767544340496) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 138546787287104) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 6789068428839538032652) (lf 1843297) (lf 1843297)) (node (lf 3440943) (lf 8707836088069808390212) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 1135030259721961488) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 105012755791880) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712016103) (lf 8707908114877520871436) (lf 16712016103) (lf 16712016103)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 89620667564060) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 819740898383806492) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 13154115652) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445854497302006923448) (lf 990902974870536228) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5570256915) (lf 119859854393428) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 9150422830154240180278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 11140382728) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 8707746009480191049784) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 100059853537296) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 9298086864632337252424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1044912086343516172) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8707908146763358076998) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 83567179055128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480589) (lf 778248) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 8707664924895688933396) (lf 16040943787) (lf 16040943787)) (lf 3408255))) (node (node (node (lf 13745036271621) (lf 900827140072210486) (lf 13745036271621) (lf 13745036271621)) (node (lf 103366442500244) (lf 900805693018800156) (lf 103366442500244) (lf 103366442500244)) (node (lf 8191327264458147414166) (lf 1044957723592818776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 7231925408891845099558) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 119857707090010) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1423172670715281436) (lf 900822184887844922) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 51133398294557) (lf 990895278289027080) (lf 51133398294557) (lf 51133398294557)) (node (lf 3211529) (lf 7969876248729490063420) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 117653516058640) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 1135017065582559304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (node (lf 3539277) (lf 8560280157574954451026) (lf 3539277) (lf 3539277))) (node (node (lf 303139) (lf 7379535382582227583000) (lf 303139) (lf 303139)) (node (lf 131405532717199) (lf 1044940126306500620) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 7969903248337021779988) (lf 131407344877774) (lf 131407344877774)) (lf 107214597963792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 9298059816646293913624) (lf 1515687) (lf 1515687)) (node (lf 925713) (lf 111063492804644) (lf 925713) (lf 925713)) (node (lf 7986798679) (lf 846777889042399268) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 981891933633462330) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 1134992876326748188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 828739301008310280) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056887) (lf 129753513033766) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 963853888912556048) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 927851479636181056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232520860) (lf 1044950569250865160) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227941) (lf 8560181070686570725444) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 117653516222480) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107668906183) (lf 138546787516500) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 8117477196528920117260) (lf 16577781959) (lf 16577781959)) (lf 3490145))) (node (node (node (lf 1089541) (lf 1135014318682636312) (lf 1089541) (lf 1089541)) (node (lf 1548429) (lf 1008889886931681304) (lf 1548429) (lf 1548429)) (node (lf 1089988771729391762) (lf 846774592856358962) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872496543862660726840) (lf 891820483057057828) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5301985295) (lf 109964249923656) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 1135017065582231598) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570696) (lf 101158828146696) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023615) (lf 7453331383668640809016) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210772) (lf 1134992876326060048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6778691653) (lf 1008926169741606976) (lf 6778691653) (lf 6778691653)) (node (lf 141302345474209) (lf 7969660049559096819724) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195187) (lf 8707908145663846449220) (lf 3195187) (lf 3195187))) (node (node (lf 1319067) (lf 702645107840745496) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 12818087944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638241481) (lf 828743699055018004) (lf 15638241481) (lf 15638241481)) (lf 3506553))) (node (node (node (lf 1006706695) (lf 107214597963822) (lf 1006706695) (lf 1006706695)) (node (lf 12550856883) (lf 7379535384781250838556) (lf 12550856883) (lf 12550856883)) (node (lf 103366625961301253300994070) (lf 1004421477447696454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615675) (lf 14093533220) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 13087146068) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 100063074844726) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 1044928579017981960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050849) (lf 8117477220718175928376) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959644171) (lf 1008906378532012048) (lf 3959644171) (lf 3959644171)) (node (lf 127008023060679) (lf 109958679658568) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 7305658327697637818380) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 8707809069770579001418) (lf 3473729) (lf 3473729))) (node (node (lf 6509830173) (lf 981868287690653720) (lf 6509830173) (lf 6509830173)) (node (lf 893021) (lf 105012755988492) (lf 893021) (lf 893021)) (node (lf 9224444023324234301610) (lf 8707691946493453205524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539327))) (node (node (node (lf 9740205138888510980100) (lf 963870386754863158) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12617973908) (lf 9298059818845317169180) (lf 12617973908) (lf 12617973908)) (node (lf 1777753) (lf 14967046232) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 7305757421183091310630) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86321931657349) (lf 123156241973344) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548475) (lf 1116994970222854202) (lf 1548475) (lf 1548475)) (node (lf 6510321749) (lf 909834881834975240) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 107764756545596) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 136347495432208) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528713) (lf 1008919573745631310) (lf 4899528713) (lf 4899528713)) (node (lf 15638241477) (lf 8707709956493916209164) (lf 15638241477) (lf 15638241477)) (node (lf 3359063) (lf 129756465823826) (lf 3359063) (lf 3359063))) (node (node (lf 1368227) (lf 9150422813661565763608) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 9396019212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 8707836061681529323540) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 13086752784)))) (node (node (node (node (lf 1335429) (lf 107212584779800) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 963853888913047576) (lf 1400875) (lf 1400875)) (node (lf 7584096273) (lf 129755190755364) (lf 7584096273) (lf 7584096273)) (node (lf 16712130775) (lf 972878680487821348) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 107214866874426) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 100063074762798) (lf 1515577) (lf 1515577)) (node (lf 66526426767385) (lf 972854491231649800) (lf 66526426767385) (lf 66526426767385)) (node (lf 909407) (lf 107763548586026) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 1116976278524854288) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 1117002666804314176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 794719) (lf 1062968266563715080) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 8117477227315245695044) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 136347495596048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127556839325892) (lf 1117010363386036310) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 8707809035685718540300) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 89620667170844) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 1134990677303492632) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 891820491177246788) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775325369) (lf 1044942872669356068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 963883583041880142) (lf 1140957193) (lf 1140957193)) (node (lf 16711622809) (lf 1135024762163740718) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454455960) (lf 111055640756232) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105473) (lf 8560136028093227171896) (lf 2105473) (lf 2105473))) (node (node (lf 119309428007061) (lf 109955994992656) (lf 119309428007061) (lf 119309428007061)) (node (lf 125357748953282) (lf 1117015860944044096) (lf 125357748953282) (lf 125357748953282)) (node (lf 1153045214564941984) (lf 747674506507878412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506487) (lf 7969903275824812474438) (lf 3506487) (lf 3506487))) (node (node (lf 1826977) (lf 7379400274593406222360) (lf 1826977) (lf 1826977)) (node (lf 761931) (lf 108864469516296) (lf 761931) (lf 761931)) (node (lf 7315742763) (lf 1044916484390027284) (lf 7315742763) (lf 7315742763)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 13086916654) (lf 11208351879) (lf 11208351879)) (node (lf 16308986035) (lf 9150422815860589019164) (lf 16308986035) (lf 16308986035)) (node (lf 119311441748167) (lf 13288333382) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 14496235556) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 9150485880549023481910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1062947375842476040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 118759604551736) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 102260219002896) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044231) (lf 963880278936961096) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 6936777489418304241676) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 118760812511306) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 1134990677302951960) (lf 4362346513) (lf 4362346513)) (node (lf 6241689613) (lf 860288693293219852) (lf 6241689613) (lf 6241689613)) (node (lf 16980484325) (lf 7969840197942238478356) (lf 16980484325) (lf 16980484325)) (lf 10939662403))) (node (node (node (lf 1138699) (lf 1008913531129298998) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 1008892084881096732) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 14764728412) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 8117450189224807006246) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 702645114753925252) (lf 1135030264486920288) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980091067) (lf 900822187572265018) (lf 16980091067) (lf 16980091067)) (node (lf 6510321693) (lf 1044942872669356040) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 8117540273311982485564) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 963880277192015888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973286981) (lf 1135020364117442638) (lf 5973286981) (lf 5973286981)) (node (lf 7449944167) (lf 7748515293456293724172) (lf 7449944167) (lf 7449944167)) (node (lf 3539287) (lf 127557845188696) (lf 3539287) (lf 3539287))) (node (node (lf 160535408844834) (lf 963853888912883736) (lf 160535408844834) (lf 160535408844834)) (node (lf 794703) (lf 1004410478975811604) (lf 794703) (lf 794703)) (node (lf 16577880243) (lf 127553281785876) (lf 16577880243) (lf 16577880243)) (lf 113262784528400)))) (node (node (node (node (lf 1335431) (lf 963859940656201752) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1134990677303263256) (lf 12550758539) (lf 12550758539)) (node (lf 102158438002440724053245970) (lf 1826852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 12348489764) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946296333) (lf 10939662400) (lf 1946296333) (lf 1946296333)) (node (lf 66524816023577) (lf 102262098051118) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709622509721) (lf 9395339272) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105583) (lf 6936804531906789441586) (lf 2105583) (lf 2105583))) (node (node (lf 31337759301641) (lf 837755296490422288) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 117653516222528) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1062977062656868360) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 8117513256112264724548) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615890572) (lf 1117010363385823248) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 8707836057283482812428) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852390) (lf 900805692213280796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076869) (lf 1044942878508122180) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315186392) (lf 1044943972181000228) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 113262784806990) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 136347495825454) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 129749620129800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 7453367412465659838520) (lf 8658067521) (lf 8658067521))) (node (node (lf 7969822190145161576596) (lf 123151745138704) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125357547602052) (lf 1135043453861691456) (lf 125357547602052) (lf 125357547602052)) (node (lf 106994141370981130044981282) (lf 891789696731217932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 8560235114981610897478) (lf 3440955) (lf 3440955))) (node (node (lf 1237135) (lf 702645112269930520) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 127556167467016) (lf 7315480645) (lf 7315480645)) (node (lf 16846266603) (lf 8707610881700160389140) (lf 16846266603) (lf 16846266603)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 138551552344110) (lf 13356032135) (lf 13356032135)) (node (lf 12685090995) (lf 85769423683612) (lf 12685090995) (lf 12685090995)) (node (lf 119311441649815) (lf 1062972121162809418) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 15570108452) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1117010366271782998) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 1008906379606097974) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 891813885987192840) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 127555697705016) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 1135009369000722448) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 1008916275210747976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 7969822179145682452492) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 127556905664586) (lf 3211591) (lf 3211591))) (node (node (lf 15100813469) (lf 8264961083723387158552) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 909832137485139980) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991)) (lf 107212852920336))) (node (node (node (lf 2885902347) (lf 1116999922186387510) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855638) (lf 963856089681149980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 15570108511) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224653533) (lf 8707755006783841157158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838675991) (lf 702645106632753168) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 102262098264122) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556701) (lf 972886377069330440) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 8560280145480326545468) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1117002666804314128) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 1135024762163740756) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 8707745985290935238668) (lf 7986798631) (lf 7986798631)) (node (lf 3440987) (lf 129757136912476) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 1116976278525181976) (lf 1368103) (lf 1368103)) (node (lf 7584096335) (lf 1044940126843371540) (lf 7584096335) (lf 7584096335)) (node (lf 1126035163082014898) (lf 909818389160312868) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 117660831105040))))) (node (node (node (node (node (lf 90117) (lf 13087146000) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 8265042148516679974936) (lf 15503646887) (lf 15503646887)) (node (lf 598033) (lf 107764957872164) (lf 598033) (lf 598033)) (node (lf 8121147447) (lf 11408850980) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 927848738104918074) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 1008892085954936860) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 666609712007053320) (lf 53332287332377) (lf 53332287332377)) (node (lf 1139548160517701820) (lf 118758396592166) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893319) (lf 900803493189845008) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 1116994970223247418) (lf 516143) (lf 516143)) (node (lf 139103322218653) (lf 1062960569982205960) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522847) (lf 7453376426261984362564) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682637) (lf 113257214492688) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745161) (lf 1117015860944044116) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831)) (lf 3375457))) (node (node (node (lf 1335443) (lf 107212585173016) (lf 1335443) (lf 1335443)) (node (lf 1400973) (lf 8265123213309972791320) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 14966636582) (lf 133605361344659) (lf 133605361344659)) (node (lf 66527500640313) (lf 1044938474622779428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 981894683016511560) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 109956800512046) (lf 12416639129) (lf 12416639129)) (node (lf 123709622395033) (lf 1062930883167813640) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056415) (lf 8707755013380910923826) (lf 2056415) (lf 2056415))) (node (node (lf 31338296188937) (lf 1008892084880637968) (lf 31338296188937) (lf 31338296188937)) (node (lf 5704851525) (lf 1008923970718318656) (lf 5704851525) (lf 5704851525)) (node (lf 106390194929471084095537184) (lf 6936642381429482881036) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457327) (lf 118760409858116) (lf 3457327) (lf 3457327))) (node (node (lf 778267) (lf 136347495825424) (lf 778267) (lf 778267)) (node (lf 129207314768011) (lf 122604941836296) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638257865) (lf 127552744914956) (lf 15638257865) (lf 15638257865)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 107212853608476) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158002606098) (lf 9150404801462079504412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 14966882372) (lf 1761367) (lf 1761367)) (node (lf 1153058409375531192) (lf 1044946171204288548) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570453523) (lf 123158389325908) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 900819985864589366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 846770192460890120) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 107764488110136) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 900819985864507408) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 963880277192114248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876131) (lf 1062926485121433612) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 127556637229126) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 900803493190025240) (lf 2214830105) (lf 2214830105)) (node (lf 761925) (lf 1826824) (lf 761925) (lf 761925)) (node (lf 16846250187) (lf 7231952420594004721684) (lf 16846250187) (lf 16846250187)) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 927841589735833654) (lf 40133852209157) (lf 40133852209157)) (node (lf 12617973938) (lf 8043681221830785957916) (lf 12617973938) (lf 12617973938)) (node (lf 9076798002144061571222) (lf 1062972122102333528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 8707664934791293583398) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 119859854573658) (lf 86321931657363) (lf 86321931657363)) (node (lf 1423205656265465914) (lf 102260219052090) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389369947) (lf 1044938474622779400) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 8117450201319434911804) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 119852807749648) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1008919572671791182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 7231970430594467725324) (lf 7315693605) (lf 7315693605)) (node (lf 3162451) (lf 8707854110164899299410) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 7600896311467144855576) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 1062954524816015372) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 8117513229723985657876) (lf 70926084186217) (lf 70926084186217)) (lf 102265520603152)))) (node (node (node (node (lf 1106053) (lf 138551552344080) (lf 1106053) (lf 1106053)) (node (lf 1908903) (lf 8265069170114444247064) (lf 1908903) (lf 1908903)) (node (lf 7584096329) (lf 122609103093796) (lf 7584096329) (lf 7584096329)) (node (lf 7986667575) (lf 882806686598234148) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 1008908582051905594) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 846753699786227720) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007735) (lf 6936777505910978658346) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 981868287690473488) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 109956800512064) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135030266232520860) (lf 14093533192) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260709) (lf 108864805060676) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730837) (lf 119852807913488) (lf 121508719730837) (lf 121508719730837)) (node (lf 128107668906181) (lf 1135043453861691476) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8707773006888699510796) (lf 16577781927) (lf 16577781927)) (lf 3514795))) (node (node (node (lf 872488965) (lf 819744752848519196) (lf 872488965) (lf 872488965)) (node (lf 1941693) (lf 9150593950447406153752) (lf 1941693) (lf 1941693)) (node (lf 1089990970752647314) (lf 909832140035276850) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 909834881834975268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1117002671837872200) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297241) (lf 7516880942) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008925627905540248) (lf 103358119837704) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1958111) (lf 7748479288848530505784) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210760) (lf 100059182383120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5704818693) (lf 119854284357696) (lf 5704818693) (lf 5704818693)) (node (lf 1153045214564942040) (lf 8117234002149041668108) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 127556503011396) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 6715317487938654404632) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 14965571592) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016073) (lf 846758097832935444) (lf 16712016073) (lf 16712016073)) (lf 3539321))) (node (node (node (lf 2617319431) (lf 107214866432046) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 837755298235498524) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1062958376529264710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332411) (lf 990910671452045348) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 136352529055828) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1135007169977516086) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 846774590507466760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 8707773031077955321912) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1116992771199516688) (lf 6107389979) (lf 6107389979)) (node (lf 118210990497927) (lf 1117002666804412488) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 7453232280287582666764) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 115462277578826) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 1008889885857529880) (lf 2214797329) (lf 2214797329)) (node (lf 761869) (lf 122604942032908) (lf 761869) (lf 761869)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613)) (lf 10939293712))) (node (node (node (lf 9740205143286557491204) (lf 963877534855512118) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 8265069172313467502620) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1062970471157170268) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025499227553884) (lf 103365233573926) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537345173) (lf 123158389456992) (lf 10537345173) (lf 10537345173)) (node (lf 12685107357) (lf 7600959380553625829434) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057749) (lf 945863679390810120) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490065) (lf 8117477222917199183932) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 138546787123216) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745223) (lf 9150593980134220103758) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 103363488743436) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 8707854113463434182744) (lf 3408215) (lf 3408215))) (node (node (lf 1400995) (lf 9297996766251510611992) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 14966423564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 118757188632596) (lf 7986896947) (lf 7986896947)) (lf 109962102112272)))) (node (node (node (node (lf 1597573) (lf 900827138058944536) (lf 1597573) (lf 1597573)) (node (lf 32438747488267) (lf 1008889885857841176) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 129757338239012) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 990893079265738788) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957195) (lf 1116994973108994106) (lf 1140957195) (lf 1140957195)) (node (lf 35737953558553) (lf 1116992771199516718) (lf 35737953558553) (lf 35737953558553)) (node (lf 103971162662587912732344344) (lf 990868890009567240) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457138689183988937637950) (lf 108863060230186) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7896026202252887867526) (lf 1134990677302771728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 1135017065582231616) (lf 565315) (lf 565315)) (node (lf 778331) (lf 14496235528) (lf 778331) (lf 778331)) (node (lf 3211559) (lf 8560199085085080240196) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 138546787287056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1044953874296258756) (lf 1135024762163953750) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642313) (lf 115458116829196) (lf 66528037642313) (lf 66528037642313)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 9298275989428408090648) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 1004413780731969604) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185305) (lf 1062957271447273508) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10035172900632860393480) (lf 981897981551394894) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622809) (lf 119854284357678) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 115454224138248) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 8707709980683172020280) (lf 8658067577) (lf 8658067577))) (node (node (lf 119309428072601) (lf 5637521424) (lf 119309428072601) (lf 119309428072601)) (node (lf 109964384813188) (lf 1135030259721961536) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153045214564909216) (lf 828739301008506892) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277113) (lf 8707773038774536716358) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 7600761203478323494936) (lf 1269911) (lf 1269911)) (node (lf 893003) (lf 111063492804616) (lf 893003) (lf 893003)) (node (lf 8255266859) (lf 1062930883167944724) (lf 8255266859) (lf 8255266859)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 119859854393390) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 900805692213428252) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 14966898758) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 1062970465587003428) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1008906378532257846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 11945787400) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8560280143281303289912) (lf 3195139) (lf 3195139))) (node (node (lf 14698127515) (lf 1008908577555300368) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 9150548940839411433544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 7231952416195958210572) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 8707854105766852788298) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 6863008534118911098904) (lf 6509830161) (lf 6509830161)) (node (lf 7315431437) (lf 882810539720867852) (lf 7315431437) (lf 7315431437)) (node (lf 138554371817700) (lf 8560136008302017871892) (lf 138554371817700) (lf 138554371817700)) (lf 89620398407696))) (node (node (node (lf 1006739467) (lf 100066497790006) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 85769423847452) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 1062977068226936936) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050138345532) (lf 8707745999584586399782) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237015) (lf 136352529055856) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 9150485882748046737466) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 1062957271447273480) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 8560262131081817030716) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 981894675969933328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028805) (lf 1008923970718318676) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 7969876222341210996748) (lf 7986815079) (lf 7986815079)) (node (lf 3178841) (lf 129756868477016) (lf 3178841) (lf 3178841))) (node (node (lf 1315106069256880132) (lf 981868287690801176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 925775) (lf 909832138022010900) (lf 925775) (lf 925775)) (node (lf 16846315731) (lf 129752305074196) (lf 16846315731) (lf 16846315731)) (lf 10939432976)))) (node (node (node (node (lf 1597575) (lf 963877532842246168) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 8265105198911463276568) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 1004413778718703654) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 882808885621522468) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 13087146048) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1405158271937331224) (lf 1116994970222805038) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 136903762043081) (lf 81366276538376) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105567) (lf 7305757427780161077298) (lf 2105567) (lf 2105567))) (node (node (lf 18143619751945) (lf 85766202163216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 123151745450048) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 15570108424) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 115461874925636) (lf 3162411) (lf 3162411))) (node (node (lf 270363) (lf 1008926169741606928) (lf 270363) (lf 270363)) (node (lf 6107553867) (lf 1117015860944175200) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860044872) (lf 118756651761676) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 85769423536156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076821) (lf 1062957277017636932) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315186360) (lf 1062958370958917668) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 1117005970372755534) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 138546787516462) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608357357895706) (lf 294920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 7969876246530466807864) (lf 8658034801) (lf 8658034801))) (node (node (lf 972878684850667668) (lf 7516569616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 8043708267617806041160) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 909804095509135372) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 8560262136579375169606) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 9150287705672744402968) (lf 1564823) (lf 1564823)) (node (lf 5033730061) (lf 129755190755336) (lf 5033730061) (lf 5033730061)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091)) (lf 3539325))) (node (node (node (lf 891803995751956615) (lf 837769597188259894) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12416606357) (lf 1116978477548437532) (lf 12416606357) (lf 12416606357)) (node (lf 135804116164807) (lf 13556768842) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 15838576676) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 1117010368419266646) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 9150593966940080570422) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 12348489736) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 109955995140112) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 9150593976835685220424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 8117396131735627300876) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 129755928952906) (lf 3293511) (lf 3293511))) (node (node (lf 15100813465) (lf 819738702581776408) (lf 15100813465) (lf 15100813465)) (node (lf 5302214727) (lf 1004413776973873164) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 8117450179329202356244) (lf 7449731119) (lf 7449731119)) (lf 10939121680))) (node (node (node (lf 5033517067) (lf 1135014320695902262) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 9150548916650155622428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 15571083368) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104127525053) (lf 108862791794726) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691175955) (lf 83565970915344) (lf 3691175955) (lf 3691175955)) (node (lf 16980091037) (lf 1116994970223018042) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1044943972181000200) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 8707854098070271393852) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 1135017065582231568) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 1008926169741606996) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663)) (node (lf 3473755) (lf 129757942218856) (lf 3473755) (lf 3473755))) (node (node (lf 30239724199943) (lf 1134990677303099416) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510206993) (lf 1062954525352886292) (lf 6510206993) (lf 6510206993)) (node (lf 2023543) (lf 972868784883023908) (lf 2023543) (lf 2023543)) (lf 119859854393360))))) (node (node (node (node (node (lf 90119) (lf 136350381572112) (lf 90119) (lf 90119)) (node (lf 15503515783) (lf 900803495874592792) (lf 15503515783) (lf 15503515783)) (node (lf 925793) (lf 122608700391460) (lf 925793) (lf 925793)) (node (lf 7986896983) (lf 846774590507466788) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624270987) (lf 963872585778118714) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 9298167905236374257692) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426865737) (lf 76968229961736) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060608667254972) (lf 8707908129171172032550) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12282175639) (lf 927825091356721168) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 1135009369001164858) (lf 1564859) (lf 1564859)) (node (lf 138553499295962) (lf 13556596744) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178789) (lf 7748524331441874059332) (lf 3178789) (lf 3178789))) (node (node (lf 121508719763613) (lf 1117005965339246608) (lf 121508719763613) (lf 121508719763613)) (node (lf 119310502125765) (lf 1135030259721961556) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 7748542315054057996300) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 1597587) (lf 1116982327987077144) (lf 1597587) (lf 1597587)) (node (lf 1941675) (lf 981868289167409176) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 909832139498405930) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417176) (lf 1062952873400696868) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3154255887) (lf 1008916278633300040) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 963880277192015918) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930329) (lf 9932275720) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023663) (lf 8117477217419641045042) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846089) (lf 85769423388688) (lf 48932092846089) (lf 48932092846089)) (node (lf 55531042054213) (lf 117655261069376) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474265) (lf 7231790286609372577804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506479) (lf 8707854102468317904964) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 138546787516432) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 105013292728328) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899593) (lf 129751768203276) (lf 136904835899593) (lf 136904835899593)) (lf 3424633))) (node (node (node (lf 107762072780933) (lf 1116999920441557020) (lf 107762072780933) (lf 107762072780933)) (node (lf 11289920815357025861650) (lf 9297978754052024352796) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 48934106587207) (lf 909835989198389318) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1062960569982205988) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 7516880931) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 100061195796534) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 882798990016725000) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657838145) (lf 8560181064089500958776) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 100061195714576) (lf 6107144219) (lf 6107144219)) (node (lf 127007486189767) (lf 981894675970031688) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 9395535884) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 129755660517446) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 83568521232408) (lf 2214830097) (lf 2214830097)) (node (lf 892997) (lf 860268902083624972) (lf 892997) (lf 892997)) (node (lf 16846250155) (lf 7453313349478921994260) (lf 16846250155) (lf 16846250155)) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 927848737836482614) (lf 40133852274697) (lf 40133852274697)) (node (lf 12349489300) (lf 8265042150715703230492) (lf 12349489300) (lf 12349489300)) (node (lf 9076798002144061472918) (lf 14497079384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 6936804525309719674918) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268876947) (lf 1117012567442522202) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656064114716) (lf 1008908577555349562) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6241869853) (lf 12616957960) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 8560172059089269456956) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025429) (lf 123151745286160) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973286983) (lf 113257214541902) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 7453331359479384997900) (lf 6778560549) (lf 6778560549)) (node (lf 3277139) (lf 120960372670546) (lf 3277139) (lf 3277139))) (node (node (lf 352291) (lf 837753099212242968) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 1062972117002059788) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 115458653700116) (lf 7584194665) (lf 7584194665)) (lf 107214866432016)))) (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 1908921) (lf 927825093638864920) (lf 1908921) (lf 1908921)) (node (lf 6510157841) (lf 122610042732580) (lf 6510157841) (lf 6510157841)) (node (lf 16712130803) (lf 891813885987192868) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 1008913531397734458) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 100059853537326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 882782497342062600) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007727) (lf 7305793452179133595690) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 1008889885857349648) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 1008916274136809536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297944732) (lf 990910671452045320) (lf 138553297944732) (lf 138553297944732)) (node (lf 3309861) (lf 7748542345840383574084) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730829) (lf 123151745450000) (lf 121508719730829) (lf 121508719730829)) (node (lf 1044953874296258756) (lf 1008923971792142422) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 111060070252556) (lf 15503777959) (lf 15503777959)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 878301993364799516) (lf 1409359877) (lf 1409359877)) (node (lf 1941645) (lf 9298167903037351002136) (lf 1941645) (lf 1941645)) (node (lf 51133264076883) (lf 12819251250) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872528070709319761976) (lf 945863679390810148) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 13892706439) (lf 1135017070347386952) (lf 13892706439) (lf 13892706439)) (node (lf 1515673) (lf 136347495596078) (lf 1515673) (lf 1515673)) (node (lf 1117015867454570648) (lf 107756703219720) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1958079) (lf 7969840217733447778360) (lf 1958079) (lf 1958079))) (node (node (lf 119307280507029) (lf 102258474074128) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926681115941660810297348) (lf 1135026961187029056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 8707529812508821061644) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424567) (lf 129755526299716) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 6862891440528599253016) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 107764957872136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 882786895388770324) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 109964249595950) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 8264979100320919928860) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 1062972120894373958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 1044953867785797668) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 138551552344148) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 900819986669961270) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 882803388063301640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304157634784) (lf 111063023042616) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10537361555) (lf 102258876825616) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 1135017065582329928) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 8707610877302113878028) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 8117540281008563880010) (lf 3522881) (lf 3522881))) (node (node (lf 4362346521) (lf 83570400280600) (lf 4362346521) (lf 4362346521)) (node (lf 892941) (lf 860280996711710732) (lf 892941) (lf 892941)) (node (lf 8389533805) (lf 7231970434992514236436) (lf 8389533805) (lf 8389533805)) (lf 89620667195420))) (node (node (node (lf 9740205143287027277830) (lf 981891933365026870) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 31339772796951) (lf 927827292662120476) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 1062972122370768988) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020102025499227553852) (lf 7453367402570055188518) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10268876933) (lf 1117015863829921888) (lf 10268876933) (lf 10268876933)) (node (lf 16980091067) (lf 900822185693216826) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767837) (lf 972885277557686280) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 8707773033276978577468) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 927851479636181008) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166964745) (lf 9298167932724164952142) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757943210180) (lf 7305793435686459179020) (lf 129757943210180) (lf 129757943210180)) (node (lf 3424599) (lf 120960775323736) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 900803493190172696) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 105013292859412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 8707854076080038838292) (lf 7718199347) (lf 7718199347)) (lf 109964249595920)))) (node (node (node (node (lf 1138823) (lf 927848735823216664) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 83570400591896) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 1564708) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 1044936275599491108) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946263563) (lf 1135014320964337722) (lf 1946263563) (lf 1946263563)) (node (lf 66524816023607) (lf 1135007169977434158) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 1044912086343319560) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 120957688315946) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 85764994203664) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 1008919572671742016) (lf 581699) (lf 581699)) (node (lf 778327) (lf 1062970465587003400) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 8707773037675025088580) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 1008923970718318608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127557845983430) (lf 9298276023513268551766) (lf 127557845983430) (lf 127557845983430)) (node (lf 13282196226605860044900) (lf 8117540246923703418892) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 819740897712652316) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995624981) (lf 1004421477313478724) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956054201) (lf 13153894436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 1008919577168183374) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 123152819290158) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 118753161674760) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067569) (lf 103366441533496) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302635278484) (lf 117653515911184) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026930679425286276) (lf 136347495825472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 846753699786424332) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 111063962566726) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 8043483061248158040088) (lf 1269903) (lf 1269903)) (node (lf 614413) (lf 122609103093768) (lf 614413) (lf 614413)) (node (lf 7181262891) (lf 9932406804) (lf 7181262891) (lf 7181262891)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 123158389325870) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 85767544635420) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 1004421477716131914) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 14764703780) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 117658683834454) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 100063075008566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 846777889042399240) (lf 53332555817045) (lf 53332555817045)) (node (lf 3219847) (lf 8707854095871248138296) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 102262098051088) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 981894677446475848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990819) (lf 7305739392490930634764) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 120959835799626) (lf 3342661) (lf 3342661))) (node (node (lf 6510092321) (lf 819738699360550936) (lf 6510092321) (lf 6510092321)) (node (lf 7315628045) (lf 1004410478438940684) (lf 7315628045) (lf 7315628045)) (node (lf 1957999) (lf 8707709960891962720276) (lf 1957999) (lf 1957999)) (lf 107212584452112))) (node (node (node (lf 1812045835) (lf 107214598438966) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 1116978477548601372) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526963769431) (lf 15570108479) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025498287898684) (lf 107763280150566) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1677910023) (lf 138549404860528) (lf 1677910023) (lf 1677910023)) (node (lf 1548445) (lf 9298059835337991585850) (lf 1548445) (lf 1548445)) (node (lf 8389369941) (lf 13153894408) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 8707836083671761879100) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663780156267462668) (lf 1008916274136809488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899512329) (lf 117655261069396) (lf 4899512329) (lf 4899512329)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 8707908158857985982556) (lf 3359067) (lf 3359067))) (node (node (lf 1315106069256880132) (lf 1008889885857677336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 647185) (lf 1004413777510744084) (lf 647185) (lf 647185)) (node (lf 16846315699) (lf 882796790993436708) (lf 16846315699) (lf 16846315699)) (lf 13086916624)))) (node (node (node (node (lf 1204363) (lf 1008895936929988632) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 963853890657894424) (lf 15771984011) (lf 15771984011)) (node (lf 133605361377491) (lf 1004421475300212774) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 909830483788398628) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 136352529055808) (lf 10537246859) (lf 10537246859)) (node (lf 1405189058732695606) (lf 7516717102) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 119311441666201) (lf 846758097832804360) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105535) (lf 8560136024794692288562) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 900805692213133328) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 7516880960) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 15838576648) (lf 1827031) (lf 1827031)) (node (lf 3244331) (lf 8117540277710028996676) (lf 3244331) (lf 3244331))) (node (node (lf 270359) (lf 123152819290128) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 1135030259722092640) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860028488) (lf 8707854071681992327180) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 1116978477548290076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 1062972120760156228) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315055288) (lf 13288128548) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5570207763) (lf 1135020368882270286) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 1135043453861691438) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 891803990382395400) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 8117450199120411656248) (lf 8658034785) (lf 8658034785))) (node (node (lf 972878685320454294) (lf 136347495284752) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 47834058006599) (lf 8265069196502723313736) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 972854491231846412) (lf 1925349) (lf 1925349)) (node (lf 3178813) (lf 8707854103567829532742) (lf 3178813) (lf 3178813))) (node (node (lf 1826967) (lf 9297861658262689251352) (lf 1826967) (lf 1826967)) (node (lf 7315628107) (lf 129757338238984) (lf 7315628107) (lf 7315628107)) (node (lf 15906726059) (lf 6936741465019331723284) (lf 15906726059) (lf 15906726059)) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 107214598045750) (lf 13745036271623) (lf 13745036271623)) (node (lf 12685041813) (lf 1134992876326354972) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 14094426194) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 7231889380094826070054) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 1135024766928781398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 1116992771199991862) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869909) (lf 882808885621522440) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7305793462074738245692) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 113254932676624) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 8560117989505461846028) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 8707836095766389784658) (lf 3342663) (lf 3342663))) (node (node (lf 123156108116120) (lf 9297978751853001097240) (lf 123156108116120) (lf 123156108116120)) (node (lf 131405532717255) (lf 1004421473555382284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 107762072190996) (lf 16040943823) (lf 16040943823)) (lf 13086605328))) (node (node (node (lf 9597722763) (lf 900822190994817082) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 9298122869240100470812) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 15839256684) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606910140) (lf 8707773021182350671910) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3691175943) (lf 819738698689216528) (lf 3691175943) (lf 3691175943)) (node (lf 532543) (lf 1135009369000935482) (lf 532543) (lf 532543)) (node (lf 139103322218715) (lf 1062958370958917640) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359007) (lf 120958896275516) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230797) (lf 113255335444496) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047159881) (lf 119854284357716) (lf 7047159881) (lf 7047159881)) (node (lf 16040927463) (lf 7453376395475658784780) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 10847144907794593103878) (lf 900803493995544600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583948817) (lf 1062972117538930708) (lf 7583948817) (lf 7583948817)) (node (lf 8121147507) (lf 1062940778772611108) (lf 8121147507) (lf 8121147507)) (lf 123156241842192))))) (node (node (node (node (node (lf 155655) (lf 136352529055760) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 9150485864056349065240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 794641) (lf 122608834625572) (lf 794641) (lf 794641)) (node (lf 7986896951) (lf 882803388063301668) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 963877535123947578) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 1116978477548830748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 801717702841434120) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056891) (lf 127554489745446) (lf 1056891) (lf 1056891))) (node (node (lf 14429659287) (lf 83568521052176) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 9298276008120105762874) (lf 1564855) (lf 1564855)) (node (lf 123160135155868) (lf 990907372917112840) (lf 123160135155868) (lf 123160135155868)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 1135020364117164048) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147973) (lf 136347495825492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 7969903243938975268876) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 1116999920173121560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906201741) (lf 9298140881439586730008) (lf 15906201741) (lf 15906201741)) (node (lf 981902380672499858) (lf 12819185706) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259286072) (lf 12616957988) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5301739535) (lf 1008916280780783688) (lf 5301739535) (lf 5301739535)) (node (lf 12416639129) (lf 109958679560238) (lf 12416639129) (lf 12416639129)) (node (lf 136903761928345) (lf 91262015537160) (lf 136903761928345) (lf 136903761928345)) (node (lf 2023647) (lf 7231970454783723536440) (lf 2023647) (lf 2023647))) (node (node (lf 84628054144109948558278664) (lf 1116978477548142608) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 46734143692805) (lf 1117010363385823296) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709890961569) (lf 7453151215494289850380) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162419) (lf 120959433146436) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614215221262) (lf 1135043453861691408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 122605478772744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016101) (lf 747678904554389524) (lf 16712016101) (lf 16712016101)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406267060242) (lf 837755296893321244) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426915254343) (lf 1004413780866187334) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 13556596772) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 7516880963) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 1008906378532094006) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 990885382684229640) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050873) (lf 108863999754296) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644179) (lf 963870381587218448) (lf 3959644179) (lf 3959644179)) (node (lf 113812943986823) (lf 1008916274136907848) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 7231871351402665394188) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 8117513259410799607882) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 963853888912736280) (lf 4362346525) (lf 4362346525)) (node (lf 565261) (lf 1004384090159480844) (lf 565261) (lf 565261)) (node (lf 15772246187) (lf 8117396136133673811988) (lf 15772246187) (lf 15772246187)) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 107214598209590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12617924756) (lf 900805694897848348) (lf 12617924756) (lf 12617924756)) (node (lf 9076798001593970114710) (lf 14496292952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 7231970444888118886438) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312403) (lf 1135026965952036954) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656265465884) (lf 102262098100282) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718605853) (lf 891820483057057800) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 8707746011679214305340) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 7516717072) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 7969840193544191967244) (lf 15906709733) (lf 15906709733)) (node (lf 3424597) (lf 127557442535506) (lf 3424597) (lf 3424597))) (node (node (lf 417827) (lf 837753101091291160) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 12818939916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 8117540251321749930004) (lf 8657969257) (lf 8657969257)) (lf 10939269136)))) (node (node (node (node (lf 1204357) (lf 878301993096364056) (lf 1204357) (lf 1204357)) (node (lf 15570763942) (lf 9298086838244058185752) (lf 15570763942) (lf 15570763942)) (node (lf 7583899665) (lf 127556167467044) (lf 7583899665) (lf 7583899665)) (node (lf 16712130791) (lf 909828284765110308) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 102265521045562) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 900819985864507438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 909804095508938760) (lf 66526963769369) (lf 66526963769369)) (node (lf 974959) (lf 8560172049193664806954) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 83570400100368) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 109958679560256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 138553499295900) (lf 1044953867785797640) (lf 138553499295900) (lf 138553499295900)) (node (lf 3326245) (lf 7969903274725300846660) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 7516880912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 9150593984532266614870) (lf 118760746303684) (lf 118760746303684)) (node (lf 9076870068535266164902) (lf 8117513225325939146764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 837759151358033948) (lf 2483101701) (lf 2483101701)) (node (lf 129754989936780) (lf 1116976278525575192) (lf 129754989936780) (lf 129754989936780)) (node (lf 48933972369477) (lf 14966784056) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456473) (lf 972885277557686308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113259295359110) (lf 113262784577614) (lf 113259295359110) (lf 113259295359110)) (node (lf 2039993) (lf 117655261069358) (lf 2039993) (lf 2039993)) (node (lf 1117012018962432152) (lf 108856349065224) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445859000902036996286) (lf 8117414170323392626744) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119307817394325) (lf 4295344144) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907571875973) (lf 123152819290176) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 81373255860236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473719) (lf 7748542346939895201862) (lf 3473719) (lf 3473719))) (node (node (lf 1564833) (lf 702645109048705048) (lf 1564833) (lf 1564833)) (node (lf 614469) (lf 122608700391432) (lf 614469) (lf 614469)) (node (lf 7315742795) (lf 972858889278357524) (lf 7315742795) (lf 7315742795)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 113262784528430) (lf 4765048839) (lf 4765048839)) (node (lf 12550824083) (lf 837755300114546716) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 13289119814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599027) (lf 1062968266563715108) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 900819988549009462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 990889780730806280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 115461069619256) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 900822184887795728) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 8265105225299742343240) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 8707836091368343273546) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 1116976278525034520) (lf 6509830169) (lf 6509830169)) (node (lf 7315628101) (lf 860285394758287372) (lf 7315628101) (lf 7315628101)) (node (lf 16980484331) (lf 7453331363877431509012) (lf 16980484331) (lf 16980484331)) (lf 123156241842243))) (node (node (node (lf 9740205143287027277828) (lf 1008906383028650038) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339772698647) (lf 981870486714220572) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 14765514844) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227422780) (lf 7748515307749944885286) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537312389) (lf 1117015865977405536) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 8265042167208377647162) (lf 12685107357) (lf 12685107357)) (node (lf 8389402717) (lf 990899676335603720) (lf 8389402717) (lf 8389402717)) (node (lf 3293461) (lf 115461338054716) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 109956800512016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 1117005965339525198) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 8707908156658962727000) (lf 3490135) (lf 3490135))) (node (node (lf 160531180961796) (lf 83568521379864) (lf 160531180961796) (lf 160531180961796)) (node (lf 647241) (lf 846758100181942292) (lf 647241) (lf 647241)) (node (lf 16577880275) (lf 120956211920916) (lf 16577880275) (lf 16577880275)) (lf 113260637044752)))) (node (node (node (node (lf 1204359) (lf 107212584943640) (lf 1204359) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1116976278525345816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 778276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 1062950674377408548) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559941) (lf 123156241842240) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279136281) (lf 102258876825646) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930391) (lf 1062926485121237000) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105591) (lf 127554758180906) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 819740897712504848) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 113257214492736) (lf 680003) (lf 680003)) (node (lf 778319) (lf 14764703752) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 111063828348996) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 117655261069328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127557845983428) (lf 9298167939321234718810) (lf 127557845983428) (lf 127557845983428)) (node (lf 13282160193960349040712) (lf 8560262104693537964044) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 107212853379100) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 85766202310684) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 1004423676336767044) (lf 46734814781461) (lf 46734814781461)) (node (lf 136904835801273) (lf 972886377069330468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 1008919579315667022) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 1117015860944044078) (lf 33539064487979) (lf 33539064487979)) (node (lf 104575551798932480008470554) (lf 127550328438792) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067553) (lf 7305793459875714990136) (lf 8658067553) (lf 8658067553))) (node (node (lf 972865490711134356) (lf 119852807602192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026930679425286276) (lf 138546787516480) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 882782497342259212) (lf 942183) (lf 942183)) (node (lf 3391803) (lf 8117513257211776352326) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 8264843990133075312664) (lf 1826971) (lf 1826971)) (node (lf 6241738821) (lf 122610042732552) (lf 6241738821) (lf 6241738821)) (node (lf 16040960235) (lf 6936723450620822208532) (lf 16040960235) (lf 16040960235)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 10939662382) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 1008892084880932892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 1004423676739420234) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 1062977062656868388) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 117660831318102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 963870383332311094) (lf 1548349) (lf 1548349)) (node (lf 6510321755) (lf 882806686598234120) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 120958627840056) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 1116994970222805008) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 9298140907827865796680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 7453313345080875483148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 8707908148962381332554) (lf 3162439) (lf 3162439))) (node (node (lf 10805813401) (lf 7379517368183718068248) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285399777292) (lf 891817738975625228) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584211023) (lf 103364025614356) (lf 7584211023) (lf 7584211023)) (lf 89620666875920))) (node (node (node (lf 2885787659) (lf 1116992774085738550) (lf 2885787659) (lf 2885787659)) (node (lf 65424633159703) (lf 1134992876326518812) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 15570821224) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067180253) (lf 8117459196424061763622) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 138551552344176) (lf 3691192343) (lf 3691192343)) (node (lf 2072765) (lf 1008908577555513402) (lf 2072765) (lf 2072765)) (node (lf 6241820701) (lf 945864778902454280) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 118759872987196) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 109958679560208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745221) (lf 1117010363385823316) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 127558113624156) (lf 3391835) (lf 3391835))) (node (node (lf 1315106069256880132) (lf 83570400428056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302198289) (lf 1004423673115541524) (lf 5302198289) (lf 5302198289)) (node (lf 16309182643) (lf 891803990382395428) (lf 16309182643) (lf 16309182643)) (lf 117658683621392)))) (node (node (node (node (lf 1335435) (lf 1008913529116033048) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 9150548914451132366872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 1062972118746890278) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 972880879511109668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 109964249694280) (lf 10537246853) (lf 10537246853)) (node (lf 1405189058262908952) (lf 136347495432238) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 136903762043033) (lf 882786895388639240) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056439) (lf 8707709977384637136946) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 927827290380009488) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 136347495596096) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 666609713080860684) (lf 1827023) (lf 1827023)) (node (lf 3359023) (lf 8560262135479863541828) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 1117015860944044048) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 1135043453861691504) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915977) (lf 120955675049996) (lf 136904835915977) (lf 136904835915977)) (lf 3539313))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 1134992876326207516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 13154902084) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531562716496056) (lf 972888576092618788) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422773267) (lf 117660831105108) (lf 3422773267) (lf 3422773267)) (node (lf 67623924949035) (lf 837769590544482358) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 945847186716147720) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 8560172056890246201400) (lf 8658034753) (lf 8658034753))) (node (node (lf 972878685320454292) (lf 138546786975760) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 98531217785703672605851654) (lf 927851481917931592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 990868890009763852) (lf 1990885) (lf 1990885)) (node (lf 3277117) (lf 120959567364166) (lf 3277117) (lf 3277117))) (node (node (lf 1564815) (lf 819738698689396760) (lf 1564815) (lf 1564815)) (node (lf 6241738765) (lf 1564680) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 6936777493816350752788) (lf 16040943819) (lf 16040943819)) (lf 3383707))) (node (node (node (lf 40133852209159) (lf 900819991971561526) (lf 40133852209159) (lf 40133852209159)) (node (lf 12685090965) (lf 7600959364060951412764) (lf 12685090965) (lf 12685090965)) (node (lf 9076798002144061571270) (lf 14093639762) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 6936777503711955402790) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 1008926176385433690) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 9298276005921082507318) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605909) (lf 972880879511109640) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178761) (lf 7453367414664683094076) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 5637668880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899528773) (lf 1117002666804641864) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 8707691942095406694412) (lf 7047258149) (lf 7047258149)) (node (lf 3440973) (lf 118761349382226) (lf 3440973) (lf 3440973))) (node (node (lf 1335331) (lf 837753097870065688) (lf 1335331) (lf 1335331)) (node (lf 113813078204559) (lf 1004423672578670604) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055)) (lf 100066497314832))) (node (node (node (lf 10403029131) (lf 900827140340645946) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 8265123215508996046876) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 15838576735) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609606779068) (lf 115459861659686) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921751) (lf 837753097467133968) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1008908578629353530) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 13288128520) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440927) (lf 127555966140476) (lf 3440927) (lf 3440927))) (node (node (lf 88521223348365) (lf 963883575726948368) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286921) (lf 1135026961187029076) (lf 5973286921) (lf 5973286921)) (node (lf 16577798375) (lf 8560181039900245147660) (lf 16577798375) (lf 16577798375)) (lf 3539291)) (node (node (lf 10847144912192639614982) (lf 7896107267041817853976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 794697) (lf 9932890132) (lf 794697) (lf 794697)) (node (lf 8121147495) (lf 846770192460890148) (lf 8121147495) (lf 8121147495)) (lf 123158389325840))))))
set_option maxRecDepth 524288 in
private def p27110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e2367c7ad0d9d1d8e3d687628d271f1434947c18f921a4a3dec7c10d251e363e386928e071f0c34947018f7a1a4a29cc78d0a71069e38081a68dff1c0c0d346fd8dfe069a36dc6fd034d002636d80088daf1b5c00446d38da60022367c6cf001140e6021875685830bfc16042c385fe0b0a25cc5130971112e28a844a889f145422744498a2a1122226c5150899148e28885229bc710f46f1433986320ce2819c51b207140ae0ea9032a0230c148154faf8a363eba805c51920153dfe18c8f7e9fe314747f8500783d640427ffc3051ffd3fb618f90069f9b1b147e645b58b6a3fb27f0c31d1fc13f8e18e8fe29fab0c747ea41f78ac607da7e5c2ff1f953f6618e8fd89f930c547e4503f80823eea0ccc31903313ece18c8fb2866f15a419b4f9f8a023e7a1f6c51f07d940f618e8f7e8993146c264433186320cc21d6c31d07590e9e18e83a6874b0c741d243e78a3e0f9a1f2c51f07c90fae28f83ea85130c1c144428d860e0a32147c307051d109618f842485ab0c1416a42cf860a0b3a166c3050599081e0f482069f3b07ac7ce4427863e109a1acc31b06b1119e28e846688cb147423244638a3a118a143c307050d0a2e183828a84af07b412b421f83d6087a1adc31b06b50d5e18d835686a70c6c1a9435586360d521d4c31d07510eae18e83aa88570c7c215445f8a3a117a230c51d08c114be28c852e89a3146c26844cd8a361332265c51b0995133e28d84ce9f2b0c747ca452d8a3214b2295c5190a5514c628c8530a06f0c6c81b5035855640d27dcc51d1f713ef61838fbc9d0704a43c386f38f4e1bca3b7cdbb1d0610f473a472d8f161dba2c5c7a70e59160e2c585830c750ce62b58338a077076c251813ca073056c7d7503780b216341ad432d83da1954327825686270c4c1965035860e184c082828aa067144436285229f1305647c44429863e10a2818c1c705b240be0a18170833b1af428a902d082a1dd43bb87bf0f6a1e0c3b58fe9033a112a37dc74f0df5404e0ea9012a05b052c3268415097140ae32a82cea053147428c84a8a04f1224240846f143540961838105050d408e3c387a58f4e1e92810c511039213b42914ca1963a2c9420a8b2a9917322c650816b02da320a650cca102ce324a645cc9d191605a4670501f9bba3c8c2188f1aa03b37bc79384371ec910a62fb8428a037053c04e818e9cff36ec73f84371ce940666eb90179dde10dc774442981aa10a280ac0991221404e28886c50a463f3c1875011863a171c2ab500f8a32128c0ed86c90a5d0b4618282d0a01b06a40d98134a017128c0ed852ea01306c40de8134a00f032c21550058a3a146425650038b16161c357424383ce090a57dc1d7026929d653a8afb05b22c7a800c31f019610a27ffc65505a13ff618f84289ff701ac3cac7950dc71e04371478f9e160f6c78b46dd814a08f22f5c5790bd609cc29c81ff0dba1e3a169c30505a53fe6182865505a53fde0a881949feb15742cc4d8b9b163c7c1b78f069b170dec1b18f3a9ab33564092811f1a4135666ac811d1a510ef66c583bd1aea0ee46ce43bd9b160ef41db8d78877b0ef46c5cd8b1b120f3c6b74ff387960f1c1da8f109fe3041c2314fef877e0eec7924fed83ca01ec10b47538f021d4a7f5c1a9036604f2377c7810ddd3fa624085229fcf176418180a504753f9635c830c8d0b02743428051004d1c9e3d68726827f38d42b18f2c827704ec0d5813e84f30c0413c4fcd85fa3f327f1c081074d3f860a9814f074d3f7e3a1871f8f7e1c7a7eec10702793f6e328864f0aad3f6604083a89faf170c1d483a5003e195c2ab4fd581020eaa7e9c5011fa30bec3414fcf8e961e263c587889f9b07541884fcb8c9a052c16043358a360c1432f86ae8333010c19a4197832e06a40cc41f58abe07d27e4c57b009e0d027e3c1f30f5f01a4370c7070c871ebc370463f8c861a5c31f4fc582523f0e3b487bf0de13f0601f8189014107c60f081f083ef078401a81f69f7f17942cb4fbd8c3a04441454fbb8aa614fc19c4fb98c3a04442314fb78392069c29186fd0f7e1e0a7dac70b0ddb1e643764fb380820cd27d8c62b0f531bd43c587a89f5f194c26645338a3214ca7d6c62f0c661aba7d5c31d0b8e022c1d4433786320e2c19b4f81818e03140e047119f561c42199c31906651a160bc817f013a07040628f808d071a0c34a86849f0307a4050802702f205fc7c04719820a0a8c09a43e98a3e0fa236ec6dd0e311d6e3c0875a8eaf0c6419c46d18da21d5a7d5c7ad0f211d961168e4e8e371eb438d42e385760b8a36cc6d90ec91e4e2ba833e8dab1b543c947598daa1d62394c319066d1c4e38987af0e513ea63d787129c3736b4705825f1c353e9e3d687108e3b1e8438e4fa58216043c0134fa3821a04240134fa1820604040134f9f8ca6054c266430f85fa0c3a7cec083043d3e6e241848108d6287a7ccc1ab036606527cbc10502793e560a7815307553e4e7c98ecb07a63ae27c9c3c107763b027c8c3d31dbd3e3e0d681b503293e362198ece9f170d841bd837719f107ce0f081f29f131a7434a821905a53e1e5ac840712ed3e161ff840307de26027c1c0511f0301540e04f7f80820ce26f1c42f0872378a019c0331efe00ac0178d1e9eff00cc64d8035190500ce0168033007232127bec1d50619) (q (ReplayFast.packedGroup 6 0x1aa3c0c039023a43ca1b0c36118620dbc5d64361a2760d841bd8bb086831e0403483fd0b2d079e2e3808b043d01ee610913b060a0c1c03d853b0ab214f429f85690ad6081c0238015002e087c12b8bbf184a0d746278c77185a305463e8c27062a15d40f3802f0b6207cc38286d10a720d042f684431ffa3172615c02f03e93096610807b060e14ec103800b06652fce837859697db002c3944bd9805e00b45f64bcf80161d5a03dc07b18412f362af907103e92f1628b80a9034d1d663ac86d2976723f414a8900812b1c1438686cf0dde0254070407ba2760c1435681bf060e0fac3ab83310016003400780290086010410385450a8e168c10f83a904ae01ec1da8bf3188a30945d98c0918560c540f28077009a02ec00490fc80f72f845e28bd7179e2f645d08bc9179a0c540f380bb009a01ec0fa800980121c3259ed0bb1f0a2cf41fa8974a2770c1c89cc58d00b2081a889c039023a444a89bc015040d44d62dd8fd4a267005405051318e1e07c2897d08102e144b6092806aa25715a481c5129897a3f5257ec0b100d12a3616c82df15f9270654682971381449e1c58330a24b0e2c891c569066144861828307223f03542fb8256a23b16ec2e9511b845209a288cc56907163eca88bc5691efd0cde0218336a22b08341314709966a0a5c56446e78dce1c22889c0df1f6a07d2888c36f0aea01341a0510f8072037c886cfb503e5442e2289000a21316041ac5107837606bc09e50df88fa437a882c2ff0c921c023e0cf7d0e9a1f02881c42108cd440620a839b09ba3d1a839c5f520e543fe3248670a1fb00e40f750fb813207140b950f98c0211e431250f7835a0fa287ac107026d43ce03590f18dc207ca877c15d0cbe1332852c6b7214943b6365863ca1d71b2c87250e98286192416050e785e23fe2872c1d90a5d438e30580ff04f543862798172a1bf03e4300844a8e73162c39c505189f6414286ec24104cd414616e9050a1b73e8c013824b0515436612782d0a1af03dc301827aa1ab3dec3118edaa1a711f42448b72a197432c50b847f140d34a60b5816d1a5143460888466a19f13644de4f538c02189a069c3bd0f263c441e98f52819f034c06781c09e433d3c6cc83bb1e41433624684831695432e245848113f9432627784f109d229da863c15105d6063a862c6b90c8e138c83250c3860a05440e050c189fe14c284bc15105a541f6032907c9a1b425c6864b6b96d62e6c4d183fb16dd2dae860841107fa2daa860c99f07f2261284fc0ff213d42fe2088b5a8e6f1cdc3a2507b85e641ea3e4c1d50f9142f6326904ea1770fc420383ff12d942de85b899f080a268a85cc1511ffd42de2038409173542d60ec8ff6a16707447f386c30e3e1d0c188473181fe182c0d3873104f142c602581fe8257019409550af8c8e19c239dc73b02e142b634f86170c3a400426650ab82120a1a854c11108c9429e0838464a14b148c3c2866ea1470c7c18e84caa14305440c9509f8c1609e284ec6fb02e51cee37c873aa0a3050c324905102e5426e17f87350db60b040798241051542660da84cea12f02c46ca5095890640aa849c33b07cd42460208338a11f197410d82d2a0eb0c1483a508d8de61d1c188508b868e0f9a844c15309fe0652843c7410975421629e8fd4a1070c3c0b990818df21d2a3aac755062541fe0a6814f004d41f607b812aa0f705447fc46818d2e1a7c3405079843e08ba83bc6150d5d41d632c82d120e717c435750718b3241be36a8706a0db171410f506b8cba0b4a834c65309fa1a02833c14305b205ca823c2df208d4196187867101d31e643a240e381d2038c013506389323f72822c6c92089418602083328eab1c3c3aa505f837204d282ec64d073612ea82dc1db0a5d41667d1828ca0af197c2685055820a0a2a829c03f0141414633886fb8df61eea827c14b097541360d681b9026d412e082828ca09315ac19850478d720c3a822c1d90a0614c2821c153099d41062c68358a05b05142738fef8c8e12ea7f4c7410f713f960ae865f099d3f5e1a183e69f8f036c0b84fb7838e3df6361830e8f931b14187479f8e9a1e7a3e3c1db094614ca37ac6f50e951f160a28647082a12e23e1c5db04791efe32384b88f0b1e643c247b5834e1e323d9c38708c91eb61a184648d0b00fc34245eb8a223eda0cec6010339078e0f185ea8f4f00bc7e347a18d7a3fa23cec51320591e4e1e08fee8dbb0c0c36e478b85fa3f923c0c3150f2507d60f081f48efb0c747eb41ef83c207ba188c2fd062108ee181823a842f079410b4341862a0d0213dc30104f507fe0f181fe83fb078c0fe423d860608f211bc303046d08fe181823e84730c0c11c424783ce091a122c1e704891d3e17e8f7c861b0bf4186430b85fa0c2a184c2fd0611106618b8418867f0c5419f441b862e106a20bc317082d12de28984b68977144c25d44b58a2612d237fc74f0dfd1d363a7874c834f1e2c0d346f98f161be23a0c78b0ef91bae3c586ea8deb1e2c37a470f8e821c3a372c7410dc900263c080088dd31e04374479b8f3a1e6a391c79d0e451d9e3d387668edb1e9c3b647998f6a1eca3bbc7b50eed1cde3da87368e031efc38046db8f7e1b6a3bac7bf0ee91da63df87688e6b1efc39a472b8f7e1caa39fc7990e7d1cce3cc87328dcf1e8437345398f5a) (ReplayFast.packedGroup 6 0x2e02609d18518250f6e1ed918798563efc3ad870c989b1a6c28c851d0d4e31328c2c0b107b617944c14c4da012313289fc02f227e1e5a5f9cbf303e5460e28e851f070a0d4a8bbc5770aea308a89ac047040d313631d84ac8dbf3e9c36f4c1f8dca1d7260dc3af18ad2ff6017804b21e52fd62b58fb2978f28b45e38c1b17fa2fd48488bf097eb146c89a83af17e9306e5168bc70a36147c1d98fe317e92fde28d851f1fc528b65fb8e9714592bf6491891f07f22492516c3cd18262fdc63d8c1b079a28b401a8bbd183e2bf40fa4a2d86ba28b41b38c4c9903012c3d34c1b9d2e2fde5fb8c81078245dc63d8c810ab6302c0f98c7b176a1c1c36a8c1b012b156c04a5177806a00ac5d54c1f8a3a147c026804b189a40dc60f51738aee165a5fbcbf722f20f1c1da8c3298eb075436283111f9e40aa5f6c519036206dc28d917686ab2fb41aa4bf797ee2fd40d881b7011e45cc0c78c7507822ff25fbd18317ed40a634d85190a3a1a9c81491850955460e1e59182988f04c48024c1b8a3a147c2bb8575183640dc6234c1d8a3a147c60e90371891308e28e851f184640dc629518398ae461c8bc9182a30f0f046365185826218ea8c1c3bb186d2fde5fb83bf17e9460631287a50e0545fe027857b067d1a8e02083390d45408e0e786bd0a46408c31550d3891e434a351c6a30d36146428d85050a0e063433e517d87f6263a8bdc02f21e230928bcc56b207145de2838c75031d45d604585c7075945ce28c851b0a0d45c628d851f074e0e9400691698a7a1d5a867c405141928b628e851b0a3e0d4c1aa8545002a0eb2513c28b051a0934511c2030aad106e20d8a2d144613cc5134a2d89b6139c516418b8d461a6c81c818b0ad619f2832c0e90cdd4106878806e98c331841c08bb69fff032c2134e978a36147c743c5bb074931d628c851b0cf614124dac6c90a064392367c65f02ba0b4a333c2df05ba277a2ffc6b90c8e41922fec059208116be28884eb0f42408c313453785da3ffa20dc9b5219e26da18bc2a705190b8632984c882c7059c88640c18b760ea203ac5c70755017e2ad913b20de07ca014c041008615ac197856900be00a4039cd1d079a3262014c00b001a00a48b48435086201cc03a8da50ab2351429e81f30e0e1b5429d85370181045e15784b0818307cc38286d10e1a1b8c38386d50682360c1ac84430ec602f420d84b307560ecc6c6407580ea0f3472d4075805245a421a843100e615640f9870d0dc61ba41c080b100de01a400280db00ba026a039c53d0ab214ec7bd8e591b46346c0fb870b0e7e1c34377870503c202f4014831701823a1c02580750d9e01dc0398e9718f231d4014800d043e0ad41108eff02ce0b8406e82e5039a045c08e8667034e1d2c18840c1801607dc38587330e1a1bbc382876303c202f40148317040e09ac1048ed9023a0a6c06e829f038e1afc0b38163061e1d1c3a587a50e82189434586010bfa17fc20d85390b5e12ea03ac317018201d4367516f8a0a054c287516d8a0a143c8b5c15309a1459e25886110955017e8b3805f22d345a469741fd8aee012c0fe5169879a37ca889c3cd19713efe2ba836f009a0cfa20cc5772161017e2ac802900be106464c45998aea0dbc2cc4419817a35148898d611b4a07cc382870d0e0e1d8c37786d501be045408f8d9b055e12bc22184190a6f14dc04ac3811f7d017e05e855900520c5c1e68e5b03c234740f9870d0dde037c04a805d00be25ba8b3cf7b22cb0f346d151638d3e1a5c33e50d18c3a43428b0c035005e32328acc21902b20b32122c0c3048a45640f9515f83e607fc7d4cfa90e0d457625e8feca2b71afc186914f0c4d45663938704a2a7454c1148be6a2af411c36d8742a107071c841510da21a03828aac565007a07ca8a9cbad04cd454608f806aa29f1d343d5514d8d7e452e31387ab0e9a0c428a4c6bf062131de1148262980702d41214ae385ba2b8a5d6cbad177f2f2460183c5045a30425d6cbad0aca30fa5d6cbad177e2f9c63b820d2235451e17a826898df151c29f85ac977f30fc5df8be6937f0a5414c89be977f0324890807b228e2efc025803d03e61c34371803f18ba10cc637818901e204541ba806aa28f00f40f9870d0ea60c4c1ba8bbea28b30ec03d5143809601aa5d6c07b0aee2eb401e81f50e1a1c1c37186d5177e012c1bd8069228310242cb4c3b83f2083a5e9c00f003a02825d6c1f1175a2f4c8a0822d1875450603d857707021c1c36a8fbea27f1c3c0fa513d8e0a1c3438386d10dc61b541a0c381068144ee2ba85e522752bf638686e315f944ee1b38596a1fb01a43ca8596984315d42cb4341809a15d41a04bd98dc243f25d2c03917b22e9203dcc21041601ea61ccac3052e2c421b0c54d043d01ee03d83611872157c2ae8c02987330e42b28c0e86c30d8463b51318b161bf285dc22b04c541c6157863a9feb15142e94c7d86f63fd2627c2f70ba530c6134907104c50d86610807b22760d8460a8c3122621e5a618cc2100f6305489d8c4f186215d42cb8bad005e308403d8c1503e21c3437187050da244ec618857518f9313e610913b189e15d42cb8c150aea00f40f9870d0dc61c143688c7d177d41c618283071f0b032412b4c7d809a01a4622c3fd067d30b607c8f530f531ea40944c278d3a1aa431d4c25809a))) (q (q (ReplayFast.packedGroup 6 0x16a899c00b22654a2e0d5828ca4af0bd4073818ea41f1a84352920e93a7070c1809256935726bc14a89aa913b277c14a89d2901f204414a880e90f322741498878a5130ba41249158a50f0934131528584320232941c08724cd4a062588ed0a4fb1afc1864b3394ae2b9416e8b32a4f7032c0784a4985b629228e8d1d124fa49ec514527f8b9a3de293ec48f08fa2e3293dc475143949e62288390a4ef0d0c25651f98d7a1afc5974f3b93b60a544fb4709a3f21c223d7c02f0f5e07ba67ccf3b07020d9c67c4f3b9a1e0da479d5275961e2d7c14c8a04a4e718043018ad6a4e307540e481cf135d49be8cd90daa4671454919526da4da0ddc1c18cdca4db3b941bc8ce2a4d73bcc770837b19bd49a6244847d1685472e4fe89ff08de281a50fca1f08f612442438b76943f472c50b846d143d499e2e0821ea4b314ec92c52658b9a4142931cb3714b20b74573526194060a645ad525f93ea070c52b525d8d7e1b0c5af525b8ace48b292cc53d0bc1493e35686a10d561a64927525782861cc292ac07f00fa0702929c00b001a02ba928c391072e12741ad50a7893a429a927d003040d1d3e276874ea4733e8491c8026a49b11d45084537849214dc925c1b3051543368668b83090e2d6a924c37b1921491e00e80f0a48b123c2448b1a90bb0a5c42e52438532123c278874ea46b0a6424492348bd7136c0a285eaa4830c7c87788e6a47f036c529485d8d66070c24480db0f512046408829710b948f639591a6a4770ab409d523981ca04d290bc2a3242d48de20e85f8a29f1b3c283478b838e0b7c3c5914f235d1ef62a3854d0bc1145e28b905d0c9a1ef28eac1c323aa0c3291ac0db039a0b7c27c878b23ab1d1c3a586f30df247523d4c0f70c061ea28e9d1d30df948ce3009104a4630924168522f83d207b414451d5a3aa04a23e2c5150f8a191c3dec7770f791cee87482dd02861cea916c57d0b5948ae01787af1855464e2ef9192a453094416851af8d66189a776ceed235e3b9a913c2af21d948962c991b8a44700fc07850718d321a94838522188c6117c0878356a43f0c7c18d845ea43b07b418f85f70aad486e2d58640809301240345219849a0a2a8dcc295237118b630580ff0d421a943b6858b0c59485e12690549d07120c0e780db1d064082316c44b213e104c12085f88c5318b43448628a42b0b6c324866ea42702bc0e052118392246a907c4d10366119a37dc6fb02e1483605e910ca417036c0ba520985424812903c50120851ea63d48626a40b09247de520382220a3a900c0ff0895307e60f8068a3ff095c13251fd8d6e13ac29151fba3f62d7c2438b86a3f712442448b48a3f30a641498adca3ef0a8413451f5849214da8f9c1b3051d47c607b91a68da7190c36951ef899e13240ab8ffca06f03dc0944f8ba06e0e426c5cd8b1f1547b60878206a37701348dd8c20a3d73e040895041805e41028f4c3430bc13e4e7c98d5f1aa60ee46ab51e782ba055421551e5805e30ac1b7804d0f5d478e088828ca3c3125c32051df805e00d464b51dd835611928edc1ab0a6547667ab8da107763ca28ebc1c705be1e2a0bbc7770e8905d60ba819b02ed47560cf8170a3a7162c8d351d1973628bc23b8b90a39f2c3c5678293140947365c38b1d052a2b528e5c479090a28428e4ce331a860eec72251b3a36638cc1e38d42a38f471c1bf83711959471e65a83751c5d47068e08a2f170e120c5cd51c593f22cc42418b1e85ab057416a4fb18c063ec483e47118e22165a4cec98307e226728e1cb1707f62cba8e0d1c11452120450a51c1891e12245c04f8b9a1e3e2c67651bf80ae11641ac50cba19a432a8dec60301ee1ed27e7c02d19593f167e2844c8e9f40ac7e7874ea3771e5403451b98c0618aa8dbcd650772358a8dad1b51c560f0469b51b587a60ee469d51b3878a0f3469b51af877635a2395c72b235d46c67968f5b0776369236fc6df00d146be3d186268d0b07a43424067805e019a843c6b9210d09162f68244985b11f461647318a2a1cc28d5c6152355468601a805e82c700d40b145af8d6616ba870c1c921c141f60e5907c833b11d40ce50278afa46827cdd0271f3544ee2ad913a978b0c0c5e250cd891e433282ec14b20b91f1627087c48f4314443d0519b821a466a18bc105062d458601e9160a207185488150e985ba43a2860c1d92181411e0e39046a1130764844506383b6418a3a7c6c50e9d3e7e28d8f9ea35b12f41d551ab8aaa154c7d280270696119284ac4d5212942a630e90a8a35315f42bf86ae8b5f12042d751a78c0609e28d2c15309993ce60ec852c9a1334241c0836719ed342679c83691a11468e8d1837506d23c1a8d1ccf906be33b28d0c5b70ace155a8cfc053038146761ff8403080226728cdc201051933ee8cb919b19f60d9c678519ba336465e1ba9196a33733ec673519986d238e28cbc38106d23c2267dc37306be33ea878c25b04b2064a033d0f100cd206e0e681289033206440d855691db071c0e881cd11f1236646c847711d93e6e7cd8a2b1f3611c45c751958b8e022c28083aaa32717742ab51918112130c1d550c58d8e18e2843c4e30c8e42bc86287b90336421a833c1c720cd463e14a82931455463674b83cd18d9462e7f18c54a3132d0c23b8b46a21b00e488651858ed21e8a8becb6522fa) (ReplayFast.packedGroup 6 0x159460b4493a6462ffc3b185691782445c5f4932b18be449c2498c668ec71d8c198856b18fe0f348308be88ec72f0463c932317fe4cb462f849318ce1d8c628477381624c7a3b1d31d182d124e28a8511023e10c424993250ec61dca996d32d0a7a15ac63f83cd07920ecc5f48c712252316a996d32b1efe2fa2995c3cd076a0f2c63f8c5b18e216ec8d6800d0ead4ca603e808107d14c9e9938c4106ea2f02993c35d17820e048918c78a64b144c28a80bd082d314628a8385178244446285323a6464c9462d5323a64631041d99326a64b4ca49928be8a6534c8c62083cd264d4c969918c4101024c940c48c7107924c9e8bc8c7ea64b4c8c620804301414c8e1e38be9078a08b463f42438bda090a990c6230706167298fc02b00d14c763ae870f1855474e24f806e816f02e405b80bb23a54c6e0f383e8a6330c1c30986ae9f6312447d84075811601d298bc1db0a594c56308863a9f073e0c10353138c3211922f7c5f30bde1aba988c6150d5e17cc233530f9b1a367c1db8d7aa61b3f5432e85c705a54c2e32384df0cd51f0e05487c2a613076c3648fbd09323ee429784fd24bd4c1e2b385ac9f87036c23881291f86112a982c60f0c1a155a83ec1d10526423483e53038cfa4a8e2e792a2a603184c15590eca5ff0aac82552fd86861eb40dc83eaa5f718048a646f5892a0d0c1ca412b839604aa2d2c6f5256d167e2cf85a51fb5108e00f83aa80df1844232406d88461342000c06f000201b297cc2eb212d1ca62b48728875b16ec1d645898b121aba97bd1a90b594a7e94f8ec6a5eb128c29652f383a20c3a7dac1050269037601c81f31f6a0372977d2ef07c93d9e7b38f2aa5e311b446552ef86b2014c1f4515f8526457a976c04306650e962e183a4a5bf0a9c82a52a985ee1a0a90cc1db094a485e3658532a1b307840258009801207ba7a6c31b1e993b1604581e721b2009a599c2db151129365268b329d6f3adc75f835f1d89067626a819ca40f086496f45878b82161a2b0c5cb0ac147e60e592a8a3e31aec8fc51e38c2e48628d8c29723e1440e30b9216a173194c9034b538c3a478a5a7c10b22050bce17990b896872d0c5a78b5b08d62d4a869c67b04d13e6e1e683b31aad3d362c2855694f746c41e283cd076635ba50bca17078a0f346a94a179d820f1c6af48d987663ae2468cf1d1b2a0eec7a648259f3629ec50b8b82903b207446c8824903b434c40e847d11a1434e2478475103129ee8698a7a969f2d0c2408b4e96872d1c5a5847516854bae46b88e3082a2322974c5bf07494b9e04382c901a2057a2bec57d0bc142a61a190a8a5cb407c21e842f1bc94b8e27284f116f54b861d78d3a9ecf3d9c21b8df0a5bf056495252c3a58636d296ec48508f22dd2575caeb07e62bc296dc2d913cd4b6644882d91085161e2c385e0a3ab036c8ea526d879a0ecc6c3526ba4da49aa96bc43108763d9296ac2b704894b4e81980c0a5a310cc68546df80961b7a370c6e103dd1d568aa8565007a1d52967c42f1c914b362bb8094a59709a495c8262a593157c7bd52c79d8610dc76752c5994a33d421b8d0aa58710dc72452c188f2121445f4b4f88de2d3a8ffcb4f08e2280a747c2d923fd33267478cc506e63322747c3811d1d3b967728ce306e63372772c38106ea3b9295ec04b25794afe2b1855b1c994af62b187a69c2336bc08e8e10a5773e8409e52a19e5a3dcc2178f68a4e301340258d48a4d301340258e78a4bf17dc9504c9f8072327a865c56303e515862b0813e95b7287c56d49b7936e432a1ffc3ff080a10045864fdd893a3f72922cb5f052a2b3a8ffc1432105472e6af83b51d953ade1b983671d6d471614b87a8935726ac8ff518f839a0a6495b4811a38a491440850cba4e2497a213c0cf084d26ae14c89aa95b7472c9348b4b08e22d4a4ecd18f15b60a644ec4879901e21e2515d0cb219a280c509848514554ade361831090234adc4fa480f901e0a6440852b9819203c2747c3751d1d4ade24089ee87ff2c3c1ff8b2e8bd31b0c2f44a1796ee11dc50b524d8aee2f323cfc6c30bd21e7c7be4a7ba49a284a513c2a1245e289a511c2a1245e04448f192191445290e521909f14f53bae77583c307623b7a775ceeb075e3b8a95ac31b06320e4a580c31b06320e3a4dbd271039a071c4db4a4d96020b6c16f8a4c96032c0416c8a848df719240a186fb0ce147fe5218293137547a612b8266960f2a1c16c8b0295b7463c56d4ac193d20a4c560487990f2209a528cb0705b60b7c5284b0795160b6458350a5a3fe09a256fca3305262b7a78ac58523d11e4e956896a8d571ab435585c1043e4a0c04181c0877b120427590a481a70ef4069879307aa0f4478a52b3809e07fa7e3c4f91f8d4ab6956891b05ba2532759c5cd21fd3aa67538eb307723aa2958c7230e5d4abe27d84e509ee2dfa956c2db05be24625b4c3f516d14aae24c8138a55307340e1891aa54f16dc2e952a585d20b4a11fc211047d4a8e2e88556a5430354215529f99b60d8c761529d81d62bea94dc0d904c947fe17491fea5330bd494bc0eb04d1492e35086a505d24776124924b05a12ece8ee85329297252c5d98299052e25024a5c96912220a4c4a55295869e016a949c1d90a654a462e68912a19b045486590cd092212245a3528f8022007c050528d868e)) (q (ReplayFast.packedGroup 6 0x11c440f53cd88121ffa799c4090fe9111618d831d063e3d242228f32a79711bc46153c991a6120445f53c78d9214ca8edc82708e2232a897d12f25e5349e6938469274a0c6c18f8461243e452c41381ab0d2e476c29988eea3b7120c9c84d2788d2452c693848f0902205a693cd2708d2452c40f84891185349e23488bba43e1a5c18d831f23b61182422c31b08d20c7c23081b9063a487c35283ed03661a7c268914b274a009400984890906239445d88ef136a03c4422880701b602641cd8d26a78b221c63388cea753191c35c866ea2970c6c18f93a88e6f1cdc8744f318c260a22790c15105993c3e16d87e89e0f0c6418e8d8781c23c3c1da8d7291a33c846c38f0f078235ca1dbc8d1076e3c3c1df8d728bd71adc2f54e2f8042004c0504d87877238ba1dbc3b707a2361a717c3d31b0d1d9618c831b23462c0418d831d1c5e452c3b28f07075e3cc2783c565009a3c1c3d3535f84920a24143869f26bd452e18e83af1a013c1e20488a89d77081c1074e2f86322c047178ebb05420abc156886111561fa440986030d7e07348a54e2f8fd20c647178291063233b418d8f07009a2c0401787af03de22a438686e3184a0a4c14c88611156184c20890ed114d4f0e365905aa7831a7c34a863c8ecb0c6418e8e2f1c7e0eec1dc87651a794ace2bd92b2a77f0c6418f8f23277b37ac21b8f5ea77721ec86888dca76b42641f64c7f863a0c7c63f52e588d24b9244dc10727691fa644d84090fd14ee627e82e0a2cf12ac8b38466a76f16ac95a53b586360c7c24c8460a7670c7418f887f18ce228a9d8c87121a2234a3fcc7e121a21fe29d7c82d21a220e2170c31d063e0b829d6c40707ea22da9d5d3ab09f213cc46153ab906e13ac41f53a9820e11820b9c09902e54e9e24d93a58c22487a9d1c24904c54e8627f9396a73f0c6c18f8107093a11829cec611092e487a9cdc2dd21fd4dde18f847f090e1214236881f11de4ddc469539983b614c29cbc15321454e5627a84dd11cd4e4e3fa840911914e4624784772722232c30888bea72311a423b921f117d4e3e0eb80eb032531b61248c6c9f971cdc7e5536d829a039c0c947a989121ea28c2c6010532437c8c28626a393075c86151b5a36a47221dec2db0779131635784c526d94a1633c86770d5d498e0ac92849c570b6c87f403789ae13c42748a6e806b00d469d80371c5500d601a803d1add16de2db85b90d5d484e1e183cb1ae52cce92a9212960b0bd40cb4a4fa4c62ccc52782df16092cce16c8b32a71b062479c538b81ce0bd41334b07960e2cd29c4cb87142a11f45ba53878d964a4a762c1e705d23b129c2c083010a17221d0c0ab07414e0e77b8dd7087a3ba2085c10b08c54e0636a9172a6ff0f346a3534fa69e36849a783c51aed4df63088462a6f7076c299442186360d2408584630842155a9bcc3c71ab903861d780e082cb02745f440e1878e361a05cc165017203821d0c3a107d100a6199802906614dde0838611093e118a901c61d24054dd625e925ea6e70494612512d809644b29b8c58d04123ef4103536f8b8613041d5536d8bde10aa9b5c4c107494da625e842aa6cf076c08282a702794bfe30992fea26303dc89891b09f6f0b647db417382860b740b950778a3a41da9b2d07304ad4d8e29f85d2a6c31c2451750cfa19e282e51483f31415433e1f890cea6bf06cc168535d8d7205142739082a45319649144eb38d6a3aca9a8d3511b4a0f146bd535ba4be43429accfbd095d42360e6908ca6af0c649a58a7a9af30f2c1e48d788487030c12153558abe07c29a9c3b5078e38aa9a8c3c7079a3cb29a7c3c7079a3ca29a6c5bb075549b62d085a70aad47ae34f82d09d7347ac0e04d579d72354c1d78d569d730f1c1da8eb8986f0f1461b4f4fa4be098a2aec55d1cb11b9e01a81f30dce026a5bcd26d1b320ed47a74a2196f211bc2448a2096f32de423e8a18a697153c2a085d2a31b151429e85ac98db184c1454c5784960a1a61bc3c70786367260dc1cd03a224325efcbdf183631b45fb83b318ad306e60d8c3721222f7a60dcbdf0a36147c7f18c1a97bf2f7c8c683b518ad4d262b5911ca0df157c615906f0b314d1e0a981d909fe064a9a2c4df0f391dde032812689731a243438415089612e43b5c7770ed50d4e2c08352a68713fc79c53418d9213f4295531d82b64c7284ed09d0cdd4cfe1ce9246a67b12c42568343267503a633780e924f9491e1f2924707d14cee84c83eaa673088c36753378f6e4cd63d291aea6670a543c5532f82ba319c214932ea6630574997c65f05a11eee3dd932d8e9a0c3a995c61109361eb2993cb5f081225e2992c17b01e14c8e29f833092fb10244be52fd8d321a5c97e531f8d320f9298ec157004d491e0da83df09a13ec614b8fb0a45b420418644238846155a894c0992105449e1f283e70d4a42660dc8466a0af06d42684c7f8ca6134263ccb59081225d2638c3e507ce1a8484c4c6782ba415a62fc6570cb6155a62dc4010806263a5c6c4091719314691685ad0b020faa620c0890755305e5c0840913192ffe008802301e12fa60069246978302c43d347638b7216ec264475181021b6602080a08927005c0784417a64e4c8c5ff85130a2a124c620803b078e0f0c1e283af17d231c463f8c5b0b7644a462f80bd086e105c36c87510626) (ReplayFast.packedGroup 6 0x1ec43354817839647123e2c815100e067441f88370f431fa41dec64903aa0ef2326c7b1242a1fa20cec30d06360c7c0ce90d111ba145440a88470c9a201c3e288cd05fe0c7441487a111ce1e743a088f70d76205c3c688ef11791e8618688150f42211a414c4d3272e4e5240bc2ff0d76403a0cec30d102a211c0ce87a1a74223c43d083f111791e861868815108e0c7418f916b0d420c6c1f2419d861a21ec40a8847119a201c0ce88f111ce31fc289864d0f8a0bfc42c8f330e021bc4289864d0f8a0bfc222878d0e5a378c46e87651136125441488ad102e0a5c095880a833b0c344738513102a211c32688070f8a233417f86bd09aa067446e87a11f621e0a3d0c7a1039e22fc414939f1159193618e831f0c8a19348b588e69f631c0442c8f338bb223da63fc6bb11ed2c060d488e58d2a14c241dc73521d20904132481989f613dc4664815902a0c349ab481582c238ba369c6d300d50c361868c7f036a4ee418d831d07ce4eb43ff83f10fe11fd617b82688a2f1aec2c98fb0861b20ec58086c906360c7482285170a6206b40ed83e7061a20d41fa87d8861b0c343fa83f5115d0c363f482d909ca201c22285530a82153c2a4830d1e66206447288149e671afc14c91d48a2f145c58090451086145c269883b1e66201a80bc6bf0f3a4cb43bf430d8fd20b640e388070d7e052c18d831f21a2226c43c830d0e961be43a0817120ba036c40a4f338fd20b6435f814b0fd244a440145179e66201c35d84d31602411441d864d0a260bfc18d831d063e405c23b85d70f1a145c3a088350f3a449c41c45d786360c742ea85d707ca20d280bc7e909a62c0482280210632004c18e81c705b2028453d867b202e1d2c7be501785b20c6418f86f9202e40c2807c5d70a2d20ee58088071182238c35d9045107613dc0a187e90ff60b648944de3882a4802693c5d90fb92c06403831b063a0c7c6938b011bc6232447588e3033a449c46b4de3880a4f326ecc40511bd349e1f983f111d5111e18d831f0c02180c2234b01916e101445c48f38636377a403c8f30812201a472c31d063e440246dc86100ca1f82467c31b063a0c7c34f86a12769232e3f684111151212e17f830310951f1618d831f0c021f1245fc40b11ed22ee174824904c122c6156929890cb0c6c18f86010c064ec242ac5150a26233a422c2dd205d209e18d831f10ca434445847f986360c7c3fc481786360c7c07c80f727751f1630193ba88ef0c6c18f86010c064eba223c8cf21a221b2222c469117611a42228477108a4f0c41387c511e2111c47547c5904e11a42228477108a4f0c4618817107e4f4c18f82e111be10542708f64888f11a42228477108a4f0c4138b011186205c18e831f27561ad4158844711be4f042644447904e11a42228477108a4f0c42a8817107e4f4c18d831f082a1f142238f3691571b2c297484588ee11142349317104e4f2c9e94827a7a611ac23a88cb27a611cc23584691089205e2348817088a43ac4138469088a43ac455846908d611b49db88a6915711a422290eb118611cc422d3b7113d205e23b844508d2205c9f180eb108a4c5c461484586320c7c972481791b611dc222846906320c7c9f088bf2582234c450900f2542237223bc44508d2154c2a0854f0a9211dc8ed881911a6205c8759376902f476c41c854f0a9215042a98819088a009418c8013063e22fc07880db1bc6376c2168dd8888b349c40b884527ba11149eb8817888a349c4228469102e4edc9e5481788d24edc69393e3108911166938845243e22ac472921f1a4e211440b846900420c64009831b063a0c7c0508189136a4f649a592e5119223342e6844507364c7c45748e5a43e349c42288170042004c05093a111ca11bc46048aba5e222ac237889ea5e311e4978521f9a4e4f7c422514b85be4d7245dc31b063e11840d5921f0d2e0c64299838f27aa11a48a593a51176204a9bbc8db091222fa422c845102e11a4010801327a226d40504ecf9d8610bc767484588d24f2446d8827a76e4dda40bc84508d24f6c9f193e12296205c2418826902f4e4440b53e388d611d446553e1917e120446d53db908a148423493a527b64f749bbc8bf26ee228223bc5210aa615042a7854908ee22fc241881891df17541f24845908a23ba9efd21923b523be23488c327be234c9d2914b11de122440f53df918611bc477937727b6229a784c37d1e114f2e9e588eea7af4f5c4534855860621529eec47308d6227a9ebd37711852c062ec8854908b11a45808844a78f076c9e34845908a476c9eb846d08f2486446553d7913e11bc90c88aaa6af0c749ab51dba3b64f5c409846d102d4f5e238847b113d476e9eb91db27b711a49db53d9a3b64f5e237847d102d22ee453848f115521169e988bb27ae11a418d831f08c206cc18e921f0d3e13448a593a5108922ee23488bb27a521162828845103e209e2408826a7af11a48a5881727ae123c46153d788d24e9446553d588d24e949ea848d092223ba9eac46922964e9440f848b104d4f4e45f84690aa615042a7854927aa2064244848727a54f569ea88d3117e11a458088a1090a486446d531fa63e1f1a9eac8bf08d2120423f93d391b64edc45053d1917e23742348319063e4a8646b934b0b9a4a829e7ceef085e3ba223bd3cf118611dc40b53cf88d6)))) (q (q (q (ReplayFast.packedGroup 6 0xc6c74940a78fd20a4c3f08861081e21d200dc7e90526029c11f87e11092006c43884b7063e0c74633886d056a00d422285ab10ce425426a87870f061db438f8775256a126c43580f9082a112c224868b0d1e12d436e823b25661c5438e85b4803700d422282eb0fd20a4c11f8035273a21ac191831f063a319c436801b0a92081c18c831b10c2219c20a8cbf19ee33ac027857b064e0c948af8cb2864700d422288db05d712843b2423f87ee00d418e8291063631b40dc823f24960fb43f8423f87ee0a4401a86130a6e31b43f480a7047e0c6c18f90d10bd60bac148864d0fb10bae079831f063a319c42a81cd05fa0bac0a286fd0eda0c8c22288dd119a22b420a833d08910c8e0e680f304710bae012811500260584078831f063a319c15a832311824ecc06d833d11e508fe18f831d18ce1fec01a82491e6207e463681b301e6184c29b82fd056a111440587dd0ffe13642ed832920561f643c182eb0e3e08fc16643f78aa60c7c18d90d1006a184c05387e90522175c1fd88d30bd60fdc45045d7839a175c1fd80350c2614dc63680f3063e0c74633831b21a2215446f88f1047220fc326c2eb2745175e01a8613063e0c74633831b0bae214c42884150bd62134032833d19ed17ae36584a12435175e01a82491e6207e463680f3039a11143e187210de61d9445d84a101b2049c03283fd1151154e05387e9052200d418d831d18da06e42eb8035049231b407986130a6e0c7c18e8c670636434442a81cd116622f411c883505d6098a11cc2fd028a455a053c7e9039a0a4c14880350aa6184c05385370471029e051831b063a029405385d7109d08e6405855301460a4418d831d0fba200c69382390baf492c1f642398d7200d40d0831f063a319c05488b3104e31b412481b31e6222bc0fc84df082a1efc3bd877f0e461d3411c830f04220b5c1664553909202943f04329888a202c2f583288a83184c14644b7881a232a23bc6b70a45111e35e860301ee48f21f8c7d50822208a194c31d063e1fec63387e486470c7418f93c4861b11143b242e18896067c3df424586be0dd467f419d878e363201ac19d063a0c7c01a889118ce091447582e125d60c6c18e831f224e0fc445c42e1863e0c6478d831d063e0ebc7a54245848a0c7c18e819d006a2244633831905c24bac822934b1ed20f1478d42e1806a0c3417088b8861b00d418f831d033a224463388e3088a0e6c18692eb06463d42186c245272600d418f831d033a224463388e309ba0c647a38f0d0a064d2c1e28f5a848b4e4c01a831f063a06744488c6711c6137440384450636210c0a2824511d60c3445c839b0eca0c8c97588d7096e3cbc19e877911521db425190df10450c8e24a83ef11510c3601a831f063a06744488c671086008418c8013063a0c7c050880301320b849758d71075e3612170c31b063a0c7c8934245806a101c4014035806a09140ce8319063a29ec112822b07e6102418d831d05c23fe40da83e70fe10b8620487e4806b067401a82450042004c05082230a0641ec44684110fc9091618c831d269609142e68f5b075e3cb2122c035033a0c6c18e831f112a319c2869357031a0fcc45e83e50d42088c84b4035a7260c6418e80352696034c122927f044608a418d831f27260914186819d112a490420a88dd21a20c741708151212e0b3434f88cf08ce22f49c781ab073621e48788ec885c30c7418c8e2f01a5091640c84f51052211a01ad393006a0c8c115822d05c21374194824485c31954170867f0d923762194c035064608ac1128ff9035206d40d99393082a0ca4364853086530c6c18e831f080a234c23386a507da0fcc45b4323806a0c6418e80d30042004c111907b014100d6170819d06320c74444803501a608a4341430d86320c7418f8f471e320ee47b14035a72613740ce8553004a0c6c18f822d048a105401a888721a2095a122c319063a0c7c7a38f190776363a01ad39309ba067418c831d082a221c1868ea51e22390401a832904890c3618d831d063e0e6c893888285ff1a7c33f419d833a0bfc191819d05fe205422388070d660c3441b85410a9e11dc17a85d306323c3c7734477906e4e8446084e30c920ebc82787750f6238ac3f44447833a201c35982ff118613bc19188c3088a1fa4715878520550c8e2e688c885ff201c0ce84f505fe0c8c3f483bd10ca1acc22283bd242a21c43db829526690c8e4038815033a0bfc19193a108ee13d4359864906320c6c18e831f0c02180c223886b029619ac3c79127104d11de3f484f50d66111490a87b70f4a46bc14a880f10da226c42c886a864713d4359844508ee20b43f48295266e485217fc19d09ea205422280250632004c18f887b05fe4e5c80e8f271eda428c0788323036604c43e2903b10650bfe3d0887b06360c7c868819d09ea201c3598649102a0bfc45f93a11072145432687010bae210a45fc31b063e43440ce84f5100e1acc18684450a1e22fc25681050fd20ef490a88d30f6e1e947a98291253922fe2228f0703124efa3d0c87b033a201c40a847727421e84432466b875e3fbc3ba87b1078a19aa43dc19d09ea0c6418e887b1eaa3c9c1dd83b9261e08b47bc487b863e067418683190a1a4d5c0c681891e1e4062326c6b30c99216627a864906320c7418f8415268a3c6c7a587750772) (ReplayFast.packedGroup 6 0x1ff44748fe71fbe3eda13bc24704ee0ca63f38411113109de13b827b8fae1044420427787ee0b640a187c90e861c7c39a82c30d1a08ec139c0a5080a2002123c1ed03d602fc808888b0fc61044447414784c2409407840bf817e23d42048808817f154c2a780bf03a2073415687d2817f07b40f580bf0c8a1924167888f08121f8a05fc553055a153c35c855305220c443a1820d07ee02fc0a3824704ee17641fb80a505220c443a5830304e6105c20783fd0552069c406885f10c603cc07c932b10d109de150887284e70fdc05287430e960c0c0f681e9082e103c1fe84110e02069c2fd80f3051e21dc42f886310de180437a8868848f0fdc0f681e910021f7c2ec920309b214543fb87e3246620120a3c54f0d72154c1488311017e1d1c3d2874b041a0fdc0a381a310021f4c07b8bc50fde0abc4028329067a1fac23e848f0fee1bd43fe41a386221d0c1fb8303082e09dc3804149882e069a0a3c3f706061a442ec88011042029407b81a6817f1d1c2c5854f0aa60a441fb81ed03d6067c0a082cd017e1a3c2ec888f0fa20b6c0a38149054221cc13d82331bfe152466140bf83da07ac0a082cd034606843a1871f0a9e1ae42a9820d07ee0c0c11e823b0e0215e4139857b0c1618043028247017e175c15e8ccb21623ea42d245d790b6145444940bf83da32ac70290b10e2602fa123c2db0542216a05fc2bd017e091a2d2c02f03dd15ee3a1871f03420fdc11d81ed03d6050416687f7110a169446a42738e861c7c0d083f7047601e411e81ed03d6050416682730f961f8c16d8147057a38142a48cca84e707b40f492030e861c7c0d083f7047a0c0c35c81a30e0215e40f58141059a15ec439888f1042180c13982db1c0a332c74e802f00ca2f322bdc7430e3e06841fb823b03da07ac0a082cd081e0ff4208857b0b4a21f437a88808b4b0b6c15e8ccb1d3a02c42f28d51045a3a7a2bdc1ed03d2480c0f58141059a229445a888b10de0d0c16d82bd0c063a6c7028ccb20de3a722a9c1ed04c509de3a1871f0e960c0c05281d10dba09dc0d345518d724bcc82387d68a9f1f9c160c4091131078e16081e30585152e36585308a9300bc86c451583da07a41548f308847004c2aa85430aa2152c21144d983da07a40f582cf059a1a7c8f941e3842a078a26ad28f045d12de0f681e9240615542a185510a964094798881c896b041c8e94491857a09c615f827104e61ed2226c48123f9112e41e82d9111511263f387e305b21f5a222c2db25e510b63b5879c87ef215c20487da87e346c439c90e8871b07b40f582ed20210d7e33a86870ce50cf607b86f30b1604a609491b101b24372194c49124490c9e0c483258102414a191d01f25ca4ef218fc6b920ca0c2a18cd1a306e20c6218ed05321e90c6e66985ed1a150c661bf836519cd0c3621c842d1e350c2627084f909da2e5a175c1c9038e07144b242ab838e07143f3423f89a2132c329850e814f23b41844035881200961f989048043159c2e94013804a029c3f48025088a1d940108013006a0c6418f939d094a0abc15588131142227c0e680f9258e08fa155c01306320c6c94f423f8b4a206a053c0a70042102c11f40a79196229a031c6c320f90086031802110060194053406380420c3401a88231006129420688ea804322a42228765006a12844758035094e018c0108013088a0c7443a88d71192208c07f87e90d8a31d474184eb09aa210c47b90b911c5029e2228765002600d418c831b19f618dc1554021806a0aa4401831b006a0c6405388eb081a008445440a7814e208c186831b002600d418c84a111520194155ccd706be3362053c0a70fd104662529300814f041401a82ab002611143b284a511d6232494e80a70e9e210a053c105006a0aac636929d25b1004e01a8445014e1d9400984a5023223ac20688028233029c2058118847f103c3ff41278c16378a08cc4450eca00d400984a50ffe103c05340138026208c053840f0fa9029e00980a710261fb401a830d094a0462053c035014e129c9db40a78026029c40f801307e1029e01a85ab06320c6c250838c80c74e9c01a40138026009618d8319006a00862d5839080371b1c31d4013888a04543b2801b06360c7c42580a721a2004c010887f0fda213445080250396029428a80f90db61bc40318126823312dc453406381b20c6418f92c5113d008600980a704d60c64010820b19ea0c6c67f8cbb19824acc7d4915480430c6c18c8cfa8027004c3ee80651099004e009802106320c6c105919680c31a8433f4021802607e408c812306360c7c05390d10036212c43f87ed1142145401088a8804b052c0a188a310664e842554021814a176411e8725034e10440a58143114e228c9d088328027046409180a706360c7c868826b0042006c2a7821f1096111408a806300ca0174030887f109a22840528515004a22a42ec8411114e004c11f8323064a1fa2012c0a51152176420888a700264acc2bd87170eb63112009c89f004a0c64009831f047a39fc39280f1034e4e840a588a280c7006c0538119024609ac010854f043e212c18c87e50ff21fb43ee80630fd2200c175832706c639d2193c31b1cf50bae28a844505d608c41b48323064b42c4304844d0ee21d3437f82b91ef90c8e18d8fa70e0a07bc71e42eb863208fc1b18e90847f)) (q (ReplayFast.packedGroup 6 0x2e8a3a7c69117460d4c6178ba7145a04c43ad46eb87760f4c5da8e9717791a8e1ae862117991a465fb83d517be1a8c3a78bb51866302c1ba85650dd631ec8bb869118561dac3d3474f87aa2f7c35186eb18f61d3c1d78c048e9f0ebc2af9177175e1d3c1c08c2b0ed71c1c36a91408eb718dc802474f975e301434883810f4d1bae1068c2e86a71d3c3758353186a0f545ef875b0d462f723adc51b0a3e0f341da8c631d0e31521a9c353176e30341908565071e0cec60e8c8101621d6c5ee47658e0e1b54610475b8a36147c1d7918a8dd7146428f8b3c86a731841ae83530dd631223a7cc2f055e146428e82ad10491ce66118c430aca2ff2398c02f17991c768ff846b88d6120c4ff47178d36146428e86a70e2618f238ac5a306511c4e2d584aa8dff146428e8637071612a21aac51d0a3e460c1c2853b06a91bf62d588248df710bc37ac3790ea91bc6017914286c72f0c621836318a51bae1b28369176d0d4e28e851f06a51b4e28e851f07120d4a335c66b14d11b165388a730822248223cc47916e51b06105828c8d1f0ff45b143d587aa0ec434746b78dc616221eace9707a91a3e34783c318651a3e34783cb21222f6a348c04b009a308a347c3c9076231621eac51b0a3e3f8c8b8868f187a0f545ea468f879e0f445f246858902408233ac3330662002c29d83568ce71a9434c863c8cd7292452946678cce26b416d89ae8c9b19344e2848f155919362408483139d192e12b82590d9d154600f85510c960bdc404464b8aa2007c17b840911e9154600f82d70c96200435a87e705ea0ba43eb85510fc61d143cc85cd09f64e6a325c01f08120bd417488411132223c04c84fb0d723a3a322c6110c7905ce0e284fb02e5183604c914a8c13015c8cf460782ba197c17492308c0b057432f90ef08520b422f6c1d7201a063a2edc0ad004d175e17685a522c5167604f809d0741166e329867c83c31a9434c863a8013078400445358b3a14d42cd4589805a45422c2c5850b1110b624484152309049e21681268027004c76245a580264a8a2cfc01324d915ee00993028af3004c62f455d80264c722abc01320fd154e009859e8a9f004c98245498026416229cc013257514460098a2689b3004c51144d5802649ba25bc013247112ce00991928923004c813444b8026436a071c01301c511260098684888b004c7ed442380263e8a1fbc0131f410e860098fa4804f004c01343298026155a160c1db25e90afe2c990f8857b0f041e98e6c8573466465b42ab83da07a4151902484f7074418842778d72111213ac6b91c5509ce02c937084e3128c9b3426f8aca1572123c1d5183504260848c5680db055c03642358bba0e82118c3012379085616e86fa8427070c7e341e38d7248520efc3010e61072627b92e2829b053492b41a3815a4a3205fc60d244d019e35f91b880473ff47cf401f803e200401184050ff9007e00f80bf0812411420388e88047007c82280be803f07b488a801f0fae0fdc05281a300ce07b40f580bf2022007c4178303004620c4420882b03a217643618f7d0e86105c38f8fe709221b720d1c067003e1f340f681eb017e404441783f70606077c0f48c291d16381472f8e9d042a157c119857703e21c140118539106221043eb882b0c96181c0e886c30f81019e0f681eb017e404400f882f0fae20c4420802310561b0c1fb85d903a207a4107829121660aec15c81a2803f0fdc03388010bb2007c0f681eb017e40443f1814308921f9c15586c31f6e1d2c3a186f9039203640b783cb02e107260f681eb017e40443f181430f96098415681c90fa6036c3f941c98e6a0fdc18181ed03d207ac6de8bef1b7e36dc6d58dd3193a0afc2af804b03c61c0200fc1c907ee019c40085d90b2207b400f81eb0fce0aac3cf820d0b960984829822e8393019c0f681eb017e404422440b389a643ea033c0bf00ce1b24059840911c2069e32984fd0cfd02ce25b84b30166004419c8423251e02646b183af1ac9051e3649068816702cc16c82c0804707b401181e900220a840a340b383da07ac05f90110812223a033c067034e225a033c1a71132019c0f681eb017e404405941a780ce07b40f580bf2022112c0d380b31081069e0f681eb017e404403382d90896223c059c4110891019e13b80b300ce21cc20887de80cf02cc03381ed03d602fc808888f03da07ac05f901108221f8a033c0b30392144412383f7060607b40f480671cbe0af410985d9046a22643e4874b034e03dc1368e65055a2082109c1ed03d2019c72f8247057e0af41fb80b3039214441818231047a084c3928723034e09d43494231816609cc1fb41fb8f923f7c11e4067848e0fdc05981c9046209c4194827b0f921d2c0f68e0507ee07ec0e485110606069c07b826f1d32083474e8ccb0abe101c03344b783d61352138c3f7046208cc2888303057a084c13841c983aa072441842138d8a1b0444c40b384ee21bc12383f703da07ac05f90111116084c41e84b702861f3c1fb830303be225c3fe82eb11d23edc052874b082e103c37c86eb034e05bc05980f701fa03ec01686d2896f02643fe427784ee1ff413b840911d109ee203827b02861f5a13dc1ed03d602fc80887e284ef09dc194851503da07a49019013080a12dc15391d084ef13c413d4247848e09dc44b883d07ee) (ReplayFast.packedGroup 6 0x21a621c8868905b3c8c4168ddc91c723a4471447fa23e086c90e446b88fe11aa475c28b245e108a430c3cb0786358a1d8c3b110c1213621a884d1e3523a61e183c91d8103a635980e891bb40042684549a45e1522443c88711ba0f2c6a948e785320a544ee482193b220823f1c01f0fc60b4a471ced5078a3af2470c0d10381237e12882ce88f311e45c148dd910e3af246dc4f709f62e1246bc24f059923565328b5b161a2bbc469c6bf0379233e8408174919b2e1457b82db1635232e90988c99b2a0f1c78e48c3a2a621c2460d267002a493a3f1c21b0fc60b4245fc1e72452401a45ec3a108c522e616c8af4916f22dc64783b9192d22de1e983bb1a05122e043821e836311fc24581b0914b0e84228805a90c322947f98860909321241ea408981120e9a45ac0e701de009a1b3c36719fd22ce38f87c28d1303e40e78e8301b61a247e248af99be0e0477948ad8f5e389a185c6bf061522a607680e5004d146e03d851a914f161442b48a59fe635d2451c55d099522860d9808d0845227e2ab86fe9137099c2148322913318d40e048979a6a0f2c710489589821982444d353111234da449c267218e095a448c4f314c10ec61e583b1078635ba28cc51901e1223e12492de911b1afc74743659b160dc41b28f08911718642c748478c32211a444d35325c1221e1e183c71ab51c462bb8711083122161c08cae91070d9c1b48cb6910322047a0838119f922061b383691a31123e247902290ff01340258e6890fb350c1da8e4490f73e6c8e54879a36e0f047c8459b8a0e166c287428f82221874124828e90ef15fc30f48758cce26f2439c05b0aad21b64368a0713ae0a544f648718c6e099a437c5f504c521b661c829305322b42435ca0913da26c48a58a00907b185c82a4835855a09922b2c83d106910868d58421169d15862b285611cb521a64168dee90cf03b425b48658c3a1352431c6590cba167a42dc69f10b5153e2a7863890c30ebc6c4485f8b0618ec309820690b7172430b42d58cbe0b5231ac0150c6921662f78ffc90af062c1ac48558c064cca429c61707a92146152863a909f184c152801a909b10fc3b6484b92be241c1498944909341dc30c83288fff1ffc59c48478692163a421c95f13220a544a24821958e2084598484195862c4486b89ec8ffb073c48041218ffa328c0908d10907f43547b9483d9ab2320c0908c90907315e491b483789561b1c98a4437886e364a067c0cf1ff920d66ac8c88830b0614419c52703b920c658e8a1505262b52417c991091e2632416c43d08763c9a30bc61b0c2e0ca2415c55d099d209e20288269053170c1ea4827880e2672411c1c120ee044a31ac01d022518c6318863507a9208614b89f4903f007c22287f2903b3ad477f86231ded20665498293139d2056758838119a9204e2a7863a901f04b409781c0901b365c9248d7290172cac5738ac9024e2c92404c58f0889201e1c88459072d201666383c31989200e3f9869f00352006309863a8fff2b2c14b89fa8ffb049408e8de88ff711543fcc23f0a0d1fde0fc807b0382108c34d47f38d8e19f23f8c1b50fdf06b40c947ed8d3e1a5431d47eb8fd632b41c08e308fd70dcc1ba8cb68fd3060c0be81c08fcf0dbc8dd47e5849e009a3f1c25506511f86025857721f91f7e06480268fbb1f746a1855b1a811f762af85631b411f6e4a18979052a256a3ecc08903811f5e2ae84cc8fab023401347d38af21322384c7091e764d823e8c541051a15fc2d647cf8ac637ca3e6d0ef03cd1f2e1d084608c7b1aa434e863c8f93184491047c596120ff4587415982b2055401347c18ace44723dfc1ad20bd1ed6183810503811e860ed8f968f3b1b3c92f478f8162339232dc39d0cb6415c1f64787a15e3fa43df47858d2e14ba3c1c4f906c51dfe0ed810725551dee02a805103811de60da8fe11f2a17741f5477196a610a23b6cdef1bca10cc6ee476b810e070226ac2a109a91d6e1d483a70b861332304c6090eb6049408f8da88eb732a40908c9a8c13384465a418b831618222c2c18b0b091d3e0c58b328b6f062c2db44c58316131239cc18b23911c5e0c592848dff062c75c46eb83163eb2369c18b26c9109e0c584268d5f062c98846a783164bda351c18b24a917be0c585ee8d37062c7c1469183164c62337c18b235118de0c590728a3f062c86140cf8316033a28ec18b20e9146e0c590028893062c224451983163e021eac18b0d5d07060c581c086c71acc33743558286192484e41bd838e0b649169030836f062c3048356836311cc5bb418b9786062c1ae81b1036e0a4434d85190a3a1a9c25484ab0c764024369833706c5062e0d881b705220f545ef85190a36141428381bd224a062c62641bd836206dc60c802f0522310c8aa870d0dc606f408a8c250e7106f634d86a7200a1c5c31d41b18d4e06dc148869b0c7a06f40d8813d0a3214744128c6886a727bc50c82db13c906de28f8c2f06a61a440db8bab179618dc60286ff06aa45c463d8a2d180e302c06c875b182506de0db8637878e1a445f541b78dd600bc1a98c2f036e18dc63d8bc722ee04c480286a3205118de31b86ff188e2fc20dbc69101b20f545ef8519036206dc28d85050a0e0bec0c746eb8d221d3c06c86eb175e45c45da875b07662ef23adc3d517da2f7a375c6910dd6))) (q (q (ReplayFast.packedGroup 6 0xec406083430721072615682a1045608b42e781c90d9219fc32786550ca627741338257003a094a4eecbe904a70eac1d841c98ba20ab415082af08d20834104822b003e08941168291095a12c41ae8253099219fc34c88470b4a2d6c1338c5f0d8a07245a789dd0eaa026469f4b5b8cfe1a5c12d92790bf113263508b5a84a7174400f86530cfe1a5c34c88470b4a20e420e825b04a613248198faf008a03040d981a3004d10ce72a84331c6914be16782cd0d2a06a429744e7885e2d3453084e7168917be2f7900098533384771837b1df110be6148e20861b0c342174a8189ea13dc26e8a80963319ac27c88b991722c4a542c4f509ee29a250cd2d119e90c361868a191e4527ce01b8b1888733bdc21c8ee893e32c6c53882df1709277e7dc88248deb3bc46708e210dea3b8a4cdc6cf24be266a217cf6d1e4e10bc7b2499b859e0b342f991e6932b27544ef89f3024e27c24a9c9531292266c093899494ff137427b8a7e861329343678309150a137c53f4c5f84b61e743b6447988f22d0a219c4331c910b9e367850c82c71c2c39f82e6817b02f40b14a6b93b2248c1fe8a6a98b31a7c35286a9109131062dd8c4088f306c423c4c57969225bc2088b4687a31d5469e83d11c951e763ce911e98ab4d3428383b0988725f48be4b9981160b2c10f4b2d92ae0b644934afb8492223c34f82ce935b19744d64abf89de135c59682991731038e0718afa8e9f060c0be874e8bdb2afc2f64c198af21342603cc210b2e15dc65e44379a5e10dc6bd48a7836a06fc4534b83809615dc60c4ad38c46368a42bcb1b15a60a545c1451d8a3a301c42b4bf398862fca629d11f0cbe497a626c1db1f693126222867c836f062c0e081b70156009a623c18b0382020c0134bf385ea2fca622c3f700b5310e0758abe987b185c8254bf381d617b255fc09f013a0fdc57d476b81061daa42bc51d17e5203630891e086f30a5c55f415f86b2215c00a815e86ef20341bc8c9506ee32321bcc379070635da61ccd61078e3b0a4c5c9211316139c4c946618596198261bd3310a0930d60878c3490df21bc57b4bcd979a2592247c603091d30d60569294986749845864a4192f20a6448149ab935629044d7829714b530be5a589fd05322c2a44bc89718531d5477148a183722282611c0850381307660e83d107a63b5260ecd5f079e356a1d2d0970d9e0e923f2d2070fca0b3a60dd207059e093c1698027036606d402d4c199ff6165a085c257223e042a2a4c09f013a1522609c6a301411cee06d873a981b3b3c7684c0b84364a92603c21b06512bde1318f8504d12b8e073844893d7002c1ac41df814a077a38ec71d15ed23a616c901691b3088445f487591d2236476046678cce21d44fd82d913d529465288ae28cc317143304c058696016a337c3d50cde17825ffc5e50a690dce5ff8d0f06e633b25ffc38106ea3c7a5fbccb506de38da5f9d06b06512fc60d4906a97df0f542c2861e8927002c2494bed8ee2447a5f5c8e104ad0b26164815e8e53010c3944be588da284a263c8290752131c1f081c097bf12cc1f24b4f976a3b8c5a781691ac52ede36982570a7e4a9a59ccd4302ce36ca57fd2b7062247c45cd4ae3976e2ba416e8b3890d321a44164a8d85b62bfa4f2ca8d13ca2b8c59042d585aa08849984bdd96162d3416f8a6097b73bd42f28ef2979730dc5e54b6988122da2546ca8d13c92f564c4890708fa26425e6c9a105b6254a5e5cd791e4a0f346ba4b6da58638d2594c55f0aee2fca4bec3f312f92136292884d0a192c9e2db802087f70fec59389a107fa2db2593c3f90822261a591c47117212c660e48a7095cb2b9458c846f08fa27ba58cc9f908e22c7a572cb2713e2122458c4ac7958e2ca4591812715c901be24d806e978f1b448bf4bc59a460ed46e74bc38bca38c25decedf076a358a5dacbb51aea05ac6924bb794a2296a5dac16d02ce376a5d7c24d04cd2eae36685b691ef06cc47b4ba7880a29325d1c01f030e2ffa31cc6a90d3a18e242dc6a510b52dde9ad84ac87f726945ce83fb16e1238606688e096c719a472a4b5b908e1112426c57907a91db680e884d0ed92d3e6d587551b992cce8d6854d26d12cae41483aa9613101c5c048298b7e20a257bd18913f91aae1f383e5035a06e43554af5860e184c2db4ae18a763fd2568c3cd07663622409c5d110252b2e363867e90a70c1c4294aad9b2a059c6f34a93a6de0f52541c2c906c30d8412b4a4b85ee200a524c613089528b627684eb14d1289e03a933103cd288e35286a10bf212ca50cc4331ebd280616f8ae093ff07ac06a911f0432009a4f2ca4b14ee0b6c52a468fa2fa2774208868e93bb257c63a898c93b329b449283fb1505275e25983ea939f15349b149ad84920b3a47bc1ab031d237e1b69372885b1afc2164447852e111a11cc1c704711ea635987a891b707344d646bd838623da278c4f111b50afe35d82be89b3187426c46858cb2237a32dc5dd0cb5195e35e868480db195c03644bd897a14f41d5801d0a7e10aa4e2c551004d146e0fc851a8a270714897419d875e067211cc51304711ea614b87a886030c0489849ad88de4bea05bc301016d23de07c8fc2889748bc22548f59cda0ed46a348f389ea2a12478d0c911b629c2477d3791d7d23a61e283af1d951f8e01381550fc5) (ReplayFast.packedGroup 6 0x834027806309a60a441188390836f1b3c4f2404f855e013a070c08d0741013e031822b044a08b4148852f009e082410682a1055a030c12d80e1036e058418f837700ef33243f5807704a6100c373431f836e3c84269832b07e21d9c9938649091227b416d831e86573c8c1e38d9a836f172c0db4275890a121c0f2c9f914660b7c4dd41b789a6143436781b724d60b3c1b941b78ece1d8c47686b906221d143cc827515e210244a740e189a603844da8a2b06e60ffc63a8c7881c3404406180d917d203841bb81b706e5038626980e107e24c9c24489ed11a626c2070c4d303ca13f49a6888901c2094c47a8ced150a35ca0f2c8d518ea0ffa0dbc485090e40544dd40c384ce1e74191404f8a5e018c115801f044a08b4106820905420ab425884af0a4e110c2fc825b08720d5c0bd80e701de42244e78ae11fda013c22c89fd036d013e112822b045a33ec1d7911d269a1564038832b09ce38a47018e2d1bea381c69b8cad062a013c7e481e5018600ac3ac432b86560f1c6c18d4f1f921d7438781f31a890ebe67d866686af08b41158225096217e429284af17d2124c1d7845708a20894115822d15c214341ab86cf1012232677288538802293a404c66726de0f744fe83d4875f17e4257844319f6273c28686cf075e44748ae8559101238d4273d16103e6139c38286d11f923a847828edd25aa3a32404c809078e1d9c69a876305be19aa404c32b03e61c1436883c71b063f246a744398962149433b84fd087117e613388c90f3a201a21cc01f0ba212bc2e78c5909624114221825b17d24d341d784510bf2169421c8584875f33ec444916104a607cc38286d1075e23d47e48d6d076a3c0a1d7c8091f920f1c1d78d7c90130f1c1d78d4a900f4b141c08f668a5f0fec1ae8063044a08ac116880910a6082410682a1055a232412d818102f6039c077852f095a42247ff8391148a0d1c00a818b074e10e2297c35d0456007c112822d092a49e4403839106960d2401385050a5e02144fe81c08a5f007c60c85590a5e2222429c20d055a202403185010cf219dc28185cf0ba20d74112822b045a12b420e826710a608244644853803e214c5bb8baf1e991076115801f0cee096c20e839090130d74031822b044a08b4104820d05420ab4464825b092620241c8850f092a149c4c58a44950b02c46404a45844a08ac1168ae106b6199c2dd919107be1bfc4fecc3f078e2f9a4cdd19107be1bfa4c5c391139e442a464c2670f3a4b1421b8b6d1cfe012c1298bc09013018c33b835d0456007c112822d04b62fa41c8841d095a13f47ff934d0ccf2224129852f833a1102273ce611cce39bc96a8e5c888345840f787070daa2ef447a84410aee165c2048c81199a33ac96a8cc488833c4c1da8d768873067461f441d88ae11441a485f90b490d3e2e8841d08a61694259858e80c7018c106822d055e0ab41a783971e7228ac46543f195e612244f0434f855a0a841578063041a08941158439069e317c3ce83ad0a5a14ac0d486950d920b4c26689e524d60fc21a7c225045608b41a783ad0a5e14ac36489e510c21bd21d6ca2b06e6315a1a7c225045608b4186834f1336110429586c9075a0dcc58c88c8888328ac11688ca8873018c1fdc20d072d0eb6167834f88723bf2167c66709122942166c01f0ba2111433f41c9803e17440e44063845608b4031819702623e3c7cc8209003e0abc07782cd096212bc0ec9089032a053c2ab805b069e0eb2166c063045608b40cb80ef055e04c47cc820d0412007c16782cd03b242240ca814f0aae068c1d6c3ad07610b3616684ad07f60e441a18c4287f70d74219825307220d0c5a784f507f50b360cb82cd092a42247ff42cf845608b4031819704b60abc098820d0412411425692790ba2007c264867f0d2e1a642fc88470b490b3693c84ac846311a425683430d1d072633f86a11011018e1068209044a08ac11682af05420ab40e4806304620b3c16683f11dca1104645837517691106539840f12410fc65ee84e6859b12c4112822b04b60b344f28ee509cd0b3e25784b10522317c13382cd059e10cc5408ac314890b3e06c84408463018c0e482ad054208341048225045608b41ae8231059e099c92f83f1131610249578a7287e310bc72a875504a6376c5da920d1e310b3e1ae8225045608b412d8be918aa3184166c2cf16020b32118c35d18be099c118843304a62a045a7425384de157c7954231a4f23ffa031c1c9055a0a84157820d044a08ac367806304ce090462f89e504623b945a68acd15da27f45a583f114c108c611582250d9e2794116835d16b5018e11582250d9e072415682a1055e0834104822d0522036412984af00c6279420b8ee5169a2c2c5668b4915da2a8c4fe896f1696298447686b90286192405285d90461018e3678469088210cc0318a85148b3ddc2af8b4e80c72b0c27b84f514ba2a2449489bd00c62912561cc291eee293c2c98a50888311a42098451088127764bd8b6107fa2d02220ccfb150a11043b3c97b08122d82220c4410ec727b45298b1110ba2b0a220c8ed0d720c443a387670881094e129849506ba1b3c4e790010ec6174c2ac89dd18c327945adc861085d277624a835d08662d3c27b84f513b92d3e68b8d9f01620f1c6408e7093bb297454589bd11b629f2129c4ad17d2)) (q (ReplayFast.packedGroup 6 0x47e419d8338824f27dc47681de814f134c133824104ae14bc0538bc50992249c06d8910814f16dc053854f03be28940a589e6814f16dc0938995014e1d1c01a840907ca23f431689088a5f134c2db852f1586102458345b7a3f223b44ca452f8a5e25242a7c33b101514be29781278812153c4b0894d1282049c4b1454fa56e236c3a3833d128d14be2048aa2888300d44bf83f30812236c4ae4231809e15ac3ab800d045640e413380ab0d92173c112822d0aa24d04299937b24be0eac0d481ab1ff208c4133925f055e2b342208bd508124e22220cadd140210244fe434f85420cb219dc6bf11b60c442208ad683bf28744ed89cd03be243a19ccca1164a1af452c4309835a229a13fc37d06fe338a055c04f0ad60cc415780aa83930c244f8414f829e0232055caf3009e15ac05585d30b72273c95386cd269208ac13381c90bb609bc1f48343037e2fba0e4c30704fe16da055c22b0aa2013c2b585cf0412083419c82ff01561b1c2a78385039102ae115833900c20bfc10682090b9e1544027833b22f20e140e486950bb60fac1f281b501560eac266834f085220d4256433b84560ce4106822d009e0a4415082ad0bb60e541a1833b22f2065c41285f886730abc33c804f22f2134c2e78225045608b42b58339070a14ba344d097229d14be234855105220a841568267095a1e7462c846711ee11b6236852e89931e3c6b54339841a0e5419d804f22f208242e78225045615442b5829105420ab413383391e9a3c543428825216e134c23685f90a0221c412384c88bf31a24297c52f136e42dc264caff0bf21d1a19cc6790b9e1544027856b067213240dd912104610ce633b86790672013a438cac716350ce68bc8339104a003c63288710da6192c84b850695e745e40274aed87d20f9c2ef835895c71fc40504985930a10241fa8b6e930b268c1f9898492ff25fc20483f516cd25fe4cb83f312fd2b765e2843188623bba56ccbab0ba5227e8ce889e959b3d441da8d9a95872cb44b44aa391fe240416c88f89307032c3e5426f8aa2273c88e8bdf0bb5094e129826f1c690fbe20083ef0806260a273c4e7080a101c4d24a93883a0faa546c19d17792a262ae8c18950b1d8c58548bd97d249ec45e43f987f2259a53fc087188d063e0ec818e94e306b42994a45861a2792505c2ad01e125f64be898f07ea2d92500ca01120212244b44a01965a122447c82d911fd27f64a489f389122c8a4a4c949137126d623789089343142c01b830d13ca1bd24cecf8f1f32016a4cdc4810912282a4c6c1e70d550fe61fc896490ef273c43b8b269317020c3f7c053015d17861ee85e08fc7007c0f3808b0fc51de61f587790fdd26061f485da92eb31140134949a5b627da247ca71082229ca18fc8f5091e257c4c6831f24862642247c9271246123c48b48f5921a1014487489f9f0e10242028974909303bc44f4689880e10144c78925132e1a2448744c98992212246ac8d5168a139453048d589ba13dc53148d384b64cc2461c1d9032a3fdc24548b99c3e1d5477048938a4a2a4a445cbd324452226018803b19351abe0fc807b0a8e47b435748278656124a08bc2ad022d208e04e809f004d20260fc807b15c51f562fe8fb9227100de01b8a7f13e51d7622884288bb7209c2ed47599bae10fc7744717836a06b40c746ff8a1e23c41e8466b8cd622e450082b505ba19aa347cb0f16c20b7c53343f987f210444ae466787fa2c522fcc5f9081228a419e8ad88bf3243419e89488bb72da44c083f31339172e2738bcd08122a34597457f974e293a297cb2f08122592273c9a108122e72236c407080a31d44b34441867a1d1a21cc14d112506de0db83d4883b02ac2ed40618d3201821e8c3d11e390bfe34b82fe87ff059c6d843f18c0645321f1d27315ba182c5c843ada5a63a1a1bbc48508da2e3a1a6c34d11150dce106837186e20dca118cc5908c501b62db822b003e089411685d10e2e08c428383e307ba12cc1a3806d0aba1f521b8c37f06e20df4678432b830205ec0e042318cee1c5c2c285e0836f146c2f040779d0e01dc06040bd8afe1c5a03bd08917d1018e0bd80ef01c20702027c0bd009e018c112822b045a0cac10682af055a08c49358377075a06dc0b08076875b49ac33c83ad136a14cc0d48ff908060c7a195c0bd07f50c7e4af892105b2254205ec0bd009e316c11841b7836e1432118cb49081225ba05ec0bd04620d740278063044a08ac1168291139e082410682af05420ab41c8832b092a149c27f814d0856224c12d817b063e3a1c1ef83470dfe30fc3aa83c7177d02f6118835d009e018c11582250a06140410682af05420ab4256841d04ce1e741c883431d0e02f21d7c95f13260b7c490432b88d249dc269868e84630d740278063044a08ac116820d055e0a8415682310a1e14344e78ae10722125429385250d9e187c4f283af0b6e0fc41338bb7002e23841ad83df06550fc61d7849306b6266c19543af987e1d54600432b91121d545de4231855a0a84106820906ba013c031822b003e089411685cf0cee19e411884950a4e13f41c8832b04ce1e7405e91911d0e0f741ef934d068e0d1400e85a51046230c1abc3c7187d02f6115822d11121d541298bbd1bba3c6c05e8d7a8657096c5f48fff269a0c7e444875504a61102118c2ad055e) (ReplayFast.packedGroup 6 0x266c6214511841e44e41ca42cf859e2792285c819153d13661a38a92891f1a6487b40e1836606e407043d1841a0e421d6c9d914d6104457e428581621b9a0d3c557032903160628466833b3e3476140c1883a0fa203bc6c9034d00de6208c232699008e05380370aa22fcc01140619f1e3e644398194804700dc0119045045a01841349179033a35ec1da8f1680c7082c7c54061939e30c401b82690046422407380ef03b2154488e80770b763e549a68567083a00540e0806115ee21247c48495252501861318281041d008e13180c1006e089483d822d04d203bc2a88023050a09342ed80e701de10740a78027068e0fb435680610302018c09342858ba2173c2d28af70c3622842884127895a20940558ed08047098c2a8803704d2039c06085cf0ba2089483d8023049a08b48bc8c3901572084203894a80472bdc05584d900463a1a060c037045a0a147c78225139e09a407380ef0aa2049c2e9911d0b72053c84b802715ee03042ed4127806e08b41428f8f044a09a48bc80e701de15442b38127029e009c10782010a05049e29e822d006e0a147c78225139e09a407785511f2a049c3678af7215a0d4e1d684d4824f098c4e7917906ba3d3c743848f15ee049c7dc830d104a22e41e88ed1119a2afc1a9448fa54a1a7c35083eb267a0d0c41288ca850b08b411289cf186209a401b855102f614143678af7050a273c570911d15b215e430e88dc850b273c28286cf15ee30c413186cd01ce03bc2a8828508da0caa142c2850502123c211444983f201ec224446d883a176a18fc69718b1049e256834316ed0306100810d034502ae30b83290966168c10183450b1d01b60e99210806f049c055831f0182273c036826922f200dc2568b53041611b4885839088db43440adc3430bb500de05582630492273c61882690a1e2b848bc80c90aa203b4096812f182611b4107820110ce494420e87b502b600dc77e8d171b3e02c41f1431f824e02ac060806d04d2273c6188ae1063e124c103820f08db16a41c4826e863f1b348bc849d10ee140a060c06d024e15442e785d10182185c26c8511020a12b2060c2250ba2049c055826900da45e4131879d018212b4316831f05fe018428183892676176a18fc46909a611b2060c26322f203242a880ed01821a6418f820f07122a4c2ed44c19432345a060c12f025a098c3ce80c9065a45e433f85070d122bdc2a3831f041e0e2426080150346016c06081b5047d1306076855110ce2a241d6c39f0bb50c7e105850280db049c055826922f2049c03680ab04d20eb418f448f851a2284260839f24b20f521d6c2630492273c61886cd15c2154428783970b52082c248911d16a617bc3e989a0863f049c036822d044a02ac4e7826904c603241ae82570d9e0c7c28582630f3a00dc18686f513e21bfc1d7841123810c7e7f5906b00420e5a036c127015609a48bc822d044a01b409380ab04d2098c06485b7065a1e743168c0d1ac20e5c3ce85d10aa216442d185a504a217c418f84d3006e1f4c26683ad03661eb44129212863f0c7c04c848e80db17442e78127015609a413180c90aa203b403685e1820a147630b851080db049c0558feb044a3fe4116910704c60d7457b832d0f3a17c47f8806d061a133401b86f514ea0f4428e8ebd0eaa384a28ec857108611d42088b7480db19e4036838e824f049c05386850bf2273c13492cb04c630c48bc8be9007e147412486c1041e0a0c570878f0a7a17842de88611df917861c885bd151a1784449478f85062b842a892a7223a21341d846c18b52447454685bd87c61024527451d8bf2029c1348685259600fc1128be922f2273c57b86cf269a14341d84127814e09a40939179072d0b9e4a580991355049e173851d0d2e029c2fc89cf004216f4093852d03561b02093c12715ed0b9e28e86990d2a1a5c05385f9139e2b848bc8397071e00843e085bd05ce466c35e900106b6491c28646bd84162d4a173c2e715ed14768bc839722f2029c13180c90bf2273c618868515c215442d48b2709221f0429981a9035a14741c783e9176e1874249835a8d0b17e44e78551014e128c0ed813d020604ec1388af710ce3e2410c82e7201517e62fc862d014e098c13480c9045a1b242db917917d20cb433f84fd269a355a316c5b70a9d17e636487c68b6f029c2a892870b4a168c101820e8a9f252c297c4090e11140e1c89139041d13262509386814f02ac05381d9045608b40279179032e140c4e782a108711106429866a87c71e4c956895905b224a213fc27f115d0cee05887ae814f029c824804e83bf28c44dc82df13ed049e5f8852c814f02ac0ef84a3092a1284027838508d2029c9a48225045615ac14892a70ba6273c8bc83e504ce090419d86cf135a41ac0a0812712f90cee3ab82a104610ce620483f516e108c6007804323d1077e115804f0ad6029c2e980ab044a077c367906b0a1a06a429641df809e15ac3ab800f045640e413380a7139e0a8412b40a781560894115822d0aa2013c2b582910b9e1b2481c875704ce00340078241046211a41c284a1092a128c150832d0cfe134c27e83ab014e25f41f38bdf01461a140ef8409163a2be45398099111a2e1a0efc9511242262448389d31289029e2e783ab04ce09042a880a721ce1a140a08bdf024f261422083e3024e))))) (q (q (q (ReplayFast.packedGroup 6 0x89c159813903ae154417790c72036027c1fb42558aa214e2113c0eb093e12940a881d705de431c0c988cb085209541d28c670a0a195483d82270fe509562a881d705de406c863809f07ee1ce424f8151032612944658429094e107412a85df06124ce4282430982a21b1c2808655261a0c222efc6990d42177c1f0857b22d90c2618483e494df179470a47d983d2238414087d9004d29ae0ac8ff894d313d47594a6389f63aca31ac6350ed5154e3c985531005292650988029403167c3f6478181b6233a398c12f025a304a395c2730bf91bc6058922a8bcf0e04025855f0f0215dc6158bfd0e621c14383811f1f4e1b5485885972362180c2f3872a8dc31b8437847658abe30ac1b7876493fb157c1b7917a93eb184c00d49cb9012488a3f0c0b10fc1254e2a48f9905191eb6231815b803e167447b40c18182072452580b5208a1eb425884ad02b60e423d6c397113d0bce3c9889e816b02d40b1c793209102d617d87ad207214f402180b5045e03040b180831f3a0bcc0f6805104b6083a0b1c2fb11721a0c05a8163045d1f4e48689f5139642cc51447ad85f622e405a822f0e2e1a0c0b1d19513f902d617d8fd3117241144ec90610a7a3f5405a838501bb0f942ed40b594020bec341818922c63f4c060801f208a431405a88250b3a118c92f8266816b0bec8b180c1218a3f4c4ec853d1faa1564341903f20c206240be809d013e134c45c801f208a198c0b080b50b3a1eb42ed40b5803e10942ed90b70fa60fa406b8027016a093c12580dd1bd20ecc6f040dd84d20a447288163221a037463a8685171a254a0b1c1f102c63bda500c2fb1fa6276429e8fd520c21a0c0c488b914020f941f483852099030617d81c90d0603040c48a19841a09a2060c2fb03921a0c45c801f208a08bc8ca820d04d2039c07780c10bb5284e00f86c70b42169c6244a01a08a176a4fed04513011aae2ed83430d5527c6013820104ad27be2048a2893d7285448384111425257e58d841112bd276e5cd8b31133e42cc55b41c985f641140e4889e8ef31de47ec4553803e154a4ecc09f0ead274e70783b91c2d26de5159280935b0cc4199853b13d5268606781c080c3007c03046239c32188c72c499b9ffa0c324b2c0ef0089258e4b189648f8b1f144ad4995842207e411b412b81f211ec095447d839a11f4300829922992626250826e92cb12541a192fd14e20faa4b1c3430d321a9424a8bb292c32d6463a8b0e92b319cc1f54951a6fe39ca337c8290cdd154e2a987f2929316c410b47378e6e411a23cd10910a10dde27f90e4836311e45a181b106ed251e01790f28ee31dc43ce48d384be234a4a2c4e314d1145e58f8ac5163a257c28b89ee928321cc22c8a7e86db0dac1b68cb687770eec739479580d21e542cc44e389f6138c53149298b9a3dca490c9211a522ab2490cdd11ace05a477848ed89c64abc53748dd996e047c6d8436791ba0e041b348dd9e860da468d47e18bca1f821b6c36d1c71198608f8db2819f115406746378c6e19841ea48db990e0f3466848cd843a08ba465c2f3186d22e634c86a10cf9225e44b8e5090ab121442a48b7836a4a0c98d48af9c9a179472748a79c3a0ecc71248a58caa1b2433e4899944e08ba44bd2cf1c6916162c283588ccf22dc33348798a76066243bc41f047d18a62c986288ac34d6c7de413f8ac204fa439c1e900b2009a438cb5325fe12a2329c65323dd21a600f844515950c7e18f846686330dc4884831890cf083c2fe8cfa8f6b130c044430790f23bb2043c3070f6a238404348578c463db2429c5470a7e16b475d48518bfa083a420d2690f4d20d672c82c98abe156c72d4087810e0b221b5cbf707060dac65748199bf237f41e08d309027432c7bd42478382238437341d3848e074a406c247101a072c4b240d78372035c20e480d848e074c4fa480b878a325a3fecd1d079e345a3fdccd1079e333a333ccf319d20f0464643f987f2470c208866683a7074c3fe475b970a138c5bd44cb8eb6132a3fbc0eb0a1d1f7e00587d3802e13623d7c8ed135d1e4e11581c88f1f06e48f146ff89f60852344c51b040d172e1c283e68917087c2458083113113be0b28fc08393029c0e443539f5e4d320e4c1c9004609be2d5863e83930d4c01185ab09421fb456581c9070a09ba142c26900864b2a137c56b04dd07261428353045a008c2d587ed1596128411285030c2613bc86481c910c113be28191dd0afe3bf2142c353045a065c8bc802306a6126c25085ab04a61fb41318429234a08b40cb80ef044a425c0b08acb06ba1544281861309aa01c4142886109ba135c4664285850a225c2e58407080a263a142c43309820a146cf44d789ae13bc5bf44dd89d2137427a8b9686a7154401185ab01261fb4250849b044a1a24282850f22de0d4c26885cf8852098a1a9c5510b56024c4e7826915ee03bc30983528127173c33c881280bb024c02e80088deb11a443443a59f560e92063c0c726491b9e0438a828d830f245684481854a2922223c481088d1a1614c88da8c5b02b4845434d8bbe0d322e3c5c71731185e365880c8bf3197460541ed83da1f7a2f8c4d317950cf614b833c8bdf002c45245d790da2102210c53f084107ae0d987fa802707ac00945b78c2621422c7c1e90fed0e361c685d68af7007c2bd455796d6) (q (ReplayFast.packedGroup 6 0x16c602f86a68b13017c351455980be1a6a1eac05f07a9070602f81c088f71c742ac848708f62dca2accbe5143514ce02f89a088cb017c0bc88b502fe062a21fc3951f6510f67538ead1c12335437d8eaa87fb10fc16443e380be1dac10f41c3838640da1abce250eaa3b9a19dc24123610c260ed8718860b11dc94488a885e30abc17493a2856f10241f14215887a0b22001c2b70ac619a42d882e50e7a1cfc38d870b042e000c0f941f7803e1b1c4278a1315ea167a0dfd0ff042a1ec406c883a837712440f041af85e2229209bcb210b9a2c7203dc9930b9a263a034c6231ca1017e03d81f900d2017c1074095a11a206a02fc09500be0ccc1ab4095812a0ab409b835700be00a4824869d035e0abc257853118ba12f422881bb00d20d5c02088bd11020cea0ddc06906ae010446b88bc826f1a740d78532812b025402f8116812b0d5c021806900be06ec0d78c65026e18e4515406986ae448c02fcc15035e0d5c04a8069061206ec1c5813718ca1aa41c3846500be1bf204ac09500d20c241ae807b174a07bc38386d5037e15dc2af859703ee17945dd41f7812a0d7403d81bf0aee01a41848ba503de1c1c36a855f0b2e1c34371835700960ff42f28c4b17f60e142c48c64837f0d7404a80690612017c1ab807b0d5a06fc6398bf9177207dc08f8c65070a0fac2ed409580d242441ab40698f2601a4182807b17c615645f08577012a1e5c3878c2b17911566034830506ba0d5c03d838b18ca08345e88125179207de2b18bfc80d30c1403d804b06ba00ac3c98559041a02c403486e50c861e5c38388bb18e607dc60748bb80f6012c2bb922b012a30422acc05f06ae06ec3549145070e0e2c2d5846518ca441c412430597421e4c501405f8f2606fc35683570d3a06bc299838507d60e2c1ae830506123dfc2ac853d1fb2017c03d88d718e6304462583fd0ec9017e5d48bb917762ec45d2805e860b22ec34e8357035e14cc1c5838506ba0c1411781e7117a0cec46bc8d70bdd0cee03d804b17c60cec60848d780f615dc2ad80950f2e1c3c0f883b3181122f65d48bb917762ec48d08ba091771a741ab81af0a660e2c03d81f9041e1a740d7853304be0d5c1c2838b045200cc45d88bd11ae280e1e68bba91af0d7403d804b067522f65f18be100be2f5a45dcc11079a2f223d7c47117291bc637891f90f5d0d5e1ab915306122f9a0b6c41d07cd059e0b38dd51a5a05b46f647fb870616220b4c7fb1999059e0b4816b02ce36720b4cd6902d23bea29cc1671b3d10d629c92d7086a3d7a442c1c72291220e41686f5087e3db221dcef708763bf23cac36f009a1e52426c1411ff121262ec823c854b0a942a0480d855e18fa25ec4bd0eae00340078b328f9f021420e83a8863b041c351831c8e532fa405045ef87663d622f0c2e90f9d155600a85ee8843153421045158a2a1ca2274c01f14d513662e0857c85570aac2f040198032136226bc4e909ad0e862aa83a0839f13ac0e746e7852203020aac15511ad074e406852103a5034606886e680db07540364839909a143a40bc0eb10911fce00f8c1a898f1a9426347e59f9a2bfa3e7c01f0fc917be00c85ee8843155421041eb892a07aa26cc00b09b1069e00f81a68d5f44e435742cd859a1a0a1d0c5470741197e00f8c4882bb057432f92a48f6710241fa8b3e8e730abc17b8a488e53184c26a4477854222ea0e7c1cf090611da38ac5a90e291bc60e181c5038e240215cc2b91106221231ecd9f059210d46c945df9caa36d421a8e488b5b2fd4027459b9406240c2088a048a734b5c7b642c98a7237cc16483c51bb914e61648ddd045a0f1c69742c98b360b246528539070e377c026838b1bd60d746e581251b6a16b43e789468b5b16b41168d2e8b5b0b2429c83871bbe32946da804d06ba0cea1fec02f03e6320438283fd178d166e10682c88a73448c164437ba68642143ab42c9994a37c41648df306f60a44115826886f70dec6e542c985920f3469742c98592166c6f8437b841214e46da42c980820ccc6f8837b1bbe0e146f5822d1b6a0b2461585390e0e1b5499082091b950dee6f887651b6907fe01781f50e0e1b542af857706f61d5463e81ff09122ff20ffc577009600bc0fa87051f4e07fc38386d50e1a1b8c2af837b18fa01a48b98bfd0d76205a2cdc5e5212237ca233c3810abe00bc025922b08ce07d229cc3811b76012c29c86f11a5d14e66dd85770a7237cc89f80948a7314e48488ddc8a730f1c69783c5045a37ca233c70708124e021fbc0b106fe1e9a1f6d20f22d60fb434f9098817b159c92d85ad017a2b821e1c3091f8200fc0c4873102c90e8630a8838863f0e8418f410d821a0a1a0cec19d1dad0cde0c4868286130cdc15683090452023c5d68262866f0cdc34e81af07ed0e960c48530866f08a419b81890d3a08b42cd4337861208b461f83c5078631aa184c69d035e0c241d28131066e0fde2778530866f0c2419b83a502622e8c03d81f9037606fc354803f096212b41c2805b08ce032c1fb927a874b0c2415681af0d3a14cc1d28c65066e06ec354803f1746209423188bd08ca032c1a583f7813a009a1d2c03f06650cde1578309861218f419b8c26861301ec0fc820f03761a740d786a9066e3194299813d0e521ecc412422785ee0bd452e41d7840630f209cc1d701d6) (ReplayFast.packedGroup 6 0x2c7414891cd053228540eb8067170209c4983820b204a092457c8241062e22c4539830904ba1cdc13d4067a39a2e1c58e8299142a0414148898f03a21afc0338b75240a18745a98af9104e07e405281fa84f7458c5c44067a39a2e1c58e8299142a0414148898f03a21afc41380a500ce223c8258af903f207ee94e8a7305b2050c97981fb0e861a344414067931e019c11ac40d1691019e34b8b8708ea110c2908b1d053228548e69103020a0a442a88715253a29cc11a806705ae404c26984f309b6310c5c48b7d073a194a11ac6a50d3e1484124842915f20b6480984db18864cfc5be4067963a2e1c14c8a15052209842d4855100ce09c441e810d115208d46214067963a16ac5c386bf131e164456a91cd074e11a403387ab0e9a09ea1d3c5ab170e473406c8b1d0d7e168c2d48feb07ba2be40758a73037a134c82d8b8109e60e9c5c443dd8aa20f7416886590cba1c521eecb1d0b56168c2d483a7171203ac1248a73239a0b7c75a43a78f26197a01dc03d111100e601d80391f9d02263be8089074e4ba49c281c087b718cc317857887af2af449e8a3d02e62a6a1d4c6bf0d722e7a1cdca9f125e2a745508a37152e1aec04c926483d700e45ec806a831b4494071c35906cd035e20184011349035606a896d12e625ec48e914b07360b7c1e6908681ab0fd452f8b3b0c1a2d02056c5ef1ee9028603e8ae2804f009c7bf853d212244641ac8fd501423d6c72d8d1d1ef60f6c7a240a18bde0ecc2f28e471e6a1d946824027804e02840c684ff03123dfc2a1804106b202b42ed83e502da1a848b580d504cd02b6020802703d601f4050818d0a0205f427f81891efe150c29e84d306420e649b783a90f9e12f41f080ad01ae0904071808f08d209a448f82910c624cf42fd90b707ba074c27383d70b5e17348a68b2e87af139c1eb91af0f4a1d7a1eec9eb00f60f5c3af87610b161d340e991b122922b1203dc4e700f6173458440e380fa06e415680e283d707ac01380a109fe418413ec5cb0bb508fe13482670d4e09f412b41eb804e40fc05086eb031a010411186cf030606247bf85430102108c3f482668143009c7bf8543207e0104830880f226602843a88bd30452157403e83dd0e9e14cc0f5823f0946044c88d827d04cd0f76293823f1ffa12740ee40278082009c40780272072150c29f90610082054c0bf809d07ba40040658533092a11b21eec153234a132c35087df1169009e114801f20c201041ac802707ba44cc0508bd30aba228c415807d0d3e17cc7fe8533214e12540ee43dd86b2009c6388229268e176a013c22304521b3c020835901021d443f8903d0a7a14fc3bc86a1234a009c2148266804f007c013841f0aaa27c413343b5876a13944a243b589c62d5a1acc38520c20e144d689a113820ccc005800d066200a433a90490a760d6422b8a0d1b220ed47a483dd0df928361c2889e93830e1482489ad1342270450683cb1b2128361c28028938326b44d0838500523d8a4d6c38508a226b24dfc69907d126861c2906106620ccc014853b00160d6422883cd1b25116e633845b0669179e7358ce51c4e179c77f437986f226fa48fcbd304964e2a467d22920d61c5201ac035141a0fd448748959a020ecc688486d88120fcc48f486392961c24207886c8d6f218c31c42c5858a2252003d10f0e1a001c35b456b8ad6446c690456b919e370c1e68dc90ad60ed41e58dc51b8e434c88e48cf878a372411683c71a41075e2a8853b0a8a075a44ec4fb119e411a122c24513410de644e829906f126fe5608ae8821b0804086450b8a1626fc4e04a118f2608ba501c1d122b51a2634886310d12083a2bcc3d50af21aa2085cfb90215274e4e98e0a93bf00bc64f49a19e160da467a4951895e4e6425448bd80a222f24a0c03f040204447de858903d924ce01f80c908924ae2475c46913bd105e23490a914550c0620b830091c3105c8c040b7882e02da46bc4172209220e20b909a8e07105c38146db882e1b6a349c4170d251e3620b878c8e03105c380482d83da23aa401c2af10050cde0c383368deb3b542f28ed287fb1bd4416888307fa379a448c89116ba299427c8b46912328b44488b4c832313fc0a981d90321203e39887288c8b125c3658644891b203c4a84473891a11cc50842ff81260bfc00d48bd80aa080412348bb9a660f3470b43d39c160f4c70b4431859210c477b443b88760b22449ccfb0052342242cc20d072920ee68b8e5513fa3cfa41cc0eb247520a625382b304dd209e55584091265206e881838d111d009e013841f0fad205e35a905090273efc0268c1e83eb07d44094435886a0b22407c3c7078a35321ffc61f07a90c766a083ff1c45017e02f831c8fd3017c5f5451980be146231ac05f0c691f6602f87d8817b017c05e473180be1cc23b5c05f0ed519be02f866e8b0b017c2c2477b80be2502067c05f019d18de02f8636848f017c123403780be00da245c05f09151d3e02f8c128e7b017c40b471980be209a0dbc05f036d1bf602f88928657017c195415f80be057a37dc05f0e9d1bae02f87e8898f017c26346e580be2c9a369c05f10b11ab602f88388d53017c59546a780be2382351c05f10511a7602f880e8c63017c318469b80be1dea0c5c05f0315131602f84c48c73017c375462380be1b4a213c05f084d))) (q (q (ReplayFast.packedGroup 6 0x17ee1a1815982b20e522f9c24104c5158e0ed849921e911b62368978895703ac09d40078ac6047c00390ca817b1e4c05e428d96a617c4825828d095612bc0d5854a8be31a5c30989508903027c04e84808bdb0d0c7d545e982860d5225dc145013243ec84186f70d0e1dd425d45dd814a209a2e9c8430812473226cc53f0a8e1b1c17b881f059a136401145ad8b5a10342078a288b5b243c205890c8aef4f3c77b45758aee15d473d45438ac64b22278c54314b10e36957838c893b2094768444b96be0a6458743dd893a10a21e8c80b19190a5e10686bc83870a5c0e1438f87ba19f21a5cf6716da493473f4337a19213c20bbc2c9023a34720b4d04702ee40b20b0c0eb0bd905660138390809f0ba412484772512043401f815923d6112a00fc7cd00e9000e0018187003e05840b48465009d05a6075816482c34e3444f404f871e445c1ca400381d6059401382af000603ac0c3801f08ca0f4425740038006009c0738187003e208c1a583d0800720240c485ad004e088c12d820d030e0584027880502d21ff466e8cad19e6000c677404f8446039c013804f04be15440bf817910460cdc023818b186a33ec12d8f2113ba2bac1d487c505b622b22e5c01d130515e62ba85771ced154e41d8f768a6f15445498b3c8a433fac2ac44cb81621f9a1cdc39b111d108615484ca821f043c6024103820604d21d4c4030f650e8630a842083731b0c1d4403d807a277a067c1b9019d006600b8018854f14fc1d041d7854e075a28cc6ab113d144e17487f286f701041bd41e983d21dea0abc15710ed131e34c84c689b30bdc2a9436d88d20db206bc0d70ecd0f6e01f8730819f06ac06743d78d6e21bc31c428784920a1a1dbca6f1c2d0e6e30d881a871b2a044768a7686ab411c16f90810425066e2ff819b0f0d0d4e17b92870a6e186c1c642b7823e15aa144c0430a31089e2e6881683f716ac5088995041d0046021803f12ca0f6c008800d001622a42a781fb049a0ada0fdc29103f6082c5a9800b0022003445484d907b6010c01f80d9051217ec30d8227096608941db42278de2164416b82f7044e019c1aa854306a62e7c4d1809911390d56290857886a7150c14c83a909ee243c28989e6844f0bdc16b86f106a6089c14c8355081223ea1aac5d90f3e1024948422785ae0bdc1a986bb0de22b941cd8521060617641aa8227148e192447043538de20d4c290835514b50d4e2c0874b0e921be43cd83d70bb217a420485cd134d0ade007829103f6082c5a98ffd0016004400688a909b20f6c021803f04ba0adc14681b3008600fc00685cb0f262b6c1a945cb808600fc2bdc22f076f079c53d43538f2602f42b3918d095e174c1a983b6856f1a5c34f861b0af612cc11281e70b960adc18345cb949e0c1a26cc2e909b10c661ae831889b307ec10583db01da0a449af854e896708bc508930683f703b426c8291041e12cc1018043007e00440fd85550ada08bc14892870b63401c53d4037806e01d411741fb87b600fc0218291041e07e425984d912ca0a449d185bd10c207ea290c52109f613dc590452194ba13d452a41fb8de20364290857903f6102448d41fb83f625ac04c8d6a8af32cdc0fd8a588a4316043a587430df21c7c290854302ea40c404c89548a4315e429089bd05322a2a2bcc17502e240c404c81a1109224b226cc4b30522083c0fc83db008600fc06c8011001a002c16b822b05ee22a445a82e904ba1bc47de85f109b215e42c0874b0e861be438f817502e240c404c81a1125a21244aa4581861e3df41d445798a86148453b89bd15161a1453e45218d720c3c3a287990a41150e54382991371148675984091231136637883551236102452c435583f62cdc204896a83f707ec4b38b3515ce0264359835483f707ec204894c8967002c1ed8011001a22a42a743db8522002c2c083db041e081c30784b30d9618ea259c043052216041ed8503113d0f6e2d5889f0b5615e4252862f0c66169c2d085810522010c01f8011001e003426c86e509660f6c53d44d98e720bdc2a144b385221b94259825d0a42288c2ee8bcb235a29ea259c263045e0d8426c8251096516062bc8291007e0044006800b0c26160410585a10b4e16ac31987d116a64bfc79881ab037246fc255853104ba16c4126859f03ee275c57a86ad09b208ba2d8c6e721821b94354822f15da136431b45818c260a442c0863a8b5f0884461458180861b2c363803f0022003400588b50a1e227c3c98bca89e313c447988f08af30a441378291278219cc021800b113e486436592170c8a1a442c281ad063225648e784578f66115a1d8cbcb223a0ec2289c1430a25157636588008aab4a1c2d24543804621a2293d1a509261f5a0b6c55102d9148653d8bcb26d619ba280ca131005138e35c87bb2751136e1c188d083f71ad42e686fe837716040fd4093835606e47cc851880471fd41ee80230cf6007c0dd809310c506ee8bc81bb07ba1b9c2e886790cee16c424982452212191444f41bb87ba008c8e784091206256c1498942804719ec33c86770376008c05e820f250e146c2bd41bb8cf6007c33c86770d224a1c0dd44cb8b5627d223ad139072111b685f8b5e88af0fcc4b6441f80da0bac52b43dd8f2641241168c38874f486459e427b8056156c1c087e083f70e248df4067970e) (ReplayFast.packedGroup 6 0x11ae230846b14824114364829126124e644bc891d12e2134c27e896f038e25cc1a988e9129d11ae82286c908c211ac9cc84d3081249741488a6701323a3c1a98af088d7102493a44618fb61184204924488c32c3c20487da838b07140e88a5288bf21c42e944538ba60e6a210c5ad0b350ff6256849c87cb029c1074273a5de09cc1f243d38012305c2058c56874f0acc1e985ab074d0f4e1d384a70c7d0e9e1d3863f074e15a40cc813a874f448c1d392ed0f7e07841ac83ea87932fa4416439b836212a4768436d8d2e114c369436b86d633d210acf71042a3caa1b5c2151a250c4e5a9842921563ff2018c03106250cee5ac848312c10bfe2d0863e83671f5422f8fb908c218640d9855885ab184c87642c78bde4762136c36b06da393211ccadb1da108d642f820e83f704b4097876b117a12da062c0f124f60314256405fa072062429d850f03120c9c7e084ef226601f49bd805f137e0d6a0b9d3a314a105be135913882c30b2c16382628253073407b8128829305241e683cb1da905266af83c91ab5050e7208e53078234fa0a0c9b5122104f61e98d3282731854504412b8d82059a083c565079a048207fc4710912266207ec8750102285a07dc52b0a5a1a5c94540f585ea08ba06fc4091205032e235847a816700bc3704097836a06b447284cc807300e46d64091930a00d41f9840905322572033c99b061a032c1fe405f83b6126402f401b8812002658e800900ce04f40048067131e006c418406f8b4e18fa004c98f01f617740488b8702821d1c2c5874b01be2dd403782fd131e03f453981c500124b745a4827115aa03fc84f81490482050c0a28af905aa2df2004c091170e1afc0a087470f4a037c5ba86010c5616442c5806f01fa29cc156800902722e2484f82f70be5024609e806f81222e1c1578091170e154403786c705ee18341c7406f81fa02445c38a1501be2dd4539898f1712475c3a386f3025601bc5a44091942a0bf407e8a7302821d1c3a5858b012202cc04b8b8881bf0bf407e8a73020e285407a8b8702821d1c3a5858b01be024404b40df81ea2e1c0a087470b161d2c0838a1505fa2e240598091931e03f453981c501220a8406f40b3942a263c07e8a73038a024417b80b301bf2b5407b80df029103d615780f50c8a2e0209ec0f524322e02083c10703b603ea083c0fb0932041c156813c828303f44428a7280df16ac03740fd931e2c244588a1501fa13245c3814116ea11f458e414192c625f207ec98f08062d2207dcb8101eb101c4c740b3963a209c1818551131e074405280b3142a03f45c3829922921d2c0608a7301f603d40a440fd8d8e1404210860d004619fa059c1d7163a263c0e882a30aa20e6c2aa8af90e722e1c03386bf22921d2c37c8161104e29cc32980fb05b2082c82580b30d0103ee0a0814323ea2be207acb87053207340d2819f01f22dd45a992050c3a07e44138af905b249f43a1871f11061a3411e40df8bba263a004c98f23ae025c50a85dd0011025e3a3858b0e960b7c4c781d105fa024404b8ad50bba052407c8b75240a187430d8af8812f1d0c0e882fd01ee177436d40918286051457c8b7d05d2181c998833b15a900268eb87470b161afc09c8009033e050c0a291a715f22df412082d480131afc09c91d70e961be416f898f03a20bf40a480f501f603fc5ba800902de438406c877f1701002608a88c5118e025c04886d700121bb406f817109e601a424c8b8081eb03d407e8a15027318c456a406f931e1544310826d163a2e240e8823900de1ae457c831105b61d2c3a186f902720bd40b98a7282733ac470493550abe1c1c36a85950ae615c446b406f847215441368b890c420ba40378a7305be0bfa037c2f115aa0ba411c898f03a215441368b890d720c443a1871f0e8e162c3798827014a04e450a8235169218dc5b2806f16ea30ec871406f868601bc2ce81fa846b0d7409582350c2e2dd217fceb11c124d5438386d5102a14d211cc98f104e02940e88551052211dc0338a7304da2e2416f8239208e20c43a1861305e22be43248143110509b652582f705fd08e64c78827014a0a44033865915aa09b457c820f208e1d0c38f882715aa07e489c8237096a08445ba815d01fe08e45be4659931e4bfc4278659104d019e23b8a7305222e1c03391cd05321afc50a8631820a263c4138653171219648128287048218c232ccb89208e1d0c38f874b0df202940fc82370422197417486588cbb2e24823874b0df22bec32cc17315f1194e052910303ae07442a882f70736169457c82d902864bcc3a587430df21c7c10781f9046e08f4108868d045e220c047868109a6419a31bcc3b0f8518c639b8af88037006c2ee863080370a44082929d003629ca318c2911062285414c8b870c2611dc1788a7315f2050c16c861b17120bdc94381f68c370744324827711061d0a136d0470e86071c17e8737028609b436d401b85e2184c97f903515f2082c120873700362e2223bcb1d08ee22c4418447785ea263c41380a508ee2be40e885510522058450a86e705322e245c3861b04ee1924309874323361c7c441848102962df48448b81081a07ec5a4447785ea11da30dc2d705be0b6c5398af908ef186c075813908ee473230dc291274620c211ac235170118564f6873713c11836328864f1401)) (q (ReplayFast.packedGroup 6 0x1a741d180af00a2083a086c5450b7e112c1ce85fd0219041605e80e501da0fbc831885102d902f607280fd094a00841ed92ed017a03b48c6847714f5008607e84a5020a463418c8567260e00846378c4f0d9219fc0eb865515ed0c6607e92ed07b62f2a082c0fd07b603b42d2810504c608bc0fd820e820b167c07e84a506321694230910325da22c423093a307ca080c194866b085e3bf406f8104885f2d3453084fb085d169607e84a50632167c831825d08c217c496f459fa5da33ec8318850863303f41ed92ed110d03f698b81db01da095490c88b10aca1e849769063278e0c6423080fd017a2b8475d459d883a0fba2cdc39525d9165627f86048ae7168430786408ae3121c3bb423d8baa08f22b2c00b002a124c0ed82548abf0bdc25ac2af0d8e292425a82f30f2619fc90c80228a4f29b41fa89248917170424544e58012101460b44e18c66149a16ec2e909c105a6272816882bf0b740af4555813e2592099c13310651546053822e809f0a8402742c58bea0b1229cc0a721a505160e8814486db1a941b6449d801e12721edc0eb07b507260e48fd0837f0b740df423f8c721a2202ec02f00b902262dd8088835706ac11f44db844616ba20fc35d112505ae0b58538858b170c162441792822d4a1bdc41710490dbe1b7881285d70dec3a8406d89b6199a01dc2eb00da00ec20f445788522db21f7c3ef08ae03da011c0a70045149e31786e48a3b1d6477e42fb939e2b8401084b305f616e431c45019ac22b4c6cd44fd9dae215c7bb44ed96d60a6486744eb83ba4b9c0e044e1a45217e415844dd87e6257226cd1d71229135e417890687a3135c1e883cd19e511de8c884770d39135e1e383d089ab1afc3d586030c4d07163ee8033038a350a266c3cb1ee907166c08da1192e44f40e2403d8a1a063c282403b83a2248a01cc03b007a00e225cc89f0bf6176a25bc5ef1edd07ee2a881fa896b1544306449d8aa2172a1ebc55107ad12662a88974809f154402744918aa2149a240c551119d11f62a8882288f7154445a44658aa2119223bc5510f9d11ce2a88714863f154418f44718aa222a2070c55101c111ae2a88864889b154428e444b8aa22a4a20ec551083911262a8873c888b154460c44238aa22f7a1dac55113ad0ea62a887ca871f154442d43638aa2228219dc5510b390ca62a885a4861f15442cf430b8aa2135217dc55109210be62a8844485b3154421142b18aa20ca2147c685172648d453c41f78bca45920f1c03f2595075634a85b6839f26cc507873713c507168ef81f28283288451987af171503fe5ea80ff028106f664883cd1a2105060a08906835f37b41e68d2a832b137426b875a82b3056483041938b8e289a0bac3cd02c63c020a9c2f503b2054c27f8147215a064a0a3c2f5032a064c9b6844912a505160e581c5116227b207bc175140a2c3c0de8175140a051c44f8b0f028a2d8418786b901ee1b2c00485510c8a2d4423880f9035e473c309863b23ee466c3729123090222d411781c7811629ea0d7c09501b209a20a2c175140a227c07b81470012411453380db161e19145a880f908e20bdc26c807716aa23540a284b9012a07dc8e7417581ee486444f40f782ea2d7c58786bf035e299c0a38009140a49d48fd80db0d0a02542b58b5101ee2b3c9028fbd15e2097416c8eb482eb06bc5338175161d06be458927516be051c50291fb035e2d8476884af161e07348a681c70c060b6c567920515e1071e0048a05061607348a687450d161e6427a8362835f1b9c8229280828f00241488147035e2d645878fcd03aa1d2c3c481c714ce073c5af844d05f62d820e7c1c714ce0a440d78b59161e3f343a58789028e002415882f9140a073c5b041c7852206bc5ac8b0f1f9a1d2c3c4800909da195c19d8b5f056628120d7cb0f035e1b2c0e38a05094a4dea0e3c147037b0bd4533800905ee0ba45b085e915e106be0a382f716be0a440a382d7161e0c2c3a2879900122d8417a82e914ce057c5784147961e0ab450282af038e2d847c3904514ce029c0a38b550012138406d829124ba06f40d78af0838f0ab450282910012071c5ac848309d625820e3cb0f001213d41568a050522073435c83110e8e1d0c3a2871f0f320c3c0ec82af16be47ec342833d03c62d445678af1049204441478f210a3e07e410880a3046e2a9a0b4c1c7229605a416f83c10bfd0c3e0e686b90cc61a3c187874b0df2299c1c7800909f2482a1c7ca67013225da10fc21f003a2fa48f4438397d2087a1afc83709610c166af85e51ab904e609c89b085db1b7c20c428d923a1044533428b80060c92143c11f0591032e23d80cb08e61c72139c383023e2e0a0bac89f16be025c4bb8099055a418c0048b5109ee1804237888d0f162bc45b0865505da1b241c7415f8c921e0a086c28702bd041652984f916250356124810d01a9037e44f8097812e041414c8a05012e041414c80de820b25e404b8a070812112a04bd32708c211ac04b40d58aa20c1204bc8b1012e25ec48e82df208e13ec3a2879912ee17341af409791620a440ba80d51162041426983b527324c5c14686970d320ea424c85fd05160fac214809682eb102453340d583ae22c4148817505ae19ac9af8afb0c0e0924925807504e603520bac1d10d7e0a44187874b0df202640ba80d91899) (ReplayFast.packedGroup 6 0x127407f80b11ac104260218108858715a4106903904d10ade06882dd06c10a9e436852685470b7c27c84e284f309941208269228e0ba409c41e98b9a035a090c5cd0241075609282b6830311c409d416d92b6104458640578b56082c14b854100ae11e20abc009170a03e6208899280c701d42588063050a140a031c07500c62fa41118225240a11ac0f3828500223e4a031c075041e2fa42e784af01f20a1428180630c0e22dc83681e709a103e604a80f900ea083c076811183f6098a07cc4ad0046143204ac075078606040bd80951422083c34d847b01061dac07c849502ad03e603a8095041e0f0c508817b03021a6c23d80830ed605b410c80eb018203e42c384ad0d9a04443578af682db05ec0c0869b0936055e22481318502098a07cc18107860254508817b00ea083c34d847b0ed6020c04580eb018203bc073850501f2173c256844903aa45aa07cc1e908aa0fb204ac075041e0fbc0bd81810d3611ec07780e70786107404a814f113e008c1178ae104c61f641034095883a022c0b681e915d901d603a83ef014e01d40ab92ed0ada0abc09884af02f603bc073820907860d3420e82dd065608bc22c898c80eb055c0c082af054204c40538291078611a406c8279004613fc24a822f0c6a01d423d862d006a03e40a581b9012903e607c897e82e30ce40b8427982ae0abc12d8131078612b446580a7045e289c28c415784f2008c08b8209055e04c425680a71172211c5f4825b0786141c46982a702ae0a8c29e90788547401c2a84157826209e40118507055e12b405383c302ae282c0218a7a84f304c45f482af0542029c1e1850f0a1a149446982a304f24bb453d4279892a08bc13c90788547096c05383c311310a3e0048a31166e0a3c5cf4279a4ce41b42a2854d07fd0956844807514f508c666d84c10ba5014e252849709421b2c15782310926015c02981d90e32152a118d1090fda161210fc35d113e087c1ae80ae843f28640d6856306ba0ab443341ad83360ab413441a583f608ba0cdc35d25d9064e2338e7282e310bc4c3416980120a3c518821f143905560d687a2829b02c41df414b8326102426e40f3a3822044859864c81c3102c5cd840d134502161ef8084804b23d4011891301c2242c01288f902d22402070c0e11226009447c8901208e1d143cc87430e3e1d2c37c87470b160b7c378890f0d6a23ec2ec80f311fe057417486072662084447e8241047606840d285cd09f605c433880d90d1609a4148827881e70384489802511f2240482387450f320b7c531890e81c3243c0118230804b243c11882f5121e008c48985cd029a1b2c48380f309ea00940aa8611092e23fc1bb864914d2242c3dc87b10336052c3a0873508260b0c85e937d0f5a08441cc833b01de03820a6c911120e243c480815511fe0ef4486840101e6240c4b1803481e7243c2e68909029a055447f8649004a240417e890f0d6a2444300866d0f6203cc3804155804a243c47a85cd09ea055448583f30336241420084151206258c484415582a20bbc84784ff09b61b3a0a6c90f080213244814025804a23d2079c5d911f5009648082db11fe0b5c48781d901e60554863814d01de00920aac90f013e0554012c41d00490556111815481e7243c16b82db11fe23ec2ec81d902a20bf435a851f01e6095404f809d06760b64484859511fa182c485930d0c8e0fcc20a878d120a1cb4849844e84ab076416d88ff121e054416b908f0cc642241f9890504aa00540c583ab07cd09560ec90c708f64a2410c926301ea2b843e0820707c9066e48786b503362402118c4051219061e001818704c5087e300846f235d06b620a87690eea0b820d5c25508e1021e92f8fbd084e1e3c212407793e628ba011c6c900ee029c3c980232732008429c402380ee1e4c01180770f261b2429881ad07de17443c9855f05ee029c62883e5059a09a4131867f04060324196407785ee4aa403b86c9208a22948b1867d1172193c276834f010e009c8998bd31efe1b641dd9117085614ec03e93290356118c1ad8158810f13b41a7904505ee1b2433e864f0ca2229403b822f1f3a021c11882a1043d08c63e382a304620cca043c28515ee098c0ed808689db0bdc364867d0ca201dc03a8fd5045d0d3e17b86c90cfa4aa48228a7b17a60d3c1ddc4ef055a0eea1a7c267069e09a203bc2f700ed0f3e4d1890f132e1a144b3432792d2102459a43218ffe239c56f401b8036264209ec321027a274c1e783271c250fd65e18e32812300d44c282990122064e58b83f512cd004e0c980128093212436e804889573ddc77f86691ef50fe627683f8891f43a4422824125350956005801504a911de1508b52832306441149346885f0ce41f989a48817103c205899e851b0a3453243bf996e179465c43bb8f8e00821d1c04b0ff50ca6296848f0a550c0605281cb06010c6605a86d885f30be42e482b0858f07648504109821203c215ed32f0a1907ce15e83bb1cf9075e6a58d4d0772351a0e9cc85078232c2086c33720860652082c39306ca03da07ecc210f221e5c368870f22223f240f98ca6817b00ec25581d2810b02143f740ad8bde368c05683bf1ead02be156802080db01b41634021a0c6076c45880ed01ca03f4252812d0042149405e810508ee151429e854d0d46187c08687b50112)))) (q (q (q (ReplayFast.packedGroup 6 0x57c117806301da07ea031c06d02be08bc0688213041e15b40318023044e0b740b0851b0a4a0ec2113c0c903c32fa41b0407b8fda07843658493047d018e036815f045e0344109820f03ba156445e854715ee058410c851b03da01ec03186830d9901ee25a83370022143c60e8ebc80db01b4109815f049a09e49d1807b00460b5411382b38f262b8498342278f42089c14ac0230b7901ee13c93a304161644135806505e600ec09f81f10e161ccc14a8115062e458c189857f087a15dc14d80090bb201ec3cf429583c60bcc9d1822f0527079c1798a7a84f309e414a827900464e8c14982a9845a0a8e11282fa8527078c2bd4279a7460a5c10582f3027e09e408a831725fe458c254857f06ba0e24672887f128d09e614b82778e2612b2036c277042601b43d0820f02be093449993a3004618fc10782790f261104672926b103a35ac058897884f3080c2b685b1045d01b613b82f300da04542b6820f05020804101826b02be4e8c126844d03020874117808104f216f445c82f884f3094c0f8870b0e66207414f8ea880db0774179856d007609dc31f820f05060a0410081f9042601940af93a3089a09e40f6803f045e08440f392670b8a034c1ea84d30d6201b414980a3046e1c9415192530f120e4c1bd8523186626da151c7ef06f6361a149c1dd038213ac25f8fb900220ff213bc213049a083c140815f04ee0a4c14ac4a300410a4e0af93a32596008c00885bd1d6909de107820104060bcc2b682b104ee11c409782798b12233213bc2f3274609dc2bf855f25520d7c03181e3142109de179822783c608bc0f383068427057c13441f386ba218c75b415f8452057a0ebc283061507463ae8f66839b1d7496241c385ee09e20afc22b26a105560f981d6828f1ca40b2847a828b1bc4173832113560de4113870882530e3c8cd411983c21b2c2ae8622821308447f3806481d3336c058830481b70e5441283430aad0196032892f08122a7206ac2b31fd601bc17f82dc80cb051c109882700ca0354074846f01b60ab40ed8fdd081224d2074c0e901b7036c084802481d3019415684a304e23b4414a84091255035641380e901b6019408c812901aa103c31480250f5622c43a684d881ab04a407480db138624c40a288b1055a453406a8603151d04a606d848508de270c55282ad20c5046641380db02320a440948469090a270c3d0846082530a5441380e9023201940aa850b08c222c42c9812914690556148882701d2036c032815f004a270c2c981291352054c4e484df039a271c3008155057d04a6361904705be04a20afc291104e03a445880d482531d1c3a287a50f321894345878281ab035448a8129208d03560af827701a9057e03281d102531d143cc815f01ab035416640e98046035c01180db13a2076c15684a304e23f7454a8ab1052a11bc76840db823201940748147004624fc55e8299231e103c3a38aa90de604a451f882709121a1406d8ab103860a4a094c2f5104e03a40a38023127e019408c8abd231e1d1c2c586f3081e2aa414c84890d0a04a45588293952a12541514147828e0a4a074c14701d20a4e084893881d3019420480e8839b0a849048fbd059a090416d8fcb04ed03a60e6811900ca1b0c49e8299104e48d4244891505ea0a4c49b8647085a137c074893505b624b4904892b0b9a0cf43db930a85270bd49a3908901b2000c3d481531255084e08c8065081224f20e8c40f147106a615786cb0ae601bc0cfc2dd0352485a08cc10900ca04642008930823316ac0a38109127212844064109881201960328abb0046067a032c11914760bd40cf8119147604244e686b912760744413806515720a64244821305260b3432482db01d2280c26f86031566054c5484293904e2ae48a380d90f5230b45489209155d084e08489cd00ca209c55c8489053224ec0e882a107e22a42032c2af104e067c08489cd1276084c54882f10c260b342f582db01ee019467242138212273435c893b042603dc243907c842726240cfc1471569046608489cd02322a44149893b05fa209a08cc93b0232101c55a4119a08e1d2c37c87470de60b7c49d81d102322ae415486130bd6067c07b411982120b0c4e6410986562a440848147156a09c407b88b1042628ea084c32b152224ec08c8ab510520422195c32b10520cac0a38ab9156a0a5425182ad104e3b44831846f155d0cae07b832d15720cac413432d81ee486449d840d15690cae42a88b114750bf627a82df01321e048eb42139572084c41342a385423b42109d0470e8a1e6449d81d10546057c42a8ab31532181c548419f80462aec49d9219139a209c06d8213033e15c2166ca99081224b2161d235104d07ae0068015043213a20a3c407080a24ea084c40d01ed041e34b8695028e4be457b40fb8c2641541e44035a24608341c58035225604ea01ac20d0ad2448c1c3838b058616ac114820b05ea042413282f705ae1e4c1ae81eb0a9e11dc126847305de00d407d882507f2041c211839d0836343201ac79306ba07ac17784d3059a041c01a8b7908120e741cc89f7144a12ec4dc42ef820e0092166c35d0f2603fc01982cd00e50b864fc89bb14661cdc4f442cd83aa02c4938806b0c861c1c0f78d4483d73b4466d856b03aa0094058927103d634ca084c0430212153c7688cdb01e2) (ReplayFast.packedGroup 6 0x18601b8023002a096c10682a1055a0abc0af835d095e232403082230f3a3b9440380678012103c1d74061849e0054053825b041a15b4150815f008a1544068821905ba27141a88cfa806f11a400a82ad0de2029c12d8039041a07d43828fa70542082409f806502be090401b8223022e1e741ae80610d9e018c9628e7f0eda0d2c7b3841901663204284884d0601018e024802080c30054053825b007207d4385873f0e0a3e9c09f829100ca0c0c0af824100c240649628e7f06963d9c5948419016632048f885d90c06111c19e8a4d0e421d1c38186631fce0c4417140618eaa0054053825b00ca057c1208ee900931d5401c81f50e1a1bbc3828fa705923cac7968cf51cea02e4926841901660c0495e4037802a0ab40ee820d05420abc0af855101a2045c2568049043200da024c15f002a019c2a84037802a096c022824f138a062c1c840218eaa3ba200ac02104260054024938d0042084c00a80370092018c03081d901de03ac064815f2112497c035806d15ee151c63783a109661e4c0e3406d804207640af81e102a208640f6818b075101ae03585a30b52284431a82b680d72b6c4318ed080c70764064806f05fe19cc45586cb02f60b74311406180420764075815f041e18fc499913921120d941c9925f08c206cc11c4049806e0054010821302be01240c482230f3a0c3427240498426005401b804905e6008407580c10192057c11780610d9a049c03d85a30b52024a030c2f302be08bc0688021019201bc17f867304de0adc23f88bf010601841f487c880c30bcc07580cb11a1012601080eb0182057c107863f126601aa01bc0150042084c075815f2746018416a815303b2021c7dc8037041601240c487850a91012606082b322c207bc38686e3045e079c0318a1f1f2605548968666806f07640a980ef01d603240af820f009224cc14081d7072e089401b859d029d0186126815f04264e8c00a802101d6030407780c905e60184024820b052e0c4c4128063031215240bc830d215a065400481570b9a3daa031c22f03ce2342024c0ef02be01241074061901a19cc02b844b0bb50056010821301d603bc064815f00c2018c00a80ab03b2031c0c48223045a059423e81790f3a04fc2328047046201b41ae87a70a621a64225897d0a5e0672036c1d918de01b2063c0210182057c151802102be095411740ab842601840108063002a03ac06080c902be0bcc13b86cd0962168c2d48093045e062405588e28127034415b88bf05ba020c10e8fd70afa188a00ac02101d60304077815f041e0254499913901263e3c03581d921123fdc0d3824724be2bdc00a8a110a9a14fc18f84ae80d7032417986cd0ada08bc068806b02c2146c16e406b9182188a031c0eb02be09340318297095e09dc3c981d900d60624111817900db041c298406b82be0954508406381de03ac0af820f012a24cc10081a703b201aa030c021042603ac060815f00da018c10586330c5e16842d383d701a6191402981d9074a076407780eb00c2031c16e86e5091608ba069c0630b56227a031c021042601b407780eb0192057c10780951266024c03190b50231018e0af82f30ada08bc0318015040a0ada031d13913fe018a036c0ef049a1454309809d00da082c319830f054a1a8c10e836280db03bc0af820f0aba01ae17980498ada0a0c024406783ce1462031c47522cd0126140830b089a0274466402180c60124109806d02be01ac7f580d500ce008c0ed90630aca06ac21480d30446020401085a30b521204222850d148a3baa069c1db035603b40698f8926f5034e011886f15ee151c29f8c6f09661f8c3c984450a1a034a033c21300da0124031806b01aa057c7f5818104461e740d482510d9e0b4c87384810d3e14247f8806708a506a6179815f1fd60c943fc86830afe3baa0c0c2f3042601b4024806300d603540af8feb041608bc1498251211e08642398181167a30d41cd821f08c1035606485ab0ce6035431186cb113d01ae109815f03c606a40358049042601b40af81bb04a2078410d847310c630e20f0c02309662b8411741bb82be2bdc2a3854d070612ca0d4c21302be078c179806b0092084c036815f045e089c128821b08e601ee05589b680d7018c109806d019219cc03586cb0352188a035c21302be078c03682f3009216840af84b500c601bc11780d111b20b742bf830680c7084c031806b05e61e4c010406b8426018c09680ed00da057c09781150092082c064813f03e21c3437181bb04460f0c2c4879d08e2011c03d8231005e087c035407b82be0f5c350807b0a26126457b841d0f7906ee09680ed02be04bc064822f0ed6091c1b0841d04a2086c23980211679018e024815f00c60bcc01182a880c7084c0af81e3009201b40af822f01a2018c2d185a905ba15ea031c06d00c6218c50b410591b229ea031c04902be12d4270815f0426078c031407b83761d3a031c0490b4e1684109806d0192057c11780d105ba0782024c20f00da094c0f8870d0dc644e40fc806500c618fc1b28393020a11842ec8cdb005e0124390871f0b161d0c03d8115184a3b1a03dc4610de24adc2eb406380da084c03182f30f26008411691610f260bcc107913900f607cc23080f719b63b0c20483f3078e23bc1b78d5480c7084c0af806307b6078a031c20f0426)) (q (ReplayFast.packedGroup 6 0x150c0f887070daa1c3437180490ee6368c2ba803680ab001c01a8359083e0adc2b780378a1e12541ac80350a8607c438386d5006e012402a83cf0b2e02c46d14055806a07dc20488408093347401a81f7180e459201bc035001207dc20481c5075e05d2018c4b1005203dc011801d81ae17347b4400f8542003c006801d1f76095a007c5510542029c1b09079001e45a200cc16b0591005e0038163000e00d4107801719b600dc00c8543009244e40188933087e04540cd853b226a251a018c007006a083c02480370032150c0648043002e336c00a822f01a200c410c908f138a011c02a81150336251a02ac035041e0154028880d1da20a1438c84db01b601ea024c037000e00d400c8043002e083c00a824904020a0c140882d0092202403f808102ca1e8403086830ff212e42e740618afe0cdc2878eae809300d4406854319b6083c0fc8065045e018410881e7017a012408a819b2082029411b871f0e861f94193883f0a020f0476640499da200d406d89b6806f001c00b8015004e08bc00c8007006a083c02181fb050a02540138148802f001c00a8017009209a401b8035033614442304037800e00d400a8017009209a40648043041e09241008283050220b401b87a1139601863d0822f0ed607641424037808600d41078201105a09ac2a181f10e161ccc01b880900fa162404081dd022a0a7c40e857f1172260201bc043006a083c100882d045e079c3b580371162227c01a805a806f00d4135854303e21c2c39981dd022a00dc14f405b81b62de2024c017000e00d41078015004e08bc00c804303f64b2c04a8f8f1f320124384894b048e10440ec88208093001c01a8027041e08bc02181fb25960254124820103ce069c0ec85190959006600a8268802f001c01a863f002a001c01a820f004e08bc8388269008603241d392cb012a3e3c7cc80172746086428f913908f6076402480190bb501260218536802f001c013822f03ce005a018caf706c2151c89b4017800e00d4064802702320e9c02192cb012a3e3c13e889e802b08ac003803504b2083c12e822905d20bdc17a80150c7e04ec00b803122720e5443140178276001c01a863f0482005a018c229002a001c01a825904ba04ec31f80650062012421490a9012101261748007006a09641078283049a042c12e813b0c7e07e4120806d006f20fc1e685008063096412e801502760bd417b82e9048200c409c80f70242035a018c229002a096412e813b08060bba00bccdb1da2075401282e10162140200ac015000e096412e8035041e00c4852800f002e081c29d8756806300d410785470a7e2f3c103402182321b2c00b885e802b0bd417b82e904ba090400a8031061200dc07b802102d900de12e8309022a001c01a82f505ee0e1428783370aa500c600a8007006a0964107822905ea0bdc024803110f605241408283030a149428682c509861a8c1ea81c107c206da018c2d704b2097417482f705ea092c01b86f1000e00d41078203049a09ac032854303e21c2c39981f90482016c1c28495085201e40188063053601841c6855280c70a640bb8137079a18f2018c2f50de20bdc1748007006a0964107854303e21c2c39981f904ba0b5c12082e1053a16043a1871f0062006c27b806309e101e621482f50de2001c01a8259041e080c126824b04d6019417b82e90a8607c4385873303f2097416b824109a614340368061053605dc09b8079051e13c439d8ae680f300d40fb406180ca160414c80610e86009432d871f014a0ac411e832f089501b617a86f105ee0ba416b82e1064e16043a1871f0036018c14784f10e6e2c0a031c5d910921b740d089a706aa249a030c58105321d0c45981ce80b704e4617805b012e2c4202dc299247e0b22024c25904520bdc17a80490a1e0522024c25904ba08a417b82f50496005401b84ad000e12c41c290d10ac21b340ee8035041e0a04141804907f231c4262839f098d012617b82f50a1d00de00380350a8607c438386d50c42157401b850f1db20cdc37a8534806f001c01a855d0c4209ac2a181f10e161ccc14f850f066e00c668b811d035d008606b80210e6e0a32010c0f715de10444a74015831a001e00a825b014e01940af824104120a84106856d000e1554010837100c60c8c44d80c302b611fc4ff83512625008600a80070aaa029c12d8039041a07d43828fa70e360a84104813f00ca0c0c0af82410042018c0189019258a39fc1a58f67165210640598c810d76180c2ec91b106021cbc2c587230e063f9c15d85b300f2085a018c79d0bee10a40678451044627fc38b805a80430054106825b18b633ec0e883810399001e00a80a704b600e410681f50e0a3e9c1508209027e01940af8241004200c40038049042a1dbc1b580c31652493420c80b3190246c49588108800f4e0c003403180420dcc00a40078eaa00e467282c91dc2001c1ab4021802a029c12d8039041a07d438686e30542082415682af052201941208037004601840188211044601140108295049e08644e28047009201b4214849501ee035c3b182df21662472036d2c50ee610da010c01504b6029c0af8021203214749ba8a7a8063008c00a80a704b600e40fa870d0ea60a840af879d006201b49628e7f08ce3d9a036c00900d710241d74031827e339480c80311dd1) (ReplayFast.packedGroup 6 0x3400bc00721750006006800704c608a40008017000b3cb41e38da48003005c017800d000e00d413181f500961c3438386e30dd21b54023883f0c7e00f402690b7004601541e580b10ee600044d189a7000a048c17486b5013606fc4ab4055806a368c6cc8535024a1024000404d802e003476d4047805e00d40fa87070daa1c3437187050da2012c00b83591102011c3b9804d1e89012e0068049800e31da023cda11b021f741a04017801a001c1318229002e4d4201cc1e901ed005e003800d002e00e4131800d006a083c01790cb04520f3438587330e1a1b8c6ae8d970a02237c0928d7f02de0a7a01cc039002e003401a802f21961c1c36a8007079a2ffc13182290a0100e600b8035001a0d74107800706fe1cac67c40178072009c00b403d8336007a01cc027005e432c38386d506b20f3489d8d82803f00340038264801f0e14395400d814e003c0068d1c8033083403a400d8032003c053820d0412003406c8e8903fe3dea006c209041a0034053800704ce08a42468467269d0066053800d001e33cc106820903263ca2007c0190072003c00f83b90516341200fc00f055a001c00f803f030e1ca200fc20d003d00e600780070072061c014c03f005100e600683cd1af5003e0078229078a00e400680a707a100e61e6800d0072432c10682090e0e1b546bb92cd1a8d006600c820d001a029c9a74019803200341e283cd191900562778266801b003400a8007030e0104014c2ad0e510036053800d1a3a0f3464c800d801a082401a80a7000e00640148da11d0a012c01e8f6f0a860fda01ec035007a01d4133403d814e00d42668da0805300d400fd1650033082400c80a708ce3a2200cc209079a119c6a74015801a003e0038266801b08a40538073006a029c12f803303ea1c34371800d001e3dec12f8209014e0052007c03522ca003401a80a704be00cc0fa870d0dc60f3412f8209001d003601a80a704be00cc0fa870d0dc608241ac800d1b46005c9348f4106d21dca00bc03522c900361ac8035014e097c01981f50a86082400b800d0032119c6dc8e7901760c544fe805d23c9006638386d50e0a3e9c0538291000e37047318ea3083207f418a89fd230e47942cc81cb015202dc02e4017814e08241ac803504be00cc0fa87070daa1c3437187050da2150c23383cd0682352200ace8905920e8c7b9400f8592366c1d18d4e801b029c6d24007802a001c01a8017014e096c10482af055a0a8400680410446009c3ce800f13b2418429f80190142007c06d82c703b21fa200fc007004e10d400480b51e7224a42734019800e418405a879d004e010401a8019072a00760c1817d013a062c4e2824f019a1bec1a180ff02822b94204800913e610c416d89e6803302740c1817d000e009c020803502b2062c4e286a7010a3d441d984b7112a119c740400f801a088c00a80170542001c05380350a8607c4382871b0ea23dfc36c8bd30a7e01c412b864b056a07ac286838d1d2a25242da8f5a801b0054032801704b60abc15682a10aa20344007801d014e4aa4582800d10b2006492f842918a617b42674019800e00d400f843500b60ca44be400d8aa208440538007006a150c0f8870b0e7e0a44198833300aa14f4006843b20f20ad403080f70032102448e401d801e005c15080150aa203440038035055a0abc032801d0052008c05a81dd072a03440c5803d085227fc1a4832f08fd00f628387f9008e079a014c007002a019400b80a7055e0ab42a8800f0542034400e825b0052063c366803d10b2012488f8429097a086c78a845a8093001c01a804703ce016a014c50f002e0a8400a855101a2096c01e806504120abc15680a7000e003c00e8859009200a40238063059e10c2024d11f085212f410d83431e2a117422d898b0a52091a014c007006a00a421885bd008f09446338fab068e0d14009832f200d00a6004806b17b5007612d80a705220054014803d003a064444f40298046227a00ec015000e084401a801d097a01545bc804701ee10240248024803b001c014803500ce011c00e80f680cf366c1e68f5c80c7001c01a824113ca179c1644061814e011c49082e509560e04689405580120154859896f13220ebc2c98efe80ab145c5854049891225e2023c27f04ea019a01bc1b9062100c61438ce4801f005c15080150aa2034400382ad055e082412d800f04a2093c10c80310e2e063c08b84ad070a043c4e2832f076a176a018c015002e154400380a7006a150c0f887050da2003c15082ad055e082412d8031255200dc7f2925f008e0d741c2838d006a02b409582a70d8215e41ec8d1d24d20cfc79e4047806a150c0f887050da212bc2218359071a00a46838f6122223cda01bc0a725520844003803504b6019400f8fab085230d41a689ff08fe0cbc0538291006a063407b80d709562a1485985e502ce2472018c015002e154400380a7001e0b2c12782510542034410882ad055e0a44032813300620d640c68037008e008c45c80dc808f143c24a82bc806f1bc425880230a4a1434268836d0a660cd405185d504761c7c3a180f701ae4adc5424031800e005c15680150aa2029c01a800f0432093c15082af0412096c25e83591f56107c01880370046458c45c933c806f001c01a8359083e015401b832f008e271201bc359006a))) (q (q (ReplayFast.packedGroup 6 0x3514009802b079a02c472b836f1c750036251800c8027000465d400f800222ea006c0010019001617a8001000601a4174800504ba003c2888fbd000208a40098e4f079a34f2009c0ff081201dc00d400fa16e001e1388510800b04ec000860904ca09041704003801e001c15780050006004c00b802526a1005e00c82a1004e045c0ec93230871004e00082af000a003c001800700261fac07b80170bca396a009c02725da065a007c001000e0abc002820900060ab4150800f0032396c00f8001106a009c0199165003a016c117400f8002396c00f8001055e00140e480070412000c01383851c4e065c4ce802901de069c0ec84e6800f0abc17a8005804a00040038209005a1fac00280f7001e1794009402d8002001c0018e5b000200b41ac82b8805b07dc07b402980022d8a003c007004b000472d8003004e007e1e28015800238d2003c001000e46ca009c001078e3502003c00100060e1400a8e27000e0ab4104801304b600cc00f8e571a8632e459c8e3b01620eb41ec836e803f0004019883522ca0076000838506ba1794256844301fa32bc6fb827b1a71004e0018385002a0ab400381dd04ce010c14484ad092603140da822f0d3e004c1688518802b001c00082f7001b143c19b8e54800f0ab40018007001a088c4458001004e0a84133879d16da00241fa83c51cb500360038003001a096c00c8001045e289c360887c801b001c00182ad05420a44006400f800232b46fa8e3104f634da006c22f042200040328495004611a413382411cb60004713803d001a07dc007400d8de200dc3a3858b0f4a00345218169067a42cc48b400d80020b7c18e85e5051d001e01182ad0542001c00780170bca0032007c9f714b22cd459b8ac910ba0022003c001000608a415682092366000412f8033106a0d742348385000e000401182910de200dc3a683cd1cae32e46fe8e3b01620bb426a87948007003c001801d0002393c65a8e4d1a7a082413d8dfa8007003c00a801f022a0094001888a804b0194157811504be0a4411782112382204485984d70912120c4ed401f8046003c104825f04b6007c02c800320a645642de401f800208bc513801f005e206443e83b304f634ea00fc0011a82395c1e08e42802b005400f82ad0841007e00a825f004600941118003055a007c02c4025802a097c12d8001045e289c97691b4802b005400ec0030051005600a825f052208bc10882af055a0174012401584be008c00a801d0002000c1458049114d007601183950582017c1cb40158046097c12d8291045e08441048065055a00540008cbb0002396c000801706ba20d40008a270b9a20645c1802b1a8900560128a31216627ea007c00f05ea082415782a100ca00740168223013a0054023889f000232d46d7811b1c0237ec1198e4f257e3934018830306ba22bc85b84b9072e1c4493991f1067a0c64381866509cd011e0008cb51c9a01340008e4f07660e5c1758e3e802b007402a800f10720abc06d800f003a00b404f822310720a8415782f500460052016c00110720a8410480f500b600b4157804b219900b665a80471a7900760078839004a0074204840301ed0076000800f04120d7400e8dfb1c9a393c65a8daf257e00b44578b82803b0a4410482af0542018400e80b507f50076157883901b6027c11182a1055e0bd441c801590b23ce400a879d0039018607a883900b61084000883901ea084402d87d3006600941ae80611bf639347278cb5257e10445c1406181ea084441c802500b6017607987d280b70bd447b871703b2091c13340598002389a026c8af070203da00fc025011e11040ef815d081e21aa007c01f055a003c114804d0002227c01180551c9a393c65a83810071015600088dd06fa03dc2f28661077d0136000805500460124713404b8002012a01ec0010606009401e81e503be0c7459c85e30bb242cc7f389fb13aa1c8c33286030d25007e15682a1003e0774026913317a60e5c02084b902261d3a02ac025080e27ba026c001003e0ab415782090097036c6fd8e4d1c9e32d413d8d3c807b00944d790b31371007e000801f055a01941048291004600f41119133072e389c02086d90b7a1784350932902960a9c16f81708093009420481de806300040188e1e807b0004011803314220844713803d1a7a347c64287dd1a82350c69885e504e500f6000803d2226011e00080471bf6393413d8e4e808f000402388dc807b00940ef8099216626ba017c00103a632e200fc0010452001c15682af0412007c017803d11ba32ec0008047823e003413d8da6807b0004012814d145d00be000802f004a02c465d402f8002122414383bf0011007e0008e50802f000472c400f800e0f34006c0011cb5001e6a28001801a01240178001000e00d41e84007801a005c025800d041e007c2a181f10e0a1c9c0038263008600f4007858d00b2000410382f505ee1cac135804704860154026927b1a15015631f8055216e1fdc19b84fc80ab036c0de400f801a083c003800e807b00041e8803d0b36007a026c7a103b61d5c29d8520807b00f4025c00107a100f6003800d04c6099497680470a8607c438287270086000466d82f505d20bdc01e84a10946051493d80f104d60c6c60140478002001c46d403d8002143c19b8c93079a3452000c001005f) (ReplayFast.packedGroup 6 0x1c00d800100060014230801103b2054c6178087006100460028007002a057c00840158006002400d82d50d9615cc03780bf02be067c57b400b81be2c42004c003001a057c004800b000e006c0008003000a1184131801502a612bc617925f052e02540174015800a001c008c0030036008c23093a30cd60162005c0030012057c00580110019002e005862f0036002436581d9002a0f0c2a5401580461b949a840118006000400892ca8017000c000801b0012057c10786cb04c61fb411a85830042481c0058051092605440ec858e8013000c1094007800e000c0028009001f4bb41344009800a000c00d8007001200d400082e905ea003c12e8038801f003c01a8023007200b4120803305c1003e01a82d5001d00260c680078052001c0008003000a00ac10584af08ee218c00440078006001c004ccdb06ea0092003c01b000e014c1224007800a000c00d864510ce000400e8009000e103c425400f841e44e4020400780ae0912000c0012432006a000c007043e005c1058005006a001c00c8003015e0bcc0009163062e118401e4001800a000c00c8007002e082c05782f3006a03ac00a800108c211dc9af88710362003a00bc007003203b40018005041e009c00b812f007e0bcc254801f1f7a105c0d24027835a00aa00bc003000a005c44f401f85e600ea00bc7a108c20032003c01901d6000c002822b04520bdc12e8007006a082c63790250086005c022801f08be09148858048803f00d416b80d9003e0f1c0134045800a02ba00bc0350051001e00c825d05ee0ba416b80eb0006001400b8469041e1cac003803f800a02bc00c401780060014019801701c211b201cc20f0e56010200bc01900060bdc115800503b63fac10787a10ab221e400b401980060064134401b800a227a00bc20f227233ec2308039002d0066001800500360062003c367000d006e1d3813b094a127c00e83d2803308ac00d80350031006e00182650f7e403491d82f700361b3417482f50452088411582d7000a083c01f80450ada011c14181d705561a8c0464047a27233ec021c461142d00fe23480e3000f03dc003816c807703dc23080368037000c0ed8103000a0c2409a885302024292003c03b01ee035c448828d1efa404c3a5874315de1be439a848e8007029c1068002800b013402580050086006c0038263008e0934239804f044600fc00285a90b46001c3c981e302ca13bc0a3817902fe152416c90ad03460224094404f800e001400d8793006a011c9d1857a801f15fc0074047800e00142d5801b009a1e4c01a803d04c6012c0278223008e0f0c3b8802f0ba5011e0278223000e00142d5801b0f2600d401e804704c5013e003800500361e4c01a85a90b46098c11780d10209013610580048097006c003826880870014003801b04d2039402192970f26098c2d185a90416012c097812d09460f7402693a3062e458c2bf8058809b00142d485a3000e098c2d580350f26174c01783c3045e1dac15b404b8036001c1318043252e00142d580350f263fac16e8bed0062174c18b916313ca0162023c5d30f3a00c2021c005000e00d43c9803d804a000600b800104d1006e00280350f2600661149350800f0834002c01b0f26000c10780050086001c0238019101202541179071179602547c780ef0936173c25084b5070a0fac3f6849122ea043401e401980861e4c0018005000e12d4023849b094211a400c82850b9e0126287802e808f1e4c001863f000d006e3c9801a803300640048c1708220eba021c829000f1e4c0034001800204f2020c00104d900f60008142806f00041db4033800201a2018c001112d00be0008432805b0004304402b80021faa014c001238d009e0008e1a804b0004705401f800234ca00bc0011c2d003e0008e1e800f001c0028003041e003c00f801704d202544048bcb002e083c13488091422025407783850a9e080423d81a70432076401240178002005c11182852365005e00b8a10804b26341fc401f8006001c002801f004a0004107826901de039c1ca851110e60864045821d004e036c72783b31c7d009e0ec813107c50096001801f000e00141cb8001044614441348043004a008c1a9927b03ce23ac7278e3f078234f2012c0011c4e00040348172803f0e5c0028a11001e000c10780070082007c404809d04c2075c2a7401f800a28440018007002f078c134400f800200140018cdb001e007c1118d33002e00040158e151c2e156c1c28e0d076e132a00fca11004e005a007c003000a001c00f8223001d007e1078a11003e202404f809d04c2075c288401f8002284470480011da214441db80db009e008c52740078006001c1078005003604b409780ed01ca007c0148589004900a607280ed025e04b41078a110ed600964398390803f03b401381111421006e001800504d1001e0018007000201a485b400585ee0012006c0011c310016002800d0942129c001820f05ea077400d825d17d2007c28180170022145200fc4a709260a2402181b501f6156429d90388037000c002801b00190076000845704c9006e17a849b094211a416b800104ca10a400c850f0bbd006660b86c50012257c80984f301f10036002800304dd001617a8001000a000c114800d2365005e0008e17078a382a006c00d070a003c04883d90002)) (q (ReplayFast.packedGroup 2 0xc004800f000a000c0048001001a00d400380f7045208ac0198979001603a2006c0350c7d0006004800525da000c1348009006a006c0008003000a0bd4006819904ba124c29d820f040e15749ac400d8456002401a8005000e03dc0018037000a001c00080030386004c08e82c88013000c00680150012) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27110 : (runProg 6 (evenMask 217) (s27110,get4 s27110 0) p27110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h58 h68 h84 h86 h88 h90 h104 h106 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4038 u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z5016,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6190 u82 82),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u63 Z3024 63),(R Z7197 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4482,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨Z2254,(R (R Z6712 u58 58) u122 122),Z2254,Z2254⟩,⟨Z3227,Z7390,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4740 u72 72) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5704,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,(R Z6858 u68 68),Z2384,Z2384⟩,⟨Z3465,(R (R Z7732 u58 58) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z710,(R Z4879 u72 72),Z710,Z710⟩,⟨(R u40 Z1837 40),(R (R Z5847 u106 106) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2623 113),Z7007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4110 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5046,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2125,(R (R Z6290 u58 58) u122 122),Z2125,Z2125⟩,⟨Z3071,(R Z7244 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4568,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5463 u87 87) u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2285,(R Z6744 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3254 127),Z7588,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z581,(R (R Z4761 u72 72) u106 106),Z581,Z581⟩,⟨Z1712,(R (R Z5737 u96 96) u106 106),Z1712,Z1712⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3539,Z7761,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R Z4900 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,(R Z5954 u68 68),Z1913,Z1913⟩,⟨(R u84 Z2682 84),Z7034,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4178 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5116 u96 96),Z1235,Z1235⟩,⟨(R Z2159 u58 58),(R (R Z6567 u58 58) u122 122),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3122,(R Z7268 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u1 Z424 1),(R Z4656 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨Z2329,(R (R (R Z6778 u58 58) u68 68) u122 122),Z2329,Z2329⟩,⟨(R u63 Z3272 63),Z7650,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R (R Z4827 u72 72) u96 96),Z618,Z618⟩,⟨Z1789,Z5767,Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R Z6914 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3613,Z7794,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4955 u87 87) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1934 38),(R (R (R Z6027 u58 58) u68 68) u122 122),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),Z7105,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3882⟩⟩,⟨⟨⟨Z152,Z4432,Z152,Z152⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5150 u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2237,Z6680,Z2237,Z2237⟩,⟨Z3175,Z7322,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4698 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5653 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2355,(R Z6835 u68 68),Z2355,Z2355⟩,⟨Z3352,Z7692,Z3352,Z3352⟩⟩,⟨⟨Z671,(R (R Z4853 u72 72) u96 96),Z671,Z671⟩,⟨Z1821,(R Z5787 u120 120),Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R (R Z6981 u58 58) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3679,Z7837,Z3679,Z3679⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4992,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2019,Z6090,Z2019,Z2019⟩,⟨(R (R Z2855 u87 87) u120 120),Z7147,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5020,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6202 u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z3035 63),(R Z7227 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4496,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1389,(R Z5191 u120 120),Z1389,Z1389⟩,⟨Z2258,(R Z6719 u68 68),Z2258,Z2258⟩,⟨(R u63 Z3233 63),(R (R Z7397 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4745 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5709 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2397 u106 106),(R Z6871 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3491,Z7738,Z3491,Z3491⟩⟩,⟨⟨Z715,(R (R Z4883 u72 72) u106 106),Z715,Z715⟩,⟨Z1852,(R (R Z5851 u106 106) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2634 113),Z7012,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3762⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5051 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2133 u106 106),Z6407,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3095 u58 58),(R Z7248 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4580 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u84 Z1429 84),(R Z5472 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2289 u106 106),(R (R Z6752 u68 68) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3259 127),Z7635,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z588,(R Z4767 u72 72),Z588,Z588⟩,⟨(R u38 Z1729 38),(R Z5743 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2496,Z6896,Z2496,Z2496⟩,⟨Z3555,Z7766,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z742 79),(R Z4906 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R (R Z5962 u68 68) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u84 Z2689 84),(R Z7041 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4320 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1262 90),Z5128,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨(R u63 Z3128 63),(R (R (R Z7282 u58 58) u82 82) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4664 u106 106) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R Z5605 u96 96) u120 120),Z1490,Z1490⟩,⟨Z2342,(R Z6790 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3293 127),Z7663,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4834 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1799,(R (R Z5771 u106 106) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2532 113),Z6923,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3617,Z7806,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z762 15),(R Z4961 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6034 u82 82),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2750,Z7116,Z2750,Z2750⟩,Z3886⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4446,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z5156,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2242,(R (R Z6688 u58 58) u122 122),Z2242,Z2242⟩,⟨Z3197,Z7344,Z3197,Z3197⟩⟩,⟨⟨Z496,(R Z4710 u120 120),Z496,Z496⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5661 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u38 Z2359 38),(R Z6840 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3378,(R (R Z7696 u58 58) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R Z4857 u72 72) u96 96),Z689,Z689⟩,⟨(R u40 Z1825 40),(R Z5832 u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2570 113),Z6990,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3716,(R (R Z7842 u58 58) u122 122),Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5000,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R (R Z6099 u58 58) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z7165,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5036 u106 106),Z1023,Z1023⟩,⟨(R u40 Z2050 40),(R Z6226 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3050 127),(R Z7233 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,(R Z4504 u120 120),Z249,Z249⟩,⟨Z1394,(R (R Z5440 u87 87) u120 120),Z1394,Z1394⟩,⟨Z2262,(R Z6726 u68 68),Z2262,Z2262⟩,⟨(R u63 Z3244 63),(R (R Z7452 u58 58) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4749 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R Z5715 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6876 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3498,Z7744,Z3498,Z3498⟩⟩,⟨⟨Z719,(R (R Z4887 u72 72) u106 106),Z719,Z719⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5860 u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2647,Z7025,Z2647,Z2647⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4146 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R Z5055 u120 120),Z1141,Z1141⟩,⟨Z2140,Z6534,Z2140,Z2140⟩,⟨Z3107,(R Z7254 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u40 Z366 40),Z4628,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1436 90),(R Z5498 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2294 u106 106),(R (R Z6756 u68 68) u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3264,Z7640,Z3264,Z3264⟩⟩,⟨⟨Z607,(R (R Z4803 u72 72) u87 87),Z607,Z607⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5748 u96 96),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2504 u104 104),(R Z6901 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3578,Z7771,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z746 79),Z4911,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5994 u68 68),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2707 49),(R Z7050 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4344 u87 87) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),Z5136,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2217,(R (R Z6599 u58 58) u122 122),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R (R (R Z7286 u58 58) u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,Z5615,Z1496,Z1496⟩,⟨Z2347,(R Z6816 u68 68),Z2347,Z2347⟩,⟨Z3318,(R (R Z7681 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4842 u72 72) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1811,(R Z5776 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2536 113),Z6960,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3637,(R (R Z7811 u58 58) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R Z4965 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1942 38),Z6054,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u86 Z2797 86),Z7123,(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨Z194,Z4456,Z194,Z194⟩,⟨Z1355,(R Z5174 u106 106),Z1355,Z1355⟩,⟨Z2246,(R (R Z6699 u58 58) u122 122),Z2246,Z2246⟩,⟨Z3201,Z7358,Z3201,Z3201⟩⟩,⟨⟨(R Z507 u106 106),Z4720,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u86 Z1535 86),(R Z5669 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2363 38),(R Z6845 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3432,Z7723,Z3432,Z3432⟩⟩,⟨⟨Z694,(R Z4862 u72 72),Z694,Z694⟩,⟨(R u40 Z1829 40),(R Z5836 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2595 49),Z6995,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3724,(R (R Z7847 u58 58) u122 122),Z3724,Z3724⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5006 u96 96),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6132,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2953 113),(R (R Z7171 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),(R Z5041 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2107,(R (R (R Z6232 u58 58) u82 82) u122 122),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R (R (R Z7237 u58 58) u82 82) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4542 u96 96) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1413,(R (R Z5451 u87 87) u120 120),Z1413,Z1413⟩,⟨Z2275,(R (R (R Z6730 u58 58) u68 68) u122 122),Z2275,Z2275⟩,⟨(R u127 Z3250 127),Z7567,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z573,(R Z4756 u72 72),Z573,Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5732 u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6881 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,Z7755,Z3506,Z3506⟩⟩,⟨⟨Z723,(R Z4892 u72 72),Z723,Z723⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R Z2671 u20 20),Z7029,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1151 u24 24),(R Z5092 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2147,Z6558,Z2147,Z2147⟩,⟨(R Z3118 u122 122),(R Z7262 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4640 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1455,(R (R Z5506 u87 87) u120 120),Z1455,Z1455⟩,⟨Z2318,(R (R Z6762 u68 68) u82 82),Z2318,Z2318⟩,⟨(R u63 Z3268 63),Z7644,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z614,(R (R Z4809 u72 72) u87 87),Z614,Z614⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5752 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2524 49),(R Z6908 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,Z7784,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z751 79),(R Z4918 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),(R Z6018 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2731 113),Z7066,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4368 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1315 90),(R (R Z5145 u96 96) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2224,Z6624,Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R (R (R Z7291 u58 58) u82 82) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,Z4686,Z459,Z459⟩,⟨Z1503,(R Z5647 u120 120),Z1503,Z1503⟩,⟨Z2351,(R Z6820 u68 68),Z2351,Z2351⟩,⟨Z3324,(R (R Z7686 u58 58) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),(R Z4848 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,(R Z5783 u120 120),Z1815,Z1815⟩,⟨Z2541,Z6977,Z2541,Z2541⟩,⟨Z3644,(R (R Z7816 u58 58) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z788 79),Z4987,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4464,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1364,(R Z5180 u120 120),Z1364,Z1364⟩,⟨Z2250,(R (R Z6707 u58 58) u122 122),Z2250,Z2250⟩,⟨Z3217,Z7368,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z519 15),(R Z4733 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1545 90),(R (R Z5690 u106 106) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2367,(R Z6851 u68 68),Z2367,Z2367⟩,⟨Z3456,Z7727,Z3456,Z3456⟩⟩,⟨⟨Z702,(R Z4866 u72 72),Z702,Z702⟩,⟨Z1833,(R Z5842 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2609 49),Z6999,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3737,(R (R Z7851 u58 58) u122 122),Z3737,Z3737⟩⟩,⟨⟨Z917,(R Z5010 u96 96),Z917,Z917⟩,⟨(R u40 Z2038 40),Z6158,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2961 u122 122),(R Z7180 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4040 u72 72) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z5017,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6194 u82 82),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u63 Z3025 63),(R (R (R Z7201 u58 58) u82 82) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R Z5187 u120 120),Z1382,Z1382⟩,⟨Z2255,(R Z6713 u68 68),Z2255,Z2255⟩,⟨(R Z3228 u122 122),(R (R Z7391 u58 58) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4741 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5705 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2390,(R Z6861 u68 68),Z2390,Z2390⟩,⟨Z3467,Z7733,Z3467,Z3467⟩⟩,⟨⟨Z712,(R (R Z4880 u72 72) u120 120),Z712,Z712⟩,⟨Z1838,(R Z5848 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2624 113),(R (R Z7008 u58 58) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4112 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5047,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2128,(R (R Z6292 u58 58) u122 122),Z2128,Z2128⟩,⟨Z3091,(R Z7245 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨(R u90 Z1423 90),(R (R Z5466 u87 87) u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2286,(R Z6746 u68 68),Z2286,Z2286⟩,⟨(R u127 Z3255 127),Z7603,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z582,(R Z4764 u72 72),Z582,Z582⟩,⟨(R u38 Z1723 38),(R Z5739 u96 96),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2477,Z6890,Z2477,Z2477⟩,⟨Z3540,(R (R Z7762 u58 58) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4901 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1917,(R Z5956 u68 68),Z1917,Z1917⟩,⟨(R u84 Z2683 84),(R (R Z7035 u58 58) u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4180 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1259 u26 26),Z5125,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,(R (R Z6568 u58 58) u122 122),Z2189,Z2189⟩,⟨(R Z3123 u122 122),(R Z7269 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4660 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z5598 u96 96),Z1471,Z1471⟩,⟨Z2330,(R Z6782 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3273 63),(R (R Z7651 u58 58) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4828 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,(R Z5768 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2529 113),(R Z6915 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3614,(R (R Z7795 u58 58) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R Z4956 u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R (R Z6028 u58 58) u68 68) u122 122),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2743 113),Z7108,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3883⟩⟩,⟨⟨⟨Z156,Z4438,Z156,Z156⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),Z5152,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2238,Z6684,Z2238,Z2238⟩,⟨Z3177,Z7330,Z3177,Z3177⟩⟩,⟨⟨Z486,(R Z4700 u120 120),Z486,Z486⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5656 u96 96) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u38 Z2356 38),(R Z6836 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3357,Z7693,Z3357,Z3357⟩⟩,⟨⟨Z676,(R (R Z4854 u72 72) u96 96),Z676,Z676⟩,⟨Z1822,(R Z5819 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2548 49),Z6982,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3697,Z7838,Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4994,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨Z2870,Z7159,Z2870,Z2870⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5032,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 Z2047 40),(R Z6204 u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3037 63),(R Z7228 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨Z2259,(R Z6720 u68 68),Z2259,Z2259⟩,⟨(R u63 Z3237 63),Z7412,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z5710 u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2398 u102 102),(R (R (R Z6873 u58 58) u68 68) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3493,(R (R Z7740 u58 58) u122 122),Z3493,Z3493⟩⟩,⟨⟨Z716,(R (R Z4884 u72 72) u106 106),Z716,Z716⟩,⟨Z1858,(R Z5852 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2635 113),Z7014,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5052,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2134 u106 106),Z6418,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,(R Z7249 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4584,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1430,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1430,Z1430⟩,⟨(R Z2290 u106 106),(R (R Z6753 u68 68) u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3260 127),Z7637,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z590,(R (R Z4800 u72 72) u87 87),Z590,Z590⟩,⟨(R u38 Z1730 38),(R (R Z5744 u96 96) u120 120),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2501 u104 104),Z6897,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3572,(R (R Z7767 u58 58) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),Z4908,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R Z5964 u68 68) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u84 Z2693 84),(R Z7042 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4324 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1264 90),(R Z5131 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2212,Z6594,Z2212,Z2212⟩,⟨(R u63 Z3137 63),(R Z7283 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4668 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z5607 u96 96),Z1491,Z1491⟩,⟨Z2343,(R Z6807 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3296 127),Z7665,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4836 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1800,(R Z5772 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2533 113),Z6924,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3618,(R (R Z7807 u58 58) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),(R Z4962 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6036 u82 82),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2753,(R (R Z7117 u58 58) u122 122),Z2753,Z2753⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4448,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨Z2243,Z6694,Z2243,Z2243⟩,⟨(R Z3198 u58 58),(R (R Z7352 u58 58) u122 122),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4712 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1532 90),Z5664,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2360,(R Z6842 u68 68),Z2360,Z2360⟩,⟨Z3397,Z7708,Z3397,Z3397⟩⟩,⟨⟨Z690,(R (R Z4858 u72 72) u96 96),Z690,Z690⟩,⟨Z1826,Z5833,Z1826,Z1826⟩,⟨(R u113 Z2573 113),(R (R Z6991 u58 58) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3718,Z7844,Z3718,Z3718⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5001,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R (R Z6100 u58 58) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z7166 u58 58) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,(R Z5038 u106 106),Z1037,Z1037⟩,⟨Z2083,(R Z6228 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z7234 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4506,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1400,(R Z5441 u87 87),Z1400,Z1400⟩,⟨Z2264,(R Z6727 u68 68),Z2264,Z2264⟩,⟨(R u63 Z3247 63),(R (R Z7460 u58 58) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z562,(R Z4750 u72 72),Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5716 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6877 u58 58) u68 68) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3500,Z7745,Z3500,Z3500⟩⟩,⟨⟨Z720,(R (R Z4888 u72 72) u106 106),Z720,Z720⟩,⟨(R Z1868 u68 68),(R Z5861 u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2664,(R (R Z7026 u58 58) u122 122),Z2664,Z2664⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5056,Z1142,Z1142⟩,⟨Z2141,Z6540,Z2141,Z2141⟩,⟨Z3114,(R Z7255 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z374 u24 24),Z4632,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u84 Z1440 84),(R (R Z5500 u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2295,(R (R Z6758 u68 68) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3265 63),Z7641,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z610,(R (R (R Z4806 u72 72) u87 87) u106 106),Z610,Z610⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5749 u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2505 u104 104),(R Z6905 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3585,Z7774,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),Z4913,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5998 u68 68),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2718 49),(R Z7051 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4352 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1271 90),(R Z5138 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2218,(R (R Z6600 u58 58) u122 122),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z7288 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R Z5634 u106 106),Z1497,Z1497⟩,⟨Z2348,(R (R (R Z6817 u58 58) u68 68) u122 122),Z2348,Z2348⟩,⟨Z3319,Z7682,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z648 79),(R Z4845 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,Z5777,Z1812,Z1812⟩,⟨(R u113 Z2537 113),Z6972,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3639,Z7813,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z767 15),Z4979,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1943 38),Z6062,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7125,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4458 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z5175 u106 106) u120 120),Z1356,Z1356⟩,⟨Z2247,Z6702,Z2247,Z2247⟩,⟨(R Z3202 u58 58),Z7360,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z512,(R Z4724 u120 120),Z512,Z512⟩,⟨Z1536,Z5670,Z1536,Z1536⟩,⟨Z2364,(R Z6846 u68 68),Z2364,Z2364⟩,⟨Z3434,Z7724,Z3434,Z3434⟩⟩,⟨⟨Z695,(R Z4863 u72 72),Z695,Z695⟩,⟨(R u40 Z1830 40),(R Z5839 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2596 49),Z6996,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3725,(R (R Z7848 u58 58) u122 122),Z3725,Z3725⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5007 u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6138,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2955 113),(R (R Z7172 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),Z5043,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,Z6264,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z7238 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4544 u96 96) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5452 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2276,(R (R Z6731 u68 68) u82 82),Z2276,Z2276⟩,⟨(R u127 Z3251 127),Z7579,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z576,(R (R Z4757 u72 72) u96 96),Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5734 u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6882 u58 58) u68 68) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R (R Z7758 u58 58) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z726 15),(R Z4894 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),(R Z5869 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2672 u20 20),(R (R Z7030 u58 58) u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R (R Z5099 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2149,Z6562,Z2149,Z2149⟩,⟨(R Z3119 u122 122),(R Z7263 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4644,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1456,(R (R Z5507 u87 87) u120 120),Z1456,Z1456⟩,⟨Z2319,(R (R (R (R Z6763 u58 58) u68 68) u82 82) u122 122),Z2319,Z2319⟩,⟨(R u63 Z3269 63),Z7647,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1765,Z5763,Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R Z6909 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3595,Z7788,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z752 79),Z4919,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1931 38),(R Z6022 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2732 113),(R (R Z7067 u58 58) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3879⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4422,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u90 Z1317 90),(R Z5146 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2229,(R (R Z6627 u58 58) u122 122),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R (R Z7292 u58 58) u82 82) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,Z4688,Z472,Z472⟩,⟨Z1504,Z5648,Z1504,Z1504⟩,⟨Z2352,(R (R (R Z6828 u58 58) u68 68) u122 122),Z2352,Z2352⟩,⟨Z3325,(R (R Z7687 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4849 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5784,Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3649,(R (R Z7817 u58 58) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z791 79),(R Z4988 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1978 40),Z6072,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2826 63),Z7133,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4468,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,Z5181,Z1366,Z1366⟩,⟨Z2251,(R (R Z6708 u58 58) u122 122),Z2251,Z2251⟩,⟨Z3223,(R (R Z7369 u58 58) u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4736 u72 72) u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1546 86),(R Z5691 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2368 38),(R Z6853 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3458,Z7728,Z3458,Z3458⟩⟩,⟨⟨Z704,(R Z4867 u72 72),Z704,Z704⟩,⟨Z1834,(R Z5843 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2610 49),(R (R Z7000 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3738,(R (R Z7852 u58 58) u122 122),Z3738,Z3738⟩⟩,⟨⟨Z934,(R Z5011 u96 96),Z934,Z934⟩,⟨(R u40 Z2039 40),Z6162,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3018,(R Z7183 u82 82),Z3018,Z3018⟩,(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4042 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z953 84),(R Z5018 u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6196 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3030 63),(R Z7216 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4490,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z5189,Z1383,Z1383⟩,⟨Z2256,(R (R Z6714 u68 68) u82 82),Z2256,Z2256⟩,⟨(R Z3229 u122 122),Z7395,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4743 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5706 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R (R Z6862 u58 58) u68 68) u122 122),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3488,Z7735,Z3488,Z3488⟩⟩,⟨⟨Z713,(R Z4881 u72 72),Z713,Z713⟩,⟨Z1846,(R Z5849 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2632 113),Z7010,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5048 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2130 u106 106),Z6318,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3092 u58 58),(R Z7246 u82 82),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z308 15),Z4574,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1424 90),(R Z5467 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2287,(R (R (R Z6747 u58 58) u68 68) u122 122),Z2287,Z2287⟩,⟨(R u127 Z3257 127),Z7608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z585,(R (R Z4765 u72 72) u120 120),Z585,Z585⟩,⟨Z1726,(R (R Z5740 u96 96) u120 120),Z1726,Z1726⟩,⟨Z2492,Z6891,Z2492,Z2492⟩,⟨Z3542,Z7764,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4902 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),(R Z5958 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2687,(R (R Z7036 u58 58) u122 122),Z2687,Z2687⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4184,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1260 u26 26),Z5126,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨Z3124,(R Z7270 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4661 u106 106) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R (R Z5601 u96 96) u106 106),Z1480,Z1480⟩,⟨Z2338,(R Z6783 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3274 63),Z7657,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4831 u72 72) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1797,(R Z5769 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2530 113),(R (R (R Z6916 u58 58) u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R (R Z7796 u58 58) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4959 u87 87) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6030,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2744 113),Z7110,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3884⟩⟩,⟨⟨⟨Z159,Z4440,Z159,Z159⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5153,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2240,(R (R Z6686 u58 58) u122 122),Z2240,Z2240⟩,⟨Z3186,Z7332,Z3186,Z3186⟩⟩,⟨⟨(R u90 Z488 90),Z4704,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5659 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u38 Z2357 38),(R (R (R Z6838 u58 58) u68 68) u122 122),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3359,Z7694,Z3359,Z3359⟩⟩,⟨⟨Z677,(R (R Z4855 u72 72) u96 96),Z677,Z677⟩,⟨(R u40 Z1823 40),(R (R Z5820 u106 106) u120 120),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2551 49),Z6984,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3703,(R (R Z7839 u58 58) u122 122),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4995 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z6096,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2871 40),(R (R Z7162 u58 58) u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5033 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 Z2048 40),(R Z6216 u82 82),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3045 127),(R Z7229 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4500,Z244,Z244⟩,⟨Z1392,(R (R Z5432 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2260,(R Z6721 u68 68),Z2260,Z2260⟩,⟨(R u63 Z3238 63),Z7444,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4747 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z5713 u96 96),Z1629,Z1629⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6874 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨Z717,(R (R Z4885 u72 72) u106 106),Z717,Z717⟩,⟨(R Z1865 u104 104),(R Z5857 u120 120),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2636 113),(R (R Z7015 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4140,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5053,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2137,(R (R Z6446 u58 58) u122 122),Z2137,Z2137⟩,⟨(R Z3097 u58 58),(R Z7251 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4588,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5492 u87 87) u106 106),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2291 u106 106),(R (R Z6754 u68 68) u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3261 127),Z7638,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z595,(R (R Z4801 u72 72) u87 87),Z595,Z595⟩,⟨Z1736,(R Z5746 u96 96),Z1736,Z1736⟩,⟨(R Z2502 u104 104),Z6899,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3575,(R (R Z7768 u58 58) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),Z4909,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z5990 u68 68),Z1923,Z1923⟩,⟨(R Z2694 u120 120),(R Z7043 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4332 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1265 90),Z5134,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2214,Z6596,Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R Z7284 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4672 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R Z5610 u106 106),Z1494,Z1494⟩,⟨Z2344,(R Z6808 u68 68),Z2344,Z2344⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7666 u58 58) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4838 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z5773 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z6930,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,Z7808,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4963 u87 87) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6042,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u38 Z2767 38),Z7118,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3903⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4452,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1344,(R Z5169 u120 120),Z1344,Z1344⟩,⟨Z2244,Z6696,Z2244,Z2244⟩,⟨(R Z3199 u58 58),Z7354,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u90 Z499 90),Z4714,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1533 90),(R Z5665 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2361,(R Z6843 u68 68),Z2361,Z2361⟩,⟨Z3417,Z7710,Z3417,Z3417⟩⟩,⟨⟨Z691,(R Z4860 u72 72),Z691,Z691⟩,⟨Z1827,Z5834,Z1827,Z1827⟩,⟨(R (R Z2593 u82 82) u122 122),Z6992,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3719,(R (R Z7845 u58 58) u122 122),Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5002 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z6102 u82 82),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z7168,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z5039 u106 106) u120 120),Z1038,Z1038⟩,⟨Z2084,(R (R (R Z6230 u58 58) u82 82) u122 122),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z7235 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4512,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1401,(R Z5442 u87 87),Z1401,Z1401⟩,⟨Z2273,(R Z6728 u68 68),Z2273,Z2273⟩,⟨(R u127 Z3248 127),(R (R Z7485 u58 58) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z565,(R (R Z4753 u72 72) u87 87),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6879 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3501,Z7746,Z3501,Z3501⟩⟩,⟨⟨Z721,(R Z4890 u72 72),Z721,Z721⟩,⟨(R (R Z1869 u68 68) u104 104),Z5862,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2669 u20 20),Z7027,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R Z5089 u87 87),Z1145,Z1145⟩,⟨Z2143,Z6552,Z2143,Z2143⟩,⟨Z3116,(R (R (R Z7256 u58 58) u82 82) u122 122),Z3116,Z3116⟩⟩,⟨⟨Z406,Z4634,Z406,Z406⟩,⟨Z1447,(R (R Z5503 u87 87) u120 120),Z1447,Z1447⟩,⟨Z2316,(R (R Z6759 u68 68) u82 82),Z2316,Z2316⟩,⟨(R u63 Z3266 63),(R (R Z7642 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4807 u72 72) u87 87),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1761 u102 102),(R (R Z5750 u96 96) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2509 49),(R Z6906 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3589,(R (R Z7775 u58 58) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),Z4916,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6000 u68 68),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u49 Z2719 49),(R (R (R Z7052 u58 58) u82 82) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4356 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R (R Z5141 u96 96) u106 106),Z1280,Z1280⟩,⟨Z2219,Z6612,Z2219,Z2219⟩,⟨(R u127 Z3154 127),(R (R (R Z7289 u58 58) u82 82) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4682 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R (R Z5635 u106 106) u120 120),Z1499,Z1499⟩,⟨Z2349,(R Z6818 u68 68),Z2349,Z2349⟩,⟨Z3320,Z7683,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4846 u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,(R Z5780 u120 120),Z1813,Z1813⟩,⟨(R u113 Z2538 113),Z6973,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3641,(R (R Z7814 u58 58) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z768 15),(R Z4980 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1944 38),Z6064,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2806,Z7126,Z2806,Z2806⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4460 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1357,(R Z5176 u106 106),Z1357,Z1357⟩,⟨Z2248,(R (R Z6705 u58 58) u122 122),Z2248,Z2248⟩,⟨(R Z3203 u58 58),(R (R Z7361 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4726 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5671,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2365 38),(R (R (R Z6847 u58 58) u68 68) u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3437,Z7725,Z3437,Z3437⟩⟩,⟨⟨Z696,(R Z4864 u72 72),Z696,Z696⟩,⟨(R u40 Z1831 40),(R (R Z5840 u106 106) u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3733,Z7849,Z3733,Z3733⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5008 u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6140,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2956 113),(R Z7178 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),(R Z5044 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2121,Z6276,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z7240 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4548 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2277,(R Z6737 u68 68),Z2277,Z2277⟩,⟨(R u127 Z3252 127),Z7585,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R Z4758 u72 72),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6883 u58 58) u68 68) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3521,Z7759,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4898 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z5870 u120 120),Z1911,Z1911⟩,⟨(R Z2673 u20 20),Z7032,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),(R Z5100 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,Z6564,Z2151,Z2151⟩,⟨(R Z3120 u122 122),(R (R (R Z7264 u58 58) u82 82) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4648,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z5508 u87 87),Z1464,Z1464⟩,⟨Z2326,(R Z6770 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3270 63),Z7648,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4811 u72 72) u87 87),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R u113 Z2526 113),(R Z6912 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3598,Z7792,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z753 79),Z4920,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1932 38),(R Z6024 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2733 113),Z7071,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3880⟩⟩,⟨⟨⟨Z146,(R Z4428 u96 96),Z146,Z146⟩,⟨(R u90 Z1320 90),(R Z5147 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,(R (R Z6670 u58 58) u122 122),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7297,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4692,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,(R Z5650 u120 120),Z1510,Z1510⟩,⟨(R u38 Z2353 38),(R Z6829 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3328,Z7688,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4851 u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨(R u49 Z2544 49),Z6979,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3651,Z7835,Z3651,Z3651⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4990,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2015,Z6084,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z7136 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4474,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨Z2252,(R (R Z6710 u58 58) u122 122),Z2252,Z2252⟩,⟨(R Z3225 u122 122),Z7375,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4738 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,(R Z6854 u68 68),Z2377,Z2377⟩,⟨Z3460,(R (R Z7729 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z706,(R (R Z4876 u72 72) u106 106),Z706,Z706⟩,⟨(R u40 Z1835 40),(R (R Z5844 u106 106) u120 120),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2621 113),Z7001,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3739⟩,⟨⟨(R Z940 u20 20),(R Z5014 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2040 40),Z6164,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3019 63),(R Z7186 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4034 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u87 87),Z5019,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6200 u82 82),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3031 63),(R Z7217 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4492,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z5190 u120 120),Z1388,Z1388⟩,⟨Z2257,(R Z6718 u68 68),Z2257,Z2257⟩,⟨(R u63 Z3232 63),(R (R Z7396 u58 58) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4744 u72 72) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5707,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6870 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3489,Z7736,Z3489,Z3489⟩⟩,⟨⟨Z714,(R Z4882 u72 72),Z714,Z714⟩,⟨Z1847,(R (R Z5850 u106 106) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2633 113),Z7011,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1112 86),Z5050,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2131 u106 106),(R (R Z6346 u58 58) u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u58 58),(R (R (R Z7247 u58 58) u82 82) u122 122),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4576,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1428 84),(R (R Z5470 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2288,(R (R Z6748 u68 68) u82 82),Z2288,Z2288⟩,⟨(R u127 Z3258 127),Z7633,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z587,(R Z4766 u72 72),Z587,Z587⟩,⟨Z1727,(R Z5741 u96 96),Z1727,Z1727⟩,⟨Z2493,Z6893,Z2493,Z2493⟩,⟨Z3553,(R (R Z7765 u58 58) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z741 15),(R Z4903 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R Z5960 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u84 Z2688 84),(R Z7037 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4188,Z88,Z88⟩,⟨Z1261,(R Z5127 u96 96),Z1261,Z1261⟩,⟨Z2197,Z6572,Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R (R (R Z7271 u58 58) u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4663 u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,(R Z5604 u96 96),Z1482,Z1482⟩,⟨Z2339,(R Z6789 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3291 127),(R (R Z7659 u58 58) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4832 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1798,(R Z5770 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2531 113),Z6922,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,Z7804,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R Z4960 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6032,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u113 Z2745 113),Z7114,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4444 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5154 u120 120),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2241,(R (R Z6687 u58 58) u122 122),Z2241,Z2241⟩,⟨Z3192,Z7343,Z3192,Z3192⟩⟩,⟨⟨(R u90 Z491 90),Z4708,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5660 u96 96) u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2358,(R Z6839 u68 68),Z2358,Z2358⟩,⟨Z3375,Z7695,Z3375,Z3375⟩⟩,⟨⟨Z688,(R (R (R Z4856 u72 72) u96 96) u120 120),Z688,Z688⟩,⟨(R u40 Z1824 40),(R Z5825 u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2568 113),Z6987,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3710,(R (R Z7841 u58 58) u122 122),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4999 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z6098 u58 58) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2876 40),Z7163,(R u40 Z2876 40),(R u40 Z2876 40)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z5035,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 Z2049 40),(R Z6222 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3049 127),(R Z7230 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R Z4502 u120 120),Z247,Z247⟩,⟨Z1393,(R Z5433 u87 87),Z1393,Z1393⟩,⟨Z2261,(R Z6723 u68 68),Z2261,Z2261⟩,⟨(R u63 Z3241 63),Z7450,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4748 u72 72) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z5714 u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6875 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3496,Z7743,Z3496,Z3496⟩⟩,⟨⟨Z718,(R (R (R Z4886 u72 72) u106 106) u120 120),Z718,Z718⟩,⟨(R (R Z1866 u68 68) u104 104),Z5858,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2645,Z7023,Z2645,Z2645⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5054 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2138,(R (R Z6492 u58 58) u122 122),Z2138,Z2138⟩,⟨Z3105,(R Z7252 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4624 u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5496 u87 87) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2292 u106 106),(R (R Z6755 u68 68) u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3263 127),Z7639,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z604,(R (R (R Z4802 u72 72) u87 87) u96 96),Z604,Z604⟩,⟨Z1754,(R (R Z5747 u96 96) u120 120),Z1754,Z1754⟩,⟨Z2503,(R (R Z6900 u58 58) u122 122),Z2503,Z2503⟩,⟨Z3577,Z7770,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z745 79),(R Z4910 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5992 u68 68),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u49 Z2706 49),(R Z7048 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4340 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1267 90),(R Z5135 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2215,(R (R Z6598 u58 58) u122 122),Z2215,Z2215⟩,⟨(R u127 Z3151 127),(R Z7285 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,(R Z5614 u120 120),Z1495,Z1495⟩,⟨Z2345,(R Z6814 u68 68),Z2345,Z2345⟩,⟨Z3317,(R (R Z7677 u58 58) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),(R Z4839 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5775,Z1809,Z1809⟩,⟨(R u113 Z2535 113),(R (R Z6931 u58 58) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z765 15),(R Z4964 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1941 38),Z6050,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2788 86),Z7120,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3959⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4454,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1349,(R Z5173 u106 106),Z1349,Z1349⟩,⟨Z2245,(R (R Z6698 u58 58) u122 122),Z2245,Z2245⟩,⟨(R Z3200 u58 58),Z7356,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u90 Z502 90),Z4716,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1534 86),Z5668,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u38 Z2362 38),(R Z6844 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3418,(R (R Z7722 u58 58) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z692,(R (R Z4861 u72 72) u106 106),Z692,Z692⟩,⟨Z1828,(R Z5835 u120 120),Z1828,Z1828⟩,⟨Z2594,Z6993,Z2594,Z2594⟩,⟨Z3722,Z7846,Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5005 u96 96) u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6127,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2952 113),(R (R Z7169 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z5040 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,(R (R (R Z6231 u58 58) u82 82) u122 122),Z2105,Z2105⟩,⟨(R u127 Z3057 127),(R Z7236 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z258,(R Z4538 u96 96),Z258,Z258⟩,⟨Z1404,(R (R Z5443 u87 87) u96 96),Z1404,Z1404⟩,⟨Z2274,(R Z6729 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3249 127),(R (R Z7487 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z567,(R Z4755 u72 72),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5729 u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6880 u58 58) u68 68) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3505,(R (R Z7747 u58 58) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z722,(R (R Z4891 u72 72) u120 120),Z722,Z722⟩,⟨(R (R Z1870 u68 68) u104 104),Z5865,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2670 u20 20),Z7028,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4164 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),(R (R Z5091 u87 87) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨Z3117,(R Z7260 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z408 1),Z4636,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,(R Z5504 u87 87),Z1452,Z1452⟩,⟨Z2317,(R (R Z6761 u68 68) u82 82),Z2317,Z2317⟩,⟨(R u63 Z3267 63),Z7643,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4808 u72 72) u87 87),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1762 u106 106),(R (R Z5751 u96 96) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2515 49),(R Z6907 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3591,Z7783,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),Z4917,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1929 38),(R Z6012 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2727 113),Z7057,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4358 u87 87) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,(R Z5144 u96 96),Z1287,Z1287⟩,⟨Z2223,Z6616,Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R Z7290 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R Z4684 u120 120),Z455,Z455⟩,⟨Z1500,(R Z5640 u120 120),Z1500,Z1500⟩,⟨(R u38 Z2350 38),(R Z6819 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3323,(R (R Z7684 u58 58) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),(R Z4847 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,Z5782,Z1814,Z1814⟩,⟨(R u113 Z2540 113),Z6974,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3642,Z7815,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z785 79),Z4981,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1949 38),Z6066,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u63 Z2814 63),(R (R Z7127 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4462,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R Z5177 u106 106),Z1361,Z1361⟩,⟨Z2249,(R (R Z6706 u58 58) u122 122),Z2249,Z2249⟩,⟨Z3211,Z7366,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),(R Z4728 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5689 u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u38 Z2366 38),(R Z6850 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3451,(R (R Z7726 u58 58) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z697,(R (R Z4865 u72 72) u120 120),Z697,Z697⟩,⟨Z1832,(R Z5841 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2598 49),Z6998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3735,(R (R Z7850 u58 58) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5009 u96 96) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 Z2037 40),Z6156,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2958 113),(R Z7179 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u87 87),Z5045,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2122,Z6288,Z2122,Z2122⟩,⟨Z3068,(R Z7243 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z290 86),(R Z4564 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2278,(R Z6738 u68 68),Z2278,Z2278⟩,⟨(R u127 Z3253 127),Z7586,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z580,(R Z4760 u72 72),Z580,Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5736 u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3536,Z7760,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z4899 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R Z5872 u120 120),Z1912,Z1912⟩,⟨Z2681,(R (R Z7033 u58 58) u122 122),Z2681,Z2681⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,(R Z5101 u87 87),Z1155,Z1155⟩,⟨Z2154,(R (R Z6566 u58 58) u122 122),Z2154,Z2154⟩,⟨(R Z3121 u122 122),(R Z7267 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4652 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1465,(R Z5587 u96 96),Z1465,Z1465⟩,⟨Z2328,(R Z6773 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3271 63),Z7649,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4812 u72 72) u87 87),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1788,(R Z5765 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2527 113),(R Z6913 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3602,(R (R Z7793 u58 58) u122 122),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z754 79),(R Z4953 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1933 38),(R (R (R Z6026 u58 58) u68 68) u122 122),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),Z7096,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3881⟩⟩,⟨⟨⟨Z150,Z4430,Z150,Z150⟩,⟨(R u90 Z1326 90),Z5149,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2236,(R (R Z6671 u58 58) u122 122),Z2236,Z2236⟩,⟨(R u127 Z3166 127),Z7321,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4696,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1516,Z5652,Z1516,Z1516⟩,⟨Z2354,(R Z6834 u68 68),Z2354,Z2354⟩,⟨Z3351,Z7689,Z3351,Z3351⟩⟩,⟨⟨Z669,(R (R (R Z4852 u72 72) u96 96) u106 106),Z669,Z669⟩,⟨(R u40 Z1819 40),(R Z5786 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2545 49),Z6980,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3674,(R (R Z7836 u58 58) u122 122),Z3674,Z3674⟩⟩,⟨⟨Z811,(R Z4991 u96 96),Z811,Z811⟩,⟨Z2016,Z6088,Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R (R Z7144 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4476,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z5183,Z1371,Z1371⟩,⟨Z2253,(R (R Z6711 u58 58) u122 122),Z2253,Z2253⟩,⟨(R Z3226 u122 122),(R (R Z7387 u58 58) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4739 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5702 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,(R (R (R Z6855 u58 58) u68 68) u122 122),Z2378,Z2378⟩,⟨Z3463,(R (R Z7731 u58 58) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z708,(R Z4877 u72 72),Z708,Z708⟩,⟨(R u40 Z1836 40),(R Z5846 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2622 113),Z7006,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3741⟩,⟨⟨(R Z941 u20 20),Z5015,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z6167 u58 58) u122 122),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u63 Z3023 63),(R Z7191 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4036 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27110 ok27110)
