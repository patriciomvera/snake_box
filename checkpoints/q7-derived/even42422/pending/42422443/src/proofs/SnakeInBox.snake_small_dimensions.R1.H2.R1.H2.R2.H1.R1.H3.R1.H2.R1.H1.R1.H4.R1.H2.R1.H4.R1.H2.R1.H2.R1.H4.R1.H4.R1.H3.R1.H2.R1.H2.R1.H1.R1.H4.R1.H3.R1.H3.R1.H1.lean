import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s32113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 1044949469739343952) (lf 57349)) (node (lf 15637733541) (lf 1597524) (lf 6936804531906789441586) (lf 15637733541)) (node (lf 14832722117) (lf 8855446056262632734764) (lf 14832722117) (lf 14832722117)) (node (lf 7181262891) (lf 91265840758796) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3539291) (lf 972886377069330440) (lf 11476885643)) (node (lf 7583670289) (lf 85771570872336) (lf 8117477227315245695044) (lf 7583670289)) (node (lf 1089990970752647314) (lf 131948912214068) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 1044916484390510612) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 927848735286345744) (lf 1098992666072973324) (lf 85771907383428)) (node (lf 136902151184567) (lf 1008885487811330064) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 8855446067257749012544) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266907) (lf 860285396771553322) (lf 8255266907) (lf 8255266907))) (node (node (lf 221207) (lf 927848737299611694) (lf 7231925407792333471780) (lf 221207)) (node (lf 1135012671898615964) (lf 1134992876326518812) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106994141370981130044981282) (lf 9298167937122211463254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1004417078730031164) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3375425) (lf 1098997064119550015) (lf 1597575)) (node (lf 96218878664843) (lf 1008919577168183374) (lf 7231970454783723536440) (lf 96218878664843)) (node (lf 131405666967751) (lf 864786791604420654) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925293) (lf 122608700391436) (lf 1925293) (lf 1925293))) (node (node (lf 9731956875) (lf 3342691) (lf 945837291111350284) (lf 9731956875)) (node (lf 1089973376620322978) (lf 783705503489703952) (lf 9002956972751445442630) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 138550679928886) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 1004410480049553444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139159) (lf 89620667072540) (lf 7231871355800711905300) (lf 14564139159)) (node (lf 103916399648939) (lf 774704901304713244) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 16643981396) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619388) (lf 1004423674591936554) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1826959) (lf 117658683621428) (lf 8117414159328276348964) (lf 1826959)) (node (lf 1153027620231119008) (lf 8855220876281263800364) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 122609640030271) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 909834883244310596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 118753161478152) (lf 4630683653)) (node (lf 24741897609229) (lf 136352529055828) (lf 7969939296925250109496) (lf 24741897609229)) (node (lf 1513262256791076880) (lf 837769590141796404) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194343) (lf 120952655151116) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 3506553) (lf 828755793682972684) (lf 5435957261)) (node (lf 64325524332597) (lf 1008885487811067920) (lf 9003002018643323879512) (lf 64325524332597)) (node (lf 119311441748167) (lf 123157785346106) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 990896932388569124) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 7453313349478921994260) (lf 10537361547)) (node (lf 33539064504365) (lf 10469408796) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 963883575726997582) (lf 1826911) (lf 1826911)) (node (lf 16980353213) (lf 1004418177570586674) (lf 16980353213) (lf 16980353213))) (node (node (lf 15100813457) (lf 981891933365026870) (lf 8117540260117842952228) (lf 15100813457)) (node (lf 125357547602052) (lf 7084387488397454164012) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 122607894986760) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 909835989198389318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 936846584397053960) (lf 13355901063)) (node (lf 131403384971431) (lf 1080983770423492698) (lf 7969903270327254335548) (lf 131403384971431)) (node (lf 63228026200147) (lf 1135012667535654964) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192074449) (lf 846758100181942292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 1597475) (lf 936852081955274764) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 8855301925681393827856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248486510676) (lf 131954281152576) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956283609) (lf 1004410480183771174) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 13087637548) (lf 7748569341049868779540) (lf 85837127663781805736280076)) (node (lf 95509714830349899516968988) (lf 117658213859356) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106390194929471084095471648) (lf 1008926169741606996) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 1004418177973239864) (lf 2056415) (lf 2056415))) (node (node (lf 11611185285) (lf 981891933633462330) (lf 8117504232420335550502) (lf 11611185285)) (node (lf 58829174300683) (lf 123156845821996) (lf 58829174300683) (lf 58829174300683)) (node (lf 1908841) (lf 122610042732552) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 972888576562495562) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 1099000918584492112) (lf 155655)) (node (lf 15570616484) (lf 15033720928) (lf 9002839868166017318962) (lf 15570616484)) (node (lf 1712325) (lf 9298239971626505338924) (lf 1712325) (lf 1712325)) (node (lf 1925323) (lf 122606955347980) (lf 1925323) (lf 1925323))) (node (node (lf 80999653353768227677749252) (lf 3342685) (lf 990906273405468680) (lf 80999653353768227677749252)) (node (lf 1369155863667114000) (lf 9297861653864642740240) (lf 9002947964452679057476) (lf 1369155863667114000)) (node (lf 64327403610195) (lf 1135026961187029044) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 860278799299035172) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 963877532305375248) (lf 1098999263142838284) (lf 3691175943)) (node (lf 1581241) (lf 8043744265628499492880) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029609626) (lf 9298276011418640646208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1004406082405629994) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 8560090981101837107236) (lf 1319063)) (node (lf 516143) (lf 8265123215508996046876) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1004421476776607804) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1098999263142838335) (lf 1335443)) (node (lf 102816082649227) (lf 1117005970372755534) (lf 8560136028093227171896) (lf 102816082649227)) (node (lf 131405532684431) (lf 9298023799943902789678) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980517037) (lf 111063492804620) (lf 16980517037) (lf 16980517037))) (node (node (lf 11745222795) (lf 3342697) (lf 801730896981164044) (lf 11745222795)) (node (lf 33538930286643) (lf 783705505637187600) (lf 9002947967751213940810) (lf 33538930286643)) (node (lf 64327672045589) (lf 1135007169977679926) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105316) (lf 909832139095752740) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14564139169) (lf 837759151358033948) (lf 9002776801278559600660) (lf 14564139169)) (node (lf 138001260109995) (lf 774704903452196892) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043740) (lf 131955757547606) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025498824769596) (lf 1004403883919212594) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6509830173) (lf 131952334995508) (lf 7969876235535350530084) (lf 6509830173)) (node (lf 614467) (lf 837764092583641132) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 14965374984) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 945863680263340100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 828743699054886920) (lf 13221798021)) (node (lf 4094009357) (lf 981902377450422358) (lf 8560262128882793775160) (lf 4094009357)) (node (lf 16174948559) (lf 864793387331960884) (lf 16174948559) (lf 16174948559)) (node (lf 16040943791) (lf 127558314950668) (lf 16040943791) (lf 16040943791))) (node (node (lf 13959831694) (lf 3375485) (lf 972870983906312204) (lf 13959831694)) (node (lf 33538661720085) (lf 100065222246416) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 7896134307331279798330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 1044957720103157796) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 9002839851673342902292) (lf 14698111123)) (node (lf 68723570860077) (lf 1134992876326256668) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 1135020364117213262) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 1044940128856637490) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 1116999922186387510) (lf 6936741474914936373286) (lf 352291)) (node (lf 12027664488512300269574) (lf 105564659515436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 107764957872136) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 936857580520210502) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 972878680487821320) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 1080987068958376032) (lf 8560226102284798001212) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 14630469684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419314385) (lf 1004410478975811604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 878296495001272336) (lf 1044938474622779404) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9664364560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 8855365002464456196160) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 936839988334166054) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682645) (lf 981891932693938220) (lf 8117513229723985657876) (lf 121506840682645)) (node (lf 103916399599773) (lf 136349911810076) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709622460577) (lf 1080987063388209236) (lf 123709622460577) (lf 123709622460577)) (node (lf 2023615) (lf 1044940129259290680) (lf 2023615) (lf 2023615))) (node (node (lf 30239724199943) (lf 1116999922454822970) (lf 6936804527508742930474) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 7896134299634698403884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1621361844068098150) (lf 127550328922120) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326245) (lf 1044946177043005514) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1044950569250971730) (lf 1106053)) (node (lf 1400875) (lf 16644595832) (lf 7969876243231931924530) (lf 1400875)) (node (lf 1695823) (lf 95663149187118) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 105015708942348) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 1098993765584617480) (lf 9887652997285959254020)) (node (lf 63225878470707) (lf 6862963493724590800912) (lf 8117540277710028996676) (lf 63225878470707)) (node (lf 51132995624981) (lf 105565330604086) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 860285396368900132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1499287) (lf 1008913528579162128) (lf 7231862348601457147924) (lf 1499287)) (node (lf 1531963) (lf 8265123208911926280208) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 123159127523406) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 891817740988891178) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 107214597963828) (lf 7969822192339821985828) (lf 1269911)) (node (lf 1564847) (lf 9298167905236374257692) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 105013293342740) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1044940129527726140) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1099005860212703327) (lf 872488965)) (node (lf 8633859947400709554314) (lf 117658683621460) (lf 7969876246530466807864) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 138550143057966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072749) (lf 122609505796108) (lf 2072749) (lf 2072749))) (node (node (lf 13892968591) (lf 3482023) (lf 891802890870751244) (lf 13892968591)) (node (lf 33538661834789) (lf 9150368766067990708240) (lf 9003002010946742485066) (lf 33538661834789)) (node (lf 48934106587207) (lf 9298167919530025418806) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 936838888822538276) (lf 7986667575) (lf 7986667575))) (node (node (lf 118759605059732) (lf 13087506460) (lf 7305712375291212873748) (lf 118759605059732)) (node (lf 9224227824150620029082) (lf 783712100559470620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 136354072559706) (lf 16980353243) (lf 16980353243)) (node (lf 16980598973) (lf 882810542271004722) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319069) (lf 837769597188259894) (lf 9002902910864219226148) (lf 1319069)) (node (lf 1663171) (lf 981879282806980652) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 122606552645640) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 990899676537126980) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 801730896981164040) (lf 1543577607)) (node (lf 12684992683) (lf 1080981569252753494) (lf 7674728343549600366652) (lf 12684992683)) (node (lf 15101206673) (lf 1080966172666970164) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 860277698713649172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3506557) (lf 936846584397053964) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 7084387473004291375120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 8265123232001670463546) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 860280998456541222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069837) (lf 107213926858796) (lf 7969840197942238478356) (lf 51129237069837)) (node (lf 68723839311925) (lf 102265050841116) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 860290895269298232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1400995) (lf 13087752250) (lf 7231970444888118886438) (lf 1400995)) (node (lf 127008023109831) (lf 8265006130714777223212) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 122608834625544) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 1044943978019749958) (lf 3440925) (lf 3440925)))) (node (node (node (lf 145136608681988) (lf 3490135) (lf 990895278289027080) (lf 145136608681988)) (node (lf 4362461229) (lf 1117024659922944112) (lf 8117540273311982485564) (lf 4362461229)) (node (lf 102158438020456222074355730) (lf 16912449588) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 936853735786283028) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 819744752043212816) (lf 972885277557686284) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 131951059927056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1135012667535818816) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 1004421475300212774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939732) (lf 1116987276527599660) (lf 9003056024455457079316) (lf 8117414157133615939732)) (node (lf 139101174472877) (lf 8043708243428550230044) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 1135039055815114836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105473) (lf 882808887433527356) (lf 2105473) (lf 2105473))) (node (node (lf 10847144912192639614982) (lf 13087801408) (lf 7674692304856976687146) (lf 10847144912192639614982)) (node (lf 15772377291) (lf 1080958476085788716) (lf 15772377291) (lf 15772377291)) (node (lf 16712016103) (lf 134155384815624) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 1099000918181838922) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 990910671653404760) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 963883580894396494) (lf 7969930286427460468786) (lf 90067113590792198824411146)) (node (lf 100948774286038799349235726) (lf 7084387489496965791790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974507) (lf 103360468844556) (lf 1974507) (lf 1974507))) (node (node (lf 5301739535) (lf 3539297) (lf 828743699054886924) (lf 5301739535)) (node (lf 133603213631667) (lf 8264916043329066860560) (lf 7969903275824812474438) (lf 133603213631667)) (node (lf 51133264076869) (lf 12214501430) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 860290893927120932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 8560027921910960783380) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 9298167898639304491024) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 14362001492) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 936853737262678058) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237135) (lf 107215269134388) (lf 7305757420083579682852) (lf 1237135)) (node (lf 869299194305118368) (lf 7084333445201925619756) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925283) (lf 105015977697340) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 891820491177246788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 93461307031560) (lf 1409392645)) (node (lf 3020251173) (lf 123156241842260) (lf 7969903268128231079992) (lf 3020251173)) (node (lf 53331750412305) (lf 9298140893534214635566) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 118760074313740) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 3309941) (lf 1044925280483049484) (lf 1140973581)) (node (lf 64324987412517) (lf 864770297587728400) (lf 9003002014245277368400) (lf 64324987412517)) (node (lf 65426780905495) (lf 8265006138411358617658) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 1004418176631062564) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 963859940924637212) (lf 9002812830075578630164) (lf 3959660571)) (node (lf 35738222026805) (lf 9297942725255005323292) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101304989) (lf 138553498501216) (lf 15101304989) (lf 15101304989)) (node (lf 17249050813) (lf 1004413779524010034) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319057) (lf 927841589735833654) (lf 8117504231320823922724) (lf 1319057)) (node (lf 1459212463387459588) (lf 7084369473998944649260) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876165) (lf 122606955347976) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 1044957722250641476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1098968476816801800) (lf 4765048839)) (node (lf 3154468903) (lf 1135024766928781398) (lf 8560172059089269456956) (lf 3154468903)) (node (lf 1728595) (lf 963875879145439284) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 1004396185324437524) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570256915) (lf 3408255) (lf 972878680487821324) (lf 5570256915)) (node (lf 30239992635415) (lf 864770298930003984) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 12885590080) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 1004403883113906214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 8117450179329202356244) (lf 51131384569877)) (node (lf 33538661785629) (lf 8855301932278463594524) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555735073) (lf 9298276019115222040654) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105567) (lf 1004410481391730744) (lf 2105567) (lf 2105567))) (node (node (lf 10773348927599370608674) (lf 107214866645050) (lf 8560136018197622521894) (lf 10773348927599370608674)) (node (lf 1035941177349128326) (lf 113261241024556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 114362027737096) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1099000917913403462) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033271307) (lf 3342681) (lf 945863679390810120) (lf 5033271307)) (node (lf 7583834159) (lf 1135043458626453624) (lf 7969885260326791331908) (lf 7583834159)) (node (lf 133605361344659) (lf 1008919572671742004) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 972858889748545556) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 864780748316999696) (lf 972886377069330444) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 7896134284241535614992) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 9150548936441364922432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 1044957720237375526) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270363) (lf 878301994572759086) (lf 7674611236765148987428) (lf 270363)) (node (lf 1135012671898730668) (lf 981870486714220572) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 876647) (lf 9150566962934502342742) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 909830485197799484) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282290311) (lf 1116999922857476160) (lf 7674737340853250474026) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 8265105209906579554348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 105014366601228) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 1004421478118785104) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 1044957723055947856) (lf 90117)) (node (lf 15637880999) (lf 14362894422) (lf 7305739413381651562546) (lf 15637880999)) (node (lf 1663173) (lf 9150593961442522431532) (lf 1663173) (lf 1663173)) (node (lf 13355992209000575352874) (lf 122606686879756) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13624500363) (lf 3178845) (lf 936859778536783880) (lf 13624500363)) (node (lf 7583834129) (lf 702640712344371216) (lf 9002920942854914785348) (lf 7583834129)) (node (lf 8929206034056095482002) (lf 138546787287092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1044957719029415956) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 89619862028304) (lf 990907372917112844) (lf 1237015)) (node (lf 1515703) (lf 1080943082922999824) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 9298167925027583557696) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 860288695306485802) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 107214061338670) (lf 7305712384087305895972) (lf 778267)) (node (lf 532543) (lf 8043744272225569259548) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 8855446081551400173658) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 945860937725395004) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1099000919121363032) (lf 1204363)) (node (lf 129204361732267) (lf 1008919579315667022) (lf 7674692312553558081592) (lf 129204361732267)) (node (lf 131405532717255) (lf 7896071250339426730030) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517093) (lf 108864469516300) (lf 16980517093) (lf 16980517093))) (node (node (lf 9731956871) (lf 3178857) (lf 1098959680723648524) (lf 9731956871)) (node (lf 1089971177395601554) (lf 6715398548333900709904) (lf 8117540278809540624454) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 963870381587464246) (lf 64327403610133) (lf 64327403610133)) (node (lf 138555110105330) (lf 891817740586237988) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12416458901) (lf 107212853116956) (lf 7748380189865518874644) (lf 12416458901)) (node (lf 103916399648923) (lf 6862963500321660567580) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861204) (lf 16912449620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 1044940128319766570) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 117660831105076) (lf 8560136017098110894116) (lf 8191210140627507527822)) (node (lf 1597507) (lf 9150368781461153497132) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 127558314950719) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1004413780731969604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 120952453169160) (lf 4630814725)) (node (lf 33538124898317) (lf 138546787287075) (lf 8117513249515194957880) (lf 33538124898317)) (node (lf 1513271052884099088) (lf 864791188308672564) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194319) (lf 122610311200780) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 3539321) (lf 846770192460890124) (lf 5435957257)) (node (lf 31339638464533) (lf 1080943082922737680) (lf 9003056064037875679324) (lf 31339638464533)) (node (lf 135804250415315) (lf 131953878499386) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 990882084351082532) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 1080953531236483100) (lf 7674674278363839266836) (lf 12550643867)) (node (lf 33539064504349) (lf 85767544537116) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 981897974504915022) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 1004421476105519154) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15101075617) (lf 1008913531129298998) (lf 9002983975657512042532) (lf 15101075617)) (node (lf 1630279) (lf 102266124582956) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 105015977410568) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 909835982755938374) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 1098976173398310920) (lf 13356032135)) (node (lf 131403384971407) (lf 1135026963804553306) (lf 9002920938456868274236) (lf 131403384971407)) (node (lf 50033483997203) (lf 13825065012) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952553) (lf 1004406080929234964) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 945859281344233484) (lf 14161191059)) (node (lf 101717107957927) (lf 9150449830861283524624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 136352327729216) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905641238745) (lf 1004411579695415334) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186389) (lf 107213927120940) (lf 8117504222524730900500) (lf 103914386186389)) (node (lf 106115557187757) (lf 119857237147676) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471083827036192) (lf 1080983764853276756) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 972882535221231672) (lf 2056383) (lf 2056383))) (node (node (lf 15369347237) (lf 1008913531397734458) (lf 9002956955159259398182) (lf 15369347237)) (node (lf 12175328519692063694914) (lf 131952938975276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044900) (lf 120952655151112) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 1004421477716131914) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 972892974609006674) (lf 155659)) (node (lf 127555698213028) (lf 15033983072) (lf 7674692309255023198258) (lf 127555698213028)) (node (lf 1810641) (lf 837765192095268910) (lf 1810641) (lf 1810641)) (node (lf 1925291) (lf 105015306240012) (lf 1925291) (lf 1925291))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 1098992666072973320) (lf 9887580933094851559428)) (node (lf 1466419) (lf 6420241635954756255760) (lf 7969939303522319876164) (lf 1466419)) (node (lf 48933972369429) (lf 1135030259721961524) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 1004393987374891044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 981874338628845584) (lf 6567779561946705330196) (lf 5838921751)) (node (lf 16711688377) (lf 8265105194513416765456) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 13825114190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 882810541734133802) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 9002812838871671652388) (lf 1319055)) (node (lf 1581247) (lf 9298140883638609985564) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 9298276029010826690656) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 990896933999181884) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1098999263142862940) (lf 1597587)) (node (lf 129205167022219) (lf 1135020366734786638) (lf 9002857885863061717048) (lf 129205167022219)) (node (lf 8781650092566125297862) (lf 11677630510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974445) (lf 111057050353676) (lf 1974445) (lf 1974445))) (node (node (lf 13892706443) (lf 3506539) (lf 828752495148040204) (lf 13892706443)) (node (lf 31339638579237) (lf 7895990169053459496976) (lf 8117513259410799607882) (lf 31339638579237)) (node (lf 64327135043605) (lf 8265105215404137693238) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 909817291058266148) (lf 2023543) (lf 2023543))) (node (node (lf 101165808402580) (lf 878304192388087836) (lf 6789203541226405904404) (lf 101165808402580)) (node (lf 138001260109979) (lf 8043555121041219354652) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305051) (lf 136353804124246) (lf 15101305051) (lf 15101305051)) (node (lf 16980599029) (lf 860290894866645042) (lf 16980599029) (lf 16980599029))) (node (node (lf 4362346513) (lf 131954482479156) (lf 8560172045895129923620) (lf 4362346513)) (node (lf 680003) (lf 864785690750517292) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 81370235961352) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1004418178778546244) (lf 3326211) (lf 3326211)))) (node (node (node (lf 107763146588293) (lf 3260747) (lf 882786895388639240) (lf 107763146588293)) (node (lf 33538124849165) (lf 981902379597906006) (lf 9002983986652628320312) (lf 33538124849165)) (node (lf 14027448465) (lf 12482723892) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 134153237331980) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894926) (lf 3391869) (lf 1044928579017981964) (lf 114359947894926)) (node (lf 64325524299813) (lf 7896026197850478526480) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061571222) (lf 1008908577555513402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 1098983323445657636) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 7231970434992514236436) (lf 12550627467)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 8043744299713359953998) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 1044957721042681906) (lf 1007727) (lf 1007727))) (node (node (lf 417827) (lf 1135014320695902262) (lf 6936777503711955402790) (lf 417827)) (node (lf 12027736546106338197510) (lf 864785692092792876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 107758515421192) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1004418178912763974) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 882808885621522440) (lf 1188959098322862084)) (node (lf 1071961176664260750) (lf 1117015865977405536) (lf 9002947960054632546364) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 15033172020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 1004411578487455764) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 1098981670956531724) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 117657408552976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 981890277923520576) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 945860936248999974) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730837) (lf 1008900885470511148) (lf 9002956945263654748180) (lf 121508719730837)) (node (lf 139100906021037) (lf 138548935098396) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397716005191888) (lf 1117015860944044116) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1958111) (lf 1044957721445335096) (lf 1958111) (lf 1958111))) (node (node (lf 56628540203047) (lf 1135009371618508858) (lf 7969822195638356869162) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 963864884029325356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361844068098148) (lf 127558314950664) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162407) (lf 1044946171204460618) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1044957723190165586) (lf 1138821)) (node (lf 32438747504683) (lf 16913031292) (lf 9002893911361545863218) (lf 32438747504683)) (node (lf 44535523139655) (lf 1080959575597154350) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 101161445556236) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 1098999263142838280) (lf 9887652997286160605188)) (node (lf 92484965266054652776169490) (lf 7084324422609508073488) (lf 9002983993249698086980) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 7896071254737473241142) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 1004400584444756004) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1761431) (lf 1080953530431176720) (lf 7305649324896429572116) (lf 1761431)) (node (lf 33539064487979) (lf 8855419019271705673744) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 131955220676686) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 909832139498405930) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 102265520603188) (lf 8117396144929766834212) (lf 1269903)) (node (lf 1581121) (lf 9298239962830412316700) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 122606552866852) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1044957721713770556) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1099005867393450088) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 117660831105108) (lf 8117450199120411656248) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 8855364992568851546158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063198040236) (lf 115461539381260) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 936838887815544844) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 9297942718657935556624) (lf 8117513262709334491216) (lf 33538661834773)) (node (lf 48934106587159) (lf 105565599039546) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 1004417077119418404) (lf 16712130803) (lf 16712130803))) (node (node (lf 118759605141654) (lf 927848736091652124) (lf 7674647256766074994708) (lf 118759605141654)) (node (lf 9224227824150619963546) (lf 7084333436405832597532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 138553095848026) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 1004410480989077554) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805813393) (lf 878304194132918326) (lf 7969903257133114802212) (lf 10805813393)) (node (lf 1728707) (lf 1008900880973856812) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 105014500835336) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 1004423676336767044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 846766893925957640) (lf 2617319431)) (node (lf 12684992677) (lf 1080981571400237142) (lf 7748515319844572790844) (lf 12684992677)) (node (lf 16174948497) (lf 1135009369000722484) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1004392886789505044) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3539325) (lf 1098976173398310924) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 102264245534736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 9298140900131284402234) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 860285396503117862) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521677) (lf 819749701120606252) (lf 9002857866071852417044) (lf 51129505521677)) (node (lf 35738221912093) (lf 9297996768450533867548) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 9298140911126400680014) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 1004406083345154104) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 927843788759089210) (lf 7453331373773036159014) (lf 1466531)) (node (lf 118211393151111) (lf 8855301941074556616748) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 111063492804616) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 1044957722384859206) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3211609) (lf 1044938474622779400) (lf 1138699)) (node (lf 3154485265) (lf 1117024662070427760) (lf 9002983988851651575868) (lf 3154485265)) (node (lf 133605361377491) (lf 113255335444532) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 936830092729516052) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931262867980292) (lf 878301992559493136) (lf 990899676335603724) (lf 10182836931262867980292)) (node (lf 1515577) (lf 136349106503696) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 8043744292016778559552) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812229816) (lf 990896932522786854) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224602) (lf 1116999921515298860) (lf 6936723459416915230756) (lf 990895282853224602)) (node (lf 139101174472861) (lf 8265069172313467502620) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397715736690848) (lf 1135043453861691476) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8658067577) (lf 1004410481660166204) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282355879) (lf 107215269298240) (lf 8560136020396645777450) (lf 12282355879)) (node (lf 14698504331) (lf 1116987273641623596) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803301) (lf 105013292728332) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 945870277333106768) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1004423677678944344) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 963883583041880142) (lf 9002947954557074407474) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 102266258800686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175161517) (lf 122608163454988) (lf 16175161517) (lf 16175161517))) (node (node (lf 5301723147) (lf 3162467) (lf 846758097832804364) (lf 5301723147)) (node (lf 133602945163411) (lf 8855211853688846254096) (lf 9002947965552190685254) (lf 133602945163411)) (node (lf 64327672078421) (lf 123157516910646) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028083) (lf 1004406082002976804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 1135014318145765392) (lf 9002749779680795328532) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 9150666003643397701648) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 14630469716) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558109) (lf 936842187357421610) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564823) (lf 1597492) (lf 7453331372673524531236) (lf 1564823)) (node (lf 1153027620231151800) (lf 95669054717996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 122608700391487) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 891820484734795844) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 101158827950088) (lf 2483134469)) (node (lf 4094009387) (lf 123158389325908) (lf 9002920936257845018680) (lf 4094009387)) (node (lf 62127843434513) (lf 8855446057362144362542) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960527) (lf 118753631862796) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143082815497) (lf 3252619) (lf 1098968476816801804) (lf 18143082815497)) (node (lf 64324987412501) (lf 9664102416) (lf 8117540285406610391122) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 8855301948771138011194) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 972882533879054372) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 6936804515414115024916) (lf 6107144219)) (node (lf 35738222026797) (lf 819740897712701468) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 136355548954736) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549853) (lf 936853737799548978) (lf 16980549853) (lf 16980549853))) (node (node (lf 1581217) (lf 927848737836482614) (lf 9002947946860493013028) (lf 1581217)) (node (lf 1459221259480481796) (lf 100067101294636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876133) (lf 105015306240008) (lf 1876133) (lf 1876133)) (node (lf 3195149) (lf 1098986074036666436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 846767993437601800) (lf 11208351879)) (node (lf 7449468971) (lf 1008926174237950042) (lf 9002893916859104002108) (lf 7449468971)) (node (lf 50033618231379) (lf 981890277923356724) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209296) (lf 1004400583371014164) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570453523) (lf 3441023) (lf 882808885621522444) (lf 5570453523)) (node (lf 65424633258023) (lf 7896071233846752313360) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449987498068) (lf 117660629778496) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554777) (lf 860290894061338662) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569869) (lf 864785697394393132) (lf 9002893894868871446548) (lf 51131384569869)) (node (lf 68723570810925) (lf 9298023790048298139676) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095537232) (lf 981902372551442516) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105535) (lf 1004411580903374904) (lf 2105535) (lf 2105535))) (node (node (lf 10773348923200854310916) (lf 963872585778118714) (lf 9002857875967457067046) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 11543412780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 114355585286152) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 936859779543466058) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033517067) (lf 3359067) (lf 972885277557686280) (lf 5033517067)) (node (lf 7583686673) (lf 6346382602065745772560) (lf 8117459212916736180292) (lf 7583686673)) (node (lf 1089990970954113218) (lf 117653516222516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 1004421474092253204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 10939924496) (lf 945870276460675084) (lf 10182981059645553156100)) (node (lf 66524816023605) (lf 8855364976076177129488) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 8265123235300205346880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1098983323579875366) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 878304193596047406) (lf 9002776810074652622884) (lf 270359)) (node (lf 1135012671898730652) (lf 1008892084881096732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 9298140915524447191126) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1004413780195098684) (lf 8658034801) (lf 8658034801))) (node (node (lf 15503646887) (lf 1135012670153392192) (lf 7969885246033140170794) (lf 15503646887)) (node (lf 14027415749) (lf 8855401020266358947884) (lf 14027415749) (lf 14027415749)) (node (lf 1925227) (lf 90166329114636) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 990906273606893648) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3227955) (lf 1098992666072973375) (lf 286725)) (node (lf 15637880997) (lf 14631067738) (lf 7674674294856513683506) (lf 15637880997)) (node (lf 1810635) (lf 9298167914032467279916) (lf 1810635) (lf 1810635)) (node (lf 1958123) (lf 105014769303564) (lf 1958123) (lf 1958123))) (node (node (lf 909820593553129611) (lf 3244381) (lf 972888576092618760) (lf 909820593553129611)) (node (lf 1369129474180087824) (lf 8264843985735028801552) (lf 7748569367438147846212) (lf 1369129474180087824)) (node (lf 51133264076883) (lf 1008923970718318644) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 1098983322371915796) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 107212048072720) (lf 1098993765584617484) (lf 3691175955)) (node (lf 16711622839) (lf 1116971880478834704) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 9150666030031676768320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1004403883382341674) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 7674647265562168016932) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8265105201110486532124) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 9150593986731289870426) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 1004418178241675324) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1044956066809110620) (lf 1335435)) (node (lf 102815948431499) (lf 1080977171206242382) (lf 7969840217733447778360) (lf 102815948431499)) (node (lf 113813078204559) (lf 8265006131814288850990) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974501) (lf 108858027065356) (lf 1974501) (lf 1974501))) (node (node (lf 11745239183) (lf 3211625) (lf 747687700647411724) (lf 11745239183)) (node (lf 1089973376418857106) (lf 7084333429808762830864) (lf 9002983994349209714758) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 981884780365381686) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 891802892548751396) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14563942549) (lf 819744752848519196) (lf 9002758786880050085908) (lf 14563942549)) (node (lf 103916399583387) (lf 7084324429206577840156) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 119861129461846) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14020102025499227422780) (lf 1044957720505810986) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2214830097) (lf 119859854393396) (lf 9002857874867945439268) (lf 2214830097)) (node (lf 565315) (lf 9297942734051098345516) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 12817891336) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 936856481008582724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 738671705165299720) (lf 11074183301)) (node (lf 4094009381) (lf 138549404860500) (lf 9002956965054864048184) (lf 4094009381)) (node (lf 12396716473473078771728) (lf 12214255668) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 127556167467020) (lf 16175194287) (lf 16175194287))) (node (node (lf 10738606222) (lf 3187075) (lf 882798990016725004) (lf 10738606222)) (node (lf 64325255864357) (lf 1134986279256490000) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 136351925076026) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1004423674189283364) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 7969822183543728963604) (lf 14698127515)) (node (lf 68723570860085) (lf 1008892084880834588) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 1008919572671791182) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 990896933328093234) (lf 1056891) (lf 1056891))) (node (node (lf 303139) (lf 1080963977066709046) (lf 9003001990056021557284) (lf 303139)) (node (lf 47834057990151) (lf 837764094328520748) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 103360468844552) (lf 7449944167) (lf 7449944167)) (node (lf 3227925) (lf 1004413780866187334) (lf 3227925) (lf 3227925)))) (node (node (node (lf 891803995751956615) (lf 3227987) (lf 846777889042399240) (lf 891803995751956615)) (node (lf 131403384938639) (lf 1135026965952036954) (lf 7969930291925018607676) (lf 131403384938639)) (node (lf 63228026216531) (lf 688180) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175145169) (lf 882810540257738772) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 972880879511109644) (lf 12013723795)) (node (lf 101717107957911) (lf 9298023783451228373008) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 138551351017536) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 909832139229970470) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230805) (lf 963864889196724268) (lf 9002947938064399990804) (lf 121506572230805)) (node (lf 106115557187741) (lf 123155772080156) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890961617) (lf 1117012562409111636) (lf 123709890961617) (lf 123709890961617)) (node (lf 2023663) (lf 1004421476508172344) (lf 2023663) (lf 2023663))) (node (node (lf 1026915284114751620) (lf 1080966176089964602) (lf 6936777505910978658346) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 136350985551916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621357445551800420) (lf 122610311200776) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260709) (lf 990902975072010314) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 1004421478253002834) (lf 286739)) (node (lf 15570763942) (lf 16107462768) (lf 9002857882564526833714) (lf 15570763942)) (node (lf 1810629) (lf 864786790262145070) (lf 1810629) (lf 1810629)) (node (lf 16040943819) (lf 97862910623756) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 972892974139195400) (lf 9887652990688889487364)) (node (lf 32439284441139) (lf 774698304234946576) (lf 8117513256112264724548) (lf 32439284441139)) (node (lf 51132995625029) (lf 1135039055815114804) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 860280998322323492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237139) (lf 981891930814890000) (lf 6789140490831622602772) (lf 1237139)) (node (lf 16711688377) (lf 8855401004873196158992) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 117661569302606) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 882798991828877354) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 1116999921649516590) (lf 6936804524210208047140) (lf 1564833)) (node (lf 1564859) (lf 8855446047466539712540) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 9298276037806919712880) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 990895278490615868) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1099000919389798492) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1135020368882270286) (lf 7674728341350577111096) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 123156980039726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072805) (lf 114362027737100) (lf 2072805) (lf 2072805))) (node (node (lf 11745222791) (lf 3285391) (lf 846766893925957644) (lf 11745222791)) (node (lf 31339638579221) (lf 8264925050528321617936) (lf 9002956974950468698186) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 8265123229802647207990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 1004413778584485924) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994446996) (lf 864780749122306076) (lf 6936777493816350752788) (lf 118757994446996)) (node (lf 7010609527555859234970) (lf 8855211860285916020764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 123159932829786) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 846774592856358962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830161) (lf 138549404860468) (lf 9002893903664964468772) (lf 6509830161)) (node (lf 1614019) (lf 11543150636) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 122605478772744) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 972885278027612228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3293515) (lf 945837291111350280) (lf 1105927)) (node (lf 103915460059301) (lf 1008923975214694486) (lf 9003002001051137835064) (lf 103915460059301)) (node (lf 132505178595473) (lf 102260219002932) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911023) (lf 134148203995148) (lf 16040911023) (lf 16040911023))) (node (node (lf 114359947894926) (lf 3416479) (lf 1098971775351734284) (lf 114359947894926)) (node (lf 64325524299797) (lf 8855256889685120040976) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 1135009369000935482) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 1098968476817285156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 878297596391964716) (lf 7674692292762348781588) (lf 14698373275)) (node (lf 35738221977645) (lf 819740899725983772) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827035) (lf 8265105228598277226574) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 1098983324385181746) (lf 1007711) (lf 1007711))) (node (node (lf 1351843) (lf 864793393975787578) (lf 9002812839971183280166) (lf 1351843)) (node (lf 12027736550504384708614) (lf 7896071249239915102252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 122608700391432) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1004421477447696454) (lf 3375389) (lf 3375389)))) (node (node (node (lf 145136138895364) (lf 3408215) (lf 936852081955274760) (lf 145136138895364)) (node (lf 1071961176664227982) (lf 1135030262339436640) (lf 8117513251714218213436) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 16107044916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 909808494965243924) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 89619861766160) (lf 936856480001851404) (lf 1220629)) (node (lf 9076653869361651925142) (lf 119856431841296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 1008911876090396736) (lf 136354476007638) (lf 136354476007638)) (node (lf 136904835801273) (lf 1004418176765280294) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 846764701413228692) (lf 1080958479508570156) (lf 9002983966861419020308) (lf 846764701413228692)) (node (lf 139100906021021) (lf 927827290783072284) (lf 139100906021021) (lf 139100906021021)) (node (lf 8302034753247350751392) (lf 1135030259721961556) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1958079) (lf 1099000916973879352) (lf 1958079) (lf 1958079))) (node (node (lf 10847144912193109418018) (lf 1135014320964337722) (lf 7231970447087142141994) (lf 10847144912193109418018)) (node (lf 14698537163) (lf 981879282807242796) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803303) (lf 134153237331976) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 1044957722653294666) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1098993765584617535) (lf 1204357)) (node (lf 32438747488267) (lf 113260637093966) (lf 9002902918560800620594) (lf 32438747488267)) (node (lf 61028331806795) (lf 7084369475098456277038) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 122607894986764) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3490145) (lf 738671705165299724) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 94567664025616) (lf 9003002007648207601732) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 8855301946572114755638) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389300) (lf 860288694903832612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 1080971122617221136) (lf 7674584206371291693076) (lf 12282159251)) (node (lf 32439015923739) (lf 9298140877041540218896) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 136353267253326) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 909820589593149482) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 107214866432052) (lf 9002839860469435924516) (lf 1564827)) (node (lf 4362575929) (lf 783720896652492844) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 122606687084582) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 1098981670956818492) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 81365202731016) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 119852807913507) (lf 9002893914660080746552) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1080959575597416494) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 115455096930316) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3195253) (lf 972867685371379724) (lf 1187857)) (node (lf 64325524299827) (lf 819734300642934800) (lf 9002956978249003581520) (lf 64325524299827)) (node (lf 65426781003847) (lf 864793388674187322) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 945860936114782244) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605141652) (lf 89620667334684) (lf 7748434233061047418900) (lf 118759605141652)) (node (lf 9224227823600260169882) (lf 95667980976156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 131956428636256) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 891817741525762098) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12953329821) (lf 12215148598) (lf 7748569349845961801764) (lf 12953329821)) (node (lf 1613893) (lf 1080958476085526572) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 122606686879752) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1044942878508122180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 936838887815544840) (lf 4764803079)) (node (lf 103365704237220) (lf 1117010368419266646) (lf 7969876248729490063420) (lf 103365704237220)) (node (lf 132506252353681) (lf 12885426228) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 860278798225293332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570207763) (lf 3359103) (lf 846777889042399244) (lf 5570207763)) (node (lf 1499191) (lf 7896044212248988041232) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9298167921729048674362) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 1004400584578973734) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 7748515297854340235284) (lf 33537050976269)) (node (lf 68723839311917) (lf 105563585773596) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555800657) (lf 9150593980134220103758) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105591) (lf 882810542673657912) (lf 2105591) (lf 2105591))) (node (node (lf 1351717) (lf 927848738104918074) (lf 7674692302657953431590) (lf 1351717)) (node (lf 1035945575865442498) (lf 9150449846254446313516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 111057050353672) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 1098987168514752575) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3227993) (lf 1098981670956531720) (lf 1812045835)) (node (lf 7583686701) (lf 1135039058432458864) (lf 9003002003250161090620) (lf 7583686701)) (node (lf 120410953375891) (lf 963883575726948404) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 1004417076045676564) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 837759150552727568) (lf 1098986069003108364) (lf 10182981046450943836164)) (node (lf 35737953558581) (lf 138548129792016) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978123) (lf 8265105220901695832128) (lf 67626206978123) (lf 67626206978123)) (node (lf 9187586568371679461560) (lf 1004423674323501094) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990895282651873428) (lf 1135001675037114412) (lf 6789167521225479897124) (lf 990895282651873428)) (node (lf 139100905906333) (lf 8855364982673246896156) (lf 139100905906333) (lf 139100905906333)) (node (lf 843877) (lf 8265123247394833252438) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 891817742196850748) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745419399) (lf 1008911880586788928) (lf 9002857878166480322602) (lf 11745419399)) (node (lf 15772246155) (lf 1135001672419541036) (lf 15772246155) (lf 15772246155)) (node (lf 16712016101) (lf 81370235961356) (lf 16712016101) (lf 16712016101)) (node (lf 3195179) (lf 1004418179583852624) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1044953867785855064) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 981897979403911246) (lf 9003001997752602951730) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 8855274920576303972398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072811) (lf 107764957872140) (lf 2072811) (lf 2072811))) (node (node (lf 5301723143) (lf 3228003) (lf 882786895388639244) (lf 5301723143)) (node (lf 133603213598867) (lf 9150359758868735950864) (lf 7969939304621831503942) (lf 133603213598867)) (node (lf 51133264076821) (lf 131953610063926) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028069) (lf 882810541331480612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376981) (lf 774708756574732316) (lf 6789149498030877360148) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 9298239956233342550032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 15033172052) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 1004418177033715754) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826967) (lf 113262784528436) (lf 7674692301558441803812) (lf 1826967)) (node (lf 9445602264933595545760) (lf 783720898799976492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 122608834625599) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1004411581708681284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 103358119641096) (lf 4630618117)) (node (lf 3020251149) (lf 131952334995540) (lf 7969930289725995352120) (lf 3020251149)) (node (lf 62128917192721) (lf 9150666020136072118318) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 122610042732556) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3424633) (lf 765703198936973324) (lf 1140957193)) (node (lf 33538930286629) (lf 79170474770448) (lf 9002984000946279481426) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 9298023806540972556346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 972867685841567780) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 7231952420594004721684) (lf 6107389979)) (node (lf 35738222026781) (lf 837755296490618908) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 138554572243056) (lf 16980353181) (lf 16980353181)) (node (lf 16980549821) (lf 936846585403932722) (lf 16980549821) (lf 16980549821))) (node (node (lf 1843361) (lf 107214598209590) (lf 7969939285930133831716) (lf 1843361)) (node (lf 11953940565910645915652) (lf 819749695819005996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 122607492284424) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1098986069003329604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 846770192460890120) (lf 13355835527)) (node (lf 3154436111) (lf 1008926176385433690) (lf 7969885255928744820796) (lf 3154436111)) (node (lf 63227757764691) (lf 1008911876090232884) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194345) (lf 1004403881905946644) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 3506559) (lf 891816085010481164) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8043645186436697161744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977364) (lf 119859653066816) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775456473) (lf 1004406082137194534) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85835946946058649289785356) (lf 878307491996762156) (lf 9002902902068126203924) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 113260167282716) (lf 68723570810909) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 1008923970718318676) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 1004413779926663224) (lf 2056439) (lf 2056439))) (node (node (lf 10773348927598900822020) (lf 963877535123947578) (lf 7748515307749944885286) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 117659287601196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 122609640030216) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 945866978798223434) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476787339) (lf 3391835) (lf 990899676335603720) (lf 11476787339)) (node (lf 4362444817) (lf 702640710196887568) (lf 9002902928456405270596) (lf 4362444817)) (node (lf 981902380672499858) (lf 119852807913524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 990873288258060308) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 13087408144) (lf 972891874627551244) (lf 10537312403)) (node (lf 12953526455) (lf 963849490866536464) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 8855419045659984740416) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 1098969576328912934) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 11678277678) (lf 6789203550022498926628) (lf 270351)) (node (lf 9298023808194401632412) (lf 1080949679992766492) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942187) (lf 8855446079352376918102) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 936853738470637628) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486322024707295297670) (lf 13826023502) (lf 9002947950159027896362) (lf 8486322024707295297670)) (node (lf 14832771275) (lf 8265123224305089069100) (lf 14832771275) (lf 14832771275)) (node (lf 7449960523) (lf 122606552645644) (lf 7449960523) (lf 7449960523)) (node (lf 3178801) (lf 1004423677142073424) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 1098992666073096272) (lf 90119)) (node (lf 12349391012) (lf 14631329882) (lf 7969822200036403380274) (lf 12349391012)) (node (lf 14832771269) (lf 9150666019036560490540) (lf 14832771269) (lf 14832771269)) (node (lf 2056427) (lf 93464864047116) (lf 2056427) (lf 2056427))) (node (node (lf 24740957921293) (lf 3277149) (lf 972891874627551240) (lf 24740957921293)) (node (lf 1369155862459154448) (lf 8855139796094808195088) (lf 7969930296323065118788) (lf 1369155862459154448)) (node (lf 48933972369477) (lf 1008926169741606964) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 1099000914557960212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 963859940119330832) (lf 990910671452045324) (lf 5838659603)) (node (lf 16711622839) (lf 1134986279256752144) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 9298239982621621616704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 860290894329774122) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 981891932828155950) (lf 7748434241857140441124) (lf 1319067)) (node (lf 516151) (lf 8855401011470265925660) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 9298167939321234718810) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 972882535489667132) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1044957723861254236) (lf 1597579)) (node (lf 129205167038635) (lf 1080977173353726030) (lf 8117414170323392626744) (lf 129205167038635)) (node (lf 131405532717199) (lf 8855301942174068244526) (lf 131405532717199) (lf 131405532717199)) (node (lf 2072817) (lf 122608834625548) (lf 2072817) (lf 2072817))) (node (node (lf 13892722831) (lf 3309929) (lf 765702099425329164) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 95667175669776) (lf 9003002008747719229510) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 1008906378532257846) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754148) (lf 1004411579561197604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14564139157) (lf 878301993364799516) (lf 6789167512429386874900) (lf 14564139157)) (node (lf 138001394393259) (lf 94568469331996) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861148) (lf 123159664394326) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020088513050675216444) (lf 1099000916034355242) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4362346525) (lf 123158389325876) (lf 7748515306650433257508) (lf 4362346525)) (node (lf 581699) (lf 819749693805723692) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 6375440392) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1004417079266902084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 801722100888010760) (lf 13221666949)) (node (lf 3020201997) (lf 138551552344148) (lf 8117540271112959230008) (lf 3020201997)) (node (lf 15101206735) (lf 100061195714612) (lf 15101206735) (lf 15101206735)) (node (lf 16040943823) (lf 127550328922124) (lf 16040943823) (lf 16040943823))) (node (node (lf 114359947894926) (lf 3219847) (lf 936842186350477324) (lf 114359947894926)) (node (lf 64325255864341) (lf 7084369458605781860368) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 138550948364346) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 1044940127917113380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 8560117993903508357140) (lf 12550627475)) (node (lf 33539064438813) (lf 1080949679992504348) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1117005965339295822) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 1004423675128807474) (lf 1056863) (lf 1056863))) (node (node (lf 319523) (lf 1080971125167358006) (lf 9003056033251550101540) (lf 319523)) (node (lf 12027736550504854511682) (lf 9297996777246626889772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 122608163454984) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 936857586962661446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3277139) (lf 936849882931986440) (lf 1188959098322862084)) (node (lf 855780147877691534) (lf 1080987066810892384) (lf 8117504244514963456060) (lf 855780147877691534)) (node (lf 50033618214931) (lf 14362001460) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952529) (lf 882786897200971796) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013756563) (lf 774708755769425936) (lf 990895278289027084) (lf 12013756563)) (node (lf 135802102669491) (lf 113259361976336) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 7896134310629814681664) (lf 15101272279) (lf 15101272279)) (node (lf 136905641107641) (lf 1004413778718703654) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914654638229) (lf 963877534184423468) (lf 7969939277134040809492) (lf 103914654638229)) (node (lf 139101174472891) (lf 131951865233436) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345441489) (lf 1135026961187029076) (lf 141302345441489) (lf 141302345441489)) (node (lf 2023647) (lf 1004423675531460664) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 1080971125435793466) (lf 9002812842170206535722) (lf 1368103)) (node (lf 12175328513094792527882) (lf 138550008840236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1621361843598311524) (lf 127556167467016) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309861) (lf 1004423676739420234) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1004423677276291154) (lf 77978150488493595035746308)) (node (lf 15570763940) (lf 16107724912) (lf 7674728338052042227762) (lf 15570763940)) (node (lf 120960239354052) (lf 11677368366) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943787) (lf 122607492284428) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 990907372917112840) (lf 9887652997286160605194)) (node (lf 30240126951443) (lf 6715389541134645952528) (lf 9002956971651933814852) (lf 30240126951443)) (node (lf 64327672045651) (lf 102266795671606) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 1004396186398179364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237127) (lf 1008895936393117712) (lf 6936714443421567451156) (lf 1237127)) (node (lf 2039993) (lf 9150548910053085855760) (lf 2039993) (lf 2039993)) (node (lf 53332555817045) (lf 119860592590926) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 1004410480452206634) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 1135014320159031342) (lf 7674674287159932289060) (lf 1826977)) (node (lf 1564855) (lf 9150593952646429409308) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 122605479125012) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1004423675799896124) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1099005865245966440) (lf 1089541)) (node (lf 8633913991695816810658) (lf 117653516222499) (lf 7748515317645549535288) (lf 8633913991695816810658)) (node (lf 8781650092566125297806) (lf 131953073193006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1876141) (lf 114355585286156) (lf 1876141) (lf 1876141))) (node (node (lf 13892706439) (lf 3457393) (lf 882795691481792524) (lf 13892706439)) (node (lf 64325255864371) (lf 8855220860888101011472) (lf 9002983996548232970314) (lf 64325255864371)) (node (lf 1761367) (lf 9298140897932261146678) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 936853736860024868) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429716) (lf 10940022812) (lf 7231925398996240449556) (lf 972878685320429716)) (node (lf 9224227824150620029098) (lf 9297933718055750565916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 131956025983066) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 1004406082942500914) (lf 16980599005) (lf 16980599005))) (node (node (lf 6510092321) (lf 138551552344116) (lf 7969885242734605287460) (lf 6510092321)) (node (lf 1630403) (lf 94563637559340) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 105014366601224) (lf 1908965) (lf 1908965)) (node (lf 3211529) (lf 1004421477313478724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1098959680723648520) (lf 1006706695)) (node (lf 11611234469) (lf 1008923977362178134) (lf 7305793462074738245692) (lf 11611234469)) (node (lf 16175079633) (lf 1008908577555300404) (lf 16175079633) (lf 16175079633)) (node (lf 16040714415) (lf 134155384815628) (lf 16040714415) (lf 16040714415))) (node (node (lf 13959954577) (lf 3441021) (lf 846774590507466764) (lf 13959954577)) (node (lf 64324987297813) (lf 9150404794865009737744) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 8265105217603160948794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 1099000915631702052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286173) (lf 94568939159596) (lf 7748479269057321205780) (lf 1286173)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 9150548944137946316878) (lf 1827031) (lf 1827031)) (node (lf 1007679) (lf 1099000916571226162) (lf 1007679) (lf 1007679))) (node (node (lf 1368227) (lf 12483584058) (lf 7969822193439333613606) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 8043645201829859950636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 108864469516296) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 1004423676470984774) (lf 3391773) (lf 3391773)))) (node (node (node (lf 145136608681990) (lf 3424599) (lf 972880879511109640) (lf 145136608681990)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 9002956967253887303740) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 16643981364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1004413777510744084) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801122323) (lf 107212047810576) (lf 945863679390810124) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 123154966773776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1080969471202066496) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 972882534013272102) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990879889489084564) (lf 1080971124496269356) (lf 9003001981259928535060) (lf 990879889489084564)) (node (lf 106115557073053) (lf 7896134290838605381660) (lf 106115557073053) (lf 106115557073053)) (node (lf 9445746397716005191840) (lf 1117024657037197396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 882810542942093372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10847144907794593103878) (lf 12886237248) (lf 7305757423382114566186) (lf 10847144907794593103878)) (node (lf 13893197963) (lf 1008900880974118956) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 134148203995144) (lf 16175145191) (lf 16175145191)) (node (lf 3227943) (lf 1098989367538212938) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1099000918718709842) (lf 1335429)) (node (lf 58827026554891) (lf 113262784577614) (lf 9002920932959310135346) (lf 58827026554891)) (node (lf 61028197556295) (lf 8855256906177794457646) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517099) (lf 105015977410572) (lf 16980517099) (lf 16980517099))) (node (node (lf 3154255887) (lf 3514795) (lf 765693303332175884) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 774698306382430224) (lf 9003056050843736145988) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 113261912113206) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 1004403882979688484) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 1116999919636250640) (lf 7748371182666264117268) (lf 14429642899)) (node (lf 67623924949035) (lf 8855446040869469945872) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 138552290541646) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1004413778987139114) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 105564055535668) (lf 7231970443788607258660) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 6715398563727063498796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 122607492390962) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 1099000917242314812) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 90162369495048) (lf 4630585349)) (node (lf 1417261) (lf 119859854393428) (lf 7969885253729721565240) (lf 1417261)) (node (lf 62128917192783) (lf 8265123225404600696878) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 122609640030220) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3277173) (lf 990882084149297164) (lf 9346855575561)) (node (lf 29140480991253) (lf 837748699420852240) (lf 9002983999846767853648) (lf 29140480991253)) (node (lf 47834326425623) (lf 7896071256936496496698) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 945846088077295652) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 107212853379100) (lf 8560090972305744085012) (lf 1269787)) (node (lf 1548349) (lf 783712102706954268) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 136354475212896) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 1004411580500721714) (lf 17249050845) (lf 17249050845))) (node (node (lf 15100813469) (lf 13087719478) (lf 7969930278730879074340) (lf 15100813469)) (node (lf 1459221260487139394) (lf 1135001672419278892) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2007269) (lf 105014769303560) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 1044942872669577284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 972867685371379720) (lf 4764917767)) (node (lf 1433647) (lf 1135024764781297750) (lf 8117450201319434911804) (lf 1433647)) (node (lf 1080987069898670224) (lf 105558753935412) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211049) (lf 1004393986301149204) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570224147) (lf 3383707) (lf 936849882931986444) (lf 5570224147)) (node (lf 31339772796967) (lf 105562780467216) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 113262583201856) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 860288695038050342) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 7969876226739257507860) (lf 51129237020685)) (node (lf 68723839311901) (lf 864776895999770652) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555800609) (lf 9298239990318203011150) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105583) (lf 882806688410271800) (lf 2105583) (lf 2105583))) (node (node (lf 10773132750418740527108) (lf 102265520816186) (lf 8117414160427787976742) (lf 10773132750418740527108)) (node (lf 963883583311200390) (lf 9298023798844391161900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 122609103093768) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1098987173548294214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3277145) (lf 936856480001851400) (lf 2885787659)) (node (lf 4362461201) (lf 1135039060579942512) (lf 9003056046445689634876) (lf 4362461201)) (node (lf 133605092909203) (lf 981897974504865844) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 1004418175557320724) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 878304191582781456) (lf 936857579513495564) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 927820693713305616) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 8855401031261475225664) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302006923448) (lf 1044940128051331110) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990895282853224596) (lf 1135014320024813612) (lf 6936741473815424745508) (lf 990895282853224596)) (node (lf 864795044787617948) (lf 963856087936303132) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876645) (lf 8855419057754612645974) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 1004411581171810364) (lf 8658067553) (lf 8658067553))) (node (node (lf 15503581351) (lf 1080969474624847936) (lf 7674728333653995716650) (lf 15503581351)) (node (lf 129207314800843) (lf 8043744281021662281772) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081641) (lf 122605478772748) (lf 16712081641) (lf 16712081641)) (node (lf 3244331) (lf 972891875097378896) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1044957723592818776) (lf 1335431)) (node (lf 102816082665643) (lf 981897981551394894) (lf 9003056040948131495986) (lf 102816082665643)) (node (lf 100949364644899552838074382) (lf 105564793733166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980467885) (lf 107758515421196) (lf 16980467885) (lf 16980467885))) (node (node (lf 5301985295) (lf 3309923) (lf 936830091722391564) (lf 5301985295)) (node (lf 837769598262853778) (lf 9297933711458680799248) (lf 8117513257211776352326) (lf 837769598262853778)) (node (lf 64327403610181) (lf 136351656640566) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 882795693293994020) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14563860629) (lf 878296495806578716) (lf 6936723450620822208532) (lf 14563860629)) (node (lf 94905178124558541550600218) (lf 9298275985030361579536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 16107044948) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 990885382885965866) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564815) (lf 13086916660) (lf 7969840206738331500580) (lf 1564815)) (node (lf 1153027620231151776) (lf 8264925065921484406828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 122609103093823) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 909834889686761540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 114354578096136) (lf 2483200005)) (node (lf 33538124898341) (lf 131954482479188) (lf 9002947957855609290808) (lf 33538124898341)) (node (lf 1513271053890756686) (lf 9298239972726016966702) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194347) (lf 120959097602060) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3449251) (lf 846767993437601804) (lf 44531361882121)) (node (lf 33538930286613) (lf 963849490866274320) (lf 9003002015344788996178) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 12482936890) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 1004421475165995044) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 7305739396888977145876) (lf 10537361555)) (node (lf 68723839311931) (lf 864776894657495068) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 138555109113976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 945860937054306354) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953329809) (lf 963877534855512118) (lf 9002956954059747770404) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 8264961094718503436332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 105015708942344) (lf 16443547813) (lf 16443547813)) (node (lf 3260685) (lf 1099000917779185732) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 936842186350477320) (lf 11208417415)) (node (lf 96218744414351) (lf 1080983768276009050) (lf 9002902924058358759484) (lf 96218744414351)) (node (lf 47834460741651) (lf 1080969471201902644) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194321) (lf 860290892853379092) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 3539327) (lf 909830483788398604) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 123158187999296) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283625) (lf 882810541465698342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 11544059948) (lf 9002920916466635718676) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 10469670940) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537184) (lf 1135024762163740756) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 936849883938816056) (lf 2056431) (lf 2056431))) (node (node (lf 88255274414894044026257412) (lf 981886984287633466) (lf 9002893904764476096550) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 119858310889516) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 118753631862792) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 1004418179181199434) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624270987) (lf 3490139) (lf 1098986069003108360) (lf 13624270987)) (node (lf 7583834157) (lf 7084252365015470014480) (lf 7969903274725300846660) (lf 7583834157)) (node (lf 1089988771729391762) (lf 123151745450036) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 1004423673115541524) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 927831143100301328) (lf 990906273405468684) (lf 10537312389)) (node (lf 12953526455) (lf 981863889644453904) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139091) (lf 9298140903429819285568) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 1099000915765919782) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 13087653934) (lf 6936777502612443775012) (lf 778273)) (node (lf 1135011022429847708) (lf 1116978477548601372) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876579) (lf 9150593984532266614870) (lf 876579) (lf 876579)) (node (lf 8658034753) (lf 936852082962071612) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416508069) (lf 1335380) (lf 9003001993354556440618) (lf 12416508069)) (node (lf 1712331) (lf 9298140892434703007788) (lf 1712331) (lf 1712331)) (node (lf 8255266891) (lf 105014500835340) (lf 8255266891) (lf 8255266891)) (node (lf 3211569) (lf 1044949475577888848) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p32113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e406653eb828605b245cc697077a20d445c51df81a6423a890d12123bd4fa60da839ea7cf06ec1cf53e58bba175437853e38c2e188c2cf53e180c6177c1ee51dd815a02a401643bd874a0ef28b3c38f0d72044417651578a861e142af5123a2461224251849f22a9448e89184970926455a891d16709564a2a23fc3b308fd4486890912309564772890c497092644829efc13902bd4f7624b928ca7b71df42a393d508b621ec43e88d7119a2234436937302f612f29ecc77d09b2147467e93d7835222640af87d590561f529eac13d0e06116c27c53d38e160cba2b1c5430ac54f462a7854b09d94f3e320863f0b3d4f361c7811105d14f2e44888bd917e22f267ec543035214742af4cf799de33dc22d8cfca793456c949848b251d478e8b79295092a4afa847c3a5008203dc84783bc88ff1a1423f51dfa24a478c24a91dea78f3a1c80b84951f7d4f168a9926f092a496a23fc0e908fd4f0e3c49343276e167a198c38d06614f060c3819102551fee40f87faa77f063c0ce812aa77b038c24053bb9d8a3ae42428ebea77315342a7847aa76f17742ec876ea76b087c197429583960a529d9c1b102554ec61d980e308fd4ebe3858330a6871e249a153ad8f1a0e729d5c3b308fd4ea62e480550bce01b49d3c8a70f6b222c3da53a5837204ca9d1c11105dd4e861d785d307b149f693e928308264a229cfc1b306da14f49cd4333871a0cca9cec38d0e160cca9cdc14302e54e6630a808304654e5e3b9868d0e454e560d980ca84db0e441365393871606d41cc41e5839a16fc0f253918b4a179a10cc1c900ee08629c7c2690c9b1934324859e89c312c427043b9874a0ee21d0c79907414e362d283bca71707340ff82ed03f940ee06080c320754e263ae87530ded4e1e08984caa70b0e3433b867b06694bd61d4860125ea08729c1c187032204b210ec1c900f6087241ac88b10694e060c3819102654dfe2df86a0a6fb4c4c07b47c991161f229bdc5b70e7a1a829bcc73f0d454cee1d28157077e4cec847c8370f97207c3e5507da11e424c249907ca6ef03c40af53758b5e1754382537389b2157a9b8c38b0f32070c1ce536f8f32070c1cf536d86e64dae3c6839ea6d31de41cb53678a861e0421e8560a6cb06fc1cf53638e0a1e1c3b74803875e15442a783dc826b1e6409a457380f6086a067c8c510050326067818b019104d62a581c30ae504c6098818902694d86074848285bf0e1c16f535f806e0eec9aec06926b71ebc4175359806e0eea9abc3af00ba02c41ee5355805a045414d82eca6a706340cf80c6a6a3223c9a7c8cd0f9d4d3608981328e0b1c1c382859ea6970e2c1d0442f8aa202c42175349904e225644b8894a68f1c0c09e831ca68b0e3438993438c7e1dba9a0c54d071a1c543b7533f8d0a03a4151533d837e03120bbc6750b3e1ad4352417582ea061c0bb533b857612ac06980f8a673169c0ee53378b9a01641e65335a5a64cc6035932b8fc21ebe46387aea28b015403647a9a0d245143d447a3905e01543d187af00d94ca60e385cb00a607bc035827b0bc91be6385876e8deb1be43aa86f4a28b00dc01a932924611ea63d483a526551ea69959331106a1ea43f385bb0b6e492c2d0858b0b0e46440e281dd059e0b2c15c90d9228a489490381db01c20a9419091eaa667013403653318b420eea997c79f10594cb611c92d2a65716e491853298b824642993c25923d54c9641a87a90fce4b4a991c6c302360bb2422c845118a20b2990c0bd20d14c7e0ab809083b700f40e482410b5a076a1dfc5a9008212ac1df531d8cc619743b7531b8d061c541525319892e035407c53178b560b3c0ef531581f24c4e3f287c7915a1f1a988c845118a1ee2987c6d90dbe1dba986c18b031209b43b282eea617191413653098e12141a983c54b0ae54c162fc93038dba1ba43b752fb8246037e08e81a281bb037c06e81a28fd74bec3f5442f8c9e10ba135c39104d54c062a8864f08654b860e992e0a5ff154421748419116210241cc8c510891e7e3cf8838800b001400085cb03dd4bf641c92fb918a228a3f9c8c50fe54be641d884690cf044c0d147a58f4a219a452c7a3114920ee3d1883aa5ef170497852f587ce1fe642687f88fdb231c3f642678722099a426c7a910991fd63f688c70fe94bce46287ea87830eb41e04805900a1fde45d87f6a5e307340f252ef8b96179a976c0e30201045608c811500594bae087810d00590e7e1c5839ea5d31c240a28506a5cf204c46b88c88d53038415146a38d52161c35152e5839e097c11652e3a5c6121424c922ea5c748c42469240a5c3038433d82a2a5bf06240c88172a5bb06c40888132a5b7050c0a092d0a5b3062c0c98172a32749341659192a5a707140ed52cf839e163c14c81fca59b4b3c96992cca447488c96c82a9057a461296cd20b0556467296bd0cf215a0ae487552d3a5a64694155920ca59f4b3c16082a9057a462a96ac75b0ea6050c19852d3855e0b148bf52cda59e4b32968c0e1005a166c15252cfa59e0ad4165917ca59f46541589208a59b463490082b92455488e902918f0562488a965c75b0eb24b2602d805f03454b1e96384d909aa35d2963cd8509a635e284ac3a509420ee281ad2c7206a00c401a9094a06b4b1c822803b20694b1e0198039007e40da962c1af072d) (ReplayFast.packedGroup 6 0x5142978172a8f716142ca86a4a8f316ec9785477836205caa3ac87d111d51ce17f9370a8e31f4c413546fa8560ef2a36c75f282d4d963cb9364a8d7087c9ce431f82720c7aa34c13f028200b218fc34b063d4dae0df936aa8cf050c9ce54658d761dbaa31c70f0662518633f876ea8bf06d4a2ec797073d516e02281e4a8b3011497854578bce515645287e0a8a7209c44a8562a893050ca245451843e505c0c9939ca89f147c3bb8560a7cf1e349f3544da7ce512e10f87530eae0ccc0c99416a893087ca0b94478ebe0cca18fc6ff063d5116305822ea88716f41e05441848e431a433c54f10cd50fe3ca9374a87b1e5c335543b8e4a50e645b8822a86f03fc07e802c913f227c43784bea86b139c9a65433828a502aa18d1dd04d54fee3c5853727f51926133826d0c9208caa17c5ad008650b61db81dd28571fa441b542983725074a13c199025550960de856e822b045417754238f2e504aa10c7150a15504e0dd9412a83f0294a0ec1b90189506e08882eca8331e640e19412853b1c3c0a3829d0669505e10f826aa82b21ec3e6541386124d2a3eac7d511a550460c5819902594e8e9d18560a81f06f42b8540d8a6e15c29bac1b726e913ee37e84faa8170fb4284540987de0212a03c14d0e2a1422a02c7650999500e052826aa6a34d440b05401814a4fe29ffd3490ac14ff63ce882ca7f70704228857089f304ec37e845b09f14fe6322826aa7ef193c13553f58dfe1c929edc7a510654f561b182a4a7931bf427c53c3916e22aa9dac19902654e8e392938f916e223a1d0c38b07414e3600a93aaa6eb14e42b85373906a1f6a3fdc7fb0fb94da644e888ca6bf06ec9a55359830a228245cc5a911714d563228268a687206c44c533b90260c7299cc0e90d0a0a92996c011003a040298bc1cf27854c361c79354a5eb1ab49ed52db871e4e8a968c391271d4b161d2935ea12b448c9e448df8efa4dca46ec1d325b5236e0e992d091b315149ea48d7806e4e32383c7072685235603d92f4919b0e449da48cb839e4dd2463c38326d123161d29358917f010499d45738c0215ca45dc18d261922c601f9316912f071499c488b8b4e4cb2149c1cb0525075e0e281d68437072410d43eb87520faa2b0c5430ac10f1e1d383c6879b0e9c1e641f1838e07c20f6c1c703d907be0e381ee87cf0ea41f342e1870e0b8216ec38705b90c6e1c2831a83bb07140ee41d9838a07620efc1c503bd0a5e0e5829690ff0e0c962439787060e5a1ddc3a5077520ae0209094876f0e941db446d875611b21e4c3a707910f2e1d383ca879f0e9c1e74469875611a2238c3ab08e111ae1d5846a89f7151427d441b8a92106a3ecc82b0fb120a64158828903720ac40d4811905620420c2c897030921ae44b886a8fa7225c3e94853912e214a40fc89710fd003e40f800e903b207c40e47e9903e1fa23e1c81f0f851ede40f87b6900f207c40347a791161e9a42ec88b10b91f0644587c0915f22c44574809917e2022437c8bf10dd22de46688ca90fb233443e4815919a205244ec8d711391eae46b87aa90f7235c43d485191ae2142409c8d71025202e46b880a915b22b445b4887915a221a43bc8ad10ed221645d888490b722ec42d484991762122400c8bb10011ef645d87bc90e7231c4394859918e21623ffc8c70ffd226e462889a8f3b23143ce4861918a21823a8c8df0ea122ae46c8750914323743a8489f91b61d4244ec8d50ea1180e45586028b0322742c0489b913616023eec8a10b011f6e44f8580830b1f6c0c247d98fba06123ebc7d903091eae3eb8184801f1eac00747a78f4e003a3d0c7a1001d1e763ce800e8f9f06a42a18561111e23343e7813902be232c37f8723111a235c40982bb06390c661c28318863b0e1418e431f870a0c7a27cc54509f112ee2a384ba897b151c25e44bf8a8e12fa20cc5490831107e2a4841e883b152420e43e587520f921f4c3a907d10f8e1d483e288df0eac237455f8a86157a2adc5430ab515762a1855ca2af06bc8ab53d3871a4f4a984c54d26114eb61c593ac8743070c1d053878a9e4e1a9d7c38d275d4ef61d993bca6cf06b49b3421d8c0208729b0c68526c10efe1d283bea637074c98d5347870a4d1a99bc3a7266d4c2e1c8930aa7e716cc1e052e98a6a4ba2134c39104d109be1c8826e88671544219422d83a208b2118c1d1046108be0e8822e8a07153428143f987620fe2354c1d30d5110b62a8842c8857154421544318aa210c2175c38f05d50bbe1c782ee85e30e3c178447b876611ea19ac38d06690cbe1c6832e865b0e3419641fd839e07f2119c1d104654b9603e92e4853f074c14f42a383a60a8a241c3b3090511f61d9847c87b70ebc1ed44cf8a9e133a266c54f0999132e2a784ca85d30e3c17442ed871e0bb2153c1d3054d0a860e982a0854b074c152423583a208d21eec3af07b90f661d783d887ab0ebc1ea43d7875e0f5a240c3b30901131e2a784c68993153c264439b87160e6a1cec38b07390e661c583988adf152c2b7450b8a9a142a283c54d0a0d14162a685048a131534284456d8a9615b22b5c54b0ad515c62a58570a7c30ebc9f05167860e459a9dcc3b327714e660e89398a6db06d49b6533f83a64cfa991c38f26454fc602083bca7df163c3504871912e21c2406c8bf10194fb602d81a2819b)) (q (ReplayFast.packedGroup 6 0x3bcc798557f871a0e3c79a8ef31fad55f603b808caaf7558c2e48dceaaf31f9c41a88c4aaef00d43d15575871a0e4430a8083046955ce41b87b700d95156a2a85e4aae318041f3556f8f3a1f7c0ee556d8f4a20faa2bc5a728ae225aab5c24725a54cae99592d2aad3168c36593a8813f152404f81849ddf034c15b8eeeaacf1db43ad84350cd6067c2188e451c4638a4ab2c4130cb22beaab1c38f072255862ef806303f9557e01f82c31ddd556e2c6801b03f90f1e2e483c6aa7301ec30083e8a88b19e434f4efb871a0e3c76fc0e90d0a0a9a76dc1d71daf555c0464ed3809217062e083c09d1301241e04dff871a0e44a224b3188a6032a10cced71d1208640178b3103c637fc01e83c11dbd2cc610c802f1dae51e4744421984322cc272acc5f04ee304a598ced71d120e341c58b311caa094c1bc4e55966237fc72a838d031a06541c58edb02da0554989838d071e3b4a598ce551dae3a241c6838f167a3b6c5988ed3859a0acc77d8ed31de719ec1504b319dae3a246ff8e55167a3b6c0aa818d032a05b41c58b31167d2cf61c6818d032a0e2c12987412a712cc672a838d031a06541c88edb1de605b45988b3d06762c843148279168d3bce0aa8dfe9da30cf462942199dae3a24022947904323bec1c7838d297e3b4c76b8e89033e06341c8838b1de63b441298edb056a0c4c6248c0b04ee031455b4ef39dae093c7444ee580ee02426d9c0bd0119086676b8e89008a16fc9788dff049e3b4403b8219046e023405e8db284333b5c74480450b7e4bc411b838f071a52fc769818d032a0e2c3dc87f32ab63b6c1278ed11bfe0c4c10e82191dca1014779817302b62cf45a7827906a218ac3188b92aab73b5c74480452aab16fcaa0c25325e13bae37181329daf55047698eeb05563b5c1879554aaaf1ef43f15555aa823b4c77582b91df60ac4aab5549808e510a775cdb3006a3bac3f387b50f8237fc12380bd011a001c0334eeb9dd65524aaa86ed2ab5557602393f2aab736cc01a81dd03ae16ac1228efb2aaf556476d5555aaaa3b7caab8eeaaab31cf435155578b6654f40cd818d025955566d980350b5a554eaa881dc9def16c43524eeb9dee169c7758edf0086225caa8c7e7106a0eeaaa7c73b0d4554e60b78376a6272cfc59e833f16913bbe07b9313112d3bae77b9549061e36cc01a88970fce1f247778efb0b7a1a8c35283c10cf2011c7758e551bfe0354079815502ae3b6c39f8ef29ddf3bdc1878c6f0d963bbc0938e552a7203dc254840d1de555362e480550799552e2e49390aa930754103554789824ec2aa2c5d307b5550e33980db08d955061c6838f05420a7c99f94bf0cf603447758e551df6125c167803f0b5654fe9be81dcaa7b011c1e0553b8e7a0de2a9cc38d071e0344069829f1da554de33c93bcaa6b1bc409386eeaa670d444635531870a1bfc44e552f8316064c0b6552daa5a315419f8c4aaa5b0d141a88cb2aa570cfc08586b1051a0bd416f88c72a53202c4105527aa4e54a4688843b15dd54a621e843715cd549e5788d13087234d2a92c043264a0eda23bc58f07b211daa91c1d1039e09a223bc477099d51863419460aa431abc14682f705b9547e8a1923f059e463aa49c02d23ba524aa8ec26b04da088c0fb859eaa3706f4089856f0eaa1332a8cc1910a1552de28886fd0eee06a4a27835d296d545e0d98172aa2b06ec1cc551380a600dc036935ba6b60ee2a88c14d0e2a141aa5cc7772971543e3c886f2aa1b0284051802caa1706f4a06c78b2819542609c95078dfe0c72a82c36b2739527e0e1949eaa0706dc2b7550186de0e7a965c757259609b2a7fc1bf29ef0c2ca7b4817901a205aa7ec815115553ee2d683bca9f34e3c39454f78f264d2aa7ac5190a2e35b29a8c1a90276144c9a8855e96572cac5ff8513165d2cae288851f165553ce1c286ff0c6e2272a78c11b099d4e8e37e93a2a9df1ab436a54ed82e64e6c0a08232a9d70e340a181a2a9d3050c19943f1828a0fc428454e78c9e02c421854e595e6539469d5409828202aca0454a9821652a2a72c43d1a6d538e2fc820aa9c352fc96654df902a208aa6ec60b0461519e1b694669a2b2bcc21c8d14a9b7050c9d74acf85ea2b3aa6cc67b0d49535e29d81b72735535609d851726ed51ae0a1946aa9a7042c3588185101e0b7aa63d4c702920a7aa68c5b70d41533e02981f0a95b193ca5654cd84ce532e0cc82f0a98f4cfca6382a0a9931bf43925497a92e057aa63c6830a0d4c6e3ae931b05d953161b4939aa9870a349a354c1817a41d2a5fc0e1053d52f608d84cca977044c26654b98abe52de9c78722a96b20443a853a38eee4e8aa59d1dd04d952c61d983b10a0952be0cc826aa95b02c413654ab8cf64deaa54c6b105bd529e217939927ed52761f6949ca94b1a44078916ea9471f6442a54a182161ac49ac549f8f3215c2a4ec7530eae1424a4dc19325fd526617e934b0eaa1d5ca4641618faa0582a4bc7d3103152562d283ba8f9f147c3e75493844209aaa48c1930a11523e181948b83e609a41338765291552360f9826d2917066417754898bbe018c1ed544d86c65132a43c21f27ef02c49fb5485811a520e3e18836a903229441742278e26089c1995463871a518a8a8d27322a212ac92a547fa71e157aa05c709281551f611f90b28a5f) (ReplayFast.packedGroup 6 0x36ec10c95631fa21f7c3f38839106a373c7da840908063ffc7f484131bb301e41f34dcf96ea00d41dd4b7596ea373c6ec8037006238726eccdc9007a36926e7c2191b76558c3b6875b0812100c9a9866b1b9e379c57d8da49b9f36ec10c956300623762613c27304fa309a6d7c5c90bc92dd66d78dbb0432558c3b6819f031a06546e78e651d8e3a8c7468e9d1bf255d47b4840d081210cc75482510c563b0475784131d3205cc32c815b16e939966dd82192ac61db40cf875b031a3d240628f0b1e4636dc7888e05017a102420184311e3219acab28f129b9f36bc6dd82192ac63d546e78fb51fa2379c7228409080602f411e80771ffe3fa4abe84130c02374e3dc883907cd373e73284030812373c6e94e65843236ec6e48e651c3a02f411e88a70f8255f26e9c19f031a03146dd82192ac6374c6d28dd99c5a030cab34dd38eda36ec3ad866b0432558c57d80bd00d61ec43de823d2af9373e10c819f031a0314ab18dd3080637642048dce9bb3369402a8e229ba7372402a8f989b9f1db46dd875b043219acab18afb00aa3e6410c95631f8e067c3b684310eb6063420685712a4d2bee0cf876d0862373c6ec8dd30cb203042098afa9eab36bc6dd82192ac61db40cf875b031a3b1c7518e9d1bf2102420184311d5e3aa42098ecb8cd6032c32c80c115f5397e97c83e69b5f0ed46dd82191b5e397c7658de72af60eec4168837105e1fcc3e188a50bca19646ec8f4907fe36dc6e98da50c0201ec11e808d04f6086a765cdaf1d9608641da8dbb1cbe231441788a5106e1f0c3db95631eaa3d247888219071e0e447c185e50b864ccc0fe4f838432558c32c8fc707fe3f04711807b017a08f40464f559b5e3b2c10c83b51b76397c462882f114a20dc3db8391071601542e4806b0bca3cfe13d8283183d3b2e10c83b51b76397c46288370f6e558c7e8805500d602f47224daf876a36ec10c95631eea3a8c6d780551d953c0e10c82371ed2091c6dfc2391c0936ee10c819b031a080c0958219040608046dd8f3f0b563e7c7818dc91b7e55dc16295529e073cfc01a8f9f1b7616ac10c838f072217540fe804d1e060b140ee87e70f6a20d403588c51f053c0e79f80351f3e36ec2d5821904063d54781932511893e7e10c838f072217540fe801127e53cfe6dd8219071e0e442ea81fd009a00441008f3f27e63a7279fcdaf0b5255dc765c3bb106e1edca9d806a9b770e3c10c83910baa07f400893f31b753a561c68391205d36ee6dd8219071e0e442ea81fd003a004410182011d3a37247aa8fbb006a556c9708f310556075c3f387c11b9204040a78e1d017a3e7c0474dbb84320e3c10182012aee3a542d68ecb1b7e37b49708dbb0556554a765ce950b5a0e3c10c8391040255dc2ea81fd009a3cfa74ac38f04320e4410095770baa07f40268203071a067c0c6838b1b5e3a5476580c52a7637e403587b10f7a55fc74c839504922b440498a93069618c4572557f8336063439e8eeb0d4555de02180371b5d556e11b82391ed23c2aaa8c6e30bf13e7e03b80791e1655d47cf553b817a37e28efc03726ba0ef2817c2551faf182c11a4f91aaa24b4a7c5c6650bf13c0e11b82391ed23c0a7c3c6010ff608727b7c0372ae53996ab18f990b9207fc7aa8e5f0bce1b347dd85bf1cc92e565468b9504ee2eaa7b4c38d071e0e44117955b0459397e7b781ff1cbe3c8c7a4c24f1bfd397e7b78fb50b5240bc1c6838b1ed2560c7a48e5f1f22094ca9d4f6f8b4216942d18e6583fe3d547c38f6f1bfe3c2c0cf818d25e2560470e80c5008a08f454682ad1cc93dbe129824f1ede3c2cac08e5f8552397a7c3cdc91f0702f470e4f759eea169c2d28e9c9eeb3ed42d68ec69ea320343eb4c21850609ec6104f458b6e1cec34f4f2b8956477a75ac0432b0a0772748c6f10d9a31ba72fc38d0626312a728c5950d41370eac18dc31d3a3cc4ac382b105563eec7b78f550e7a397a6e1d5832ac6370c7518e911b5e00dc02a8eb51d960aec15a8e511d323cac3a08ec1094a55cc1de4f2b871a0e2c1bd8379029e05ac11b82511d8237e474684a51e560ef275ad5631b863a8cac18e911e8a3a546d78055006e072c1d2838d07163ad472880d305663a6439e837b06f2053c11b82511d1a37e403b8ebb817a1e743dc80889d6b558c7518daf00aa00dc76385c903361da409384cd1d76397c39d8ec109320ef4416879f079a12c475a8f4d8cf24ec27a2c38d07160abc1548ecb1d321cf41bd8379029e08dc1288df91d1a00f41dd8f2ba9063b926e1c38d0716010cac48f2b05620adc1558f450b6e3d346e18379046e094496987e70f820e341c58379046e0dec0a78e5f1e063b947084e5f861e1a8a6e1c0432ac63dd47a88e5f024e3e1c6e19577077a121c35386791f053d3602195630e7a1cec7ba8f511cbe3e2c0938f8709320ef4abb8dc29e8b010cab18fd71bda015479fd57307753caeac195631e9a55fc7a48f2b00863cfc9694f2b871a0e2c11b8dff1e0208fca9d8f2a9e7f16dc3f387e1106a22941de954b0d8a1a9435186790e763cfc2468f44ab13010cac1956305723cd47a4888b0fce1f8441a88a5077a1a3caa5488ba5a6222c11b8dff1e01561e74e82b91e6156163f088a52a9555e6abc81dcab070e341c7839105420a7c2c7801d03f956061c6838f1f76))) (q (q (ReplayFast.packedGroup 6 0x39242d28f0b1c7a1b447888f69077a20dc3db8da90f463c0a789c25903dd3c462438f751c6d3b1e07184828da33c2c71e8e490b4a37dc02084a1077a20bc45286d11c9e1b2c76346d19bee39247858e3d09421b4436280410b4a0ef441788a51d8d1b466fb80410b4a38f425083bd105e22947638df70082169471e84a1077a20bc45288370f6e1f2c41692f31c7a1b4470a8df71f0603dc7888e1b26f619ec70782b71e2637f2788cf111bed3c2e72485a51e1637dc0208f55077a20bc4528ec71f171b149e84f838a9e153406880d501a638dc707868509053c462db86a30d4a1cec33c867b1c8638dc707815901aa0acc07c4f0b9c923c447b48f751c6e169478587b7106e22a41de8ec7091a1b14aa78e429e233dd471b8e490b4a393c7b484931e213dd62a7854d1e753c4678883bc9ed300dc6d44f55895612547278e371e9319e49dc4f3b81c611f279ac3b326c13cc63a08f2382d614fa789c1ff1b524ca47014e2d8bca38b40354f11906e1edc7854f019e02389a785c54f0aa236a48a28f0380da389c0298f01a7c2380a77dc2531daf16eca2c4ec78b4a153c2a8954b1c4e4f849778e029d831ddc394453b8f1614eca814ea98a222de2751c715029a0cca74cc44f287d3a560dd830d2695237e2a1851b0d16237c732d3cb0da9397e3c786f68df31e2437c4e4b86060bba722c5a508ae194c1db8e3fa902179271cc05903dd38ce060808c9c5338a415c82bb208938a682382cf20a12cf61258b3c95ef104c57b4e2385c609b270ec46d00120f32708c60100ee09041f4884f0fd24b4a705c2cb0496077a6f9c6cb09b5311e16681552631302e3848502967b0b240aa931503bd2cee03c808c80eb0eac06c80750f390486094812103451fb60a2850a8fbb172402a83ca8f431fb43d0429585c60a8a149c6c329e10a4602181de83e30db4a6b41ed808653ea0f4c34b0d3103ce0798e1c83371b9caac40f381e637e459e81d90336063402185ad1c1637cc15b80d303d238140f68e1105ae07743ef92f3019e0a542bd866d0ce607c4719804d00b2388c097838d072213041ed93ab0b1a008c11a41ed83da129c25084ab1c7e38e410a8e4a83db2cf470582b7285d07a606982b703da07641c6838f0722311c62681e9182107b606982b70b5a010c24a84a7094212ac7198e3f1c72392c33c81ed1c220856373937883db076416b81dd0fbe4bcc0678839052a0a4c2be857b03da07c410a804d00b2388c26083d708f6104427784fd07d638a20f4c2150b5a010c1d281c703d255ba11fc0db0ce611ba079c0f31c2d07ae12c857281e737e459e818d032a38747058df302da010c2d682b1047e077c3ef87e70fd21f2406983a5167639140798291062607ac7024291874a07640e3838d0722302c0f4879d00e63a520f5c1d9038e0e341c8838b05220cf460681eb03d21f743ce85fb00e608d2079c0d301e539161c6838b17522eac19e8b20847f08dc11f8dff1c0938b613d81ee9b6f1cec6d2c5b70d4d33a619f8baa98871b9c3524c419052230a5baccd319aa144c5a94b3b871a0e3c1c58c4118860cf459d4b3d99d237e46db8e4b1c3a0e945ba8efb03b23d247198e0509262cf470882051b4a391402988d70b9609644168de7a5e607ba59ec38d0716379c1298b3d06f1379e6f982c71e9238140ec83910716385c12c8395181936fe3e38833077d33a61458ce90b5a16acac04ce99b7e38745ba8df31df638cc0218ce89b9f1fa40ee4dc9829e03d26dfcdb71c9533a61678ce903b936ee2d78f8a9b6f0e341c78ef299d3125c06a937c9867014c0334b75871a0e3ca5f4afb84b20e54142488b8d9a1a5a10cc4950779076610c958303b1210e03c84f107d107660ec8b751bce169c57d88431e620eec41b87e91115210e204884295f707645ba803b1c15210e10c8843046e3da40ec8c33108608e45ba484383b2086442181d916ea086457d803b2b06382a57dcde715f62dd42d392d30fc222943ad4afb83b20864ab18afa9867560c7804afbab063cd2421d5831e751d6e2e48dec83b336fc6f38dbb0432558c3b6819f0eb606341c8838b0812100c21880cb0cd607647118e2d1c52559c32c841319d209dc61941d98eda36ec3ad8dbf081219ac0cf818d0196100c42181d916ea379c2d382192ac60e341c88afb017a4b4c3f387c12afa02346db80731fad36de42181d916ea379c2d382192ac638147888db71e32015405f93349b8701ac9d385e49b7f2dd410c8dc3046e3da46df824716e9370e0ec8b751bce169c10c95631b864b4c3f387b5106a373c8a28f989b8707646e181d916ea379c2d387e7106a0eec6e44ded8cb217926e1cb751bce169c0ea8dbb0432370c0ef41d983b2210e7818b7483b337b45ba8de70b4e397c42187e903b1397e5ba803b0086387410c8de716ea00d4abd803b0002558c20484031c4638b472f8e289bdb2dd401a8043005e0ae46e494431bd9397e20983ca9bcf36ec6f38e451cca15dc72f4e659b76391474c8b751bce00d40ea82191cca17ec7518f230c023fa42018dc31f6a077ca158dce9d473a645ba8035071a0e4411a80731d3b02f476b92d29d332dd46dd8219046e09047b48f229cbf36ec10c95631fa201545ba81d50aea3dd420484031ffe3fa420980791cbe0f2a732cdbb1c8a2dd46f3803525a6) (ReplayFast.packedGroup 6 0x3f8c25984b10aae1f6442a84189d93063c0cb86310e7a516c0b98f7b1d5a092c5944e83861e04ca724c54b0a9a38446b08bed0a3e18c46b34e118a96153428e852117fa18c46c34deb9e92063c0cb854d1cfe39bc0b78e7709e238446f58b789c2339bc73f8f491cee13c42a5854d02b6398c7088d610a3e1cf46b34e119e9239dc6f5c4850f8a39ea6dfc03b25a5077e2d3803b03bd35de278823e99f319ec673c0e105492fee36293909707093ca2d4b758076169c99242918b5a0a4255fcabf00d52b5621b8d3c955711f49dc801d0b1e200a437c86f0fad22c623e93b90fc700542c383c08f8b4efc3dfc6e727a103ee7248d771fda1efc07d90270f8a3ee47a4901309e2123470847c581f6409c2db8d771fda3d2480987c52a7a3a0a3e2c18f032e1534076815702de13c42488b7881f71f143f18e830e762aac07d86a31b6e163c33c867b20263d2c5fd82ad0dce3daa07dc7e31d061cec01c854b0a9a14fc56a814f19f203ea3f1c73b155606842a5818f0a9a3dd429f9013081605ac8018db71f26163c33d8bfb1e96049c7b58deb018e0aa405f8aba8f7f35dc7f6807920661efc81387e31eea404c5ba840d1f72124c673803d0b520ef45c1882d1ed6049c458901e99cf3dd4809840d1f72124c6738ec90b5600ec1de803b0b563dd4809866f0a96153441b88330fd222b40ef869904961c5c7918f9299cf3dd4809866f1aee3fb403c854b0a9a16ec2068fb9007a16a424983bd106e20cc3e188ad0d321c5c29f814f28b208dc0484b759eea404c55587590ece117c2338b75188f049c37893d097070b141608b8296eb152c2a68d610eb21d9c80f86ef09ae3592458c5510a9e2aac2588fd327c23be40e38d771fda0ea467347e3a0663a0c01c8b75202622c43e388330fc522c606a88b10072152c2a680f5188e053c7c987410a7d2dd6458854f0a9a0ecc9b0847d1e96034415d840d01ee36fc7dc48b189561f123f1c3bf0f8b10347dc47bfa06635dc7f680790f8a3c945ba87e31ed23a0c0ab84a901221efc3e187c10f8e20dc3f380f5001a22c27b4cb750fc635dc7f6903300f2153445f8fb90b5212941de88370f8602440ad8f9304a23dd480984f117d92dd601c803d1d0622fc7dc47e3846e40cc2a7854d0fc622fc7b4901301c6120c2c3945916e93da66bb8fed09e240cc7dc8f55894a38462a68d1a917f16e4a9e47e3846e3a0c45f8fb90b721f8c5bac2471d9122fe2548157117e0efc7a5883719261f2c80980d501e91f8e02492f08f8b35dc7f6903316ea08f40e48d771fda3d5441887c50fc622c47418efb1c2200ec7644b758422143481987610eb2152c0c781970a9a3e4c19981730e86056c38e8b7517160c4c2788f4b1926404a708cf751df6404c76484f10b563842458c03902ae0efc25480fb11623ee41668ec90b723e4c02495409eab180403c87bd1092210c8098f751d0600e498f4d779aee404c7aa8f751d053d56724854f0a9a0ec46bb901326c23d2c2a88609080610141fc8fb9204e008c45f84830cf240ca6bbcd771c9135f62a5854d1702359c2898d6c9aef35dc6be8e829e1715342a880830c2a0fe26d1c73f0a7d35f62a6855107fe1824201840520060fe47dc902700e6020c01e848d1e4a0ee441b87c31c66090c1208b8397063e4a6bbc0d50072100c2028fb9204e12540ab80f519f31f1c679c8330771339e3ce804d07ad027604d809d0f3932de45686928daf22f436b4c938a9e153479a4c2386420dda5fdc54f0aa2407c25883d51fa52fa600883d6970f189c22b4b839df63b22555caab0a96153c2a68b09170e409c5c18d75277e3dd480984f1091a3fb42018fb89707153c813850f0a9a14745c1818f032e05bc7ba80ff202612342478fb9288640ca5c3c40b170d2f360628456970f2c242068fb915aa3a0c555854b0a9e15342a890031eaa18ac3138625080a14fc7248fed170e2f345f48d5102d63e4c1ad8c74979b01e401e814f0872022c3e18837077616b47649459277d2e1e7b5819d0a96153c3b3854d0aa2293c6a684131fa64f8477c82ef19560b5c7a59361202612542498e8325c240ca584c54f1a312aae5558b090816409c2a5854f0a9a2e1c6ba8d5d0a2a189c6c04b87a04e2f343138b86979b153c2a685110a36356a5c3c54f0a9a357c2878d7a961f21cc4174b0995561dac3ac866a95ab12ac24a90331e92404a565c06901162afe3de87b09557153c5c38d290612368c5e687810ed606842a785410a9a15441878303283a2aac13d82831846339c6798cf918b2324c13694170c6e1abc0f38bfb196d2aae2a78aab04f22b6a555c76b0342153c2a0854d0aa22be455f8b0915562b2c587863704da505c35781e715aa2feea90870329692f360d0854b0a9e2f3467a8283283a2c2a5e6c5510a96153c6a686370a9a35d43ac818f0a820bfc186839f06c632146558d7f066e333c357877b0e0653f4a614b878a96153c5c38bf91afa09fc1848cf4970f153c5e68bfb1e16400c2a7854d1aee063c0cb8e49048e09247648f931df6102c0b790270a262e1a785c4351e152f362a78bcd1ed209fc18481a10a9e507456d4f698a9e2f725e6c28105060c245e64f558a96153c6938f0ba006153c2a88f0b0a9e34a2788c05325893c2e21b8d0c9e0700c405e8247265601c2368c54f0aa2)) (q (ReplayFast.packedGroup 6 0x16941d28f750a9e154404d9017001e129446b88370f6e45147e593e12a263bb204dc03d091a210c42283bc801f3dd46ee400b83be0fa42e0800d01f63dd42bc800b1fbe405c03c85fd0bfe37747ba80bd094a003c01e85a5077a20dc3e180bb105e22946d08541011605449c891df0d8e1b240289358801f169402780b6801715f40ef83e90b82003401e80fb0b4a150424683bd105a20dc43087c30d2e367c7f88dd7001e11bc005800901ae036404d863b013a02ec0a980b7816e477a0a9d4a3083502ee01e81530176022a04ec435081d026e2a685511a1d003e01e85a5091a0ef4416879f0a9e154400787dd1f8a4f84a898ee6801f1c046cf803d0b4a12341de882d106e15fc1d284d10a82026c0be8467001e027403b855682fb152c2a78d26801f153c2a884670e36003c7e2805327c23b9a04dc63b09e61c0401e85a5091a0ef441988ad106e1f0c41688610f3e15f428886930d8e1b2444e88a1111a214c04d841f0ab212dc426409b82fa026c38c85628ab3214c0c285590835155e31d840f086a155a426c57d0af2387238dc467078a1e7238cc03d0a2610e4045469783be0fa42e0800d007a03ec2d2848d077a20b4430857d09e211bc00486971be220dc3db803d00d91a5e2be83e903be1704006848d007a03ec2d283bd105a2184278846f00121a5c3ac87670a9a049c3788d308d2f16941de88370f6e1b34093806d1b81003607d8fa31f7e003436681271eb117162a785510b961724083cee127c23e72006cfbf1eea3eac247866f01f6168c6cd84d10a82290c79980e1001a3a840e281070af217ec3008f0f0b8a28d445a45c58ed6068434986970e3a0b147b98f590642094414f8e23045d041e24784f10cde168c1d488431096213445687a50fb61a4c234846f0b8a171c2e487190e36041c44f400d8b46123c278866f0752366c2a088b308d211bc006810716ea210c425884d115a1f6c34985c50b8e172438c871b113d2dd630084631e1d22ce43088b30d261c7477d8f729487123c3378d7710c222cc34986970e3a0ae47b98efb1d4117060ef83e901f61d643b386ef0b823e8c7df8faf09361b2c521854d1ac9290e2788f751f5528d645285e68b831d9c1f487590dde077c07d854b0aa2169401e8a43077a20b43cf85c1146a1b2c5ba85cb1bc2014c8ef80b5017e39147fc4b7581f62c247f18de10fba104c7fc80550b9216942a585511c8a02d48ef4a35807a169452183bd105e229451a93909613153c2a88ef127c23f322e0c0fb0b82172c2e488028b8303ec01e85a514860ef47f8882f114a20dc3db9391161217042c78b75228a37c25bac54f0aa20f547ec4b09a046152c2a7854d202e13c46b084d71ab5290e2528499204528d601e85a50a9615342bd85cb0b92200c25283bd1aca35ac4198511196d200e2a785511dfe4f847ec45c18a9e153476341df87d2077c017803d00763ecc2e08ec483bf40b40ef80fa8a531d643b38c4683bf077c45f8fb288c316e41e041df8a523dd4807866f08c2168c7f380790752153424983bd105a20dc3e187e9113618044018f2108c63b140ef824717d9077e2a682370c62094404881df1ace0d747c748039eea403c1d4854f0aa2290c1ef8d408a5307140e48ec51e42118e2dd824f28b111862a785510b96172420ccef527c23f3a1f4c0fb1e9237acaa48419075201e4294900f1f66169401e880316120eec4168837105e20e43f488a516ea0fa4230846311361e742e48a351f9d2dd62db85790bf618047908b831d8a4b4c2f282370496194c319873d1f1d2c2607d8deb2a9210642948fb3007a16947a4900f00f2063c0cb854d077a20b441c886116120fa411f86011e8e3c8467c8b83064231f476281731f1e2dd41ac8b789613200c7a4900f07522c24521c4670f3a28d47e780551bc928d6026854f0aa20f5a401c1c503923b145c18f208a53106403c85291486200c2468d971c223734018848d1b2e01e451a80909b2f08dca2d82471d4128d624687b90f8220e43f388430aee18047878b832ad63a82401cf491f56200c2d2803d1c2228d2521c0791e9213c428b8fab1006169401e8a35812221563e18837077514a620c80791e9214a42788fab0b4a00f41de88370f86200c048814f02b614647c2873d1af9200e11b945b1005180e30586328a53106403c8f490a523eac2d2803d077a20b441b88390f860fa430086031e3a02445c18803848e3ae2294c419031e065c2a68529100605cc7b9815b16f1200e2a6854f1ab628d42a88d430b6e01e41d48efb0e7a3a84353803b0b1e19ec7998d7701b621a4007804d078a200c7ce45298aa215346a1854b1ac216dc20c80790d12063c0cb85410b4a00f41de882d106e20cc41c88610f86221c4218d770afa17fc23780d701b2180c5bc8529011605cc38b8777013206b419b87210d4e234433d8d970309180e2a5854d1ac2053c0ad8e490a3e35f411b873d28b6091c74d44199e923f7c7f38fa30b4a00f424683bd105a21842db840f083208fc79c867b0d4e1cf4764815b1ef5106621a8fe71e923f7c246803d0b4a0ef441684190965155e20d88530c0512ce2a58d1c88333d247ef8fe709e616dc1d58d9f0a9e063c0cb85410aa214442898ec91702357c5218d4902e6119c04e8efb1d5a320c35386a30cf63ce41558f5d0dce) (q (ReplayFast.packedGroup 6 0x172c53d8b090f7e22ca5bfc5c90b962dfc5c784ab092a2c4e5898802971f2dfc0208b8f02a22c362e485cb1166170c5864c198a9e15446ce93e11b292e3e2ba942c96ff17242e58a7b161222cc2f08b75824e1702589cf4911b52c360ff884d1dc52b56a9e85c0950f3ddc9f08edc94f731942e485cb150e29ec4014a878b92172c2f084890946290c46d4a7b8b92172c2f08f4911b6122c38dc00b0e35290e7ba85c0946b3cdc9f08ed49167227c45948db8a9e154477693e11f9522ce45985e10d2d22ce2e585c90fee1d643b385e11d22200a44fc0ed277d21562a785511ba24f846da484d8a9e15441ea47f78a9e15447ad93e11db11c6e2a785511e011c6634b800b1c9e1b4438c85510a9e4f842e0800b01f636a47138035024e55a471e471980ae0822380d2f30f591b4602b86c9801637f20a8c54f0aa205420f5c1c9047607aa363c5b70e7a1a9a20dc00b0836390a34bc00b0d2e17f234cc69905560af479746999ea60ac47944697aa92170231dcd430a36354a2ffc0432aa517f63688e208b83002c6fb458185c60a822abc5a71bd9155602183ba80af015c005841b8da2103471041e985460cd202bc00b00ae1b4471084091c61015e0058df7086a16ec3b587610eb23bec02b860b049e2e0c3a1866b0c65015e77d843501f61dac3b081a10eb2153c0c781970a9a0ccc7ba8e431c12386c71b826b019619ac1cf865900ae33e4707841b19ee0c4c13b8c1c80af386c3b087590a9615443a18e4f0e3a362456a8d56801703ec2a6855100163c2c02b84050c120ffc20183f900e6155c2c085551d1e3c847878efb292a3c2441b815b0f8607a4048458181f61dac0d087590a96063c0cb854d007a3a847d98fa7019619ac77d80c10cb22c4c58b81730a262a1a2aac54d0aa218241fc807308060ffc20280fb0aaa3acc7fe8fa71df652547c088370f8615fa2aac40307fe101407d85810aaa52522c0c18f032e3a847d98efb1ee605cc121815b018203ec0d0818f0b02032c53d45818342063c31580cb0cb22a1a2bfc2430ab3056c04845579cb239d473485a5007a0eec2aac8370f8608f4060957c88cf1a3c6b841538c4e0e0202bc03b01f6169c005854d0aa2091c27a87e70f8220d430483ff08060fe41dd80731c663e9a005c00b00ae119c0a944b78a9615347984467881a00ec07d85a71eea13d43f3883508ce0eec25b8faa8a530ef441b87e909eb00ec2d3956a8977102c7d341538016015c0a9803d08ce3dd42068fab01f612de20581a1031e3e9c06586590182106e2a7854d0835054e00580570a9615340a984b704923cc474d44b7846e3b5a0f4c249047a3c220a9c00b00ae103407d81530b463dd43b081a1032e12ec0f48fa31f563a842e283a90cde011477d8f731dae093c04283331e1e07243008f870b020c4c3fb8f330ae6038446d829f04b207e477041e9896e07a476b44b781f6168c7ba8eb91d5a124c03c840b077a12dc75941e981f6168c3b5876103421d640c781971df6093c1cf826b066613d429483bd03d220dc3e1840b011a03047c045298d123dd4249849f0a5240320f4c0fb0b463dd41de883710661f0c456808d03d20304337840b1fe913d603c80771e2d07a6046809103d213d41ab8cbb04f6306227ac1e90d320d3c3188cbc83d30d0c0f444bb8016119e3ac876b081619aa0a9c00b00ae103407d84f508ce054c7f884bb1f7d054e05e81530f761ebc0384467881a37c42338dcc89eb08dc12484f503be516c74d44f59d9e3bec7cb44bb80f203ec2d28467081640241dd84b781825212233c5a510aa054a20fc5cb00a607ba20dcb031626116c58643e98b4e4b4a0efc16b0a9615346d141cb824e3a5a0bec60b0465054e2a5854d0e7614fc0a780911dca01e478b8b831d5905462e585c9016f3a2c9f08ea6813719ec6db4057801639bc02b840b1cea104c73a80fb0ed606843ac818f0aa23b2a02bc00b00ae002c73580fb0b4a15442a793e11cae102c73a8dad017e3c4202bc40d1cd1002e07d818f032e0fa40058e7f1cde05bc04d8057016d02ee029806c80af3a1c73f8e69031e065c0b784d100ae3a1c73f8f551cd1015e06c84a50b4600f41de8833115a20dc3e1882d0f3e01e41d48d8f0a9e15042a684f109ea39dc1d993611cb6072c33880bb0d8e1b2444d85fd07be22844388151097612f402b83ca82a3152c2a785511a9a144c5b740d98a9e15442e585c91cae4f8473540bb8ce2152c0c786930e2e1c7428885191cc62e3c048823729ee0e0205bce871cfe39a425280fb0eb2152c3b3854d1cf61bbc365809d9aca35ac2898b7e8137003c73b84f1081206840c7854d1cea026c6d6400f8a9e1534458400d802a0f02005c3e903be002c006800f0a523dd43ac87670a9a1bbc04e80b709e212146b240b78a96405c24d8d6b0aaa10247fa409d8a9a40342788d30801f077c1f4800b001a3dd407d8f8b001e1b2c80684f10342063c2a68de108123fe404dc0c7017e2bb2007c54b0a9a408c80b84f11a5a153c2a684d71a49003607d8ff1001e003436686cb1eba049c7f1400f8eb21d9ca9a400d9fe23dd47ef848f1a41002e0ef83e901f617047ba800d074a169401e800b001e3f7c7f8848d0cde0ef4416809b113607140e48ead08c63c5a04dc54f0aa2172c2e48ee727c23f12007c03d01f6) (ReplayFast.packedGroup 6 0xadc8ae4b0da2620b3c90a4b099612487c167913696130ae415b91709557065c0ca8a87a8c20a9253dc551014e068a521c1cf075e177c3824a358a26157a22ec4d708b9236e2a185471afd22ce14682d29153458c8dc82cf257121ae323859e90ab14ac1f68803a93a15c40c3818b0a121f2e3af92fe883b026421d863708391e8e0e187990add1a5e3c98e948bcf06d41ce455d89a62364a3a855c88bb1df4a7741519fe23c2c79340f9859e0aec749400d8bc2003434b40f785fe04ba07ac8bd0da90036076886f0bc21a5c07c80f50b6e03dc75085a71e923eac00680d5007e388459e8f730e7a054422e82c3056e3d6479986e70a5319ec350445d807e4c540ee41518a9615340a781570a7e3eca07cc5bd0bc22b5407687c481ef178402b815100a103d607a845d10aa16942f080f700ae003402080d50a520ef441b87cb1b8e03e46d440f781ea117442a85a50bc2179c0058dfd1c3603dc02182bd2af1179e2d2800d008203541de88370f961fa44018e9b1bfa03e615f80f881eb117407a80f70bc21a5c294c03701b2169400687a281ef16942f08da91b62002c01c8803001a51ba07ac85501b2169402785e100ae003402080d5077a20dc41787cb0f6e22948a285e71b521b149bc80f501ed11762d285e108ba010c4358e1500160034294486b88ba010c2d285e1024e170400683bd106e1fa443584f51b5121ae22e80430b4a03642f081270b8200341de88370fd2013c41788a50bca4b4c02a828123bd117606c85a50bc211746fe8057001a01046d487a38f460ef222ec45d10d503e60aa80f890d7178444f800a88bb03642d285e1001600e400683bd106e1edc22e81ff00a1215606c85a51e92178471b800b007200341de88370f6e45146ee4803858607723fbc77d26a11f763ee8e9305923cba3eec2b705663a6a22ed1451b6101462f0805108b912b66e4853e8907004c978405181da014477887c500a23bc43ac854b0a9e1d9c2f084ed061e1bc2028c19d031e1784268805108bb002c70140f582ae03d21f0c21f2a09003606c800d08ba0f8424182c9058612b47a484a1094e1254806900f1f0a08547b044ad9e9200fc2d38fab1b9a3dcc24893a91f661b149bc448388ba00fc2d3955307c23d2422e803f0b4e00342a5854f1f56122c7d781dd09061f8445285a7009e179a1f0c45d007e003406c804f0a9e15342a884ad1f7e0b3c24b8fab08fa4ee406880230cda16541fc8fa307c23732256c45d0b4e003407680d90a96153c2a684ab09424f1c81183b326c23d3c15b8eb509071b1427643e18b4e07141d3805503ba1f7c3cf879d11360f843ee445d801a11742418ea109563b3a241c89f090612ac0ff8efe890707fc770445d890600347a48fab113e3d24253900f094211748064483801a1254248849709163efc7d98faf113e1176373954e81df16fc621400d8b7203642a7854d1d12120c00680ed01de377424b848b1be21f146f040ef81da40d420083b501de3ae424b848b1d9e1f1475f40ef80aa14341d3804f038a169c8a293a90f5a1edc3d786c50f3e22a43f087dd079a17940ee84d50d5a1dec16782c9058603bc36a879d118221ac256845d11360f847f893791ef5120e3fb848301da1f14401902d092e403a401c4a90922405a3fbc54f0a9a0036006847c8fc721043f3448389063d243f1902d0946406a3f1c4a9093a408a241c4830e371274248900c8907403c245901a81ef3794019914481b3036405b80f70b4a041c02485a1078103de07b8ee30bc2036405b805702a303b40ff93be81ef153c2a88be901b202dc2f0805701ee200c2df848302a2236c1d588550782041c46b882f114a1c6c352858f10991c6e0278bfa8907054446d84951d12041a07bc15111b6178406c80b700ae125c0a880f711b505462a7854d155503de2a5854f075603dc36286cb09da2c2207bc0d9016e215402785e7114e20d446b8ed3020d02de2a78551016d036642a85e10b4e1f8c46d80d910061c6c01a80f7059e125ca9f40d98bc21a5c07680d902a21f1458440d990aa00d42418eef01b1120e42a80f72abe1fdc45886e7006a169ca9f82c92956120a458c0ed10df06740c7812c8fc71f8c7a488028fc7153c2a683b326c2036443788b1095611f49dc87e3020d22c642a80351ddd21be2f08a428f930db43a141078a9e154408345c781c204022e2c3d700220f0207bc0d501a603dc46d868501b1120e2a78551150d0546251848b162503de2a7854d01a2035424188da809f172c2e48855009e13440ce818f0f920146076812c809f17242e585e1161222c45ba85c90b9601444018b0902a2171401b80f71832171c2ba857b0a8212ac15d83bd105a20dc43087cb0f6e036464988db01aa013a06cc54f0aa228d2028c5c90b962c24458812701b205442e280371832171c2ba857b0a823d2446d849501aa0ef4416883710c21f2c3db804f88da11bc07a813b00e201b40d28051009e21bc25f415182a222c644f87c98b92172c2f0871a82a317845ba85c3109a03dc2e485cb0f92200c37385bd0d4a19ec79b82b702a11f2607b85c90b960b3c0a8cc1d02a103de2e485cb0bc222cc53d8b0910aa2dd42e485cb171e200c5bf85c50aea153c2a68033161a05440ee87e70f9203dc45888da81ef035424b80f6983b07fc7714b8f8b92))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c1a7891ea62f1db43af876b0eca4f3c98b81d103a64cca591c34f06722c8a9c8c33706862f04744c299065e3a241985333a6660bc29bec45301912e8e5d18bd4a6f7061c1cf50878a42421a889c77322254d861079353a8b250a29a8c1fd040d4d2608984ec9e233d547c98f10a22706a4889533b82720d0c9bb533383220cd2995c6050c654ca60e781d305d5444e1ae851f0d1a444c2af532591921c8a98fc54709f21bf498cc87d11554c56a8681a2a61b14846e4834b0272525a97cd23f2496159492645cf8b9e17e2435c64b10d54bd63b9868b0da93d567aa864517c54bbe0e194f6a5d325444a7859e92cf07d4032495587660ebc4b3829312a93d567c9941f1ea94b2e1d983af098d48560e983b30d0a167a45dc2fd293207cc45d51df92e225cc2cf51b183a2073c4494c1f983e09c48ba4c1f983e09cc56b4ba3953a09dc5d15189973609dc54a4b9f973e2a6272fc4eb061e397a8bdc14502dd44de346877d226d45d660f827d154d05e64648179267544de889855aa23310d42ad51139122223c45e88b70daa1d249cb50fd9a7e348c3478c7081eb1abc07a50878e461f540af50598d2231ba82ad3c32991414637f831aa08f51fc9fa504586a23c8a5d2cba504ee2f5a5cfcbd104ee2e7a7cfc77d0ac5046e08d82f08daf18947c986d6897b042c25e4f8f8a3e36d41ae94f88ac34f5c2b04c1398262ed2180c3010de12c268bd823d21752ac65848f9f1562471a589cb132376445415d91849c5338a47c74ec1916e3b02819d033215608e48605033848e08f48ba4ab185760b3c8c4484184ea0a04558470190821c02813c52b0ad5407e28f83571e45404e12390fc8293142428181492755400e1a68f1c96eb1e149ff887e8daf1b5c5ba8ae09fff1e042b14f9f96124462586cb0d1f3d2dd67ff85bb0b5e0824132941c8daf2f8c36b8b7505062a525bac6d716ea2a4a36bd00308a2400c21a875f17922f8436b8b27035e18b41ff840b17ce3b9c28483571c662f7a801cfff0b7616bc104826501993ffe7ff8a7b954a29ec54d8ba197422f4a7ffc5830b0a1944053941c9e733ce40d14ff180aa3c5c6d7465b8f02196c2b14fed869e3c8a2e6c5cd079d3fa60a6814709010fa601a83e900aa4cc27c8c4e50ded379e6f387de9c73010c7c847018b9a38e220fc701083d3f8e0d38fdf86ae231a7ebc87d10453f4e0e0845101953f4601d957d1f97555c9694e2983aa38a482782b720c53f1e07893d88e43232439047cf8eee1f3a7e2c3d9015a099a7e0cac705ee2ae27ddc27f05022b627dcc27f05022b8a61ec0a501992abe61e827316352a96557827f050209d45524fb584520de27cfd1b122260aec8c14ae195c209fc1408ad69f3b3e7413f8275183d3e76617827119c13e660a683348fd7172c20f87eb0bc93e4e3ab94129f1f38a482c4e658d1a39942b144678d1a119a7c5c6af11bd3ce60c98f3904cd304e56182731825309e13e8ac295c32bc413e8ce08fa320243e84aaf984e2b841388aae9f0f1eb40354f83851a32ea36bc1b30dad3dae3b9868d0da93da685980bd20a91fd63fa81ee90831fc442093369e3b06bc78e4f5596ea2a527a5c4e729753ce619280810c913cde19282329e630bdc17d8bb88daf1b5c792c19901893c8e8ab934910fd3c763c2945310fd3c5e9d3806a9e232f2413c8b9a9e0306fc9a54ef980aa4b12778c28315392e66381936894f729ec13d8279152529ee5cc8283151522be0f98dea8daf16142c1876d1dce031453d80a50ca1024e35786d6811f024c001808e91270294133465b912622bc32d4ba184ee2e82777c68d05f648aa776c2610ca12f1e776835106722f1a776cbc1068a2f5a773c18703260312772c03700a6107c380806a9dc7030c770cd891d9700dc41b87b700e100162e585e51146229c9798835000a0eea764c67101a60a5a763ce3f07753ad62108bfa9d2b06cc0624e919b1238b6029882d106e20bc97987b7114a38b2744c081046139d6130822e9cdf548ca494e598c9a5472725c54729a539262cd930c9117168c445455d8a1e15722bfc0770afd086602082189c8b00f41dd48df8ee6237a719c511274538c62d695249c4f1484a524e2389ae4bd23e7c3450f9d387624f8d7e9833173c60c4aab81ce2aaa51ac1a9146938462d293f08df30e3437c4e09807a0ef204fc389013d380e28994f49bef02b49654ded86d2512227cc51709f115562d68554971f1e5c9a5411982322e3a1f4c03507d137ae0888e4a9ba3139ca8d4dc9869654226dbc36b28d50fc629983f08a5f06dc2974db58352513a6d1c531281536860de94349b3f14cca1948d7874a235a2b9c1c90ae521fe3c2887e90ab111c42a4d9d81da015a6cdc54d25d101460288ef89b2f061c0c980ca9b2b0de46c7c38102860cd26c4c5a5118935fe2d483bc9ad701146b3c16b020135962d28d57808607726a9c6c32979350e2e785d10edd33de0da950091bf136446f4cbb8d5e0b7a65bc1450a0d311e2c885890bf130763868c1c988706440c4816e983b051423985330a0d11de00e811708ed183630683f8983318142d7859e97f7175c1ec4be980ba068a5c7c1f905dd2dfe5bf80c3018241025bfd087017a43f25bac28105062f2259ec5cb03dd2c4e58982b7059e486a589d165057244ca586cb0d0572) (ReplayFast.packedGroup 6 0x388e2878e228c1f183c7764e758c1e39d223bc6bb08ed387601b8e1c912f00d444b43f18e220fc29a1c36d29b534ae9e593431a6e134c6955343a79613649a153cb9a3a348426b8d18a787294c530845b147d4ee684a91230942121c8b553a599da2d5c2898ceaa72f148c8dfc885106117fe2d685fea1df125c8775117a22e46fc88d5117892612ac88b5391814a03123fdc6010ff615ca776c5d91dd94d4e78893a4a69301ecab851c78b52471a83fc2912856155283cc4931171413601b88b8a09741e4825904d0926413a83cd079095612548485079a0fe125c83c51bf892a46fa8d3d1a72222125c8d6534389aa349a99ac4ed2663044c267531580a6077601a933103b94ba697581329d973b2c4624b598d0a2d6276dc07704823b6a8b4c5ad1f81456669d82f919392f0e8ac8353067a2f0a8accb2706762d42590cb210255435e8b4849322b140ee35782dc82bb1f4c0ae4fd187da10b27e0c2411fa13cfe10f814306d20cca79cc0e30d0d39966da9343063d2ce60f0820e8a5316dc2944b338efa399240dc191033202149754811959a2ce41ae8b328ea30e1435782f7051a1d44408881b197732ec0c0c181063930d684980bd22112b3661a82831599395634584d90a3652e2683c43919ad34066208f6a992b40ec86b80bd20cd2b960e881cd04a92b3e572835d1571205640a8dc895472b3c5514b5b86860d145ad415f86ba057a61fc68d0ee606ac17d9533188253ba61dc4e7025d30a61649164984330846148cee986b2b3413b8c3e985309dc61a4aa995b22c0c13c8aa8981b06bc2b14ab395662b92567cacf0506303260ac76d0ed63ce49f681fc96b303a42404ae3aa161a8a567cc1519292ad655a8fc115c52ad656782fb05f22ad2567cacf18dd2cce5ac827b16652b36683827b185117362d68e3880b301642e64aa3958e2a8c5664c1584f63052617c68d0d1e2c1a544ca8906a20d5c53e4a8995120d3c5624c2592fe09dc4f84c17922609e447c4c0d84ee305a551c27915452b0e5618aa0963b3954141827b18192b0e561827915712ace5598279163930260de9306962f19746044aad955a30ec1418c24955b2ab458b4aa7954e3cfc6174c3b9a0209dc61d4aa795e22b5c13c8aa6984b09ec6124aad955a09e456f5189a0de02f48724c2f985e09dc6705175868632ca823c51f208d448611280848f071e0c1cb51138efe0e5a7ffc67b05453f1e053842c9eab015401a933483af4cc40eb4f3980be2ee2798c60f04693c962eb83d49e2306247924e49823239225a9c339069e0d445a94c9f85f6327a777c77f0f0634ea744cd1f04f230aa72fccdb19c6135466c4c098b5e173a600c25922412f5e1a88eee9727069c1a78b2f28e205720f5c7f303d52ce65c98279069e0d4459c4b93869e0d445c94bb98eda1d7c3b5875717712f4e4f88931069e266a131c76d0ed609841318f388647039c191829e978301741ec4ba788a203225cfc28d295103d65cf80f50eae504c5d38ae097734edc0fe4ba7a83e1d5ca098b9f1f3a03d25d2c62706f12e7e9be8b9e974307f400892f0973f1d5ca0980f5173e19148ba4b9f8eae504c07a827304e22b5a5ccc35906be31825cbc5a525892c9640b83189647150c5cc8a3482bf1bf428c813b02bd22ce1d9951114c91f460d68f8a8c93006c05686488daf04e434780f111661f440ae463f835204e47ff934306310b4e0e881cf03a6533207ac6d70eca3d5407a8b230bee397c34b830f05a64d845cf42d381ea2c8c2fb87650eae0c3c37b84d10de21a5c7aa86d70c7e19ec34d936122ce2e949998b951792411417a82d28c7f2c8c320863f0dae25844af859e88ab044418193a481eb2c9407a8b2308aa0322592cf55164a2cb2597c1a7069e0e5a596d18917912c96a118b239e222f8a07acbe517b62e8407a4b21a69204c24aec1cf039a081a07ac0f517c105e6239868681eb2cb45e98bdb0c8218fc7aa86d701ea05e45d58b95129e254497481af12ba2e9c357862705f2237c5db495d83621db43b5876502220c0c17693b302320a6c07f88dd262905e65968bd317b6190431f86d70eca2c8417982fb1e624ca4a0d895d0516167c14c862717821a3c5eb8bc70a361bfc9cb817929712c865968bd317b62f24822862717cd0b4e5cb8277151d03d65968bd317b63d5436b80f517562e5416982f326a6083c33080c885a72c8480f8627176d03d6320863f0ebe1d9407a82f305f63cc4a0d9329023225745928deb0b3e4e449678fc702722f0207acc0105a603d43138b2e81eb1a3c3be851d01ea33f2169cc010d1e190431f875f0eca04441818deb05da4ca408c828b17720b4c48f8b250b3e2c8c33d92cf06ee48aa169c68f0efa14740788cfd1fda22444ae88090b3e4e441694bb987021a8c5eb8b2f069e48aa07acfed112203d45dc4c01a08a444c5924bd3a8462cb25d0c4d917c12cb67888f550eae301c6008bf128262f4c5d08a9b27722cb46038bf109b22ed417d904518123a240648337086a3c72822c51b20894ee63ab941317a6136428e8bb51fdb0bec7f653a7834e0d5c4638c4125e919462c785950ca14e8e13b894ca6672f2c5ce8277152d2e965d28a9e82bf057c3eac7d5272d4c5e5fd84ce9d1314f4773951696473a245918b21067a2ea2744c3370c8218fc3af8e8925d2)) (q (ReplayFast.packedGroup 6 0x13f4260847aa77b3bf49de54e3907a1e7c424882d07ca000c1dd54af8a8e150c24f86cb076e2c3c26d53bd8b7637ea77ecde90cb23bf2808c5490a8a52ba6f4cdef0b5e16846f49011204a129406194d6a023168401b93db2022161ca7193bd1d0212aca6f54e38a92151427e8feb118a20b441c83e500f2391aa6fc5451a354f6e24983bd27b6536e2a285470cde11a2a6bc5490a86110441883b690bf01ac3db885ea9a720f442d94cd818611021e3c5490a8e0f1aa64c3bb297b20bca5ac859240d52be03c83e4a957055c29254a58a8a151c06a846aa06320e44414def9bde3fbc81888570a92150c22080c11c99481e32c843ea06315242a2883907ca01e47264e3980aa0f226f7cdef08063ef26f7cdef1d9a16b42a485430aaa3bf4417885908820a0471c4efd8a92150c9034def9bde00dc06194a500d6014c77e85490a86110442c882f1b12080481854a58a92150c3d8885b0881528e3c6839aa933093ca6e54958b5a4b4a97bc0771f8209642bb821a9edf014c7b7404980924bdaa38c5b528b20814098406f89d201baa37c43d087631e23fdc1c90ff52dd60d78b74a8d71a6c34e886aa8930e3c35c876ea86319149ec52c980c650c2866c1bd0ad917b62f985ed0b3d2c26584824704724332897d2c903f9444688882cf057244baa18c5df07b14dd65f38bad0d1a2f928c0c6bf0999444688882bb23014906322930b248209a287ed461054111e623c80ea9a4343f482c8c650d1a3482973d2e7148e29e434789aea5cf4164520868d133d416634590588cfb1a0433e876ea5b31aec3b78681099d49060548232a40f1554418843e97834e842e98bc100c64c2a7e9c7730dfe0c7c97387229063216c4184fb5889e19aa7b2c6770cea1dba7b1c6e526f13c962df86a698ef1c2c19a4c758dfa145438f431ba9be0c6a639c54f0a9a154463a8c7708b631ca6ddcf651ec6068a67bc5af0bf11ad635a86b30b3d33be3c793e30d661a6c3784c47a482492c2499230987f0c1c96d4c218d7222ba147c28f05bd2c763c081ad087a158a561c37326c901c6903924b05724642037c6b709990006038800100dd2aa66108aa88bb7176c3b749f99a8617e23ccc60907f107c6a0c81f084c71e6467b41f184c63f4c0f84999aa5a51c246ed38302dd098e29c8193036e05bc5d3826303e307c474c8aa68a77083c10385d51b751186230840e8a5f2c7456142638f46049c1d041f1836e14e448b8e9904c603f407f852f0a764b640548c3f03e2525229dc263036e14e448b853b1d32152c08f852f03a2049c1d08fd329d60e440d1814102fa2374a1584e712ce23bea44826d0c9e3c9246ec163028203fc2c480210b362374352824f259a2664477453b836e14e448b852f03a2098c07f80fd1d32152c3d1856f0a761d5c61f8c4702664b7c4fc8133021e07449748e6f1f69311e1368391023a53ac0d1814502c651ac0fa942a987f074496c91dd13f3094467749178f2213ac2b7452f836e4e4413180ff01fa14e474c852f024e1e8c2b7853b0eaa1d5ca91826b23ba4b2c48b8a13133627c450188fd187e2802297c539036e14bc2b781330eae52ba297c1b713f2098c07f80fd07223a642a5811f0a5e09540b181a326ea51248ee452f839a27e474c81e30a5e311c2fc82010b1e4b42297c26313f2078c0e6811f074206dc29c94c50a9608340fa942b0b361a9431882530a5e284c4cd8a112a5a51baa15c0ff01fa0e448ee943093f3098c07f80fd072206dc2a589f9023e049c275942b039a51642c485b5041a47740fa943183460504a1b542b84c627e409380ff01fa3a6407a952304d647749bacc47041d27e613180ff01fa14e474c81b70ade14ec3ab8cef2a4650c2131c9f90eae4dd40db853902de4e0c2738c43025613ac13180f502ea064c13381ff027e05040a283750d46064c13381cf08fa102402581f52855098e4fc81b70a72310c0ba825104c527e60db853902de05040a1819302ea09ac0be836f06ea27e2a4bc44729cd52561ba861d046527e60db853902de05d40c9814304d609441bc491794e627e414189169333266414189aaa9270944135542b805a28045088a132856281a137c1cf04dd520618192dc996b0d141a88cb4a8ff3234562828318c151ae3518a132a5a266c503946b140151d61a2835115a151c66728339198d51ae348946aa8df2f5c3468cd919ba51ae28a9274a8a7145422d92bea89f04440955449839e164c2c581cd29c53eee2d885f90b1e3bda728c5b71ca218ca677c5970b1218ca603c2070baa17e258dc58f0bf12a5e54b8cef050609f45f84a97952e2b62581cb1b04fa301a54bcb0304fe2a5a677cbcb1f7633ba682cbd51f72341262fcc27175a2f241a88be6984f309c62a835518e1309e1a6835b19c92ed65da8c2718be0a0455c4c2784fe309a5dacbab151a0a0c5da48ef91da23bca1b543fa87e2b845e4543fa87e2b8454a543f85062b845f1495f92be25840164c3f89aa30faa1ac58f178150ce5748d1f285f0a0c66c542d8b061634319542b8a2a1a2c8f14ce987b6017497f4ba9978e2ea46748bb6a817181c3194181904a2084406881303020b7a9ffc37127cd4fc600680faa7db06f42758791260d4f662fb93d78f1e19aa0ebc0bd048e075a9e7c30d0d494f2e6408c5705062af2776c0331865) (ReplayFast.packedGroup 6 0x44023856d031213349d08a391a152be62a485471a1a29b643a885507d528e680e84a31d0113f651c849f093612247d884fd1f5128e67d68493094a402c27e901890eb15242a18d1107d6111421f8def0a82150c21a8875076628e42398a091a3a21ac53684c507a216842cf83f7085e4bfc616819f014e1dbc5778af904f634d257cc5410a861c1c3c78d390d1634da536c86b085610c41fb81992302167a51cc5470a86349a43ac3eb07da151c2a1887507d637bc51c8d5d0d2232123e5c19103321f2c285487587d6111421a870d10ea1d943af84232a32132a43ac43507d621d40cc883e90eb10d4222870d07d6132c3ae8425107f0fb497f442583261094285470d8992131c0cc8765086115ae9f68d7889cb50ec1cb43eb89c611146f78545086a13942b587910f160faa272c4e3088a10d460484e30a6e37bc2a2879107d511162a28543088a13942a38d750e1a37bc643868f09d236123f6c42b085a1d940cc84ce89cb1fb422284e5087e151c2a1887515f20ecc63c8d251b0229b441f4d258fda139421a8d250a622162692c44515f2151c2a184c11a4d31e62a38543086a4bfc21581930982368c6c04af98fda13942228875086a215c2a185311a7128e621a88570a8e150c2988d8090eb1c342228def0a8e150c3488c851bde1c3434584450a8613a469b4859885610b43af949090af140c282875f2935200e0a694208fdb11143868def0a8615242a38d4d09d2215c6aa470d888a15242a18d45100621643f6844509ca10fc2a18435147228ec6b6870d0e1221ac239885b8a62140a42cc4450a8a150c6b047ed888a15142a18d61088a15242a18d45086a10fc27284451006150c3f6842b075e28e438647ed8ebe1d9421f84e5088a200c3a687470a8628e451d886b08e6140c3f6850b0d0e14345bd814d0516332c6e4834b10262324392483f88e621aa401c5470a86349c222c85909ce37bc222852b0a8a151c6bc85371ab61a2c6bd444589ce34942728435100610d4273805d087e37bc2a485471a8215242a38d4f0a821114345883f1aa11c3621592ff09820f440c9850b0b431c34388859e89cb101402e843f1bde15242a385a107da139442d84451a81216e2a4854709ca16841f6885b1a9e10d42a18d4d087e37bc2a0883f1aa21a2c6a0485b8a8e150c2a48d4d10b310d49f644e58b420fb421f8def0a92150421a885910b621d4272883f1a8e41646ac48758a92150c2d083ed1a21216e42c85a107da101402e843f1bde216c2a484e5088a351a42dc5490a8611146a248598b42150c2a483ed09ce37bc6a288578d1e31e241fd40d0f161c240c6862713f11686692855789ce138e2a285431a59111681284a509523edca9e8e808883173c2fc85d308610fae68d8d330d1634c21eec5d10d76167a0e0c5490a8a538a02ec5a100ba07046f7883f07d637ba0e0ce1f1f424044423885910b6372a02ec4e30b4237bc2d185490a8601740e094bd076d07066f785a109c601742a485471c3e11147cd8dcb10b6215c43094db1f521304a6f83ed1a81017620285571f62123c7d484a91cce038c70f85490a8e150c21a80c10882215c3cf83c71f361304aa3847d0b1e0fb457c8d4d0382031c02e83dc8aaf168c2528e41007a0eec41788591bd1138e2d08def09c610142ab88751f5a36ae252901890eb168ca57849b1f61138e2d185470a8621d436594af1c3e3e84808884b10ee138a2abc5a11bde168c2ab8fad1c760304a6b48759f5a38ec4188fe08b431684206840310ea38ec7f09011108e216442d8dde90eb10fc6f788751b56215c41c8ea5202239042548df29d4b3f94254953d1cd936ae21f88751bde37a42548df310b636aa6f9d53d1be937a6720885b1bc521d621f8def10ea536c431886510b221246f4885b202237526f4c5490a8653346d348758a92151c2a18de91c6a369c43a8e2529a60f1a6f4c5471bd240447ee8dd510b6215c3cf954d10ea3f0a6f4c84b108e221c42c885b1bc615142a1852502ae36aea9e8daa90b715242a1885a9a33055c42588a3910e149243ac4c11a31168620684031bde15242a18557093639047f29011108e216422080bf1bc5155e6f785490a8616842ab485d8c12167a42dc0bf088120fe2d185490a8653242a485450a86000c1f294b5108d20c601e9011108a0eea1f5c5a31c5600f41f58831077511161e3883d10b60fae2a485430cb20304222407b8a92151403d860107d510fe2dc843e8aaf151c2a18df288f715142a185330a7234b221fc55708f610fc2028fa0887f16ec74f85af087e3eda2abc47b0aae16bc7db455788f637bc7d885490a8e150c2ab8fad0d96126c26d85a190ea216c90345579f6215242a285470a86155c7d4866f091e11a4a5a88628aaf3ec42d08557107e0f1c7528f9a907f387c2a28543107e221c29281571146399a2abc5bb1d3e3e8421fc5490a8a150c32c843f10ae217441c88a707c615e42ab45a18b0e3ec42dd8e9f0952399caa38f9b0b921682451c5872a8e3e6c2e485bb1d3e16861e3879f1146155a23dcdef1bd211ec2dd85a10a92150ca5e8eb69a4b15142a38d249d6f15541db84a51d853a962a2854709823a941f68d249d4b15242a38d0c88f737a46f785870b423bf49de803d295e4f6c1dd882d0f3e20e41e390110b763adc7528eab1d7a))) (q (q (ReplayFast.packedGroup 6 0x4e4a6adc18b04d5356621e87ce9a0b14e41c04b039a0a2c0c7dc8ef089474544251914b093e454a251c4a10946496a6aac75f04d1353e91784892469353639f8f249a4b182c6924d4784a25372642c595190935160c5826c877701041dd4d31a64e473a002c5a50009349e3c4866a9a4b05f4117807d04d934360608cf5807a01dc04687b90f861fcc41b821b0aee0eea667c0a504d932ee0538643089a4bfa265c1130d6e13a426546c3835a3e7a08dc6c302351cd639a91ac995706eca274c8584464b4240bc345051a530c40b94a898f30ae416582cf225930fe61f82b70592483261fd153056244e25adc1f304d92d3e35c8c3e88630c24a8a43d38c860f4c218430d8f260c32598c25300912c2e9898b5316b62d3a2acc0790ab12be633c86a695c712947044a6d835e52e2526c371073d28e62a79464941306cc59848db8f9e31ba43ec34b27e90c6609c831890eb16ac705486d8b5a382218ec749063921763cb839a90af10e46da483f8b06163c353480b868a14d23fac5f10bea167a045d48301151f2e3cc840e8f43164c2c585f88e6b07548889213056e456a390c5a5238d1c3638692788e234974932841324c110662c685850bf109be0e8826e87f71ae417643a98f4207ba068c3a901a21dac3ac84350cd606842a5818f0aa2032ca9340d183420ea421a818f0196390c06083fb1f661c4480d80d11d8a06743ac8767040208141778f672696379420c92c50b5240b43718ab48e2337941fd8fb3075210643908e7f01861c42390c3fb1f6603447628f750402403c77a84872a251c4601b935d10550fee2018fe7074e3f3c1d48413031e06841d484350196390c2a880c115cd0ea66f28ffd08123ecc1d480fb0b4a0344762805700820eec1d480d11d8a015c20c88370f6e10247d9804100d90ea62048fb31bca00dc1fd83a907710fee2048fb307f616a4816854b0a9e3d2480784872036155e37184ec87f7379401b88c5075320dc3db8de5083201b21d3c54f0aa2109a068c0d11bc90716371933481a3390c01d8721038a153c2a68419074e40b42d583a91fce3c2c790807725a61f7c3f3883507f63ecc1d283bd0f3a124c068847d201d0fee7858f2107f63f0405f8ffc87d3521446243a9874e40b42d58e4300f200ec3908e9c874f390c01d8721038a02f41d48fcf074e0fa407d85b10aae3f9c03c87351f66023420c87b90f3a1c44a9e8e7e8e6b1c842e645579e163c847e085ad08063eca1d4c41900761c842a7855127c23bd41d48fe71e163c8412c856a87531c841d485cd1f650ea603c83a90aa2153c9f08ef5075e02f420c803b0e4207147a4900f011a1ee43f9879d25ee1c4406d8f2100163d1c30585d30cf6155a20cc54f0aa2014c02a84188e43091c721471181aa034c7a38c93201d1c369528493253915ae03b856b0aee15d43fa821a8ad74b4c2b587df0c8f15e43f9821a8ad7379c969453585ee0a3437f87730d1a1c844058813197514c628f81a92971111628a88d88853145ca6a941511b10f4643e886c80bb10d41e8805d27da2b8a213c5d307a90f462a1854907a23442211c113036204b21f5d1bf0a4905860b0872287a301742db843507a2108c1f5805d293a1cd435344238a8a150c696805d0b6e0f443c584230d8a0fac34f805c8847151421a84e327da34c21f5c3d107d61e2c3c8842887db1c8ca1c911287d7150c1f5805d0cf20f443ab8753086a0fb4211442584a63a7a211c42b084a4bfa1f5c5451a590f461f583d10a8634721f5c3d10a8a215468d43d1886a0f44a0783eb0a6e0f421fbc2f9274d0fae02e83eb0d8a1a8a1e8c3eb0d8a017435185450a86151c1e88d7500ba10d429885450a86151c6ba870907da052433c885687d70f4402e86890e9a15142a0818302fe1d1c2a3854307d635d45278a4d11b6108c5c28c8501e2109c19b90871b021c24a35869b0d3a1cfc29a81491e9a0fdc6c884448a6b1c24a35869b0d3a1cfc9848149032a0fdc222c1770edd109e1f5854707a2150c2118b85190a03c446d85451aea01742a084451b3239847a68535084e06e45858dc5017e386229ac5450a86151c6ba8cab25c23cb41468ccf09fb053438a8330884f1ae48b381110cf6339c0a688032682109c0d1430d861a0e6a222c35d069e360467a869b0d3a4f3c1cd442387a20fac2a1854700ba15146ba81b10846111435386770a86151c1f583d10a8a367c6ba44cd8cf23692211c1451b3614d47a6873d02e10fae42a83d10a8a151c21a856a87a30f442a285431a5a0fac0c5843509ce4c1a1e8c3eb033e150402e84231eca064c2a1843507da21546d1842b075e0f4421486b70ede1c442db8a090b3d10a6351805c88470fac0cc876508521334274876507d6066421484cf00ba19e421a84271e8a21621f5c4fd086a20fc1f584fd0c8e130402e84350e1a108c42b85310d451c3627483ea8c8f10d47e845578b7a0f0400b859e89fb155c1f5c3eb0a8a150c21a8c091a5910fe1d885b710b90fae21a883f088a017421a843f0cf21d9496586470c960fac2cf44458b6e017221fc7650e1a132c21187ca87d7150c42a8a0880bb10d422283eb10ea409c1f588750a56017421a844507d621d453687531bde15242b681870a1213f4685405d886a11141f5887515f21d54536805d087e37bc2a483c10a56) (ReplayFast.packedGroup 6 0x29b42e688e1046e08e411990c894db0ec41d991b309e246f222fc3a31262112c22f91c1220e238612385cc88bf0cdc1d683b302d614f429c8a011426282c89186ff14d90e8e188844b029e0e8c82b85cd046e30fa1d1c14f0622112c47083a3075e0ec41d98bd311fa30fc11b8c250b9a3c448d991bd235e132403c805508be280a61fc39300560084013801912be0df413f8627141d309611b85cd21692f4e13e828312c2210e3158a0e8897162400c92f1187e31e422584310cb7266c4f88c2517a60d4419c8a131b6e2742225cc3f0b120064978823710860f161d783b311fa3c442648a03019223841d183b1089627f41e2865b211a410422f80792109117e01e808d0f721f0c3ce883708be0ee232dc8fd0192114c507844b13fa18dc2288a0b086a4b142d2865b035e368e21889f098f330fc2c4801925e208dc42183b120de498401b805518f201ac3d887bd1676439263cd189187f162400c954090870ebc840803707664a741d892990b1200649788237049e47ec87c8601017a55f447e87b90192102c41c8843254529e619b839513e229ce3c9839a94530ebc8d783b12366102c8db90b5082602fc4fe8fc711f927a63c8942493bb1cfc35349d98eba1d4c37949c9875a0ecc8919293133b45b424a92bc92ef0be417a8c6e92e7272c1498a5892a3216c01383ad0a7a1f2a4a3c4d1277124ee2248643875e0ec4321492b822644b2469c44b1f8d04dea0f81368f9b24ac4a5880b124d1eae7cf8fd11295098e1ac9376826f27c47e781370f56508c3e688fd11a626ac0da850d26da53dc4d78c6f0d5e098c140895084c71dd4760899d0c6e1524a268263132a269ca98888d26cd234e7fe81b50b360b5401582a311a64db4a7b897712e6202c4ac891f86ca3b42469c53d0a7206d447e8533050229dc5348a61147e0d6ca7b81ad0dfa3954539485798f230fa3e6c30911fa508c4a28ec1126610ec491850d0f9a252c3a094a28f9b0e844a083b303764d2ca7b83990eaa251c19b82f7226e134426b938712751eae09b89f111fa1eac3e6830920391f362cd802b124e06ec17f8b8f0f9a513440cc2a50a151f364a28281123d1eae3c6936d124e06ec75b413793e23f3c888900b289a23f476087ab013228b44ea8697026e26744058a288f57402ca2688fd0a1a1eac09bc1a50b3600ac34b82a5026e142c4e489cb132226cc3b986ff06963c844de450b83760bfc0888da305d904de01583b1076604dc09d813913c226cc28582ff02224c6a3d5cec10f9a51341d883b30f5604dc09d813913c2142c3a994128f9b0ebc1d985430a8e15245118a1b09ce3d1a3d5d44d034a3b047f3889911861a5c3d5810302161f348a8869722f60d2c40c8535133a215c4d3481994d6215c51447cd875e0ecc4f6899513d2277417b86af1ed6134426447ab870e1eac0c287cd101e206446989ed132a0d749bb89d891a7234c4d78a7905ee3e0a469c8d31b920a34637877310f93f9e1c3944d034a3b043ec810302163f9a8bdc6970216040c9b78337225a268c4ee853514a944b61d783b309ce13227f3d1511fce0ebc1d99419282644b45275151875e0ecc52c912d28253f9e1d783b32846504c7f38755099e268c3e789dca25b1d54267512187620ecc4e88803140d44467dc89f0a05b4ffc4f8500f93860a4c52748f391e60a4c4844fcf93e2403c7e75027a04e29ac3c08a72a04f1dec3be8a68a03b06d41cc81b5171e16242cb836f0c65406e0da83732759403e7fe936d201716242cb94230c653ff61b784309f9f3f3c4f84fd19fa229ba7f3c439087a289a7efc927052624ea7e8c51314c93f3e7e894230b12165c7e74fd19fa222ec1d683b1289a18c4207862b086a271c4a289e714ee26ac40587cf14e64bbc5344fd19d82194c1d683b1081e506422b4fcf8c663ee63c694129f671e341b3937b275d3e7e7cf85190a3e29727cfc9410a2224fa7b3cf670a42147c51d4f67926e146c4a04f4782261322796c6b725953c860788691210d3bf60de891690b70ec41d9870910b53b0632783af076202c42194e33875a0ecc4f9d2bb2522124c96046438c8610aa475c145296123a64f988e904e223aa4f9c27d2745258e7609477028a28dc0a189d912c624140d68efd13e64db45238e33068a267a77ed47712c624140a28a37028627647908efd0c62291a790c1af067e38ca4b1cf2112c651dc0c981870c5628fc9c88983267a09e44f94f21a8ee050c2c480270b2e08dc1198f2113e64d949b686329e4309c44c1940104fe28fa77ec27d12c53bd651f828112c53bc605893009da34b549f44e33875a0ec420784351c653b164de829314653b060f88a3a90f71bf427c87730d1621ec9924ebd836253aa585c35716152d4e5858b531da13ade17f934a9d4b06c48bd4e9d867e395218dc6ff063539fe39b82cb187d1cde39b911b056a442a39bc2b3059a462a397c7370e5e1dba730c2510701390e2db8d9e9c170da49f54df385fe4f326f7c14b224137a627381348ac306a428985609bcf0cfc9fa4735a2221cd26f2c51f1fbe0d5c76088228c0b1814303876e9a8b35141cf4d278c8a349a6efc2c5057a49ca6e2c62f0c42167a6dac53f0f95368e3aa934a9b3f19342cf860b04d5366e3c386f69b331d5c1354d918eca1d5c37b4d798d361a742cf4d7586de)) (q (ReplayFast.packedGroup 6 0xec41d99027012628fc5348a611c46143c5298293138e15ac31a8657026e27c44c5878d0c7a289c4698433122a062c1848a4d203625bc4d587f71289195e27c82f91e460cec318896e8ad70ebc1d98e2314a60a4c4e386af0e06150c287838509f20ec4591889d128a22342ad84350fda2542049d027012628dc52e84f90ad624fc0d4851d19fa223c9a7933b134915ae4ee827f0ad5024e0498a0a812f116c25e4093a04e284427c809711fa234c3ec86370c72285c4c08e230a1e04dc4aa82f922ae224432b80928fb3409c04b88fd14220ebc1d987d9086e24cc4b189798d5a1abc76249638e0615141c284f9113a2c8c4468937181a14f44b1837313e124ce813809711fa1f6421b87030a8a0e1450884f91c46143c2ad888d113a1aac1d783b3266a4b2c50147d991a61c0c2a28385142213e450b8e230a1e2554357889d16462234499855b086a254204bc13d0e0615141c28a1109f206b421e8b1d111a025c356855d0fb1025e04b8a108fb3227431b86391b46285a04bc545148e13e458e8899111a06b41d783b31aae359c44e86ab099e040c3ec8097013225e26b3c6370c7225e64aa8ec112f1355e27c8b1d111a1abc44e863912fe0a0c09b4d4f8c6e18f44c54d4da1e6440c2499108997700ac00c810098f306c40b64c3f892644025e9c28112891fde27c80871fda0d6413981370fee261a225c6310c4e112a5a9cb5304e625fa5a9c27d026d28d63be8a348387070c5264a7985fe29aa537c35105f621fa535c59b005629aa4c6c3b107662274a9886fd131929ae28593d52a2926561d883b30dfe1bf44ca8803134923ae1d783b30d5a1abc4754a4b804216440dc944f26a125ee1d883b3113a54c437e897b1006261a4a6c59b0b12165c2c891df129a25ba514c3af07661ab4357900e9437151c2a28a4a91a70ebc1d888d293770eb41d8840e930b0d2c9ef4955875e0ecc4dd8293143523ce1d783b311e525364a683890c72228435686af12a925ce40189ec88bb1df427c83af07661b5422e86af12e525e61d783b312f20a4c4c249e9875e0ecc35686af1fbd13e62688a2909f127769b689f089f3277426884f914d627a45054a6b9406355c5084a559a9e127c2439244843b19cc10e4a4193360bd44db44f989f213445358a4114522952520c4d309ae290252aca3309b22952535c4f909a23cb44eec9dd140513e65058a011b6e32ec26a8a11029e13e45358537142629bc63c4a6b8b3600ac1d683b31ad635344a344f989f229ac5054a6f866e0d5c5e94a6d87060e2409b898894d732ec4eec4d31401263652e880313c52206141827b026e27c434b898c89f332ec4ee828b0a8e14dc29c852b142628044988a0709f2135409d88811422459c9f689b708a2111c1c3810b11fa27f40d280990fb1291e141827b14f127765a98a0314da27746db859b0b120ecc5378a4714d630fc500849f090e1a9c9374a6f94de134c29e893694df14f44a04a6b9ace29bc26984d514d529be6b38dc91481291e53784d3148d359e18689f106a2269c2698d669b93135c51d4db78a7224c26b3c30d13e20d444cf4a6d94da32ec6abc4d5140132ee5a98a0294f304dc4c24a6d96a6277465d8a6d14aa28cc0a78c7914f22f4a63cc02b075a006463c8d570202452a53cc3570a6e2962536ccbb13ba359c5368a7913e1368e760898294f30d5c29b8a1294db053c2cd802b00324dc46d1810114da0bfc1514a6d94da0b2453c4da3861a31ba6b3c9dd029e30fc5008d57805600641d98d569977053c5a989dd005600641d98a03197630fc5008d5798f2121c080914e997732ec520830d13e20d3c4cf4cbb89a629ac18689f1069e269a63cc3ad0766122c2509252987f0eb41d783b324a612c49274c2594a64d944844bd3861a27c25a9c4d114512c2e31c8a2693bb27745004abf8dfa1de43914a79875e0ecc8c384b1230529b61d783b3226a12c48984a29875e0ecc7a349dd80560eb400c83b313ba359c4a349dd8b3616244ee4991832e1dba475c9910526268a402c5ad1aad0bae35c82ea8ff709643fd421d81b60c4c14b8805043923860a1832c8aab0cdc2aa483596162d4a388c69713e1196e34b837a8ad718c44b44555872a54544f8445f906a1552225c96f050609ec09b894c878b00ec2b543a3878a0ecc1d683a325160ec493f859b0056162400c844b10b6281c27892910a7a280435281012129112e4cd83c514220e8c2cd8589075a284c350868d25250f161d983ad07464a2c2cd802b1e5a280c4cd83c524620c1415189b724220a34890845b14010f161d683a3078a00641798a79041e1bd4aaa9254878b0eb41d183c5235243c41d683a320f600d41d7927900aa0ec493f8247017a01e455f808c878b0eb41d18589003208149188a792a8249521d1c3a3026e25fc0158021004e00641e2895f04e609d447e937d141d0f161d1813712fe27c41e2836306de0dc44cd89d11262284c22588fd04f6508c507444b819210d422887cf14150f166d183a388960e4c1d1845f12c217348cf865b08960ebc1d1845f0b9a0f148d7445f875e0ec413e827f04e223f4507897f1976114c05289fd0e2228241a9893087470e8c89083af08be16b42e688e104fa410477c90f888bf112c82b8a6d145247021d1c3a312620c4422580270b2e117c28688eb140e) (q (ReplayFast.packedGroup 6 0xbfc0dd8723066e0d6c1ce879714f2253222ed2e70aa6280420a859b0b121a7c0498a1109f20ebc1d883b313da200c532850f09f6224445e845d135e0bdc17d89cb13e20a4c2188a5906ca116c29f92be89df280450884ef0d1613dc51644ef89de13c476085351312234c49d891104f629a229ac4f1140210540498a1109f21df427b851b09f6223c45b8c75224113de760898f11a624ec48d827b14ed13c62778a01082a024c50884f907620ecc51689d514461dcc401851b09f6287c44788b718e913be277844713f913be4958a01082a166c2c4869f012628441d98a130abe1a2c95a4415940213dc2ad84f1082a024c277853e89ef179c27884150aaa10d42cd85890d3e024c1d783b107664a8420984f70a7e200c4f189d50c863f1c2b544f79422284c3b983af0bce166c2c4869f07664a842aa8413202a105421a8093076224ac89089fd1262280c21586ad0c6a4c7a278d2e7082a166c2c4869f0c7213dc1d984f1257d13de04983b107661eac7b3897289e310d427885550b36162434f8535082618e427c848d1c660ebc1d883b309ee13b231cc59b0b121a7c04983b31256179c509912128a6280a2f3c5e7142114d61d783b30a6a1294249929e8a6b0ebc1d992a1091a4a9a27bc7ed13f9105629a92e709e20ebc2cd85890d3e0ecc20a92a1029e15548828079007a424405f805515951056299853909e215542cd85890d3e284424a84150cae116c31c44158a7214341d784131faa45740b5925f082a299452e8439086e243453093650c5627c41aa8968882b105427b845b1426017427c83af07661dcc63a88d11192225444e86af145210e421b915711e627c49b28c250526271a278c4f10a6a14cc973859b0b121a7c1d683b3251e13c429a83b1086a0ebc93e865708b614e431cc639127627f231cc9fd086a0ebc1d883b311a61fb44848639149d195e21a83af07620ecc50f853911a624ec3f68a5d121a18e621e93c28a6b10d44dd44f18aaa10d42cd85890d3e28441d683af07620ecc29a86390cae13c4345894b1166145c946927b08b6104c52c87ed145913c61d683b3252a4a3c278893f0a4222ca32bc59b0b121a7c0498a11075a27b44f0868b0a2a4a5231cc59b0b121a7c0498a11075a0ebc1d883b3100621644f689d50d1649f229ac59b0b121a7c50883ad076614d42f3928e8a6b10d42cd85890d3e024c1d683af07620ecc29a927d0ab614fc40189d513c6234c49d856b91ee10f44f3455b812615aa29ac09314220ec41d9868b13da200c532853f08b614d22aac59b0b121a7c1d683b10aaa4b9c94145558b36162434f83b125ce156c1d992ad091a142c24a915f02d6498c27c92af024e155491d455b9422156c2f3c68b1425156e2ad859b0b121a7c04983b107664ab4246850b0a7e15ae495855f9406116c890455b812613be27791208a170eb41d883b325024aac24992b089f71df42ad44bf89f20ec495492b10aca4aba1bfc6af05f21b52153c59b00560a8c9a14235875a0ecc32b417ba4ae124c936413d9bce4e3c8ab4093812607c409e40938ad628441bf89370d16166c2c480930d3e0c4401583ad00320ecc08082a512460d143e693c50a160dea09ec56b06fe024c1888a110b3600ac09e8941126e157c4f882a51246142c3e6413d897e04f42b58a1102f624cc4de880b133d05ee508856b0ee61bfc2cd858901261a7c18884f90056009c2cb83ad07621a2c28d855f126604dc1538235243a47fc189872311a2103c44a9118827b2804286853302f628442b583af076612fc09e86ab266104f62af81370a66143427d813d130e18f431c8a1f1276298227dc5430d161dcc37f8385113a232438f413d8abe27c409b868b0a1a1dcc37f84f9075e0ec41d98635027a13ec3f68433086a06642ad84cf1122223c3aa88bd116e4bd439182f3066e179a27dcd4f1616260209ec13d0abe27c40da850d0dfe24ec27d833728b913ee3cb868b0ee613e472a8723035a233c46888bd112a207c97a855b09f60bcc20a8f011201157e37f81af1d3912fe2b58a111266270c40589a682f724cc2b58a1109f205ec25f8a4f145229744e18445812e0f4422244bf8ad62844499817b10b626fc40589a282f7286c508856b0ee61bfc1c284f90fb228ec51b8a33137a241409e8a1702f6209c450863d130604dc19f87f682f72254438881f0abe156c27d817b082612fa482c4f91d82234c49d8983120a28fc58e863926d124ce1d783b30526245627c84ed0745216e50d856b1422388c42d83451349216e71186ad0d161dcc37f8e550e4606b40d788c9121a04dca9888d3130e18f450f47f785f221fa2b5c093142514d64958a5886ff024c509837f0a4228021bfc34b14221dcc37f8093062213e42cd802b06fe1f6497382a5133e1c8c29a88cf137a22f436a82fb0a1627c21bfc59b0b12024c34f86ff14220d2c3458fd309f214c40a7831100420eb42c883b30ad64f141bd837f072604dc1848a6b074207f460089888ad7053c65d409390b6024c2b593fb089e1fdc4828a3f1dea0a0c81647f7812615ac50387f714222454227851712561c0c2a28385141e280c3bd86370d5a4c6446c4915812607c449847f793fa15ac22380928ad715ac04947d994220ebc1d989788caf43b461f90fa8ad70eb41d88537081d024e3138a11075e) (ReplayFast.packedGroup 6 0x548c9aa82670eca18d43ab875f122602540c982d3066a504c3c088f905b609fc47342db91f206bc47a88f10a8613dc16d84f9123223b417a8b750a36240a27cc37511da238c17a8b750a3a240a16dc38703a6073c0e8920b23e20b6c8ea44f7866e2b92278c97d09e227bc7c9952289e325f414184ef1419092e01281cf03a24d545124243839a0744121824b22f10c5600f897d09de299c8d89523121e1d5c141941313e90b6e18a831705b20b6c9ac44ef839e07449aa4445803e25f401284ef088a243a277c01f12fa009421e843b144112e68c2918f055a4452240c8f911ea0cf44714445886e23fa214c33f12ad09be137891d067a255a137c33b06a624a204bc95b13f60d244e6402992da27dc19d89e4804b02c4327826e803f07c44be952303a2073c133818b03261d7c3ab94ad0b3a00a40128599003e0fe429585070ade139c9d5401f92fa46c447d897d2a461d5c0e881cf04ce062c222875f032615bc26885090eca0b4c0e98335003e24bc4da86b1140a27fc4e780970a2e0f461e888d8803f25f4a9181cf295a07449aa8267012a062c3b282d30eae11143af8193003e06642b7859d0052142424084f109a2074c19a8635143228c449c8a511492145c214863105022592222c97d2362548c0e794ad03a24d54133809503161d9416981d303261d7c19a81990eae18d42ce8029003e143427784d10aca5034295848109e212e4214891911e223d44858903088a241a25cca2b1372285450c89d3088a2872214c4f708522494494893d126a11144a444298852277c4d889d713ca27ac1c386b10eea4c7a214c1cd0b1616640e8863304aa0cdc21489c514be29d42228a3c8853069425c8a4514c610a44d644b982720e140d285490dfe1dd443e88d11192214c0c2889d09721072222c6b1088913de5188a5713b624e45288a490dfa0d2c3ba8139034a3c844d044f18eca4c5a277c40b260d12fe0e681d108961176856823d22ed112e11c824721850c7628c8abe85bf0c7416f441782860de40ba44158e521d1439342a78db61b843b742938cbe199c7b242639a722d9428c8d2c846b448c84a89471339079600c870f0e2617b209bc49f09124a32043c49b09321214947402b8a2e148428e8d86804f43849338157229900860108351069e2e02010cc8306ae2d0a00cc263010e0064a7f89f080330a9c0f280870042164450785f7003207f4187820c8033021c507899b052613e40158021004e006409b9431086a210c4af9003089e282a0f2ca0f010e459c18386b90b36009c2cb85f71842024c0f28415041e3c94314823083cb021c18386b9046a3084049862b0032079452588e8882b166c01585890032040467c94670d4d0ece3588096876310cc22b43af837a14dc48b43ad851a18fa1d1c51d26750e769f886f08527098c04394ff13e20a4c50782a784f2507c4bf429384c60bcc04381b929fe27c42cd802b0b1200643c785f714821ae48b3944f0de20a94080939f0d4d098e04386c500560084013801911fa08d4440827d141e18ac4af42358e22021a049c78f0bee1bc2043c08712620e74049863112c1024e27c8a11075a282c0499121146a223c9a781a91402145c09d82631335021e043839d01264e7c4e84087875a13e41d783b3010e08d41d184ed05260e740498631054e256211acb5311f9021e04388e5073a112c472839d0c4e2f4a043c3ad122a10542058417082a0eb42cd83af07620ecc3f6952708ba3d140158021004e006450088fd12be021c11a445d8c620e7220bc627073910561ce89bb0c4e0eb422b8ec111fa283c13d897e875b24ac1d680930abe28021d6c39d012600ac010802700320ecc9fd85371402448447e81f10c6224c44af8517010e440a1ceca1309ee284427785490ee61bf427c859b0b121a7c20a8a010d160e7428a853518ea232427d84bf082e227435783ad08ba4b0427889b688bb284427785490ee61bf427c859b0b121a7c20a8a010d160e7428a853518ea232427d84bf082e227435786ad075a102c95b84f1125626fa1ceca0114221a2c3b9839d09de152420a859b0b121a7c04983af07620ecc4f18a6d1452200c52e851518ea1174464898d082e142c20592a8875b13dc37e83ac89ef024c89043ad89ee13e42cd85890d3e10545008a110d1614d425f84ef09f6105c3b985490e4623241d6889c8a6b4084814856520090eb650084150b36162434f8a1109f200ac1d68019076607c4475810113d227248f180f10aca459227dc4f9075a0ebc1d9870d254e159494d44f7940228443458773073a13bc2a4809309f20ec41d989e314da28a44018a5d0dfa1c8c46788c9117a263497a863d131204dc17d89a689e313c419b84f728e627c227bc35106ae07c449144f1875e0ecc14984ec88bb4a9c205929a873b0e7427c8a11082a280422e851b09f6223c45b92e70efa265438f439d89f2284420a8a0108ba146c27d88991052224445e92e70126166c01583b1076629bc4f8839d054613c44d98803138252dc48f892689e31abc17b92f4873b13e450884151402117428d84fb113220a453789f10b3600ac1d883b3073a200c40c439d89f2284420a8a0108ba146c27d8899105229bc4f88137111e22dc44a888d25ce1df42778549073a1d243a5874f0dfa25ec17f942314d6298413a8968873b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c2a68bf917fa116c5f748758a96153c2a68d811b0e116c6b6463b8aa218ec28785111a9210e4583463b8a9a154443584390c7521ae57f851b1629060635882f5051a06041cb485ba8b216d46ce485390a6408a0e5cebf0396394a42cc18f032e05bc2fe80ed0015214e15c8f4290873d0c15b8ebe9083405c1678eb881f303e47438e530572396a07cc0f91e9e0adc76740d980a6015406c48358b46169c767481f9f56324c79944bd8d6212f2264c6190c4a167a263d4d9169e4b8208bc4c7022e1322037c01f103e09dc13d806f1352508c4cb481f91da01be47d806f2846007c13b89ee84970b3c895406f91f6207c00f806f04f6092c4e2481f903e00a400f806f04f609cc538896d06e20d8c53a880b13c9207e34b806e8f2f14643cb481b833a068403248198b621a9a3fbcc6718d6134c63247f58b5e18ca1f9c53307e6103a030c06117d11fb60a687152a2211fc19847d98e4605ba3e6c0830c2a08c23e2d1a5057645fa057c0af00591eae0d68e5485a71bfc169479782764f247eb8fe28eb7169c01a861380aa030c78b875a898f131c6a986bb054511be06a846e8b27164c2ea85d300ca00b22f5c7650eae1bc22f4c5d5039e16c436f930f1eca184c2cf45db8bd615d42f445d7806601b21e8c5d70bb50ece1e883b28efb0bec6809532803300646cf47518032390a3a7c0191af11d2e00c8dc48e8b0064a59472980323212393c0190fe9168600c85a087bb00641ee4723803251a2390c01919dd1ad600c86b48e3f0064a15411580320452388c01928d51c3600c92e88e0b006440d46db803221aa36bc01918311b5600c8e6e8caf0064a86464d80323962321c019286d18fe00c864c8c7b00649f1463980324b4231ac019119517b600c936282ef00640bb45e780321c122ecc01925d500b600c802c8b3f00642cf441586ae3f8ca1c841485bf2094410880d10260b7a2cdc841155d16662cc8239288116668bc823d2165022e01e808b0779165e348851b0e4516460ca8990827b1de409e42438352090a18ec35706390e8e0d483a2826f126c09b458b872620d22c4c36b28a10ee619b8e7e851f00f41dc4105820a0a3a2b5c0ad12cd070e2ce81c28abf010ca4a43d3815e0f4a2adc64516b5155601d88748a6b16a4571450b8b5a1c8227dc2ff195513e6aa487c480bb017473944f780ba3e92278c05d1bb513be02e9000897f01747fd448180ba3ba2222c05d1e790e2602e8f5e86bf017478d435980ba3ac218bc05d1c5d0c5602e8fda85d301747f942db80ba401a16cc05d1f9109be02e8ff684bb006412b801f23b9096e17b86d684871ddc823421380763b6a0e1c6bd1c9106163bb8f8e820708ec57d4097870e392a04ac5d9182900a604b862715ca00a40c2896c805300a425f406f803e01bc13b827b13ed01be60b801e805300a421a810300de025c29e8d972a2d00a65728029012a06160378097003e4db413c895a812b007c13a802995ca040c0e981d1012e4f4c04a81c326d600a204acae500de040c0e981d1012e4f4c0c28ac30426255c04a895a842707340e8824328fa431a0e1c4530205061600f81d112da27941098243218d040e08181c3030a0cec19c862b129d06160c281c3020618ac4ad8341132d070e0e981d1012e4f4c47a81c304ba27320e1c10328be01ba081c06f012e4db40814185812e4db403741038206007c12b8185067214ba0c2c10303a6074404b93d3003e09dc47a410383a6074404b93d3139a265c1a0831480df01bc0c28ae5097e2472037c1d303a2025c9e981851252040c3c5806f12420ce40e1892c830b2b9412d81d303a2025c9e9818504de239c24084be84df040c9fd809684b7040c9b7825a84bb09dc00f425b803e09dc57281d303a2025c9e989cd06b2256a0c2d36f02072b940818185047608e42784185803e040c12d81d303a2025c9e981cd039e255c4b58543030a239c9b5895b04de1e142228317040e0c0c1878953129e1d444b84185803e09dc218895a8207025c9f382db012e007c081896b13ea18a413c8a6682072b9416d835f0a86074c0e8809727a6007c1c481cd039e256c48e826f035e1e1409c91c923ca09740818185104e0e5c17982068207074c0e7810305b2254c18182e886bf0b6c0e981d1012e4f4c572895685b7074c0e8809727a60d7c27782db139913be0e981d1012e4f4c00f84ef04e623d21afc09706be4dac04b801f04e209d431389f689df4dac04b435f803e0d64471827b1286189c04b4359868e12fa16dc271003d025e04b84bf05b5025e1ac82db046e10c40e981d106aa0d7c04b88e112590d6616d801f086209c44fd42db8862074c0e8835915ca25d427782db06ae0cb40a1891c89df2b944ae830f0b3a162c4a786a109ee13ba278c01f039a073c0e884f089df007c0e781d109dd13de222801f039a073c0e882b909e345dc12c917285d70c1417544efa3b609648fa4445803e074c0e781d123ca09648e5442980ba3dfa1acc431062b2b944ad42db8852256a169c1391e41092e0e981cf1be5007e4be81cf03a2224c00f40958672253a037c06f012a255c1ac8928812b0d041a1891c80df253c4c9834712410096089806e803f25f4012801f012a13bc22b409592fa0c5404a91b1088a092c21c84ef1225025618a897d09e2074c0e781d12362) (ReplayFast.packedGroup 6 0x51bc5468275154106062a6854f01f23cd44208e76813f19bc3388eb919263a4a04ed52708ae3fe2007c00f04fe4fc40f38767033a12cc1ba86e70aae16fca6c82f107ea0bb417f809d05e6134434481810ed606842a5854f0a9a154418493a504da1dfc1bf88c1118621c44148b2f16f62ddc5b68b79166e06bc08584bd09e6027a2abc00f04fe4fc40f382088967003c13f8437a7e2079c9df8d9d04150fd617681810a9615345a68ca50a26329a1bac27f001e4fc40f3819d031e04b46ce820884ff003c1ce827f0617063c0ce8132813b0bb40c0854b0a9a027213fc00f0b621b94352858f04fe189c67b42ed801e152c2a782ed0922121418583750aae16f4a9e8e7a86eb003c18585bd05da124456a430b85da12342428491001e39a47d7812706164fc402b81e704150c2e1ce800e85db003c7a4830b1f56129c24c8e77201a3774176837381f64fc47b78d888617003c7a485bd061654f473b430b801e3d2427c871a84ff060413f830b1af909fe2a5854d005609fc2878515172109fe2a6854b00562e2c28d8b88801f06042a5854d04fe003c1b98375005614743138d8286eb15345b143738a1e145428b8b910c4e2e32007c27f0a96153400785170a3a34b2007c27f001e06042a58373086e2d921b9c54b0a9a15445b9850f16e1003e1fa83731eea0dd4254800e86eb3a1c80484a706e90fd6247848d20120dd62048fbe86e7405c7fa84a508123eaa13fc1810eb2152c2a6830b1afa18c4313837316fa09fc59443738eb206041858d7d0c4e18c42a5854d0966144c5f68d6304ff09fca0993a4861706042a5854d06163aa45bd430b8a96153428f85191ac10bfe0c0854b0a9a31fc63e851316850606286818f032e06040b7400f9d0e123c2528e77001e39a213bc54b0a9e34aa0c0c181117e143442c41818b5e0bfc1858181046e216c13b81a10a96063c2a883730c1618645e6837486e7060411b885b06e609da17fc181046e216c13b85af05fe0fd41b9c63306e61994785837487eb06840c7860b0c320dd4062854b0aa2115a1bac1a1031e032c31d859886e7060411b850d0c661994aae840e85ff22641b981810c4e08dc0d0818f018a2a5a13bc2770a9631fc2a5827711320fd4676836519960dd46b6854f0a9635742a68d610eb2063c9a582f3102e0bfc65343f58a9609dc0c081a104fe35a413e8a0916010dd62a58277113206041b98ced0c4e09fc6b442779eea226407682770616002c71b848f0e7a393a185c89906161214247848d06ea55747df839d8dc64f421bac73d20450c2e7ba889905da403424d873d202d0bb67ba830b27a109de7ba80ed030208dc2a5827710ea322c71b800b11423d841768f7528b6206475c867b05563d02185c6e305db557480b84a51f5509de7ba889901da060411b854b0a9a1454643869105da0d941ba8703061609da1bacf7506ea0e7480b848d2aba3efa1cecf750a1a516c3518cf90dc64eec1558f41090a3d0a1bac0ed1b3a002c6fe8e4f055633e470742ed8a9a152c28a8c8714b622640c08237034206743ac81970ece0de467d837505e60bd417d8cad1b0a0bb4177811906420a640f38643010a0fd4393839c86eb15342a58515190e1a447ba80ed0e0609dc1ba848510fd0dd607681271c7a214c8114277834206740c781971ec238547b6848500161b8c6dd4181830214340c7819702dd06063568181113206842a5876701da3dd413b837506e621f45d98bd11c6e002c3c28f6105ea0bec5df8c03115e17dc74a8aac8f0b152c2a78bf90f0a300c37286ed202e126c806478589aa22ca13bcf75113203b40c082770a2a1ab42a58c0510ea322c1b78e3700161e147b088a1914222ce093900c9143153c2a58d8109aa126c6c586e5202d1e162a58d0303421d9c17a82fb1962362c457941d0bee2ab213bc6ad0302226428681a10a96063c0cb87670a9a2ff4a62836f06ea05bc6438cfb0f0a0bd465688af283a30dc13b8b108f0b15342a58c871b0e1a447ba80ed0e061e142428f6110ff38dc80b88538dca002a3c2c0ed034206740c781970f0a38546dd8f6d0dc6002a3c2c54d0a96321c6688307024e52fc656828d1e851c0e2a5854f0a9a4b1c3518f6d024e408a356c1811132153428d850f0e061e14356885317fe0dbc67f485386ea0dcc5e747858a9e15346bd837517ed1c0e644837517611ab60c0850f11321ab41ba854d17bd1ab60c084d30a1e146c44c8337034215343568f1d05e65074435870305ea32ba381c54d0ed61d9ca46827718711ab60d08435272a18ea0c0c54d0302346a13cc1af09ae1ab43be418191320cdc28681a1033a152c2a7818f032e1d9c45088b304f22fd46af94c506de05bc6668c8319e21c0c0d78785030232a442982f305f60bb46b98cf9115e50740498aa890a733c42a78d5f19061e1438181af030232a40ce876710fe2084409934705160bb4178916710a6135c6b9427991320dd419b83731796153c5f58baf0a962284459878506da2f1438181af03022ef43b58767117a189c5f88279291a2e7245ec54f17d62ebc3c28703035e06041818bbc91672fbc1ba8d6c91431444259485381da079c171885327e236740058dfd1c9e0ae47074853840a049c75f88530dca1a8a44cc50d031e065c0b9489597ea14445f648818a36143c5ff487d8a96)) (q (ReplayFast.packedGroup 6 0x20b441b88330f3e21843db8877039202dc745810100aa13841718a2f194611b41e48d5d00ea01a435780d7020a02640d68f5083930dd4279415185960b340368dfd0396002c24484d281f300e40778eb9202e0b2c7c240ef88b23d247ba81808073003410c80391e92324c7a740398432003400780d100723d3c7a08dbd01f203ec9f880ef081a3cca077c04f01a60dfc0068e5b00660aca01cc0d3040a1d840cb80ef0666086400780d1045a103402b803901f6034c1bf8151202e3c9c6f88fbf278e0eac06a81c900ee03649fe88d6845b1d840cb80ef06660864727815181a61d9c33d822c81df093410c80f901f6015c0a8867b01dd0ace2d2849504ef38b446b40ef81a60dfc0ce818f01de04b20a8c21102a2393c6f88155007201e480b80d50756034c06c81ff1dfe071c1248eba849b0864069837f1f0a398c7cb83ab01aa19ec12686e51ded09361268e1b1e163dec03c80d306fe398c10c8f971b8e00cc33d80fb27e2013c06c81c707521e9c12b87f1299e0b5415180232931093610c8f970cf6034c3b081970ece0ccc116c5811bd60a8210cc0f900ae0b3470d854d0a9e034c1bf822d1e6a03e402b82cd1f0a035433783ab01f6168c027803904323c240e48077049a1f6c3d380d91b8d093600780d10c0210147bd421981f2015c16682191ee6093c02442198a9a153c069837f045a3cd407c8057059a00e47c280fb0b4608646e380f901f60364ab9422d801a3cbc1668e5a81f30814069c00d00da1d840ce81970ece3ca40698f6d01f23d4c16582cd1d2e397402b820105de52fc231833281f301b400780d101a63db407c8e97059e12dc72e40f981f201b40068f290ed606842da8277049a0c849788201002609b4116427780da03e4782825300da38546e0876b0342063c1008ed904da031412c823d017a2a2a07cc06d0a9a153c0068f291e6a3d840698f6d0cde0eac00780d101f6013c2d183b301f23a5c02b84971c2a09dc78281c9080a094c7ae80490c023d6444d882d1c1109de3ac818f049a0c849a5837881f301b40698f6d059e002c70a40d3886e16c4036800d1e5206740c78eeb29b10036036819d031e003415a82b3056203e40698133001a0acc158806d056a03e40698e97073a015a07cce871d9e131c6ce40d38da21b949e886d1040a1b4437282771d7d0036036819d031e0bc407682bb001a3d4c7cb87bf0259003617882b7057601b40d0819d031e065c0698f6d1d2e3d247b0800d01f60e746dd848b01f2080476c40f980da3d247b083a707ea3d6a006c06d05763db400681e70bc20832069c2f1056e034c076828b001e03442a5854d097a1ab407c82151e921cfc9f888431d72122c6d8803300a6175c3d987c709591ab617880ed001e03440ce818f0d5a12f407d82bb1be207fc77f8e4f0dee2cc47df46f7817a014c5cb44bd840a12f2356c215025912f6076828b01f2003c068821511610bc6145806d05e212f472e869901f2003c0688f630b811a6610285c089e70e9c75344d39b6237f400780d10342063c2a8840708020e9c75980c71d5a3a9c05f8af6898f3db41028ece8767003c3a080d085e301b47a983b305e23a6c1028056876701b47a9800f01a20b5c372954e85af002c70d406d831e0bcc0ce812b0eb2063c179934b0d3201b427985b5001e03443b081a1033a152c2a781970ece153410081df05de131c19882d705520e546de80c51c1e02f456c8ac715a22b7456f8adb09a60eca16bc5b50402003c06884c703421dac13682f30ece067417781df1dba3cbc16b8dc70eb2063c179934b0342031470d8aa3017a17dc55a469980da13cc179876b034206743ac818f0ece1a640f382ef0d5a1c6c9a5826d102e0abc1608785018a1bdc707881b1b791bde00786f701a1206e1798767017a2ad40498aa68f0b0bcc0228767033a0bbc0e68761032e1e14797481785e601b4279871b008a1ab43b3819d0d32079c17781cd0ec2065c1298f9705523d3c3c2c0e1297e0ccc112802d074e206a38dc2f3277d1ab6179819d00da13cc2da818f28b204aa34cc06d09e6003c0688699058e0abc16086ad04023b5476e86f781c235aa356c2011cad1a6603684f304023bfa279c06d05e612ce6ce93be82033ae425880b680db003c06884f30d321ab47ba84b301c21bdc75c8ecf016e0b0474d816b020236c4017804700aa3a84036849326b51bde34c86ad058a0af47cb84bd801e12dc06844b3896612f47a7469989e64fc41ce82f3061513ce179800f01a21a6427986ad0e7e1bdc16182ab0b82396c2d8867b0d4d1bde34c8e530d5a003c06882f309e61cfc38d82ad1d2619ec3ac87670d46206437b471b85e613cc00780d10d5a1cfc9bc86e30b820b0c1568e930e0719ec6d246ad8d5a3b3c1638e528d5b0b0c1628e868d330bcc3b3819d03ce0bbc00780d10d321ab416282bd096e3e5a356c699001e034476782c1096e3a6a34cc2f3001e034497081df0d323a4c1548e9a8ce30aec795463b81da04aa2abc557008200dc6d645579cd200cc6e644f389e6155c72e82bd1cc5155e16182c91ea513ce74b8e53057e3a6a25ec2c51d2512ce15782ab1d9d0fd625883752ada550a178c2f11f2e0ac47a7437f840a36721bac4b1266d0bfe305873d04a218ca178c2b905963cba176c0bf07d109fe609854b0aa2) (ReplayFast.packedGroup 6 0xc3c098421984c23cc210bc5af0c6a502a10ac69f00c219d433b86610cd2013a030cb1b0d3d002e005806083bf002c2f441dd80160f420e5c00b0525072600582a6838f002c87e41c5801618120d1c00b1d790686005872e833b002c9814121801604820cbc00b25b1063e0058a868303002c4fc416180161c7a0a8c00b0cf9041e0058f64820b002c89741018016512207dc00b1a8503e600586f881df002ca3040df801653aa06ec00b28c50366005870681af002c9db40d5801617b2068c00b261d02de005931c813f002c9a2409d80164c12036c00b25f5015e00580de80a3002c06e404f80161dba01fc00b034500e609c86ff02c100ce209805510be110a007c00b00c20f62006c57907cd002e04e93d10d8a002c01c803f05e64efc7ba8ddd001a1b8caae8df11b9a015c3378032801b1b140058039007e0bcc00687590ece03ec378804f09f2515c0218dcc801700e400685ff001e034406b84bb007200342ff80d700163efc2d58051017e3882028c00d03ba4c5402a8106801700e4006806d00a2552400585ff1f5d002e028954901da3d242a58767013e0dcc0058e20813f0e9c0e240518e3600fa01cc03f05e606740c78133007e0bcc0ce818f0c76035436280391b62003472980b700a203ec371955d1d9e3a8404f84932099035601c854b0ece035407d83a701b2394c7ba933481b300fc179889e81ab00fc179819d031e04ac028c0390bc203b4364403f807200fc02880d71d41014601c803f1bfa36c404e8051001a035436286ed0dce002c767809f0956413206ad3d1013900fe04e805101aa4f4401a800d0d8a1bb401f40d581aa03bc6d4800d01b221b441b87e9048e0a42077c09d00a2049c6d640d9895612546f88f491bb9027603680391d7e02740808faf001a17fa04ec0391d7e003c068809d0fce03642068fae81b30034402409d9ff200e475f8de10f6a027407d83a71f9a015401a806b017e38f204ec00d0a96154402780d9112e169c0ee87e1016a22942f286530139035606b8dcc8067010c01940d38276158205bceb91eea394a036c00d0a96153c3fb4051833a063c31d80391d2e37040d0819d0a96153c0c7819700a236ec2768e5d1eea3d8401a800d0d8a01b4371955d1eda3d64337907880db00d4006803f81f6013ca2b4039807e00e4006876b034206743ac818f0ece01b46ce8201269609b409993d1012602dc066852e80db00e49df40579be237742498dcc807f00fc07d839d00720c2a028c19d031e1344099403f80721784259403980723d24102805703fe014403680fb0b4a01041d281c7009e06843b5826d001a153c2a6803f1bba12546398c7d18f6304423282591b723c2c6eb83df26e60ef201fc5a50082013c7484039840a015c0ff805100da03ec2d28041009e3a446f884ab007237c42d28671007d00e606a803880db035c6e681a10ed607fc136820500a2003400780d10eb2063c0628e21017a2a8412c8f0f0816093c7d3866b04fd00e62d2800d211d00ce0068dcd117237c2006c0330072034c3b581a101de094c2dd81ff040a0124978826d00a217f40099499001a36e411e82591739003601c80d30066094c10280fb001a0dfc024855701de0364ab988d6801b00cc069803903fe06843b5826d0b76094c97880132932081407d804f001e034402485fd00a21014036800d1f7e207c7d18f0f0b4619bc1d5823d0ff503be00780d1081a034c019837f00da00342a7854d01de3d3c79a93c681df034c019837f0d32003424b84ab103d02de0d0854b031e15445e6403f8a9e15346de8f351bb900ce06980f9024e03e40368039066e034c0c08033007e3b3c72980b70d8a1bb407d883501de3acc007840b01a103be02780d5092e364c04f81051d4238444168833105e218445688a508de11b434985e3096a03ba082c00f01a215442008d0b08263ab2077c7750dfa003c2a0865520a902de01983c301f203bc2a58767266900fe07c80d3007e0b3c05b85c0807f00cc1e180f901de01b4069854b0ece3a1c01f80b701f620d499a86c52752054205bc54b0a9e1bb4276403381de01b42a78551006607249f083a700a203ec2e08151009e20d4167803f016e04149e38276816f153c2a881de806701b40c083ab0072153c2a88ecf013e3a9c05b8e53074e125c06a80fb1b6220d406c8033039620b446b8ea103bf21342c185c48397071c3ce8073009e071c979889b0f3a2cf410b82571a8e3a3a0e4c06d1cd60b3c7ec415180da37c41678dac820b01b47df82cf1cd10406007840701a103e601c800f01a206740c784b70259035e007840d01a101b601c800f01a2077c069821510dd01a62db82fe807301b40348039001e034439d80d70e061f7206bc00f083501b603480d30dca003caa780d080d300e400780d101f201a47678f97059201b4811824500ea10347df4075890e38c2036ce87024e034a034c03901a601a474d82cf1cc601b40938f8880db03e4244806900da003c06881a10a9e063c6e380751ee60e9c2038f771c363e0406384b1017e2bf203ac0691b8e387441b87b700723a6c01a854f0aa201d476e93e1228a3dda03ac035017501b601c8e9b059e0b5a034c0d3059a1c6416580391b6203e416581511d4200dc24982cd001a3a4c6c9866f01de034c036854b0a9e15046fe81cb1c3a))) (q (q (ReplayFast.packedGroup 6 0x7ba05bc0cd0066092485982730b5e0b9430580cb072208dc81b80c3016e19143318217005217542cf810701de42ec85482b5157507be04194ad097502de01b80cd006609240658257016e429402981ee816f08dc066827305ca182c0198249019600a412f82610baa02dc85d85a91d9509ce066803304920f3413980cb019a00cc12490b9079a40dc11b845d295a429420d8653045d117606682e50196098412f8033049242e42d28029079a40dc30582371b1220bc45284af216211743298dae895f092420590b7072208dca4485df25921124a1f80b7098a42ec316871d15ea0a0469e40b7872202da22ec55708350f360668033049242e48598659019640dc0618af10c8a349ca1e8af506aa2b5a05bc5b70ea212f43194033816e00cc06594ad046e0f34332841a879b02dc0658033295a0334172860b046e467425d8645042f4c2c25b9240816f00cc10440838b5e182c2a64033819a0b9406582610c160e440148237006616bc2ea859f0106199410b8633013a102c29684bd233e1d0c10191a50f1a46343678b028107033482982e50c1600cc2d780290baa167c0658261072208dc04192c92912529c1ee870f016e1314a1f4083819a46748568031017a0b9406582372332539c02a806b0f5a1edc3cf8839106e020c2bc85751c8a465c201919b08ba3762041d199079a0f2c257845d01061e649cc84050fd900ce06680cb215a414c2b09197081200c405e91a3233a1964201842f233600cc2a84561a0a602f477091a28ab7169405e8eca8aaf0ffc2194551a59246622a7c22f05023b9225bc193096d112e66c827d15d10b3e0d88866848b48ac167913a819b032c2a586450896182c11b80cd24824c2c0c984b7048a091c87485a7048a091c06680cb0a9642fc32982570fd640f2066c0cb0a961914225860b048e09141c88029019a16bc33185d50b3e041c07792d7048a091c3318645072216bc30580290baa167c08390eb0b56054487180ef219e17fc86d840d0806439c86f848f1aee40f443480351b9d03362a5854f08a6032c2a7844b04be03322a7c54b0c4e091412380cb0a9619141c8854f0812436c0fb8667005213242ff81cb01de4b5a2a7c245048e112c065825f0a96191433590e1287a1e3c3ca855b207a083c06182f315de2b5c5798ac915ea06bc7c58ae88a9b18cc1c882610baa14c2002c6590009152e06584d7a83e135a21bc43724d5150607a826c8a6317e4296c6b501a914262179526834717640d144f98f1a03d46a2441b8836115a26bc43115c113163198a430b3e1e3451c44bd8e66041a225c245089512eea93841ba6de50fa173c2e7083512c6029803703df01ac3d687b725e620dc0f78575118911768cd84132331032e26280cb09760b921cfc5a51d8d0b9622e823b0492429a139c409215d08be02985cb006e169413941bf8b4a38fc72240cb845e032c25882370b5e0b940df936526d60e7ca1686eb0bf10b960658245046e112c26b82e51f39117e22483d4845f032c2588c1f0b5e091411b844b09ae0b9411b860b045e537401184f90c050b9632e94dd0c16349404084b68197091c12284b1046e385c22594dd0c16008c03e8081045e131406581bf26ca4dac1cf803f0c661d4c2c3833105ca0a8a065c4c5048a091c065840921b643a47ce8653089a117c10485c92592437222fc5a70bca117c45340cb848e091411b844b21c21f34a6e807d0a024dbc06580f5287a12f2280c0c9183d13e617e80f507161e3420d8fb284e71fac2f282731e2d032e0df80ca89e7014c2e58dc289bb194436b44b1896208dc26e820e89c3197425b44dd840e135e2ea802929ba182c2d7801b010208bc2cf92cf0e1e0cc2269c2c7234912c6258845d0962112a263c79319ed13162188c1e8963092411d82450962429a25ed2ff2a4d12c625884bb846e537403e941c896312c411b860b045e537404080f5041e12de01485ef0b5e198c06e859e8963182c1248245096208dc552839b29461e4c319859b0b5e16dc85c86cd217512c62588245049242aa25ac723007d12ce070802c8963463412390d4888716f457c44078b42101a21cc439152902160ca819f1bfe02121fac5ef09910f9e2218d1507ea0be41f344ad8b42140a245c67b0e4e14a2244c2c3058e46ea1bacac506ea318221cc43917b111be3b18508887310e45f0446d880648e2232c24708da15dc232446d818200ec7e5846288cb030403c8dd308c700ec59d445990ee136a221ccdf12ee326a21bc2cf2299106e07782a2880f18441fc43f5959210e464b43e79a0e2b5a1efc5a10a1107961c681e5009d0f461e882c3055644ca1e8d143056e48121e1cbe517ba135c5f043b38a3e14445b143ab8296051c01643a98d9a222c45a88a50bb50e9e0188db2874b06cc9c8439d8316509a1bfc38f022200fa1bac28304fa32343158bb686e7363c197430b860a522a180c1b9014a00fa17fc8570f8a443a178c2290296511c13542ef89321372176c78b0a5a15ba171c4c509fe1404027800b1d690b5e3c585370add0b560de811318750a5602f805b007d03a6074868505290ace01b82ec854f1adc27486f285270a4c153916b094a4552153c48d091e456a149d0d722dd0a46192808102f909fe040803e84ef1ae4180424d8dfe0d2c29841b5836a050c1b2816c845b) (ReplayFast.packedGroup 6 0x13c04f839e89930e9451c44c78e1e0cd2123c6b50ddd08e611b8238847b404c8db42399bfe091c11c823d1bf1091e74682471c0909d60e2863284e3007c13a827089774f9437886b903f909c600f827113ed12de38a8f9885fb16dc0e586a680670bf4a118032895f05449d541298252049c0b7447787de4bfa019c03308ee307a241cce518aa1a3467141a39982326c0d18c6a88ef4df417e418d831a067c062445d8b06041217ec45d1f720bf4019823708ee50b424142fd88ba0bf40028efb09f5120e107820d0b762e8223bc30908b909de3c9827685fb0bf4107446780160f6a0d9c1b302dd11760198f9c88a7035c08243f78d5e0fda226c1bf009d04d68ca917d05764432080c7870201045e09a840b0f45022e99f81168067022ca1180330116001411b8ba48837129c14943a9852612ac8f143738182030c81b8239207100ce045803326aa07dc9fc81930c8a095c00f839106e61e2463b80ef0c790dce045803326aa07dc9fc805b015206640c58257003e001411b83810c860e74096830f06e603a49fb93552592191412b801f0492132433f933486e700cc045935504ae007c11b81f706e61c3c26443a58c0e0e7e387859e873728e435f859e87331abc17b8b3286cf2b5c55a8f1d15dd0d4e5418ad91602407c58340338116508c045862700650c960d687ab0e92237a140c51519f500ce11b8005011600cc1928645066e3bec148824907020e940d8816f081614cc3358755115e2c8417981ff2616066409684d1050209f466c8c9119ca337c3e88ce285032bbc1408ad6864f11dc27643258c8a095c00f83910f1e16ec30586b5009e0c9c1bc40338116508c01941a3901634da019c08b0c4e083c104825f03ea0e44002823707020de419281210066068c0d8804b081a2372173cabb04fa3152172c50f0a3633fa140cf2304e721ac2878511160d09263ca8fb4800302f400041798b4205e211dc49509564412117d09d2146124c85040eb82a203aa0bec17d094e12a491a417da46612ac926408b8116001411b822f02fa092407a826b03164d2c39c823a82fb16ec241817c849307fc07a8268847708dc00285bb25e2004c0be8efb265609a413581ff073905f61e6836702f908be11b941f287d06fe36086bd0b3d068e12b801f04be08a40d140f99a4a09a2065c60b0b3d02d63a083808117083c11b941f00d70c24a1f4041846e3944584804100d62c141408d6e80d701ac1408467190101ae6178abc808341640208b1f05023632020c68f20b232341408ac48067095c00f8391023a048c0b0803f064a0dda017c7310e72013a002c033005e081400280410cca21742804041846e3e74a5184c7073500be0028033046e16ec978801329320124017855108ba153c11784af03fe0104329885d183e02d4064844d0a961532020c033005e001411b85bb25e2004ca4c80490aa2153c22e822f095e07fc2ab801500223e74a5183990736502c319942d030e06243aa83330b2a0e7a017c005006608dc2dd92f10026526476b80490476092484b82e703fe09cc1ca82bf0862315200ccc9105ee338a002c033046e16ec9788013000a080425b84d6800b08dc019800509ae3b5c00c839d27f1006611b80330b764bc40098005041a07dc26b80190c8a07cc76b80f9009200a4305817d0b3e00bc172885d041a07cca188453156a1502017c66d0c8a21743298391213643540178667039605441d482c721d500bea1883531569001601982370b764bc40178ed701f2095c024820503fe032c3229355261634940c9865300520014333840b07fe037404584c90b860104035906b037e41ca035c0bd00d5032e01981ff295a081411b80f90092032c11b841b097647549349251045e41b225bd3552616182c0be819309c10b9633393c101b900663228029280602940648ee702fa006433380dc81f30b9407c885d0c4e309a172c0f9006608dc07a82e5294612da172c23701f200cc76b9429287d03e611b803303fe0e442dd92f1002a13e43229355261634940c9818b28ba309c3c482e501f113e611b8033009208140ff80cb287e0b9c27c83cc898f50b4263456180fa02ca2abce17047a3c1a020d0e92136010486d454da59215322a8d0db047a47b22a7d0e9047a47ca2a6d0dd047a47ba2a5c0370b4a3fc22a0d22920ca156c91043a9a1aa43a487590db21c6124c1d444c5823e049401f44b787320f346ad42e78476092485e90cb207208bc86242e585ce4eba045d05b217e476488f91d123ae474c05e85a5094e055c03c808a800b12dc00282e500d5107e22990e080d7014c258806b083e4962002d07320d6001483644b7a0b642fc8ec855b23a108be2a78275045d0b9622982e4895f472411e90be88bb417411e903c88a7030405e906c879b16ec301439f854a4e2a1a9d03d05cb030c870427384e608ec12490c0856b07142cf4273a1aa08f48f442178eba1d4c37841ef8b4a184a066c0cd17322d52066c35506a62daa065c0a50a8102de2449114808301041cf4033806602dc229854a816f032c61e8033819a0b940658029046e09cc0198665010652b420d403384e603340f78663019619140198249216602dc8579037018616bc172860b072200a4aae82170bde167a10bc10701de1cdc55d41ef819a00cc12480cb04e642cc1728029046e)) (q (ReplayFast.packedGroup 6 0x1a8a364cc5518d62d042f18c708d834e1c35fc75d0eca1da41cd46bd9a421a8c1ab82630a7e49d2328c48f251510de21b865123760b3488a423b8c864eca117c22f047643bc87a42918522083228bcce319b22d5466e8cdb0a2e339210ec2a904390fc61f88c1d0b3d065e08981968d5b01f4262459ba0d602f486d42918c560a42007c66f15022b2456b8af315762bd40d386af0efe166c1cb400b801600fc00780ab00590a4610385b505224df4a2c839d26161a8220fc41f0182030c81e46a1800a2cb20dfc1bf25b512be1c684af10050be62ec93b28033006417c427f80fa09fa17ccc6f188a0be462a469f8d6e3e4223fd32121b10336066847e8d332d5c675851919e11a4e5418aff0a322c1a343c005152919be5448acf14fd0d5e33783568bff48b42ff918e8b3731042cd445b88b63192213ca55188d0b2e6748426854b0b2c152468583a20352289c61902a2144a0c5c18b2769119e2e9846681a71e04069467f81f6167a33ec8330d96116206ac6df0db2035408388188597377c8cf82c123850916122918c854b464491282cb249507a60f482a48ce31d94a6540718056146c03845bd989e0cfc6454021804216f462b466f8cde33941ae8b548c271654309466f86a20d3c5b546698bc62d7a1a2ccb9068a340a330d52d133231c222dcc6918e231546338b4108b61e5a328c2cb185110de21b919c889b445c8d343b99bde00b217fc3b905fd106e399872b08990ea62c193ee831f0a94328818e83d303940f4429387520a4c254841a850b2004142465598e2312c7328b40813b3ffc33d80e701ca027415046398c7246da326c7870de119063288106834318c407a81a08c7b09641e2463b8c620dea31cc5cd250d04bea02812e88ff11fc5e4444d871e113231ac51d0a362daa319c7650ebe1a1c36d462d891a4af226ec78709b9184e2c386328c234bf4aa54607a50e41fc8db4605837e04522f3c5730ff254e20f2c78f03c90b4e1a282d28b2f1ddc2cb43c584820f120b0c1b102c10fd62f383f48c03548c3a245fd8b0a1ca22f6c5e50c9917a62f28638850b00141424289800a0a22143c005050d0f3612783cc85e302a4178430187220c022b5c10f0ad5179e9be806e8bcb46c403740d783ce035a1f4c54729410d0e01b83e883af0d747904035806a075a12dc34304b5145e28b887a8bc706a46f245e183622372164c2c9059645222efc0332a3d176e9169143095648fa2e4c7951811162e2c585c88baf00a43218c788b9354b467245c5890633745aa94b719c9106e248841b251d17068c78e31245916f6678835d16ad0fb63b983ec822b4ca408a401980320bd464f41e981ce00fa0a5c023029607a22bbcb410aee2da2272c1a70ef213922cdc7730d1a1b4a0d1c1a31a71166669c8b6518d6389c68e458199c6136466c44ad82a212b2289c513270d15de5a88b6b10162d2a2bacd3f16d2236c66243a9a3c60ea49ee829286af2d0462a835718e115be5e48be505f62eb22abc6b71b35154631187890c7a179c51c454f8c8217ac390873d0051152e792820e89932f24264844a87370e6c02742438696090a289c75d0735137635a82470e56013a264cb27069e2eb2244cbdb17c213645f2447f97ce0d5c59343c389a24d341e1446faa2211fc25b40d783b2035a225cbc91e3a2f821d9c51517f9098e13183b316d6144c69943e7832a11ba1a3c347167d0b9e1518d94825f065c8c0859e816f1ad40f2409d871a00fa038c50f1715014626e9510808317640168051025d00ce05b8489058a4592002c071006616bc04e8237000a0b9ca09869706121d5c3c6854f0c0601021b9cefd08164fb2173c071013a2b82002c07100660274002823714f60e2c34b84fa852306ec5c74071a84601c211ec1bf283501c6002844b1df6155c0198665013a17dc03893550b32080c0f9903306e62ad2038c033000a112c2ab865d013a01bc11b807104061544985818b015a05840a94071846e0014148844b1df6155c1c88071098a097c1034071806619943318c09046e027403785570bde16bc305859f09920e4432e81511e8e001422594e7020e03bc2fb8efb040e07cc04e82e71a5600142258efb0066199404e823d07ce01c2225c5570066112c9fc935503160664101812a889700cc331866508961034a078557013a00cc11b86630cba0e4403785af0bde182c2cf854b099205442fb8574889708dc019809d00de155c2f785af0c16167c2648663072219740a880050bee1994225856f0aeb13b42b8c3dd2669112e01986630aae0e4432e8151020e027411a844a89930e4432e86630cca16bc5e080b1294e1324477456f837a15c43a08d0481d703bc0754557813a307a2a8c199040609b2040c0811e6d153e2da820128b215361ce826c8a9704c41019411261514ce09382068a03140410344dda67e12da04ec033000a08dc04e838b29fe508c27d4271874a0cd211cc1070d4102769be818d013a0c3c299409da83a02849be8271014608e432180a7014a06340198005046e4d4c1c083770e16150410385d50b5e137404e45418b6a516211cd37d006650a4102830f047114ce0198005046e13ea280c5d5020908e60198005046e08e427dc5af19ee50b439c8731030113e6130820689c31d943ab86f289af1c3c3898726873f174c8c0409f871a) (q (ReplayFast.packedGroup 6 0x2b345594087a7ee021a058c8ef015a02c41eb429d8bd20a740f7411783ea0582043c4232592160c7e24021810e2e9c01082050042045c376832904a2080c58b826906122a9a194c08726de008408b86ed0c6216bc11b85f906860ea437c4117810e07c40438ba7010e0084194825106e6045c1b3c20308990ca60438373004218c42d785f90b1e5344043936f154e00840438631040a2c5c101936f046e09a410f858b0df1021e1848631004216bc04386ed08a606340648ee704062c5c2058ccf0dda17e42e885d3040a08dc1798215266a049c18181291a424cfc2cc83290d921cd431a85cd238904de82c83670d1e0dd2043c6310042021c096c6e500c1021e18784530192105412880210406224c788818d0c6216bc3cd840b0bf22c5c1cf81b9025a0ca409b808688a70c3c0108203082a0944226caa70b5e173c1344415804218c42d78237082a0324773840b07fe545c22985f907521132229c029040a17c41ab83df04c646842e69256889b00841028631046e06e415886f8882b0c3c20a80210c6201862d78060882b2a9c3188021040a095411b821f0cc21be21dcc15902b6427a0c0c72b0e66060201ad08921fe47848dc80530069008618480208647147431641ef84ba099a090cb01163214545884075a1fe02f4844402180420dcc31886a300422e9c553862f08a60944010842327ee0e44318872f06e607c41298337046e0c0c10481f503ee1c841bd874b053a0ee46908075206a012c0f7844d04ba0c8c090407583e206f41798127181215b436987550a1a14ac7a58f3b0a2e01d438a841509aa2d7a1dcc63103e20dec317825108460dcc12981bd08160ffca038dd108ea012c1dc870488eb095c11b81271a423cec39b80870ded07be7148ab116261cd40f78b0c88a700845d38452889b06f422683ff0e09114e010863106862a9c1b9863104ae114c0ff8d2121d6476c92d9075298212c2229c2370df109b69ab826c889b3024a088d988773113412883ff0ad21f641dc444d84a214e420283b986f60a7412e83b886cf36346848283163d0d0e1ab8661036e14e4a6243299d123362180c52f102219ba11ac28316f908be32c8af0815f001c1a14021861e18c4010824f015e3c4477382510f360c041048ee7031a50740dc830300fa028c229902f0bae0ca427e86bc833707440fb82610a5902be553830f0c621e6c010821f0722182c127825103a208dc10481f704c218bc3a5810701de05443cd80af286619846908127278902be3609433010e102c2028509015d04be83e80bd1a9903a66258c55067a2d02038c20906065582010c63101d2094c0e6807101923b9c01086f108160ffc0f0830f0e5213b435e84750a0903a60108255033608d43188255066e01c406484351dce008426882f308160ffc18781b31a420dec2cc86c9280e3c742e2407180e2008437386cc80e304bc12983370042134411a8071041250cc55393f72a4e2a9c0f9830f06ce181c58980e9089a08bc82587191e0501c60388aa685274ec479d858f07bd04be01084d105e604bc368812728660a4c117904b0a1a02f45778ad715763c8c8228339069e2bd45699467150104be12a85bb154e4fdc22b812f03c207fc2f4826703260664054952f04ba18c423c8db488474fdc96485e9286a099a097c04503fe04ba11ac1270041025657f8ceb0506358a038d3f708ad0086318807127065044a0e809504a631e418781ff0d46099c211858b00421a0411a442389462aa204ac07128225074318872f05e609540258303061e2a9c3519411283a4fdc135809503621784211870507fa3484a938d2b256d02563af86a327060dec19a933f046a348433440718c621cbc038941d1dce032405080a30c86025412980450cae0c3c07183ff0816141435e409580e2507405086310e5e028c32180c91dce048c9c8818d023a0bcc181830f041204143cd86a32ac202548c0813708163484043866880e318c403885bb008a07fc18786a3154e04be13485e904ce1d943af825d01c23ce2038caa70412079c0ec86310e5e0c3c351879b023a08dc9fb81f703ea18bc3108d2107b21b4c0978d2a805700ac0388281150a0a0c5c64737986a47fc8848cf525291cbe0e781cd04111ca632b941c8e432aec303cc55050631b2158c661298a0d5a057d21924ca46dc1588606815702ac057471f86722d42334cd1d19b219a469147058e0a04b2360c6c11a5501d694491bb00ea4ad226acb6909aa2d8238dcabb087a31aa378c12718f105a60b48165007d1bbe37886ee8df3348437c432ba97e1aa434194e883d300fc19581e88e33142c2d585a7252d1c5657a8d3d0876345a383ccf11ae20a0c58346f9a34a173492d46f79a462d7c28c8d1a826f05449d84087810e04da0bdc17b24e91446641851118f9194665a8cf106723332316cc7f1686147c3188c82810f021c31684a50ca118b6043862d25251bce287851b191116f619c8cd2868b16f41a2835106723352378c6f10932126c92d46f1a4e6129492a45bd8b7a3172340cea316b21a0209bc9f3026e4a5424392be8ddf49c493a849f24ad1476377851d0a3618c45a446ef968a14843188c8a8d030cbc19686811fd11bae0a2850485030a0468143b187fe0ec2368c6d116b11b4e8e185cd25251b4675193388d9f173490946cd8c62) (ReplayFast.packedGroup 6 0x1932000c0a52316001436780bd014a462c00280010f621ef42318403242d0296052825321a6012490981ff007a040c2da85410402418c9789139239a004c00280f5017a3bb43d887bd011a55f403c91e7242e18542a682308207487c83180490ab6484a052c1ff2a2a029490681ff241200141ca8bab057e3b5c89c40a5a1a607248314053872a014c0818259014a191c3fe41c9849e00c411b920d23ce02f4abe87bb0ffe081490981ff24120e540818289239a080490f86590391081611b91e7006202f4abe87c3106e1eec3ff920d03fe48246c4921f020608048e641ffa0c6434c05e8205243e12240ff80490142473412785cb00a6479c052862b0726009a244d063040a487c8698031017a001490985a5014207fc8e68a95091213ca258c0050cb22f8a244c65300410726204921a82ef013c0e4947b02ed0b0e62e8c490586316c2ae8c58850b0814142413f832604fc2c944798156131222ec0a108ba1894a1f445d861211562dd85af041d08e639d823888a31e242d8872b0c2e197425e867e885f4cfca8894c68417516c10585b10be21a1220cc2510c050e1e3bc872485774b8c9199243090e491a158c5af0a610a161008290848b03fc07e81d1005a1c8c356421581623bc2104c6e3042906e615d8ec8836703345938be709ca2f220cfc53d02e906365f18a95087a2f82095cd0b08762ba2074c38707063242069cb6715020a0c5aa40a59e26096414287ee805700ac23c40a38dc63eea02bc16300ad028606980a526fa3a5405080a301d2190c4ae830f0f4103a60528ee701d20322069c0c9014a04ac07e80ff01a504ae0528ee701d3102c0d940d3896612c2052c0c9031a0292053c8190e5a0342052c0a7014a4d4a063c0e909fa0d3c38f40c5800a2f6a053c0c51da606e49c880a508aa3b9c063955d014e54f2062c451086a0c3c18482f3018a001424484c8818b4df401040a788ba0822052c419283a10bc05380a5033e03149be80d30dc219043188f2481a703140648435083250740cc81b9061e04ac217804525da3b4c076819329ee13ac9be82530816091431882b104c605ec68e8d1f16be034c68d442f818a1064187895d283a066405181b90256029c052819f03264df41078207095a1ba42f8916701c2063c967874a8833507405380a5014602840cc80c503724df4217812b174e257427684d5008a078c1f492ed2646140410693a1083215c2280c1fd2592177499a442f81924df421780c4895b140410740c5837212b406280a7014a028c788818d26fa0c3c095895d0a0a1ba42a085f1040e07f48b380e1031e4b3c393871301ea0672282c30f1e2206e409580c5014a028c050820f041a4d84022858307d2459c0fe44ad819211440dc80c5014a028c0508f111dce063427684ad025614142a0804528b208341f4858326460412282c4ad0a760322256c3090959133e7018b2b17f90c0618084ce81cf19ec07344fda2ea2d5226ac20f09a7081c2ea8cf6897300145d643d187a212e2259c1cd0e5112c610481cf0e5112b626882f3019210d400284c8818f50440dc8409018d128e3098da48117354c0454497800a2e8a245c0f516b629ea23bc1f329590ede2d283b6827b2a7c5498a99027a2a4223ac0051729116e002933288a72ef45f98bf5175e202c5e242398b6e08e221bc5cd227910be2048020885b18ac01042c385863172166cedf03f6485203ac2cd00e90af683880bd21cd097e12f8560848b102c1ff8504846b08d412282c1057a47121a6c34d0de6322c28a8c86816f17cc05b4149a9c205221a0c341178d10ae3c8869e882b17942fe43e983a612ca065c1d101950f9e037937d141902de3c780b687b7074c24542158b6208521b3c38707d10d362888c7e85270a4c2c393b0868f052435492cc86830d341a0835b19790b3606180c12085039e15182a101ce4e72164cbc318920d1c5d54245a3420b1493a4149848a052416484d3221d0b2616082bf2235091612282c9232a0b3488643018eaa1afa161c1ad157108d68c9922682930b0c15e82c522a504de0cf876d25fd02562c783e7095901c697f842d0c960f6a01ac71b18d900ae23a84a9091e4582013c30f001f003c013825304a20d9c104402785e60084229800f081a05d4318840908060c0c769820919ee2c5c2c785d30856009c6e8940f08c21d4c00a814905460bfc22d4027aa4e10dc01a802714fa2d1c1418b3e801f18c4010840905e6114c181820303fe100c2068071001e0944964800f08c20054015836903e20a7ca938b13060100ae230801506f6501c0158dd108fa04dc390823508ee025420a8e27096104de18088a9012a04dc23a402baa4e0c04454802b01290c069e58137092d003e0ba82550602107c26a822f001d01c60ff8203060610bc03884a289ab10dc39044b195022d9c21d8b5c894710ac216805b1771125e845910123fa46ec1dcc0bd0425009e1dc802688f311d4959849722c511de84992a7238a1d6c9614475a2ca4ad424892b885273cec0a2829288a722fc010427383ea1b52090c27302410c062c5821f0601113618786cc88472aec636827b181d08d624184150d1a2bcc1418d3a812b025438386930d32146411a441595ea33941418d3c87af1c6428591ad0b4646aa1d4c22103dd0e7e01680ab08ed0d0e2a494f28653))))) (q (q (q (ReplayFast.packedGroup 6 0x12c0068053004203aa05ac0a11529014e8279149016a014c075c0f5214602d40e6800500963a1410080eb2252182c1e682b10ba200bc0d09153033e45bc0ad8b2681d7449407a904f214602f4002821104b209a40508a8a816b45c48278005001a456c85180bd013f169404f400d88120032038d34926221222006c04b0142003418480dc801b02d48b280eb0142413c7429149073a4f0485180bf00e206f49f684e706fe119c8ae8055001a2ad48af8401293d01c68b280b5009603ac9f98011014216cca93844109d2100c03840eb82620c24050804b01bb009ca1f40b5816a413a006c079006202fc0068f86816b428c8b880bd0812012c8b280af819208ba04fc0af2589012e02590a2810b17348ad404b8c56413c9be804a80a708dc127820104a6428c894912522a602f403b80528097001405e8a9480170a140ff804b0252197433181b507ea17dc32e8663027a07fc0258239050a17bc2d7866526fa01bc2ca809f001613b4a098533024e4b3411e8085016a0e9406e832f02ca4cb40fe821f0a6e033205ac0b50c5207c416440b5824a01f42c5825502ca0a541224085883e2aea005c65d0cc605442fb813d03fe012c11c85ef0b5e4df403786bb0aa20214273853f266a044c07e80ff024a0594005409fa6fa01bc0ff86630cba17bc2fb813d009608e42d7816b0e82027c27680850a7d027e315813d0e82012c0ff816b024e0e841c040858d7605e2025c13d050a103402583f5027a101432e86650cc64df4037808525fe04dc0c9819901d602aa042c6270c5604f414281ff081a13442fb866526fa021474c809f000a19741fa86631d3204f4313862b050a10342fb80ef283202d2077c0ef020e05449b782ff18de033411893c5175d027e1c58391071e0e34079800506fa2c9c04f845b092e030454f8a8f07ee2a4a04fce7102aa3df2042c3f50c5604f414281ff081a17dc32e86650cc64df4042804d013e07646ff80f3000a10e4757863d1e31027e9be81ff0cc6199432e85f7027a0a14315862707ea021420285af020e03bc10585ef26fa01bca0981950d76027c03e8379000a107c5464195859615ac23a408580de0214193802c810b4e8420284ed010a065a09ec1ff027a006c9be806f0cca008c009865d073e4e841fa81bf0bee198c0ca815103ca1d7499a41e5837e04f40ca86190bee16bc32e866303fe4df4037839b09d906569be806f0cca008c00d80130cba0e7c313862b26fa19941c6838b00fa0de41028f7c827b04f40df85f70bde16bc32e86650cc607fc9be806f0c32189c1fa84ed07ba065400883d30782103c6da840703c9082e1028b12827b186431581bf0bee17bc2d7866503fe4df403784ed07e204f400883d307821f2a0cac62b027b4df4037813d032a190c0ba4195827a4df403785ef0b5e06fc2fb865d0cc607fc27694130362190c1ee816f013e06542a88378827b4df403785ef0b5e167c0df85f70cba198c0ff813d0b4213b41ee81e588e61644283413da6fa01bc2f785af037e07fc2fb865d0cc613b41ee809f0c4e198c0df81ff28261344332937d000a2c9c2678075027906fe3328663281d06d607783f4801b20e43cf8055082600341e541818b16087c297416d8ebe32dc306414b8c6610ca05bc333016e1c3c354412983b2079c299410591020ecc60240b7865a089c14c859f03f606fa053c5b708a2060203ec34100fa31845db833b18a501f638b8ba906920d54624405b80b608b4187807d28ce06c40a1805b01fe02cc050806f25ba02dc1b480a70bee135c309814a814f1bd49c49385029501f60d8838d0286016c07f80b3014e01f4114822b044a53b41bf836d0252364437a820b107e0412059c0a100de1c32053c05b028605ac05980b7014e0cc497086f502da03fc0d880a100de08a4386416d82d602dc07f8143071a06c4050806f0316037c2ec8225025351c425640a7871a1d7c9c489d90e1e029a05bc14306560cb2059c05b25b901fe05894e680b7016c05081b100fe037c6218e0b036a02cc0b6407f80b601fc05980a100de04a407a8619016e4f5a094c0a10362016c0a1812902e20d9403f943e825304a41b2805b00fe02cc050816d80de03d4a1f93d70dba0792094c05b028631e203fc3692a5d016e0a1838d0362049c07e80ff098a097403f824502da016c5a7824f095901fe09484e9016603fc0a1838d098a03f412e80a100de02ac03f812729d2238426b809b042d05b608f81b104fe5372094c4e9016603fc0a1838d098a03f412e80a100de02ac03f81b1273501fe1b4816b08c201fc3e6846f07f21f2c2c2953c8167050c1c680a100de04a423c8129089202840d8814302da0d94059836914f502ce09484eb016613a410a412989d6050c1c681b1014204a409380fd01fe131412e84570bee083422b85f70f1e050c1c6829504be12eca3393850a9504a62058143036205ba059c143071a06c4050806f07fa04a40b780fd01fe131412e80ab00fe02cc22b805b052107960f2840b27ad11e607e80ff08f1122601d82412af90afea3688cc84632ebc3458bb683ff18ac0ff85f70cca4df415f823083ff07fc331865d0b5e4df4037851307e906ce00281b2857f1724695423196fe1a1a102c005087107fe1c8838b26fa072631586a0820716c4aa84001a1a6000483140a58d72) (ReplayFast.packedGroup 6 0x56629a882d0f3e05647e182391ba9056613b871d1ef23bec75584a50a6a20b443094db1fba20dc3f48717007a0c54067845d1fc205647f586650c06076c78a40cfaa8e13042c7845f0c2501ce142828104be02442a28543052a01cc0678fa109560a620acc5470a860912067c09104be0a041428073053a168c14a829105620a742d1807305220a6c14a407b8a8a150ca554073852a15242a285431c3e38ac255840b077e39044168833019e20e4443807b07ca0f8c2928e0700e617ec0ac82331c320c4419081b91c190a7614a82b5053a387c7158e470b5e199420583bf1c820ade41688331072221c03d823d1c0e1c5c301429d856a15142a1829d1f420a6620583bf1fca0a6441942b589560ac6254840b1f610a7614d85a904fd0a6e2a285430816404468c8fb08533055c4514295862e0c5427b85a9052312ac13f42858502024420485b9062e0c54142840d097d0a162a285432022212c443953d00ba12a4a55428184be02441ff83170502100c27b4281850a13bc14085450a8614d42528277106e20cc38e87e9110e10a4292815700ba3bec27a8358850b1824142800b0fe90a1638b82770503101425f42778a8a150c29a84a5272d097e12f8409046e0c5c201831509e201e48089311074d097e13b825f062e13dc04885a904fe0c5401e85a9046e15142a183bd1c6210144198359097e221c12985230e3a10a213fd011108a382213bc281085a02441428f57046e102c1ff8fb11f42404442787e904fe09dc2128f70850b0a0412f8237012215142a1828484ff1c740ad827e850b16a401e840b07fe0ef441688331072221c8088fe5050a1494129815b1ef10a1601e85a907fe0ef4416883710721fa480882771d550a06048823704be387c7188dfb049e094c7038e1908160ffc7208e2b0e3a01ec818823c84eb18441e3425f8122097c13a8e1e84ff08dc3f4881d04ee3a7c1298f71072a0b041b042778b5636fa13ac4f7046e0ffc7d080792022213c3e183a71b95097e11b84a504be12fc72083ff1fca09d48088f1f109e093c12887e91d8615547c642758a9201dc9a4884f0f860e9c6f1425f84be09ce205831684bf097c13a827308160d7c12783590aaa1f7c41c9011080a0c5213ac25108160d7a12fc4ab093e097c139825308160d6402e826f024e0e2427882c5077109ce205842884bf0844249833704aa16ec19b8211046e15242a2840b05d21a043108405062a23542f3831304b21114166848084974cbc1e342458cfa35fa11ec5450a86148a048c2db08123ef411e8ecd000a0b6c20583ff205639347f78079007a404442787c3012215640ab8f951df6003211ec2db08123ef41ff8e4d1fde16b441842398a92151c71c4231800a4b4a021c005008615242a3805525a61f8c1e441c589ce4e1ca5d81bd0f223bf40e293ec845f194462b8c4d067e320a115c0a100de097411085d9007d089e2fb8aa883bf188c30b81de814f1cf401480a6844b09042b94135826a089400682b70001089615c824a833f067c15a40a7833e029a0bbc19f02ed086e0cf82b08413067c1044057833e015a10bc19f095905a60cf816881ab067c06a4215833e119a09bc19f026d082e0cf8274840b067c17e41fb833e0e6a0efc19f09b901060cf804083bb067c26241cb833e13ea0e3c19f059d07160cf82e28343067c296419d833e07720c7c19f039504f60cf81c68253067c0e24119833e0672083c19f020d04060cf886681f7067c07d40d1833e0342036c19f00d9013e0cf804e807f067c01f40d98f2a113c295940e814b067c13081de812700145cd8a9504f62f8a017c02f061a07ec0cf8093060e1ae4052864d014201bc06c854f025102962fb80a48127024c3819166814b00bc18681fa812700bc18683070d72024c0fd402f8d2e08140cf8697020204448b383070d72028403787870e7a00bc052865d03420a6c14c8c2102320ddc0c79409047504060888b4f22ce0c849728e750416308c1bc81b1027a0402105d1670f2606ec555837e814b0c1c0528277040b0e0402d837883f702846108a7a8047004c01141f986d2051a08ac1f32916088408a41ef833e06c425a402380460ea20f4c2730c0107962ef8ef307a107360cf80fb01ae083206fc0df0c9102de0cf85af0dbe1b642f881c50e9e09d200dd45b008a16fc0e6867b25c202dc00d811903f2181435c861f26fd02de33d8ce728b601142df81cd075602da057c435015d07262088464837f0284a1f41b5800a3432038c41300e104ae10f829c824b10d40958125036a028422d862b025506d6a11812b814210d40df8de90392347c0da812a837f347ca1781be83b3146437e8823116e0e1a0e4c1bf185609ec68f41bf81422ba2092c7950c8a04920dac0b1292d068636b85ea828f087c1968193057d00b6014821f05e20ccc12a814703c200b40fa81ee833f0e441c580f2811f0d6c1ae808e83371ec43de808e832f17ec10d419585ea0a3416840bb886a028463793ed006900de01b80ba827b1d8c09e4179872603ca06ac5b101a905561c8819a81070744041415185ca0a0209ec68303d104de2d88684825316dc20d40f3814203ca092c00b0cd503ce0e48aa681df0bd456440eb861e1bd2042c6550345014e967859f03f60a8a025ccdf087a3382006c04b2236001400680848097)) (q (ReplayFast.packedGroup 6 0x16400d800900064044425888700aa01740678007001209fc2d28037204a01ec740405d8012404441c882d006e001c02e80731d02169441840738036033c001405d80b2006c0038003094e0174067902480bb001c2d283ba80ab00dc0038009203239e4253807a808700dc0038e6d09423f8201bc0370006133402e40378006017433c93b1008600dc2a485430e1216dc02a87330c3a00a40fd86db1a2101a60e380ff0155017601d80430006016460585030cee369202cc40b0035010e2718037800615242a28547037a016401b95371a96132c27382d70d4500de00181bd006e19e49d884e700860bb4351403780760164076852b100607c46058503006e1d74273938680b3111c00d40438d6e071201bc0030d121d342a4818302fe1d1c2a38d4116de354401b8cc880770ffc00d40378696421a00dc0030086553c2a3801b05d215140398003006e0174021809b088a036c235886310e621a43f488070ce601a421480070a861b1402c84df04dd006e01b804300d200a4001873b0b6e017433c95370076511427f801b09dd01ce01b804300d210a4001805d0136111400385450a8e036c339848708e209bc43488070fd2553c02cc0030dc61b9c277838905520a5c6b2831300b101a6001873b00ba1a243a6818302fe1d1c2a38543066e01549bc816b09964fb46c08b85210e3572021c03700ba001c00185450a8e010c03484290e7a3bec02a835905d207b4416886108d219b46d24069808612fc003803700ba002401e80030a8a150c0ad85251112221c3e188330afe07b402cc35f17060d6202ac6790d8d010e25f8007091a0ba424c826f006e017400186792a8e0b6402a83590b5a010c27840559e4a18c4a2d4037800600dc1748679000e00242a3854300aa13bc02c84051e8a0c5436286e3202209bc42584a108b101660048007007a15142a184bf094e055c292888719e5015600380090a8a150c2d2803b097e129c0ab83eb1c1100ee00385a5001210144188314806f00240038495294a219442488850a8a150c8088315080a52ac25f401b8dae0342003c0070076399c0048055003600dc7d8401b803615242a28059088e14ac687405980aa150c01d80071cce2d9468e80f118d5015623d801b000e15242a28059036e05bc0a2805480b3001c2a285431d4a34b202ac4471a1d00ee204801b800e002427b805d0036103425f803782ae15242a2854316ba2d9442a8b628037053c004805d08f612fc00d8883107201ca00dc0030a8a150c29385250e2e124400d40078006001caa484f6800f102c0048003000e552401b8e9f17063bec043843101e500de02a80030b6e552401d80370ca619940c7861b07ce3edc2cf85a70b86515427a403780aa000c00395491f6200dc0108237000615142a180792022213c3e18559011a3dc40348f0d010e179c079827b074234d202ac5490a8600145f0844717b1001e00180072a923e6a003c00709ee557427783c7107a2124039401b88860ba2003c01b000e015201bc3ff1f41006eaa480028013000c0488df50012552470f4009801209cc72084990a8e150c177887910ee1edc41981ed1bf6006c1db8e46803708046d380371c01002671d80911bea0c5c00185b70012006c39d872b0e7a1ccc7208029091a38d47a686792a8e130c712819f01f6035c7238e010b4a01640e083ff1c55006e00480030b6e02446fa83170412391c2058e41091a38d433c94452a8e1b1413a8e248013000c2db8009003602446fa80031e9a0c5c2a18209288a1b9c2158d1c803700240488df500063d342608e250a8a150c38b873b1c82148c6d380951105002600185b7012237d42a485450a8e38d400d882d0f3e20e44308469047e11ac2be857b0cda383400483e303a6536467c83cf1c5610fc35386e10e160674712401b800602446fa831703da37eca2d8efb170608dc70c8e07024e384c00d83ff1c1a08747154091862e000c0ac80911c8e033e10486e3014d02461398e41012238940718e1f094e033a048c15904e6390400180910922129c71a8e1f0cf213049c6944282b338ec1398e41093a0246048831681c7102418b40cf8496384204ac79f047102462a485431a3a111c68540598a92151c02c40738806404418a4007907a21241ff90111f41000e142800309ee024412f828102b206e470f80731cce102c7d890111096211c3d2883b000e3ea424794da800f13dc0038f9b00ab15242a383c900aa372a003c0e32a8e1304067858f0b2a161c2ce83d508fa108404a81a10ace13b2001c159012216a441881b902b201cc12f8091062e37d400184a508163902001c3170a86000c7208565000a2fba001c3170a9215142a38543000620b4419879f1072218444383e507c6536c29180070af238d438b83cf019e3892001c5a90a9215140f683bd1bf6000c77d83e51c32212c38e8887047906e60ac8073050a097c04881b908ba076c11985a9048a09fc71d8e4104ee391c33282b71c3a369a13bc5470a861b2c26d8b0f076d091624f8daa846706e422e85450a86387c7338fad1f62126c808884f10961fa444385250a46056c38b8f711df63a7c2d5823309ea3eda119c6650c063c341208dbe83b702441428159081606e618b84f704de16a424f827e82b301cc142828104be024471583151f4239b40ac840b1fc9) (q (ReplayFast.packedGroup 6 0x3341eb907521d63c0c8d240af811e06fa04fc08f001606fa04dc30f012b0284022820f011e002ca1f408f808a0c24a11869709a902262f880d480af175402b80a501e5020e1b183710aed0206040800517ca2f9c9be8a9503e2508c5f08c5f0ade0c945ed4081800a4dd45d68be726fa2a5459381a506ba508c5e4856f118e208c45b831d17be03642f18be080f31bfc3ea898480af16c400340418142010422b83ef08650146093807903fe433405082f328460c3c1818051117e34843518057010218ac62f4081a4d649dc83a8ee324b5015e07e80ff0246015c03fc25d01e501461ab807f00ea107c131837b1cc2014203fcaf515022bbc55d8ad715e61a342f14079814201ac01095490612009a03bc5af061e001a035c0a100d5017e318805e80e32bcc69d828319c5017e05087410c4e528ca1f4049a0d201248c890d908fe017c8f58071247a10248b4923080e30124103805f23d6464486c8077246201c491b84032592072491c407180be47ac024919121b201dc918847f00e211b202fc07f249207fc02484d300fe49242f8805f04a229cc05092250c16074423f8049232201e42d685ab2462492caa4840d0e9e020203cc04900fe49240ff805f0142081c1288a73244a074423f80052322436401882310fce1f943e088ad00f2098430784e10e220ca4047852e80f31ea4065866d0d8a48948c8813724960a9434a871d08c6491c202923880bf11fc04a4049800a436403f924900be48f4024923100f2093c8f582011a6206d203cc05f247a436405f80b48093436402f923d017e01fc92480310402473c02490d904a6093c91291eb080601e4abe405f80fe492486c803100be094c127847f244a47ac10091cf2afa0ffc03cc7b903d648e202fc07f24924364018847f040207fc3d4840b07fe491c91c805f00f22c9c044800f0f72180c3fa87f323d634c40cb407f810601fc91e80c3000a026c2584083a1b201fc91e80bf0c5602ba03fc005081248c486c847f013d017e0ab815b007a3bec912402b810612e4101818900160284041802b0eae4d2c390402b8056080c2ea8201032206240888217033216c42f68677001603442fc402b81c6080c10081910312044410b81990bea17b4359805f02265514362800b0142020c015811f2a7a1384a8780bb076217fa015c1130baa038c0e78203040206440c48111042e1a5c2fa800b021a0284041822d09a213ac07b840908061034318807f192a01641ef952706a611f401540f7807a1a5c36280a1279602ec0be840b0bb5038e2ea80a9801633da041c203033206240c885d500160804088821701c6020c0548135259a047c67b84e1292502a6041823701c6080c10081910312044410b80a1001606642ea85b1015217e42f681310d2e029433c84c70d3655249fb825506f60dcc0b584572a4e0aec2e04083840608040c881890222085c005819901ea020c13540e38222043415186830b0e080400582030baa03dc2fc80f901c608b207cc6970222043415185870332062404e933f014254f408f8427152d03de088810d053e06440c482170016066410f941727ee044408682a30b0e06640c4809d014217e4270811f09d6115ca9385de81c703d408c40db8b1a161400340d7820a22545f740cf83fe191430c937d00de077c9eb878f0c4a0814123403d81c6033c84c913d209202f406d9147040242640029049227a035c8a183ff228201e41d387bb0f5e02f401e80f881c7035c2049142819f035c8a18409019d035e84c904901c644f42019141000a01e41d387bb0f5e03dc88680d7228e02fc018820101f330cc88e40f781c644f40ea8403228211942088413227e4b2410340d781c6035c89e40e381c603dc32c914681ef00148249099017e02d48248237018603dc1279099224e03e467a40f7876a033e067910c81c7038c84c407780ee16b412082b281c7412405f80e3228e0ed421a80c9019e443407d80f7224d03ee0da80f984b203e207bc005049e03dc3138a9a81f3080488e40f780160f32071d049017e036e002809e81af030c32c8005080642648a08079074e1eec3ff82870512095c0bc40cf800a10da054c00b0205026e9be8a94812b001405a40918376044407b408d882a1812040c33702ea19ba03dc52f043e2ed200fc257003e18fa007c0a100de003c39d87330e561cf42db92df00f61d9433a81b102ee3a0c352407b801e1cac399863101ea013a039c11d02c1000e00187d680bb000c455405580062272021c127041d003e31880a1001e4db43138a7a801f18c4313800f036214f4050806f0286519c1b68229008605c46fb8642801f015407a800e80b306c49e0816e801f003c050806f01f209ac0fa8199015208ea02ac1b10a7a003c050806f0c1653b4040816f0e621ce476b820f039a13e410d40438e161f22007c30f0142189c9b6800f287d00ee07f81ee806f059c02b401ba6fa006c5778cdf04fa2f8200dd37d0036147c5f38af504fa339200dc005164d00262d881070b3d001e00585f8800700ec01b800700b2000c00484a1093239f2004c0090036404441c882d051e001a00dc00309a2016401b8007001215142a18fe51cda010c0ab8525110e20cc415400380b200dc00d8009000e000c2a2854300aa3f947368fe102ae129c2928887106638440678fea80ab) (ReplayFast.packedGroup 6 0x2f9c5f288bb007706b45dd83c3073100de00883e8806315d469b402f843e12da014cce108762b5a000c13d0001006e018802f0036003c1848007036200a2017c62b005d00c6017862b005e006c0078014803700bc315802f0c4e0c24018802f0cbe002c124802f0062197c3338037009e1bec179801b036500de01b802f26fa01bc31286b5010100de30c802e80630054017c06b089a0c2405080dc805b1e1c18784e9004a132c00782a70aae19e434e80890db62fec996813080570dac46640298816105c0b74009801600b403086df0db204a4050806f0e4e19dc371802b0b6200241ed8029083200bc9af837a805f4e0419a4029800e08b2004c0a1001600b403086df0db21b8c01585b1041600241278201061a062c13380f28013002c01680610dbe17c436c812900520024015830d07b600bc018864f01e500c622b952724461c82017c00b005a0dcc030402d8016029c318873d005202da015c00b0dca029c09640278dfe4b6c9e686ab0516205402e4021a9160884046401f84ce19c4134400d80be1d0a000c13500020b14006401783e2337a00ac0f527b20202003c00701fa03fc08e8017002a05a200bc0070612028400f802114f6005c010c007061e003c351801f06120284013401f814206c40f88007061e049c1818309003e00842248b870c561024102939b00fa00143778452802f001c08e80fd01fe06c4050806f04ba01cc00b80de8043001c0078050803f03f407f8007006e005612e830901e5001e00380ff002a35d4a3c820e802b007c00380f3002a03ac07f80fd1b2207a4a2d820e802b047c27480b10029007e010801f023e0054079401f83624d3400f4021800e008200fc1f109da34aca40801e80430834a44811301fa03fc050806f00c64b24055803a803f00640244017814201bc08b4015814201bc2b58160800f001c07e80ff0016097400b93f30042007a003c015002e001c07e80ff00da06c40ee80b32a2a03cc011822b0402095200ac02d002e08dc00380ff27e6002c07e81f1036202840b5836f00423bec03f81dd007e04041bf80b3042a085c10394e700560fcca939433002618e479d8075090a0052016c0070362028403780fd01fe07c40058457015600fc00b806d00d208540ee810f0082193c00fcd7501e5005e007801f02d6150400580a10fea184c251942d01b601dc1868016803f003c00380fd036205cc00585af0c26502c0e58603005e1a5c1734007801e050c0a080ff27e6002c0d880a100de007c003870d0612008403e401f814201bc07f8723009a05140b1816503e2053c018801f000a035a00fc1f1001602840c9819102c605140a780ff27e605940378723009a00c4090841f08ae03f4218801f0282164c0a181b100ee16bc054874b07fe04cc37184e903860a4c14f81490c66052c100802c8063439c8388031000a0af40cd8066803f00d41a6926708ae2ed4297864f03d1001e07f801f014201bc39181450286058c0b2819300164fcc0f880a3024e0284a8a822f000e00d41a6947f008a0b0c55c84e920b230d2022c33f18a20a0c55b4007824e54541a2822f000e143c0a8851b0b79001e0939515045e028c08f80a1046a08042da8065000e13a479d80b1065204bca3a402d84da0ca41138aad0a3605ea00fc191028204fa006c2af058e442a000c00d00020ab409a4017976a29ec00892cd068e038412e848a802b4a142e691b480272aec0778ad68023026c0478621011e01140088013002a005c00f8207041e11542ea800b19ee011c12a80ff0e4e00b434b863a80a734f457a827b186100b60f98017002a0044029802d098d011e0f982510c1640bc26b8053066200b60c883fa803f007c1b98045013600b200fc08f008e10b400f8045005b083c0718206803f0114107800b0022081c2ea81fd011e005c03d84d7289a00b4050801e80f70114107800b0022081c2ea81fd00f610d40649527006a4fdc0528095029101ee00a829f008a083c00580ff0022081c2ea81fd04ae023c002804700f608449fb80870142115c04f8c951ed202bc05e90d121da0aac83f40afa0c240fc83b82ab0abe1f7c3f9822521061014718851d2111027e22b809f016a418481f80af20cd02d605a90ed21ee16b47aa40b59f8216b4916920f015f0aac109409fa30a2b4c564828d157501ee022820f0016004410385d503fa0014023807b27ee021c050845722f247dc863905f23f216b405e8f5480f70284022820f0022081c2ea81fd014a002c04a8a7300f50256022820f0bea023c103809501fe196a04dc047085a023a00fc08f008a011c010825108aa083c00f8c0680f7023c022801104aa026c03d821f068e4b3496782068137023c0228255042203fc0a480350646026c0c08375013e2b0455b8e6514f9027e20f840b0579007e1b98011008a083c10385d503fa021c9fb808f04aa17d404d8047002e004c22b801f04d6027c20784070232062a04fc015080a05ac29f802503160dec37484ae803f099400f809f02d614fc1bd814d270a0774270409f808e004c3e5842f096e03fc1bd409b8c62023a04ac22302a9023e04a8127013602840478005008e02bc06280b5153a2f5463780ff164e027c1a79189093e166a057c0af011e03fc0a940b5818a12e434780ff013f02bc022809f0136023c02386270d46)))) (q (q (ReplayFast.packedGroup 6 0x2c66f801315ae32cc6ac801580423392009c00b00623382005c393287e05e43908015003a00ac005821f010e0c2c5648013001a2bd41a89533104a209c40687d300b60094069943315d65354a548aed051600ba005c01d00562bc400a83930e4205e456983390016021c1858ac900261e0c412880d173e0094575400b803a2b4c1c9821100162b24009801f005706bc0d38aef03e22a0200fc3930e420a3419c801d15e200ac3c18af51042003c409831901a5007600a83930e4205e40d58283005a007401c801f042230841c98c9d05ea00ac0278d3c80570a3417a8339063654ca00fc3930e42007401c8283035600540bc808727ee0c2c6898c9d01320bd400f8b67001e34f4a958040803f32741468139008d0076141801507261c84a1f8179043e00dc1858044802b0e4ca1f8179005600740f98015043e00dc1338269066e064ca23401582f20e4c00e81f300560a0c0d5872100e20bec01c83392226208440980151a7a00fc00f811b042234a418f827916ce07c469a403f87261c8403882fb005606ac14180151a7a1a3401c83390dfe0fb428691131042204ca1f8179003a07cc011847705164ce401f934720a22d9c69782110dd605b413440158726005200ec02b050606ac1c9872100e20bec0bc8257193a013401c8339051a202c8898d3d104a2084007801b101a204c0699521173e0c6400e87010422021c901404d80560a0c1c98721287e05e401b8045801a0d4469e402b87261c8403882fb1dde50fc0bc800b008a003457a8351005607e401780d315da0764597402b80360e4c038800b0e4205e4a1f82fb008a003457a802b007a14a45eb8369009a034a006c01b07c20dac38581870326051ca25809d001901161c98071001600ac39082fb008a013e007801b01a600f4026c0f12865002e1c9943f02f201bc0f983030016081a015c01101da0e4ca1f81790e420064027802b05061bec3af8ac903d20384028839300e21abc1418eef287e05e41c18b2f104a20844048055009a18dc569948715cd00ae777839300e20044076943f02f21c8400c804f05062b24015828b01c252fc12e821f1e7e099c06981e7165e54a481d402b95920e4c00c8721287e05e401580519502003c0fc804480573bbc1c98071287e05e40d38b2f104a20240268ad3005e00ac576815f15e901361a781a7009a0652027c39300321c8403880ed287e05e45788c9d0356013c0288037222600e4412828d1016202469e82d1001e0134069404f95e200441c9943f02f2007407094bf16ce09746f6402d80220e4c3908af1287e05e401680e104ba07a43b2804f297e00dc6f6834f01a5013e1828114805b05e401681f305d500b61c98af102f250fc3908051006e00e464e828d005a04e40274051866e0ce40a38cc2805b0c3c1c98721193a0bd4900802d009f001c5b3402d87262bc401b80390e42327417a80ed035601bc0a7837b005a34a45cf8097101e02e40ae404d851a04e41a782f5072605e412b80711dde1abc8898b93104a208416f880d1026042416e83c506310076145828322b23274777839300e205e40378721267e0d3c5978037104a00e4150829f101a04e45cf858f0b2a161c00e80e5007634a41ec8300807f0a2c19e813907260a0ca83881310423f8c01f807105f631b201fcc6d02f20bd46108c9c806f0e4ca1f8283035605e410f8087006e034c01f830b193a0134697814d005e0f84390828b1a7a0bd43bc8397104a2034a548040809b0e4c01b80d3287e0a0c0d58179027601340a3836b0e4234f43bc86fd03ae50ca026c393006e034c09d8283287e05e410f803f06163274a438d130132021c0d5828b0e420bd4023c09700830094694403782f20e4ca1f83691bda07e417880ad006e54ba01fc28318da3bbc1c9807102f250fc10f8087050606ac17d8b2f104a208c40688b70036522c64e803f1a7a1624385836b0eae00ac073800c807f1abc17d868d0efa0c742688d2f005e0a2c04594a91a51000e4068002807752b49fb81e704222c9481d403999660a0c66140218062001400ac631287d00063c3874f0001002e0f081e303e60082002c0310c56189c0028bad179203cc322800b002a020462f8435019e006c10684d103e62eec17a8249089500d662a8c911016338a018d4230062504c3c69419061206ec34b8005006a024c5d6818d17c22a545f38be508ee00ea01ac03128261e343b88431066e506418486971aea0d8c01f803908ee4fdc0418211008a00d40238d3d1a7e3284663843d00820eb201ac0350109011e02281a9008e330c6628c8f087a01041cc40478f9e090c02094e4808b2b245798abb15a6202c57a40398d2e014c2118045008e1f3c0d4851f29ca01e4346880b01da093401c84d101820244564403f9a6a2bbc0d1827b08ee30b2018d4130f1a506418484310d2e549c01f8d7506c600c40298423008a011c3e78d3515de09ec616404795022d9c13d8b34808b330c569827b183500c6a9383091aea1e341b180310ee2095c45d8083034606a40208563112222344068851008a2bd469e8ca11a2e31c4663841d05ee54845cf8700808b06a40228c9d188a323c6ac8ac8808b158c44686af0732318c63683431895010626c8c99197e31944058d22807f5064a9394130f1a0c240dd8697000a024c5d68be1152a) (ReplayFast.packedGroup 4 0x50fc0798721051a000c111805702aa0dec0a44003810e4fdc0128cd719b60264358810b00060b82004c03101e600540fa81f7287e002c037821f290e335c014801f040608042fa84d71e7e034c390943301e2002400885c7075609c2004c03d026213ac00484570065007e00d8013001600c4079943f290e335c31b8029043e021c00a81f5003a3244074806f00b62ce4012872101a60eac66d943307c21ac467287750d224c7c0c28cdd19be14ac2374015861e083401880f3287e17d400594ad19ae00a400e8c910e4200540768011025632cc146800701a6007c66f87cf0c62339200fc00b00622b5c0d283af28664c346724015861e00c4079943f00160054659821f073a099a00ac031003e034c39080f3001652b466b801d19222b5c00980150272069431b80990eea1bfc6ac836719be0b5466d401f80621c84079943f00de002ca568cd70052008c00e802b03e2115c0f281e105f1007601880f3184200c4005801f003a154c00b401f802600c4038877b0016034c00f8cb3070a004c005803101e611dc66b863703e60c0c010802719c9007e018943f003e03ca00ec03100e203cca1f801d0062002c56b8cdf035a03cc0f9943f001e33940158cb30cc21bfc72a94328057087c6aa8f3e803b007400fc21f291d007601880d30e42)) (q (ReplayFast.packedGroup 3 0x1a8c29092f8800f06940de81f10032324465980c7006a0a3409c8ce500760b5c66b84e70132025c66d4003834a03cc060843b19ae0494a43825b1965000618780090002004c018800b15ae005c0078ce50006223c45b8cb30dfe50cc39086610b2d000e00393670a1a0162000c03100160024659801503ce007464880e915ae03cc06981a502720004001828d18a90006018943f049e00c4a1f801d01e600540fb80090022088c1108721043201bc00f874f0002010c075401f80621c840058ad701a606940048cb3002633943ba82d32865004601885f5002a080400580091966034c09c8ad7034a079c00e8c9101d2) (q (ReplayFast.packedGroup 2 0x3cc390800319be012c0d6800709a20e643618ce5111e003c006934f01a632cc1d19432800f002c018800319be000400e8019003616040244003800200c400e80190036002c00180491b42397a001c03100160004079943f003a00643908ad700e207c40698007001a120c67280131922000c00d84d12866) (ReplayFast.packedGroup 0 0xa1000a00c40008071001600746488ad7287e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32113 : (runProg 6 (evenMask 217) (s32113,get4 s32113 0) p32113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h70 h76 h84 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z6643,(R u1 Z3 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z4564 u36 36) u100 100) u106 106),Z7567,(R u84 Z1000 84)⟩,⟨(R u102 Z1955 102),Z5412,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2719 49),(R Z6039 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R Z6851 u68 68),(R u65 Z237 65)⟩,⟨(R u24 Z1198 24),(R (R Z4758 u36 36) u100 100),Z7744,(R u24 Z1198 24)⟩,⟨(R Z2134 u106 106),(R (R Z5569 u90 90) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),Z6159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4020,(R Z7021 u70 70),(R (R Z510 u90 90) u106 106)⟩,⟨Z1427,(R Z4885 u106 106),Z1427,Z1427⟩,⟨Z2328,Z5747,Z2328,Z2328⟩,⟨(R u63 Z3138 63),Z6298,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,Z7217,(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),(R Z5177 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z6508,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z6685,(R u65 Z27 65)⟩,⟨Z1052,Z4634,Z7633,Z1052⟩,⟨Z2009,(R Z5457 u106 106),Z2009,Z2009⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6064 u70 70),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z6895 u70 70),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z4799 u90 90),Z7786,(R Z1283 u90 90)⟩,⟨Z2151,(R (R Z5616 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z3013 u90 90),Z6196,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4134 u90 90),Z7058,(R u76 Z601 76)⟩,⟨Z1478,(R Z5074 u90 90),Z1478,Z1478⟩,⟨Z2367,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2367,Z2367⟩,⟨(R Z3199 u54 54),Z6336,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4398 u90 90),Z7244,(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),Z5324,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,Z5930,Z2541,Z2541⟩,⟨Z3319,Z6539,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z6726 u68 68) u70 70),(R u1 Z44 1)⟩,⟨Z1082,(R Z4668 u106 106),Z7673,Z1082⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5509 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6087 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3863,(R Z6934 u70 70),(R u24 Z369 24)⟩,⟨Z1301,(R Z4822 u90 90),Z7845,Z1301⟩,⟨Z2217,(R (R Z5668 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z6218,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4176,Z7110,(R u79 Z646 79)⟩,⟨Z1505,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1505,Z1505⟩,⟨Z2401,(R Z5817 u106 106),Z2401,Z2401⟩,⟨(R u118 Z3223 118),Z6428,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z793 79),Z4452,Z7283,(R u79 Z793 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5352,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2577 113),(R Z5984 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,Z6570,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R Z6811 u68 68),(R u65 Z129 65)⟩,⟨Z1168,Z4700,Z7707,Z1168⟩,⟨Z2089,(R Z5541 u90 90),Z2089,Z2089⟩,⟨Z2891,Z6127,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3934 u36 36) u100 100),(R Z6985 u70 70),(R u65 Z440 65)⟩,⟨Z1367,Z4856,Z1367,Z1367⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5714 u36 36) u100 100),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3109,Z6256,Z3109,Z3109⟩⟩,⟨⟨Z695,(R (R Z4276 u36 36) u100 100),Z7152,Z695⟩,⟨Z1526,(R (R Z5151 u36 36) u100 100),Z1526,Z1526⟩,⟨Z2478,(R Z5843 u106 106),Z2478,Z2478⟩,⟨(R u127 Z3255 127),Z6472,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u84 Z902 84),Z4496,Z7379,(R u84 Z902 84)⟩,⟨Z1887,(R (R Z5378 u36 36) u100 100),Z1887,Z1887⟩,⟨Z2647,(R Z6012 u68 68),Z2647,Z2647⟩,⟨Z3489,Z6611,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z6652,(R u1 Z9 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R Z4574 u36 36) u100 100),Z7577,(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5416,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6044 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z268,Z3749,(R Z6865 u68 68),Z268⟩,⟨(R u24 (R Z1208 u20 20) 24),Z4767,Z7753,(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2139,(R Z5580 u90 90),Z2139,Z2139⟩,⟨Z2965,Z6170,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z529 15),Z4028,(R Z7033 u70 70),(R u15 Z529 15)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4889,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2345,Z5752,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6308,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,Z7224,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5183,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z5870,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z6516,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z6697,(R u65 Z31 65)⟩,⟨Z1063,Z4644,Z7640,Z1063⟩,⟨Z2022,Z5463,Z2022,Z2022⟩,⟨(R u118 Z2794 118),(R Z6070 u70 70),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,(R Z6904 u70 70),(R u79 Z340 79)⟩,⟨Z1289,(R Z4806 u106 106),Z7802,Z1289⟩,⟨Z2155,(R Z5637 u106 106),Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u106 106),Z6202,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z610 76),Z4142,Z7081,(R u76 Z610 76)⟩,⟨Z1491,(R Z5081 u106 106),Z1491,Z1491⟩,⟨(R Z2373 u38 38),(R (R Z5776 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3203 u54 54),Z6404,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4410 u90 90),Z7252,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5328 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5956 u68 68) u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6547,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z6736 u68 68),(R u65 Z71 65)⟩,⟨(R u24 Z1090 24),Z4674,Z7679,(R u24 Z1090 24)⟩,⟨(R u102 Z2059 102),(R Z5521 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2847 127),(R Z6092 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z3873,(R Z6941 u70 70),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨Z1305,(R (R Z4828 u36 36) u100 100),Z1305,Z1305⟩,⟨Z2237,Z5681,Z2237,Z2237⟩,⟨Z3082,Z6224,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7117,(R u79 Z657 79)⟩,⟨Z1509,(R Z5114 u90 90),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6438,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4464,Z7296,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5363 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),(R Z5990 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z6575,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3706,(R Z6824 u68 68),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1177 u88 88),Z4712,Z7715,(R Z1177 u88 88)⟩,⟨Z2104,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2104,Z2104⟩,⟨Z2902,Z6132,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),Z3988,(R Z6989 u70 70),(R u65 Z452 65)⟩,⟨Z1388,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1388,Z1388⟩,⟨(R u76 Z2278 76),Z5729,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3114,Z6267,Z3114,Z3114⟩⟩,⟨⟨Z710,Z4296,Z7159,Z710⟩,⟨Z1534,(R (R Z5155 u36 36) u100 100),Z1534,Z1534⟩,⟨Z2498,(R Z5847 u106 106),Z2498,Z2498⟩,⟨(R u127 Z3259 127),Z6482,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z934,Z4508,Z7423,Z934⟩,⟨(R Z1896 u38 38),Z5391,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6019 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3496,Z6618,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z6663,(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4584 u36 36) u100 100),Z7592,Z1023⟩,⟨Z1977,(R (R Z5424 u90 90) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z6054 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R Z6873 u68 68),(R Z272 u38 38)⟩,⟨Z1248,Z4787,Z7759,Z1248⟩,⟨Z2143,(R (R Z5598 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2984,Z6182,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4036,Z7043,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z4894,Z1447,Z1447⟩,⟨Z2351,(R (R Z5764 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6314,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4372 u90 90),Z7233,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5189,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z5883,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6522,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6707,(R u1 Z36 1)⟩,⟨Z1072,(R Z4650 u106 106),Z7647,Z1072⟩,⟨Z2028,(R (R Z5472 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6076 u70 70),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z6908 u70 70),(R u79 Z346 79)⟩,⟨Z1293,Z4811,Z7814,Z1293⟩,⟨Z2191,Z5649,Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6207,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z4152 u36 36) u100 100),Z7098,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1496,(R Z5088 u90 90),Z1496,Z1496⟩,⟨(R u102 Z2382 102),(R (R Z5781 u36 36) u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u118 Z3212 118),Z6410,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4422,Z7264,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5335 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z5964 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z6555,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R Z6751 u68 68),(R u1 Z90 1)⟩,⟨(R u118 Z1111 118),Z4682,Z7690,(R u118 Z1111 118)⟩,⟨(R u102 Z2071 102),(R Z5529 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2855,Z6102,Z2855,Z2855⟩⟩,⟨⟨Z406,Z3878,(R Z6964 u70 70),Z406⟩,⟨Z1309,Z4838,Z1309,Z1309⟩,⟨Z2242,Z5698,Z2242,Z2242⟩,⟨Z3091,Z6234,Z3091,Z3091⟩⟩,⟨⟨Z680,(R Z4260 u90 90),Z7123,Z680⟩,⟨Z1513,(R (R Z5128 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6450,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4476 u36 36) u100 100),Z7343,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5369,Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R Z5996 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,Z6590,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3722,(R Z6835 u68 68),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1184 24),Z4722,Z7723,(R u24 Z1184 24)⟩,⟨Z2109,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6142,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,Z3998,(R Z6996 u70 70),Z478⟩,⟨Z1393,(R (R Z4865 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2300,(R Z5737 u106 106),Z2300,Z2300⟩,⟨Z3119,Z6276,Z3119,Z3119⟩⟩,⟨⟨Z720,Z4306,Z7171,Z720⟩,⟨Z1541,Z5167,Z1541,Z1541⟩,⟨Z2504,(R Z5851 u106 106),Z2504,Z2504⟩,⟨Z3264,Z6495,Z3264,Z3264⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4516 u36 36) u100 100),Z7437,(R Z941 u20 20)⟩,⟨(R u102 Z1905 102),(R Z5400 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u84 Z2682 84),(R Z6028 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3505,Z6628,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z6675,(R u65 Z23 65)⟩,⟨Z1044,Z4626,Z7613,Z1044⟩,⟨Z1999,Z5443,Z1999,Z1999⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6059 u70 70),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R Z6889 u70 70),(R u15 Z309 15)⟩,⟨Z1274,Z4795,Z7771,Z1274⟩,⟨Z2147,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2147,Z2147⟩,⟨Z2990,Z6190,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),Z4046,Z7050,(R u79 Z555 79)⟩,⟨Z1468,Z4900,Z1468,Z1468⟩,⟨Z2358,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2358,Z2358⟩,⟨Z3183,Z6322,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z751 79),(R Z4380 u90 90),Z7239,(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),Z5316,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2536 113),Z5911,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),Z6534,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z6716 u68 68) u70 70),(R u1 Z40 1)⟩,⟨(R u24 Z1077 24),(R Z4658 u106 106),Z7662,(R u24 Z1077 24)⟩,⟨Z2039,Z5502,Z2039,Z2039⟩,⟨(R u63 Z2815 63),(R Z6082 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z356 24),Z3848,(R Z6914 u70 70),(R u24 Z356 24)⟩,⟨Z1297,(R Z4815 u90 90),Z7829,Z1297⟩,⟨Z2209,Z5659,Z2209,Z2209⟩,⟨(R u127 Z3051 127),Z6212,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4166,Z7106,(R u15 Z621 15)⟩,⟨Z1501,Z5101,Z1501,Z1501⟩,⟨(R u102 Z2389 102),(R (R Z5785 u36 36) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u118 Z3218 118),Z6420,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4438,Z7274,(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5341,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z5972 u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3372,Z6560,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z6763 u68 68),(R u1 Z104 1)⟩,⟨(R u24 Z1130 24),Z4692,Z7694,(R u24 Z1130 24)⟩,⟨Z2083,(R Z5536 u90 90),Z2083,Z2083⟩,⟨(R u24 Z2878 24),Z6112,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R Z6977 u70 70),(R u1 Z424 1)⟩,⟨Z1355,(R Z4852 u106 106),Z1355,Z1355⟩,⟨Z2254,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2254,Z2254⟩,⟨Z3099,Z6248,Z3099,Z3099⟩⟩,⟨⟨Z690,Z4268,Z7133,Z690⟩,⟨Z1517,Z5145,Z1517,Z1517⟩,⟨Z2469,Z5837,Z2469,Z2469⟩,⟨(R u127 Z3251 127),Z6456,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4488 u106 106),Z7350,(R Z886 u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z5374 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6002 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z6600,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3732,(R Z6842 u68 68),(R u1 Z201 1)⟩,⟨(R u24 Z1191 24),Z4732,Z7736,(R u24 Z1191 24)⟩,⟨Z2128,(R Z5562 u90 90),Z2128,Z2128⟩,⟨(R u113 Z2946 113),Z6151,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,Z4006,(R Z7004 u70 70),Z484⟩,⟨Z1401,Z4877,Z1401,Z1401⟩,⟨Z2318,Z5741,Z2318,Z2318⟩,⟨Z3123,Z6284,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z726 15),Z4320,Z7195,(R u15 Z726 15)⟩,⟨(R Z1548 u90 90),(R Z5173 u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2514 49),Z5855,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z6503,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u84 Z951 84),Z4548,Z7454,(R u84 Z951 84)⟩,⟨Z1923,Z5404,Z1923,Z1923⟩,⟨(R Z2694 u100 100),(R Z6034 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,Z6636,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z6644,(R u1 Z4 1)⟩,⟨(R u84 Z1005 84),(R (R Z4568 u36 36) u100 100),Z7569,(R u84 Z1005 84)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5413,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R Z2724 u54 54),(R Z6040 u70 70),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R Z6856 u68 68),(R u65 Z239 65)⟩,⟨(R u24 Z1202 24),(R Z4761 u106 106),Z7747,(R u24 Z1202 24)⟩,⟨Z2135,(R (R Z5571 u90 90) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6160,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4022 u106 106),(R Z7023 u70 70),Z512⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z4886 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2342,Z5749,Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6302,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4344 u106 106),Z7218,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5178,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z5863,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z6510,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,Z6688,(R u65 Z28 65)⟩,⟨Z1053,Z4636,Z7636,Z1053⟩,⟨Z2015,Z5458,Z2015,Z2015⟩,⟨(R u118 Z2790 118),(R Z6066 u70 70),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z6900 u70 70),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z4800,Z7787,(R Z1285 u90 90)⟩,⟨Z2152,(R Z5632 u106 106),Z2152,Z2152⟩,⟨(R (R Z3014 u90 90) u106 106),Z6198,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4136 u90 90),Z7062,(R u76 Z603 76)⟩,⟨Z1479,Z5076,Z1479,Z1479⟩,⟨(R Z2369 u38 38),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z6338,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R Z4400 u90 90),Z7245,(R u79 Z757 79)⟩,⟨Z1659,Z5325,Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z5942,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6540,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z6727 u68 68) u70 70),(R u1 Z45 1)⟩,⟨Z1084,(R Z4669 u106 106),Z7674,Z1084⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5510 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6088 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3864,(R Z6935 u70 70),(R u24 Z372 24)⟩,⟨Z1302,(R Z4823 u90 90),Z7850,Z1302⟩,⟨Z2218,(R (R Z5669 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3063 127),Z6219,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4178,Z7111,(R u79 Z647 79)⟩,⟨Z1506,(R (R Z5108 u90 90) u106 106),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,Z6432,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z794 79),Z4456,Z7286,(R u79 Z794 79)⟩,⟨Z1765,(R (R Z5353 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2594,(R Z5986 u68 68),Z2594,Z2594⟩,⟨Z3380,Z6571,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R Z6817 u68 68),(R u65 Z130 65)⟩,⟨Z1171,Z4706,Z7711,Z1171⟩,⟨Z2090,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2090,Z2090⟩,⟨(R u118 Z2896 118),Z6128,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R Z6986 u70 70),(R u65 Z441 65)⟩,⟨Z1369,Z4857,Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5715 u36 36) u100 100),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3111,Z6260,Z3111,Z3111⟩⟩,⟨⟨Z703,(R Z4288 u106 106),Z7154,Z703⟩,⟨Z1528,(R (R Z5152 u36 36) u100 100),Z1528,Z1528⟩,⟨Z2479,(R Z5844 u106 106),Z2479,Z2479⟩,⟨(R u127 Z3256 127),Z6474,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u84 Z903 84),Z4500,Z7387,(R u84 Z903 84)⟩,⟨(R Z1892 u38 38),(R (R Z5379 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2668 u36 36),(R Z6015 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,Z6612,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z6655,(R u1 Z12 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R Z4576 u36 36) u100 100),Z7581,(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5419 u90 90),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6050 u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z6868 u68 68),(R Z269 u38 38)⟩,⟨Z1235,Z4784,Z7754,Z1235⟩,⟨Z2140,(R Z5583 u90 90),Z2140,Z2140⟩,⟨Z2977,Z6172,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),Z4030,Z7040,(R u15 Z531 15)⟩,⟨(R u84 Z1438 84),Z4890,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2347,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6310,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4360,Z7226,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5186,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z5871,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z6518,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6699,(R u65 Z32 65)⟩,⟨Z1069,Z4646,Z7642,Z1069⟩,⟨Z2024,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2024,Z2024⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6071 u70 70),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3808,(R Z6905 u70 70),(R u79 Z341 79)⟩,⟨Z1290,Z4807,Z7804,Z1290⟩,⟨Z2156,Z5639,Z2156,Z2156⟩,⟨Z3018,Z6203,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4144,Z7095,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1492,Z5083,Z1492,Z1492⟩,⟨(R u102 Z2376 102),(R (R Z5777 u36 36) u100 100),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u118 Z3208 118),Z6406,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4412 u90 90),Z7254,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5329 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5959 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z6548,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3666,(R Z6738 u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨Z1093,Z4676,Z7681,Z1093⟩,⟨(R u102 Z2060 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2849 127),(R Z6098 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3874,(R Z6943 u70 70),(R (R Z403 u70 70) u88 88)⟩,⟨Z1306,Z4832,Z1306,Z1306⟩,⟨Z2238,(R Z5689 u106 106),Z2238,Z2238⟩,⟨Z3085,Z6230,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),Z4188,Z7118,(R u79 Z658 79)⟩,⟨Z1510,(R (R Z5117 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5823,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z6440,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4468,Z7321,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5366 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5991 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z6580,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3713,(R Z6829 u68 68),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1179 u88 88),Z4716,Z7717,(R Z1179 u88 88)⟩,⟨Z2105,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2105,Z2105⟩,⟨(R Z2910 u88 88),Z6136,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z455,Z3992,(R Z6991 u70 70),Z455⟩,⟨Z1389,(R (R Z4862 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u76 Z2287 76),(R Z5733 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3115,Z6270,Z3115,Z3115⟩⟩,⟨⟨Z716,Z4298,Z7162,Z716⟩,⟨Z1535,(R (R Z5156 u36 36) u100 100),Z1535,Z1535⟩,⟨Z2501,(R Z5848 u106 106),Z2501,Z2501⟩,⟨(R u127 Z3260 127),Z6484,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z935,Z4510,Z7429,Z935⟩,⟨Z1897,(R Z5397 u106 106),Z1897,Z1897⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6020 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3498,Z6619,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z6664,(R u65 Z20 65)⟩,⟨Z1025,(R (R Z4588 u36 36) u100 100),Z7596,Z1025⟩,⟨Z1978,(R Z5428 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z6055 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R Z6880 u68 68),(R Z273 u38 38)⟩,⟨Z1256,Z4788,Z7762,Z1256⟩,⟨Z2144,Z5602,Z2144,Z2144⟩,⟨Z2986,Z6184,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4038,Z7044,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z4895,Z1452,Z1452⟩,⟨Z2352,(R (R Z5765 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6318,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4374 u90 90),Z7234,(R u79 Z748 79)⟩,⟨Z1606,Z5191,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z5886,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z6524,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6708,(R u1 Z37 1)⟩,⟨Z1074,(R Z4652 u106 106),Z7648,Z1074⟩,⟨Z2029,Z5485,Z2029,Z2029⟩,⟨(R u118 Z2801 118),(R Z6078 u70 70),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z349,Z3842,(R Z6910 u70 70),Z349⟩,⟨Z1294,Z4812,Z7819,Z1294⟩,⟨Z2193,(R (R Z5653 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6208,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4160,Z7100,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1497,Z5091,Z1497,Z1497⟩,⟨(R u102 Z2383 102),(R (R Z5782 u36 36) u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u118 Z3214 118),Z6412,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z786 79),Z4424,Z7267,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5336 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5966 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,Z6556,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R Z6753 u68 68),(R u1 Z91 1)⟩,⟨(R u118 Z1120 118),Z4684,Z7691,(R u118 Z1120 118)⟩,⟨(R u102 Z2072 102),(R Z5531 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2859,Z6104,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z6970 u70 70),(R u1 Z414 1)⟩,⟨Z1311,(R (R Z4839 u36 36) u100 100),Z1311,Z1311⟩,⟨Z2243,Z5701,Z2243,Z2243⟩,⟨Z3093,Z6242,Z3093,Z3093⟩⟩,⟨⟨Z686,Z4262,Z7127,Z686⟩,⟨Z1514,Z5137,Z1514,Z1514⟩,⟨Z2454,Z5831,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6452,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4482,Z7345,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5370,Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R Z5998 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z6592,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3726,(R Z6836 u68 68),Z194⟩,⟨(R u24 Z1185 24),Z4724,Z7726,(R u24 Z1185 24)⟩,⟨Z2121,(R (R Z5559 u90 90) u106 106),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6143,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4000,(R Z6997 u70 70),(R Z480 u12 12)⟩,⟨Z1394,(R (R Z4866 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2302,Z5738,Z2302,Z2302⟩,⟨Z3120,Z6278,Z3120,Z3120⟩⟩,⟨⟨(R Z721 u70 70),Z4308,Z7177,(R Z721 u70 70)⟩,⟨Z1542,Z5168,Z1542,Z1542⟩,⟨Z2505,(R Z5852 u106 106),Z2505,Z2505⟩,⟨(R u63 Z3265 63),Z6496,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u84 Z948 84),(R Z4528 u106 106),Z7441,(R u84 Z948 84)⟩,⟨(R u102 Z1906 102),(R Z5401 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2684,(R Z6030 u70 70),Z2684,Z2684⟩,⟨Z3517,Z6631,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z6676,(R u65 Z24 65)⟩,⟨Z1046,Z4628,Z7617,Z1046⟩,⟨Z2001,(R (R Z5444 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u118 Z2783 118),(R Z6060 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R Z6890 u70 70),(R u15 Z315 15)⟩,⟨Z1277,Z4796,Z7781,Z1277⟩,⟨Z2148,(R (R Z5613 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2992,Z6192,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z4048,Z7052,(R u79 Z557 79)⟩,⟨Z1469,Z4901,Z1469,Z1469⟩,⟨Z2360,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2360,Z2360⟩,⟨Z3189,Z6323,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7240,(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),(R (R Z5317 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2537 113),Z5914,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,Z6535,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R Z6719 u68 68) u70 70),(R u1 Z41 1)⟩,⟨(R u24 Z1078 24),(R Z4660 u106 106),Z7666,(R u24 Z1078 24)⟩,⟨Z2040,Z5503,Z2040,Z2040⟩,⟨(R u63 Z2820 63),(R Z6083 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z364,Z3854,(R Z6916 u70 70),Z364⟩,⟨Z1298,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7833,Z1298⟩,⟨Z2210,Z5660,Z2210,Z2210⟩,⟨(R u127 Z3056 127),Z6214,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4168,Z7107,(R u15 Z622 15)⟩,⟨Z1502,(R Z5102 u90 90),Z1502,Z1502⟩,⟨Z2390,(R (R Z5786 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u118 Z3220 118),Z6422,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4440,Z7277,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5342 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5978 u68 68),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3373,Z6566,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z6768 u68 68),(R u65 Z126 65)⟩,⟨(R u24 Z1133 24),Z4694,Z7696,(R u24 Z1133 24)⟩,⟨Z2084,(R Z5537 u90 90),Z2084,Z2084⟩,⟨(R Z2880 u54 54),Z6120,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,(R Z6982 u70 70),(R u1 Z426 1)⟩,⟨Z1356,Z4853,Z1356,Z1356⟩,⟨(R Z2263 u36 36),(R (R Z5711 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3100,Z6250,Z3100,Z3100⟩⟩,⟨⟨Z691,Z4270,Z7136,Z691⟩,⟨Z1518,Z5147,Z1518,Z1518⟩,⟨Z2475,(R Z5838 u106 106),Z2475,Z2475⟩,⟨(R u127 Z3252 127),Z6460,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z887 u20 20),Z4490,Z7352,(R Z887 u20 20)⟩,⟨(R Z1815 u100 100),(R (R (R Z5375 u36 36) u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6003 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z6603,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3733,(R Z6843 u68 68),(R u1 Z213 1)⟩,⟨(R u24 Z1192 24),Z4752,Z7737,(R u24 Z1192 24)⟩,⟨(R Z2130 u106 106),(R (R Z5566 u90 90) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),Z6152,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4010 u36 36) u100 100),(R Z7016 u70 70),(R Z485 u12 12)⟩,⟨Z1407,Z4880,Z1407,Z1407⟩,⟨Z2319,Z5743,Z2319,Z2319⟩,⟨Z3124,Z6290,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4324,Z7201,(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5174 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z5856,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6504,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u84 Z952 84),Z4550,Z7456,(R u84 Z952 84)⟩,⟨(R u102 Z1951 102),Z5405,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2700,(R Z6035 u70 70),Z2700,Z2700⟩,⟨Z3525,Z6639,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3557,Z6649,(R u1 Z6 1)⟩,⟨(R u84 Z1011 84),(R (R Z4570 u36 36) u100 100),Z7571,(R u84 Z1011 84)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5414,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6042 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z244 u70 70),Z3745,(R Z6858 u68 68),(R Z244 u70 70)⟩,⟨(R u24 (R Z1203 u20 20) 24),Z4764,Z7748,(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2137,(R Z5573 u90 90),Z2137,Z2137⟩,⟨(R u113 Z2958 113),Z6166,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4024 u106 106),(R Z7026 u70 70),(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),(R Z4887 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2343,Z5750,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6304,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,Z7220,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5179,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z5864,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z6512,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,Z6691,(R u65 Z29 65)⟩,⟨Z1057,Z4638,Z7638,Z1057⟩,⟨Z2016,Z5460,Z2016,Z2016⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6067 u70 70),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z6901 u70 70),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z4802,Z7790,(R Z1286 u90 90)⟩,⟨Z2153,(R Z5633 u106 106),Z2153,Z2153⟩,⟨(R (R Z3015 u90 90) u106 106),Z6199,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z604 76),Z4138,Z7067,(R u76 Z604 76)⟩,⟨Z1481,Z5077,Z1481,Z1481⟩,⟨(R Z2370 u38 38),(R (R Z5774 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3201 u54 54),Z6340,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4404 u90 90),Z7247,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z5954 u68 68) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z6543,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R Z6731 u68 68),(R u65 Z69 65)⟩,⟨(R u24 Z1087 24),(R Z4670 u106 106),Z7677,(R u24 Z1087 24)⟩,⟨(R Z2055 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6090 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z3866,(R Z6936 u70 70),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1303,(R Z4825 u90 90),Z1303,Z1303⟩,⟨Z2229,(R (R Z5670 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3071,Z6220,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4180,Z7113,(R u79 Z648 79)⟩,⟨Z1507,(R Z5111 u90 90),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6434,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4458,Z7289,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R Z5356 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2595 49),(R Z5987 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3415,Z6572,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3701,(R Z6818 u68 68),(R Z139 u68 68)⟩,⟨Z1174,Z4708,Z7713,Z1174⟩,⟨Z2095,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2095,Z2095⟩,⟨(R u118 Z2897 118),Z6130,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R Z6987 u70 70),(R u65 Z446 65)⟩,⟨Z1370,Z4858,Z1370,Z1370⟩,⟨Z2274,(R (R Z5716 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3112,Z6262,Z3112,Z3112⟩⟩,⟨⟨Z704,Z4290,Z7157,Z704⟩,⟨Z1529,(R (R Z5153 u36 36) u100 100),Z1529,Z1529⟩,⟨Z2491,(R Z5845 u106 106),Z2491,Z2491⟩,⟨(R u127 Z3257 127),Z6476,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4502,Z7412,(R Z915 u90 90)⟩,⟨(R Z1893 u38 38),(R (R Z5380 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6016 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3493,Z6615,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6656,(R u1 Z15 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R Z4578 u36 36) u100 100),Z7587,(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5420 u90 90),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2738 113),(R Z6051 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z6869 u68 68),(R Z270 u38 38)⟩,⟨Z1236,(R Z4785 u90 90),Z7755,Z1236⟩,⟨Z2141,(R Z5585 u90 90),Z2141,Z2141⟩,⟨Z2978,Z6174,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,Z7041,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z4891,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,(R (R Z5762 u36 36) u100 100),Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6311,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4364,Z7227,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5187,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z5872,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z6519,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6700,(R u65 Z34 65)⟩,⟨Z1070,Z4648,Z7645,Z1070⟩,⟨Z2025,(R (R Z5469 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6074 u70 70),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R Z6906 u70 70),(R u79 Z343 79)⟩,⟨Z1291,Z4809,Z7807,Z1291⟩,⟨Z2157,Z5643,Z2157,Z2157⟩,⟨(R u63 Z3024 63),Z6204,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4146,Z7096,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1494,Z5085,Z1494,Z1494⟩,⟨Z2377,(R (R Z5779 u36 36) u100 100),Z2377,Z2377⟩,⟨Z3209,Z6407,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z767 15),(R Z4418 u90 90),Z7256,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5960 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z6551,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z6742 u68 68),Z88⟩,⟨Z1107,Z4678,Z7684,Z1107⟩,⟨Z2066,(R (R Z5525 u90 90) u106 106),Z2066,Z2066⟩,⟨(R u127 Z2850 127),(R Z6099 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3875,(R Z6945 u70 70),(R (R Z404 u68 68) u88 88)⟩,⟨Z1307,Z4835,Z1307,Z1307⟩,⟨Z2240,(R Z5692 u106 106),Z2240,Z2240⟩,⟨Z3086,Z6231,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),Z4256,Z7121,(R u79 Z660 79)⟩,⟨Z1511,(R Z5120 u106 106),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5824,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6446,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4470,Z7331,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),Z5367,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),(R Z5992 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3718,(R Z6832 u68 68),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1180 u88 88),Z4718,Z7719,(R Z1180 u88 88)⟩,⟨Z2107,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨Z2912,Z6139,Z2912,Z2912⟩⟩,⟨⟨Z459,(R Z3994 u90 90),(R Z6994 u70 70),Z459⟩,⟨Z1390,(R (R Z4863 u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5734 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3117,Z6272,Z3117,Z3117⟩⟩,⟨⟨(R Z718 u70 70),Z4302,Z7166,(R Z718 u70 70)⟩,⟨Z1536,(R Z5165 u106 106),Z1536,Z1536⟩,⟨Z2502,(R Z5849 u106 106),Z2502,Z2502⟩,⟨(R u127 Z3261 127),Z6492,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4512,Z7434,(R Z939 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5398 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2678,(R Z6026 u68 68),Z2678,Z2678⟩,⟨Z3500,Z6620,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z6669,(R u65 Z21 65)⟩,⟨Z1037,(R Z4622 u106 106),Z7604,Z1037⟩,⟨Z1980,Z5432,Z1980,Z1980⟩,⟨(R u113 Z2745 113),(R Z6056 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3762,(R Z6884 u70 70),Z300⟩,⟨Z1259,(R (R Z4789 u36 36) u100 100),Z7765,Z1259⟩,⟨Z2145,Z5605,Z2145,Z2145⟩,⟨Z2987,Z6186,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z550 79),Z4040,Z7046,(R u79 Z550 79)⟩,⟨Z1464,Z4897,Z1464,Z1464⟩,⟨Z2354,(R (R Z5766 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u127 Z3166 127),Z6319,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4376 u90 90),Z7237,(R u79 Z749 79)⟩,⟨(R u24 Z1617 24),(R Z5313 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2534 113),Z5890,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6531,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z6713 u68 68) u70 70),(R u1 Z38 1)⟩,⟨Z1075,(R Z4653 u106 106),Z7651,Z1075⟩,⟨Z2030,(R Z5491 u106 106),Z2030,Z2030⟩,⟨Z2806,(R Z6079 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3843,(R Z6912 u70 70),Z353⟩,⟨Z1295,(R Z4813 u90 90),Z7822,Z1295⟩,⟨Z2203,(R Z5656 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6210,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4162 u106 106),Z7101,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1499,(R (R Z5092 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2384,(R (R Z5783 u36 36) u100 100),Z2384,Z2384⟩,⟨Z3215,Z6414,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4430 u36 36) u100 100),Z7272,(R u79 Z787 79)⟩,⟨Z1712,(R Z5337 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2571 113),(R Z5968 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3357,Z6558,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z6757 u68 68),(R u1 Z92 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z4688,Z7692,(R (R Z1123 u70 70) u88 88)⟩,⟨Z2076,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2076,Z2076⟩,⟨Z2865,Z6106,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z6971 u70 70),(R u1 Z415 1)⟩,⟨Z1341,Z4843,Z1341,Z1341⟩,⟨Z2245,Z5704,Z2245,Z2245⟩,⟨Z3094,Z6244,Z3094,Z3094⟩⟩,⟨⟨Z688,Z4264,Z7131,Z688⟩,⟨Z1515,(R (R Z5138 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2465,Z5833,Z2465,Z2465⟩,⟨(R u127 Z3249 127),Z6454,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z864,Z4484,Z7346,Z864⟩,⟨(R Z1812 u100 100),Z5371,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),(R Z5999 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z6597,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3727,(R Z6838 u68 68),(R u1 Z199 1)⟩,⟨(R u24 Z1186 24),Z4726,Z7729,(R u24 Z1186 24)⟩,⟨Z2122,(R Z5560 u90 90),Z2122,Z2122⟩,⟨(R u113 Z2940 113),Z6144,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4002,(R Z7000 u70 70),(R Z481 u12 12)⟩,⟨Z1395,(R (R Z4867 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2303,Z5739,Z2303,Z2303⟩,⟨Z3121,Z6280,Z3121,Z3121⟩⟩,⟨⟨(R Z722 u70 70),Z4310,Z7190,(R Z722 u70 70)⟩,⟨Z1546,Z5169,Z1546,Z1546⟩,⟨(R u49 Z2509 49),Z5853,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6498,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u84 Z949 84),Z4538,Z7443,(R u84 Z949 84)⟩,⟨(R u102 Z1907 102),(R Z5402 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u84 Z2688 84),(R Z6031 u70 70),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3519,Z6632,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,Z6679,(R u65 Z25 65)⟩,⟨Z1048,Z4630,Z7629,Z1048⟩,⟨Z2002,Z5451,Z2002,Z2002⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6062 u70 70),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R Z6891 u70 70),(R u15 Z318 15)⟩,⟨Z1280,Z4797,Z7782,Z1280⟩,⟨Z2149,(R (R Z5614 u36 36) u100 100),Z2149,Z2149⟩,⟨Z3002,Z6194,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z594 76),Z4126,Z7056,(R u76 Z594 76)⟩,⟨Z1470,Z4902,Z1470,Z1470⟩,⟨Z2361,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2361,Z2361⟩,⟨Z3196,Z6328,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z753 79),(R Z4392 u90 90),Z7241,(R u79 Z753 79)⟩,⟨Z1655,(R Z5320 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2538 113),Z5918,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6536,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R Z6720 u68 68) u70 70),(R u1 Z42 1)⟩,⟨(R u24 Z1079 24),(R Z4662 u106 106),Z7668,(R u24 Z1079 24)⟩,⟨Z2050,Z5506,Z2050,Z2050⟩,⟨(R u63 Z2826 63),(R Z6084 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3860,(R Z6917 u70 70),(R u24 Z365 24)⟩,⟨Z1299,(R (R Z4819 u90 90) u106 106),Z7836,Z1299⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u127 Z3057 127),Z6215,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4170,Z7108,(R u15 Z634 15)⟩,⟨Z1503,(R Z5103 u90 90),Z1503,Z1503⟩,⟨(R u102 Z2394 102),(R (R Z5787 u36 36) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u118 Z3221 118),Z6423,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4444 u106 106),Z7278,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1736 u36 36),(R Z5345 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2575 113),(R Z5980 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z6567,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R Z6782 u68 68),(R u65 Z127 65)⟩,⟨(R u24 Z1135 24),Z4696,Z7700,(R u24 Z1135 24)⟩,⟨Z2086,(R Z5538 u90 90),Z2086,Z2086⟩,⟨(R u118 Z2886 118),Z6124,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R Z6983 u70 70),(R u65 Z434 65)⟩,⟨Z1363,Z4854,Z1363,Z1363⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5712 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3105,Z6252,Z3105,Z3105⟩⟩,⟨⟨Z692,Z4272,Z7144,Z692⟩,⟨Z1519,(R (R Z5149 u36 36) u100 100),Z1519,Z1519⟩,⟨Z2476,(R Z5839 u106 106),Z2476,Z2476⟩,⟨(R u127 Z3253 127),Z6464,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4492,Z7356,(R Z888 u20 20)⟩,⟨Z1817,(R (R Z5376 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z6008 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,Z6607,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,(R Z6844 u68 68),(R u65 Z232 65)⟩,⟨(R u24 Z1196 24),(R Z4754 u90 90),Z7740,(R u24 Z1196 24)⟩,⟨(R Z2131 u106 106),(R (R Z5567 u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6155,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4012 u36 36) u100 100),(R Z7017 u70 70),(R u76 Z486 76)⟩,⟨(R u84 Z1425 84),(R Z4883 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2326,Z5744,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6291,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4330 u36 36) u100 100),Z7215,(R u15 Z728 15)⟩,⟨Z1550,(R Z5175 u106 106),Z1550,Z1550⟩,⟨(R u49 Z2518 49),Z5857,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6506,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z969,(R (R Z4560 u36 36) u100 100),Z7473,Z969⟩,⟨(R u102 Z1952 102),Z5408,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2712 49),(R Z6036 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3545,Z6640,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,Z6651,(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R Z4572 u36 36) u100 100),Z7573,(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u102 Z1961 102),Z5415,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6043 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z261,Z3746,(R Z6864 u68 68),Z261⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4765,Z7749,(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2138,(R Z5577 u90 90),Z2138,Z2138⟩,⟨Z2961,Z6168,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),Z4026,(R Z7027 u70 70),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),(R Z4888 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,Z5751,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6306,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4352,Z7221,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5180,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z5865,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z6514,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z6692,(R u65 Z30 65)⟩,⟨Z1058,Z4640,Z7639,Z1058⟩,⟨Z2019,Z5461,Z2019,Z2019⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6068 u70 70),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R Z6902 u70 70),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z4803 u36 36) u100 100),Z7793,Z1287⟩,⟨Z2154,(R Z5634 u106 106),Z2154,Z2154⟩,⟨(R (R Z3016 u90 90) u106 106),Z6200,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z607 76),Z4140,Z7070,(R u76 Z607 76)⟩,⟨Z1482,(R (R Z5078 u36 36) u100 100),Z1482,Z1482⟩,⟨(R Z2372 u38 38),(R (R Z5775 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3202 u54 54),Z6348,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4408 u90 90),Z7251,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5327 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z5955 u68 68) u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z6544,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z6735 u68 68),(R u65 Z70 65)⟩,⟨(R u24 Z1088 24),(R Z4672 u106 106),Z7678,(R u24 Z1088 24)⟩,⟨(R u102 Z2058 102),(R (R Z5514 u90 90) u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2846 127),(R Z6091 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z3868,(R Z6939 u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1304,Z4827,Z1304,Z1304⟩,⟨Z2236,(R (R Z5671 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3073,Z6222,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),Z4184,Z7115,(R u79 Z656 79)⟩,⟨Z1508,(R Z5112 u90 90),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5821 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6436,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4460,Z7291,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),Z5362,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),(R Z5988 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,Z6574,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3703,(R Z6822 u68 68),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1176 u88 88),Z4710,Z7714,(R Z1176 u88 88)⟩,⟨Z2096,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2096,Z2096⟩,⟨(R u118 Z2899 118),Z6131,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3986,(R Z6988 u70 70),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z4860 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u76 Z2275 76),Z5726,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3113,Z6264,Z3113,Z3113⟩⟩,⟨⟨Z709,Z4292,Z7158,Z709⟩,⟨Z1530,(R (R Z5154 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2497,(R Z5846 u106 106),Z2497,Z2497⟩,⟨(R u127 Z3258 127),Z6480,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,Z4504,Z7422,Z917⟩,⟨(R Z1894 u38 38),(R (R Z5381 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6018 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3495,Z6616,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z6660,(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u88 88),(R (R Z4580 u36 36) u100 100),Z7590,(R (R u84 (R Z1022 u68 68) 84) u88 88)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2739 113),(R Z6052 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3759,(R Z6870 u68 68),(R Z271 u38 38)⟩,⟨Z1238,Z4786,Z7758,Z1238⟩,⟨Z2142,(R (R Z5588 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2981,Z6176,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4034,Z7042,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4892,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2349,(R (R Z5763 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z6312,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4368,Z7231,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5188,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z5882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6520,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6706,Z35⟩,⟨Z1071,(R Z4649 u106 106),Z7646,Z1071⟩,⟨Z2027,(R (R Z5470 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6075 u70 70),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R Z6907 u70 70),(R u79 Z344 79)⟩,⟨Z1292,Z4810,Z7811,Z1292⟩,⟨Z2189,Z5646,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6206,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4150 u36 36) u100 100),Z7097,(R u76 Z614 76)⟩,⟨Z1495,Z5087,Z1495,Z1495⟩,⟨Z2378,(R (R Z5780 u36 36) u100 100),Z2378,Z2378⟩,⟨(R u118 Z3211 118),Z6408,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4420 u90 90),Z7260,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5333 u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5962 u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3352,Z6552,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z6747 u68 68),(R u1 Z89 1)⟩,⟨(R u118 Z1109 118),Z4680,Z7688,(R u118 Z1109 118)⟩,⟨(R u102 Z2070 102),(R Z5528 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2852 127),(R Z6100 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z3876,(R Z6960 u70 70),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1308,Z4836,Z1308,Z1308⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨Z3087,Z6232,Z3087,Z3087⟩⟩,⟨⟨Z671,(R Z4258 u90 90),Z7122,Z671⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5826,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3240 63),Z6448,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4474 u36 36) u100 100),Z7338,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z5368,Z1791,Z1791⟩,⟨(R u113 Z2621 113),(R Z5994 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z6588,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3719,(R Z6834 u68 68),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1181,Z4720,Z7722,Z1181⟩,⟨Z2108,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6140,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z469,(R Z3996 u90 90),(R Z6995 u70 70),Z469⟩,⟨Z1392,(R (R Z4864 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2295,(R Z5735 u106 106),Z2295,Z2295⟩,⟨Z3118,Z6274,Z3118,Z3118⟩⟩,⟨⟨(R Z719 u70 70),Z4304,Z7169,(R Z719 u70 70)⟩,⟨Z1540,Z5166,Z1540,Z1540⟩,⟨Z2503,(R Z5850 u106 106),Z2503,Z2503⟩,⟨(R u127 Z3263 127),Z6494,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4514 u36 36) u100 100),Z7435,(R Z940 u20 20)⟩,⟨(R u102 Z1901 102),(R Z5399 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u84 Z2680 84),(R Z6027 u68 68),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3501,Z6627,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z6672,(R u65 Z22 65)⟩,⟨Z1039,(R Z4624 u106 106),Z7611,Z1039⟩,⟨Z1989,Z5440,Z1989,Z1989⟩,⟨(R u118 Z2781 118),(R Z6058 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R Z6886 u70 70),(R u15 Z308 15)⟩,⟨Z1260,(R Z4792 u106 106),Z7767,Z1260⟩,⟨Z2146,(R (R Z5609 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2989,Z6188,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),Z4044,Z7047,(R u79 Z551 79)⟩,⟨Z1465,Z4898,Z1465,Z1465⟩,⟨Z2355,(R (R Z5767 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3177,Z6320,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R Z4378 u90 90),Z7238,(R u79 Z750 79)⟩,⟨Z1629,Z5314,Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z5902,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z6532,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z6714 u68 68) u70 70),(R u1 Z39 1)⟩,⟨Z1076,(R Z4656 u106 106),Z7655,Z1076⟩,⟨Z2038,Z5499,Z2038,Z2038⟩,⟨(R u63 Z2814 63),(R Z6080 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3847,(R Z6913 u70 70),Z354⟩,⟨Z1296,(R Z4814 u90 90),Z7826,Z1296⟩,⟨Z2204,Z5657,Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6211,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R Z4164 u106 106),Z7104,Z618⟩,⟨Z1500,(R Z5095 u106 106),Z1500,Z1500⟩,⟨(R u102 Z2388 102),(R (R Z5784 u36 36) u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u118 Z3217 118),Z6416,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4432 u36 36) u100 100),Z7273,(R u79 Z788 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5339 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5970 u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3359,Z6559,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z6759 u68 68),(R u1 Z103 1)⟩,⟨Z1129,Z4690,Z7693,Z1129⟩,⟨(R Z2081 u100 100),(R (R Z5535 u90 90) u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2866 24),Z6108,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R Z6975 u70 70),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z4849 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2248,(R (R Z5709 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3096,Z6246,Z3096,Z3096⟩⟩,⟨⟨Z689,Z4266,Z7132,Z689⟩,⟨Z1516,(R Z5141 u106 106),Z1516,Z1516⟩,⟨Z2467,Z5836,Z2467,Z2467⟩,⟨(R u127 Z3250 127),Z6455,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4486 u106 106),Z7349,(R Z885 u20 20)⟩,⟨(R Z1813 u100 100),Z5372,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6000 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z6598,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3729,(R Z6841 u68 68),(R u1 Z200 1)⟩,⟨(R u24 Z1190 24),Z4728,Z7731,(R u24 Z1190 24)⟩,⟨Z2125,(R Z5561 u90 90),Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z6148,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4004,(R Z7002 u70 70),(R Z483 u12 12)⟩,⟨Z1398,(R Z4876 u106 106),Z1398,Z1398⟩,⟨Z2312,Z5740,Z2312,Z2312⟩,⟨Z3122,Z6282,Z3122,Z3122⟩⟩,⟨⟨(R Z723 u70 70),Z4312,Z7191,(R Z723 u70 70)⟩,⟨(R Z1547 u90 90),(R Z5172 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2510 49),Z5854,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z6500,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u84 Z950 84),Z4542,Z7446,(R u84 Z950 84)⟩,⟨Z1911,Z5403,Z1911,Z1911⟩,⟨(R u84 Z2691 84),(R Z6032 u70 70),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3521,Z6635,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z6680,(R u65 Z26 65)⟩,⟨Z1051,Z4632,Z7631,Z1051⟩,⟨Z2003,(R (R Z5454 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u118 Z2788 118),(R Z6063 u70 70),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z6894 u70 70),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z4798,Z7783,(R Z1282 u90 90)⟩,⟨Z2150,(R (R Z5615 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z3012 u106 106),Z6195,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z595 76),Z4128,Z7057,(R u76 Z595 76)⟩,⟨Z1471,Z4903,Z1471,Z1471⟩,⟨Z2364,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2364,Z2364⟩,⟨(R Z3198 u54 54),Z6335,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4396 u90 90) u106 106),Z7243,(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z5323,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),Z5922,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6538,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R Z6724 u68 68) u70 70),(R u1 Z43 1)⟩,⟨Z1081,(R Z4664 u106 106),Z7672,Z1081⟩,⟨(R (R Z2051 u36 36) u38 38),Z5507,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6086 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3861,(R Z6921 u70 70),Z366⟩,⟨Z1300,(R Z4820 u90 90),Z7839,Z1300⟩,⟨Z2214,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6216,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,Z7109,(R u79 Z645 79)⟩,⟨Z1504,(R Z5104 u90 90),Z1504,Z1504⟩,⟨(R Z2397 u106 106),(R (R Z5788 u36 36) u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3222,Z6426,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z792 79),Z4448,Z7282,(R u79 Z792 79)⟩,⟨(R Z1737 u38 38),Z5348,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2576 113),(R Z5982 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3376,Z6568,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z6786 u68 68),(R u65 Z128 65)⟩,⟨Z1167,Z4698,Z7704,Z1167⟩,⟨Z2087,(R Z5539 u90 90),Z2087,Z2087⟩,⟨(R u118 Z2888 118),Z6126,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R Z6984 u70 70),(R u65 Z437 65)⟩,⟨Z1364,Z4855,Z1364,Z1364⟩,⟨(R Z2265 u12 12),(R (R Z5713 u36 36) u100 100),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3108,Z6254,Z3108,Z3108⟩⟩,⟨⟨Z694,(R (R Z4274 u36 36) u100 100),Z7151,Z694⟩,⟨Z1520,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1520,Z1520⟩,⟨Z2477,(R Z5842 u106 106),Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6467,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z889,Z4494,Z7361,Z889⟩,⟨Z1885,(R (R Z5377 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2636 113),(R Z6011 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z6608,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3739,(R Z6847 u68 68),(R u65 Z233 65)⟩,⟨(R u24 Z1197 24),Z4757,Z7743,(R u24 Z1197 24)⟩,⟨(R Z2133 u106 106),(R (R Z5568 u90 90) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z6156,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4018,(R Z7018 u70 70),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R Z4884 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2327,Z5746,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6292,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4332 u36 36) u100 100),Z7216,(R u15 Z730 15)⟩,⟨(R Z1551 u90 90),(R Z5176 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2520 49),Z5858,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3271 63),Z6507,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u84 Z998 84),(R (R (R Z4562 u36 36) u100 100) u106 106),Z7485,(R u84 Z998 84)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5411,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u49 Z2717 49),(R Z6038 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3546,Z6642,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32113 ok32113)
