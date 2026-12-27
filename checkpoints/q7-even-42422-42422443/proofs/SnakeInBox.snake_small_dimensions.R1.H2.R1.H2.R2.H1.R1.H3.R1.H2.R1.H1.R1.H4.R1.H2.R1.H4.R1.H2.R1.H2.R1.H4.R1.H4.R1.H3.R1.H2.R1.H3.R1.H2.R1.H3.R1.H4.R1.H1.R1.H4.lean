import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s19905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864774695634141208) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 91265841201190) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12617996332616565440534) (lf 7231871364596804927524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3457327)) (node (node (lf 9195012228) (lf 837755297698627612) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864341) (lf 666607517815701512) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852630117) (lf 9002812842170206535722) (lf 7852630117) (lf 7852630117)) (lf 3244381)) (node (node (lf 1220629) (lf 1135043453861691432) (lf 1220629) (lf 1220629)) (node (lf 864792845495992472) (lf 9002956938666584981512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 139104933028021) (lf 9002956971651933814852) (lf 139104933028021) (lf 139104933028021)) (lf 963877532842246168)) (node (node (lf 51129237069837) (lf 1116998268757901376) (lf 51129237069837) (lf 51129237069837)) (node (lf 125357547602052) (lf 9002956940865608237068) (lf 125357547602052) (lf 125357547602052)) (lf 909407) (lf 117660831105102))) (node (node (node (lf 1597579) (lf 6715425574329711493144) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 909834883244310596) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 7231952429390097743908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473723)) (node (node (lf 13624369291) (lf 117653515894824) (lf 13624369291) (lf 13624369291)) (node (lf 9002839869819446395028) (lf 6272640657369000624136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15503777959) (lf 882803389674061874) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 810733705035423890) (lf 105558217064492) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 102816351084699) (lf 666609717644263436) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577880247) (lf 1098987168515031110) (lf 16577880247) (lf 16577880247)) (lf 107214597963816)) (node (node (lf 221199) (lf 1135043453861691470) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 6789149498030877360148) (lf 1663051) (lf 1663051)) (lf 3350935) (lf 83568521052176))) (node (node (node (lf 10000343173) (lf 83568521478168) (lf 10000343173) (lf 10000343173)) (node (lf 1351139264859291684) (lf 1098989367538212938) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 68725718556749) (lf 891802893421166628) (lf 68725718556749) (lf 68725718556749)) (lf 3211591)) (node (node (lf 10470137994) (lf 1116991671687872552) (lf 10470137994) (lf 10470137994)) (node (lf 9076653869361651925142) (lf 7305712368694143107080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68726792233005) (lf 7305793459875714990136) (lf 68726792233005) (lf 68726792233005)) (lf 3391869)) (node (node (lf 13745439023113) (lf 95663149400110) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135012671697354908) (lf 6789167508031340363788) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16712114361) (lf 134148204101724) (lf 16712114361) (lf 16712114361)) (lf 107214061289518)) (node (node (lf 2214797329) (lf 738667311078342668) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 7453313349478921994260) (lf 59928551710733) (lf 59928551710733)) (lf 3408153) (lf 5637472272))) (node (node (node (lf 10134560903) (lf 1116978477548240924) (lf 10134560903) (lf 10134560903)) (node (lf 102816619602099) (lf 7231754255613330292744) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876163) (lf 7231952430489609371686) (lf 1876163) (lf 1876163)) (lf 3490127)) (node (node (lf 1224996691971784712) (lf 1135012667535654952) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 882780299929878536) (lf 66524816023605) (lf 66524816023605)) (node (lf 16846315731) (lf 9002956965054864048184) (lf 16846315731) (lf 16846315731)) (lf 10939367440)) (node (node (lf 12416393353) (lf 1135006070466052148) (lf 12416393353) (lf 12416393353)) (node (lf 1581241) (lf 7748515293456293724172) (lf 1581241) (lf 1581241)) (lf 2072701) (lf 107214866579514)) (node (node (lf 88255274414894044026257412) (lf 945837291984273428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 133605361344659) (lf 891794097328144404) (lf 133605361344659) (lf 133605361344659)) (lf 3260709) (lf 102259682131984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134990677302902808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 93464864456746) (lf 31338833174565) (lf 31338833174565)) (node (lf 16577650899) (lf 747687705345048612) (lf 16577650899) (lf 16577650899)) (lf 3309875)) (node (node (lf 1006739467) (lf 963856087936237596) (lf 1006739467) (lf 1006739467)) (node (lf 12148170917) (lf 6125057697579801018376) (lf 12148170917) (lf 12148170917)) (node (lf 7852564517) (lf 7305793452179133595690) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 46732801187861) (lf 1135002771930857516) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120764056) (lf 74774039298056) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1135043461982863540) (lf 107759388131396) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878300893853155356)) (node (node (lf 10478164982626875818004) (lf 136347495546956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 76973062553612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16779231422) (lf 119859854393428))) (node (node (node (lf 1089541) (lf 7084369463003828371480) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 107759119622212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 138003407790235) (lf 828752498369429540) (lf 138003407790235) (lf 138003407790235)) (lf 3408193)) (node (node (lf 24740957921293) (lf 819750793317302312) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 747672311108517896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13282196222757368004648) (lf 7748524321546269409330) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309941)) (node (node (lf 1237015) (lf 5637767212) (lf 1237015) (lf 1237015)) (node (lf 12953542837) (lf 6272631652368769122316) (lf 12953542837) (lf 12953542837)) (node (lf 2039929) (lf 111057922916426) (lf 2039929) (lf 2039929)) (lf 13086867496)) (node (node (lf 516111) (lf 738665112055087112) (lf 516111) (lf 516111)) (node (lf 99740291179273090748661770) (lf 9002758786880050085908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326221) (lf 819740897712504848))) (node (node (node (lf 11074117765) (lf 1116976278525345816) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 6980100188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492372788973043788) (lf 909817291930681380) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3424585)) (node (node (lf 3154255887) (lf 100060793061416) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558581) (lf 9002812823478508863496) (lf 35737953558581) (lf 35737953558581)) (node (lf 110016824868412175078228012) (lf 882806689014251576) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506557)) (node (node (lf 10330428896601853558792) (lf 9150404814656219037748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 765688909446594572) (lf 532543) (lf 532543)) (lf 8389615675) (lf 107214463926324)) (node (node (lf 319523) (lf 909804096918732812) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 828743702544842772) (lf 59929625468941) (lf 59929625468941)) (lf 3375389) (lf 98959536521232))) (node (node (node (lf 13355835527) (lf 819740897712635932) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 630578720796672008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892547) (lf 828753598149492774) (lf 1892547) (lf 1892547)) (lf 3293523)) (node (node (lf 5570207763) (lf 119852807847976) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 7453376393276635529224) (lf 35737953443865) (lf 35737953443865)) (node (lf 68727597867093) (lf 101162318364728) (lf 68727597867093) (lf 68727597867093)) (lf 136352529055760)) (node (node (lf 6107144219) (lf 864791189114060854) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 9002893890470824935436) (lf 614467) (lf 614467)) (lf 14020102025499227619436) (lf 1135014320964337722)) (node (node (lf 1026919682161262724) (lf 1098983322371915796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1089990970752647314) (lf 9002920916466635718676) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3211559) (lf 5637767184)))) (node (node (node (node (lf 1335429) (lf 864774695634173976) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1098983324385181746) (lf 57728185999399) (lf 57728185999399)) (node (lf 16577650839) (lf 765702102780821540) (lf 16577650839) (lf 16577650839)) (lf 3408183)) (node (node (lf 5033517067) (lf 95660598984744) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 7231862342004387381256) (lf 134702322573461) (lf 134702322573461)) (node (lf 15369543845) (lf 891806191956049962) (lf 15369543845) (lf 15369543845)) (lf 3309923)) (node (node (lf 83418980840616371454885892) (lf 98961281417260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957909018) (lf 6272559594774731063308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023543) (lf 9002920943954426413126) (lf 2023543) (lf 2023543)) (lf 107212853379100)) (node (node (lf 10537361549) (lf 138546787287116) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575395639430) (lf 6272631656766815633428) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3162371) (lf 1135024766928781398))) (node (node (node (lf 4630585349) (lf 9297978751853001097240) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 108858027245638) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 137453651968154) (lf 882795693092667428) (lf 137453651968154) (lf 137453651968154)) (lf 3522881)) (node (node (lf 81000833945388945089052676) (lf 1116988373152940072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 6789167505832317108232) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315742795) (lf 7748542335944778924082) (lf 7315742795) (lf 7315742795)) (lf 3408249)) (node (node (lf 10268893331) (lf 138546787237932) (lf 10268893331) (lf 10268893331)) (node (lf 16980074677) (lf 7305649320498383061004) (lf 16980074677) (lf 16980074677)) (node (lf 66528306077753) (lf 115455700992082) (lf 66528306077753) (lf 66528306077753)) (lf 138551552344104)) (node (node (lf 1269903) (lf 882780300131205128) (lf 1269903) (lf 1269903)) (node (lf 119860392116362) (lf 7231925398996240449556) (lf 119860392116362) (lf 119860392116362)) (lf 3457297) (lf 1134992876326060048))) (node (node (node (lf 13221798021) (lf 783712100156768284) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 134148204068959) (lf 11745419407) (lf 11745419407)) (node (lf 778319) (lf 1098968476817260580) (lf 778319) (lf 778319)) (lf 3244363)) (node (node (lf 11745222795) (lf 1135007169977434152) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 7748461248061741924360) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852679219) (lf 891813888269008952) (lf 7852679219) (lf 7852679219)) (lf 3408255)) (node (node (lf 101715094462613) (lf 9150449850652492824628) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 7231952416195958210572) (lf 1581247) (lf 1581247)) (lf 16980599003) (lf 981891933230809140)) (node (node (lf 1368227) (lf 76973062479884) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 7748515297854340235284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3522845) (lf 117653515894800))) (node (node (node (lf 1122313) (lf 85767544471580) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 6051198663690790535176) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925283) (lf 9002893904764476096550) (lf 1925283) (lf 1925283)) (lf 3424599)) (node (node (lf 12013707411) (lf 136347495546920) (lf 12013707411) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 891787500258377736) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 112434676557187077582389332) (lf 891820484533469252) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878300893584719896)) (node (node (lf 12550643867) (lf 1116992771199696950) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 891789699013197836) (lf 1663171) (lf 1663171)) (lf 16980590836) (lf 13086867532)) (node (node (lf 56628540153895) (lf 891802892548751396) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327135158341) (lf 81370840530964) (lf 64327135158341) (lf 64327135158341)) (lf 3424553) (lf 981902372551442448)))) (node (node (node (node (lf 1335431) (lf 963853888912719896) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 101162049855544) (lf 57727112224777) (lf 57727112224777)) (node (lf 2039961) (lf 801730899799851044) (lf 2039961) (lf 2039961)) (lf 3277113)) (node (node (lf 13624254603) (lf 105557411594280) (lf 13624254603) (lf 13624254603)) (node (lf 12148056213) (lf 738665111853760520) (lf 12148056213) (lf 12148056213)) (node (lf 7047274535) (lf 1098971775352242218) (lf 7047274535) (lf 7047274535)) (lf 3244397)) (node (node (lf 99516339658901) (lf 864791188308672556) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845856947) (lf 7305577262904345001996) (lf 16845856947) (lf 16845856947)) (node (lf 16712130803) (lf 108858631225414) (lf 16712130803) (lf 16712130803)) (lf 1135014318951071772)) (node (node (lf 270359) (lf 1135043453861691468) (lf 270359) (lf 270359)) (node (lf 7046995977) (lf 738671708923527188) (lf 7046995977) (lf 7046995977)) (lf 3260675) (lf 83565568262160))) (node (node (node (lf 2483200005) (lf 864774696976515096) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 945866978798223434) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133398294557) (lf 7453376408669798318116) (lf 51133398294557) (lf 51133398294557)) (lf 3260741)) (node (node (lf 81000834017453136398098436) (lf 98961147199528) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135801968418983) (lf 765686710691774472) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846250155) (lf 9002956961756329164850) (lf 16846250155) (lf 16846250155)) (lf 3539321)) (node (node (lf 12282159239) (lf 9150395804158429397038) (lf 12282159239) (lf 12282159239)) (node (lf 16980123805) (lf 9002749775282748817420) (lf 16980123805) (lf 16980123805)) (node (lf 13872528070710125199416) (lf 1098993765584797778) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13086916652)) (node (node (lf 104463940632718) (lf 74773770788872) (lf 104463940632718) (lf 104463940632718)) (node (lf 59928551710789) (lf 801722104512135188) (lf 59928551710789) (lf 59928551710789)) (lf 3277077) (lf 100059182333968))) (node (node (node (lf 4764803079) (lf 85767141785628) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 6124949611188743929864) (lf 1466419) (lf 1466419)) (node (lf 106994141370981130044981282) (lf 6789167522324991524902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539277)) (node (node (lf 10035172900632860393480) (lf 1135009369000722472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 9002839845076273135624) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443662547) (lf 909828287046959160) (lf 16443662547) (lf 16443662547)) (lf 13086556176)) (node (node (lf 12416393367) (lf 98961684283444) (lf 12416393367) (lf 12416393367)) (node (lf 1581121) (lf 828739304498331660) (lf 1581121) (lf 1581121)) (lf 16846250203) (lf 107214598160438)) (node (node (lf 29140078370853) (lf 801722103908155412) (lf 29140078370853) (lf 29140078370853)) (node (lf 102157552558725185994768402) (lf 9002893894868871446548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3490079) (lf 95663149137936))) (node (node (node (lf 2751602697) (lf 783712102706954268) (lf 2751602697) (lf 2751602697)) (node (lf 64324987412517) (lf 6789068426640514777096) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315726437) (lf 91266445180966) (lf 7315726437) (lf 7315726437)) (lf 3440987)) (node (node (lf 12013756563) (lf 136347495596072) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 9002920909869565952008) (lf 106115288719513) (lf 106115288719513)) (node (lf 139104933028083) (lf 909834883848290372) (lf 139104933028083) (lf 139104933028083)) (lf 107212584878104)) (node (node (lf 14698373275) (lf 105558351380544) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 909804097522712588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1056863) (lf 119859854393420)) (node (node (lf 100617059360903) (lf 90167201751076) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995510293) (lf 1098959680724336660) (lf 51132995510293) (lf 51132995510293)) (lf 3375405) (lf 702645110390882328))))) (node (node (node (node (node (lf 286725) (lf 83567984312344) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 91266445205542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248672278) (lf 7305658340891777351716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506479)) (node (node (lf 83572078723204) (lf 864776895462899740) (lf 83572078723204) (lf 83572078723204)) (node (lf 64324987297813) (lf 666607518621007880) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315693637) (lf 7231952432688632627242) (lf 7315693637) (lf 7315693637)) (lf 3277149)) (node (node (lf 29139004497941) (lf 95662612267052) (lf 29139004497941) (lf 29139004497941)) (node (lf 1116998273120780468) (lf 74773770764296) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136905641205941) (lf 107759119597636) (lf 136905641205941) (lf 136905641205941)) (lf 1116999920173121560)) (node (node (lf 18143888187405) (lf 5637783628) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839118407) (lf 76972794019852) (lf 5839118407) (lf 5839118407)) (lf 115457138689183988937637950) (lf 136352529055822))) (node (node (node (lf 1335443) (lf 7084360455804573614104) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 945863680263340100) (lf 32438747504683) (lf 32438747504683)) (node (lf 104576584825608357357895706) (lf 7305739405685070168100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 13624500363) (lf 136347495268392) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 6789149491433807593480) (lf 1499191) (lf 1499191)) (node (lf 135255433986214) (lf 882803390479368242) (lf 135255433986214) (lf 135255433986214)) (lf 3482023)) (node (node (lf 810731505810817156) (lf 105558753935404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001260109995) (lf 666609717912698892) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781943) (lf 1098987168515063878) (lf 16577781943) (lf 16577781943)) (lf 107214866432040)) (node (node (lf 778267) (lf 9298276023513268551766) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 7231871355800711905300) (lf 50033081294923) (lf 50033081294923)) (lf 3178765) (lf 1116976278524854288))) (node (node (node (lf 11074084997) (lf 1116976278525280280) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859291660) (lf 115455097012306) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132995575837) (lf 9002902910864219226148) (lf 51132995575837) (lf 51132995575837)) (lf 3227975)) (node (node (lf 85771370446980) (lf 1135006070465789992) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651826838) (lf 801715506637062152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13429788191944845590604) (lf 7453367412465659838520) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3416479)) (node (node (lf 31337759285257) (lf 963865983540953134) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351525532) (lf 7231889365801174908940) (lf 138551351525532) (lf 138551351525532)) (node (lf 136905708437688) (lf 134148204101736) (lf 136905708437688) (lf 136905708437688)) (lf 107214061338670)) (node (node (lf 4362346521) (lf 747674510333100044) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468997) (lf 7748461254658811691028) (lf 59929625468997) (lf 59929625468997)) (lf 3424537) (lf 136347495235600))) (node (node (node (lf 11208302727) (lf 1134992876326158364) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 7305541231908302716936) (lf 133602945179827) (lf 133602945179827)) (node (lf 1876131) (lf 7453313359374526644262) (lf 1876131) (lf 1876131)) (lf 3162451)) (node (node (lf 1224996691971768328) (lf 5235114024) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638497305) (lf 882780300735184904) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846315699) (lf 101162049830968) (lf 16846315699) (lf 16846315699)) (lf 13086851088)) (node (node (lf 828746454143238280) (lf 9150548929844295155764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 882782498953134092) (lf 1597507) (lf 1597507)) (lf 68727732084845) (lf 107214866595898)) (node (node (lf 98967120789636) (lf 81370236551188) (lf 98967120789636) (lf 98967120789636)) (node (lf 1089990970954113218) (lf 9002902902068126203924) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3309861) (lf 105558217064464)))) (node (node (node (node (lf 1106053) (lf 783709901133545496) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 882803389875388466) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134423) (lf 6789167521225479897124) (lf 14430134423) (lf 14430134423)) (lf 3326259)) (node (node (lf 2885787659) (lf 1116978477548535836) (lf 2885787659) (lf 2885787659)) (node (lf 12148170901) (lf 6272631650169745866760) (lf 12148170901) (lf 12148170901)) (node (lf 6778560549) (lf 882798992432857130) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 819754091852234796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1098953083654569992) (lf 1531963) (lf 1531963)) (node (lf 1117027414004498612) (lf 1098986069003403332) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 878301993364799516)) (node (node (lf 10478164982626875817996) (lf 138546787237964) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 126458200121538) (lf 1098955282677825548) (lf 126458200121538) (lf 126458200121538)) (lf 8658067577) (lf 136352529055828))) (node (node (node (lf 872488965) (lf 819738700165857304) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 107759388057668) (lf 129204361715851) (lf 129204361715851)) (node (lf 137453652033738) (lf 828752498637864996) (lf 137453652033738) (lf 137453652033738)) (lf 3440961)) (node (node (lf 42333143965709) (lf 837765192095219752) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 747672311913824264) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925227) (lf 891810588928819250) (lf 1925227) (lf 1925227)) (lf 3342709)) (node (node (lf 3691192343) (lf 117653516156972) (lf 3691192343) (lf 3691192343)) (node (lf 12953542813) (lf 6567779557548658819084) (lf 12953542813) (lf 12953542813)) (node (lf 66528440393833) (lf 1098989367538188362) (lf 66528440393833) (lf 66528440393833)) (lf 13086916648)) (node (node (lf 778255) (lf 801715506838388744) (lf 778255) (lf 778255)) (node (lf 99740291233316286277107722) (lf 765693307493105684) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3375377) (lf 864776894657298448))) (node (node (node (lf 13221601413) (lf 1134990677303263256) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 7248535644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839352759550854397980) (lf 945846088681275428) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3539273)) (node (node (lf 5301739535) (lf 100061195714600) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813353) (lf 7231952413996934955016) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449731119) (lf 882806689282687032) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 10330428900450345598984) (lf 9150422829054728552500) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516155) (lf 9002776796880513089548) (lf 516155) (lf 516155)) (lf 8255135803) (lf 98961684070435)) (node (node (lf 352291) (lf 945832893937762316) (lf 352291) (lf 352291)) (node (lf 12249124504285601103884) (lf 9002839851673342902292) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3391773) (lf 102258474057744))) (node (node (node (lf 11208417415) (lf 864776894657429532) (lf 11208417415) (lf 11208417415)) (node (lf 8929061900174174208146) (lf 630578721601978376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892515) (lf 9002839861568947552294) (lf 1892515) (lf 1892515)) (lf 3342675)) (node (node (lf 5570453523) (lf 136347495530536) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 7748524298456525225992) (lf 66524816023593) (lf 66524816023593)) (node (lf 68727597867061) (lf 1098979471933636664) (lf 68727597867061) (lf 68727597867061)) (lf 138551552344080)) (node (node (lf 6107389979) (lf 864791189650931766) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 7453376395475658784780) (lf 680003) (lf 680003)) (lf 14020102025499227619420) (lf 107215269232704)) (node (node (lf 1026919682161262724) (lf 747687704472633380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132995625029) (lf 945837291782946836) (lf 51132995625029) (lf 51132995625029)) (lf 3260711) (lf 117653516156944)))) (node (node (node (node (lf 1597573) (lf 83567984345112) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 882806688410271800) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108003719927611542) (lf 765702103586127908) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424567)) (node (node (lf 9597722763) (lf 98959536521256) (lf 9597722763) (lf 9597722763)) (node (lf 12416622757) (lf 7305649318299359805448) (lf 12416622757) (lf 12416622757)) (node (lf 134155788124324) (lf 9002902914162754109482) (lf 134155788124324) (lf 134155788124324)) (lf 3342691)) (node (node (lf 86321931657363) (lf 98961684070444) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957843482) (lf 6567707499954620760076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8121147479) (lf 945864779573641286) (lf 8121147479) (lf 8121147479)) (lf 963877533110681628)) (node (node (lf 10537312397) (lf 981902372551442508) (lf 10537312397) (lf 10537312397)) (node (lf 7047012421) (lf 6789140490831622602772) (lf 7047012421) (lf 7047012421)) (lf 3187075) (lf 1117012567442522202))) (node (node (node (lf 1409392645) (lf 837753098675372056) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 108858631249990) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126020317460381850) (lf 882795693897973796) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 1135002771930857512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 7231889363602151653384) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315742763) (lf 909824987438334002) (lf 7315742763) (lf 7315742763)) (lf 3424633)) (node (node (lf 12282175639) (lf 136347495596076) (lf 12282175639) (lf 12282175639)) (node (lf 16980074653) (lf 738667310877016076) (lf 16980074653) (lf 16980074653)) (node (lf 13872528070710259515448) (lf 115455969427538) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214463729708)) (node (node (lf 1564827) (lf 891787499385962504) (lf 1564827) (lf 1564827)) (node (lf 128656485138570) (lf 7305712375291212873748) (lf 128656485138570) (lf 128656485138570)) (lf 3490065) (lf 2953117712))) (node (node (node (lf 7231862348606289805445) (lf 810733698323644444) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 134148204101727) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 843877) (lf 90167202086948) (lf 843877) (lf 843877)) (lf 3260747)) (node (node (lf 11745222791) (lf 102259682132008) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 828737104401334280) (lf 35737953558553) (lf 35737953558553)) (node (lf 7718199347) (lf 9002902921859335503928) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 10268893333) (lf 98961684267060) (lf 10268893333) (lf 10268893333)) (node (lf 1564859) (lf 7453313345080875483148) (lf 1564859) (lf 1564859)) (lf 16980598971) (lf 1135014320561684532)) (node (node (lf 1400995) (lf 1098955282677751820) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 882786896999645204) (lf 1728595) (lf 1728595)) (lf 3359007) (lf 136347495268368))) (node (node (node (lf 1677795335) (lf 963856087935975452) (lf 1677795335) (lf 1677795335)) (node (lf 31339638579221) (lf 6124985639985762959368) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990851) (lf 9002902911963730853926) (lf 1990851) (lf 1990851)) (lf 3490135)) (node (node (lf 14161191059) (lf 138546787237928) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 9002902895471056437256) (lf 106115288719541) (lf 106115288719541)) (node (lf 112434676557187077582389300) (lf 891820485607211076) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 878301993096364056)) (node (node (lf 14698127515) (lf 1135007169977614390) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 891789699281633292) (lf 1728707) (lf 1728707)) (lf 1056891) (lf 5637767203)) (node (node (lf 56628540137479) (lf 909817291058266148) (lf 56628540137479) (lf 56628540137479)) (node (lf 46734814781461) (lf 81371108966420) (lf 46734814781461) (lf 46734814781461)) (lf 3162411) (lf 702645107438092312)))) (node (node (node (node (lf 1597575) (lf 1116976278525018136) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 101162318291000) (lf 57728185999369) (lf 57728185999369)) (node (lf 16644751512) (lf 801730900605157412) (lf 16644751512) (lf 16644751512)) (lf 3359035)) (node (node (lf 11476787339) (lf 5100634152) (lf 11476787339) (lf 11476787339)) (node (lf 16443154597) (lf 738665112659066888) (lf 16443154597) (lf 16443154597)) (node (lf 6912794663) (lf 1098971775352274986) (lf 6912794663) (lf 6912794663)) (lf 3260781)) (node (node (lf 99516071190661) (lf 100060658843692) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550758555) (lf 7453151215494289850380) (lf 12550758555) (lf 12550758555)) (node (lf 16712130791) (lf 108858899660870) (lf 16712130791) (lf 16712130791)) (lf 13086588968)) (node (node (lf 270351) (lf 117653516222542) (lf 270351) (lf 270351)) (node (lf 180324605132808) (lf 738671709728833556) (lf 180324605132808) (lf 180324605132808)) (lf 3285391) (lf 83565836697616))) (node (node (node (lf 4630683653) (lf 9150449835259330035736) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 111057050501194) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605901) (lf 7748524313849688014884) (lf 68725718605901) (lf 68725718605901)) (lf 3293509)) (node (node (lf 85771370446980) (lf 98961281417256) (lf 85771370446980) (lf 85771370446980)) (node (lf 135801968320663) (lf 9002776794681489833992) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772246187) (lf 97863514947634) (lf 15772246187) (lf 15772246187)) (lf 3187075)) (node (node (lf 14429905047) (lf 819750795330633774) (lf 14429905047) (lf 14429905047)) (node (lf 16980025501) (lf 6789149493632830849036) (lf 16980025501) (lf 16980025501)) (node (lf 16712130805) (lf 1098993765584830546) (lf 16712130805) (lf 16712130805)) (lf 138551552344108)) (node (node (lf 2214830105) (lf 74774039224328) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 9002812830075578630164) (lf 42336231399437) (lf 42336231399437)) (lf 3293461) (lf 102258474024976))) (node (node (node (lf 2617368583) (lf 85767544438812) (lf 2617368583) (lf 2617368583)) (node (lf 32439284441139) (lf 6272523563778688778248) (lf 32439284441139) (lf 32439284441139)) (node (lf 1892581) (lf 765703203097755686) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 10035172900632860393480) (lf 105558217064488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 7305793433487435923464) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443662515) (lf 9002920936257845018680) (lf 16443662515) (lf 16443662515)) (lf 107214061027344)) (node (node (lf 101715094446217) (lf 1116991671688085556) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047669792) (lf 9002839847275296391180) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16846250171) (lf 107214598209590)) (node (node (lf 88255274414894044227608610) (lf 882786897200971796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 102158438002440724053245970) (lf 7453376399873705295892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178789) (lf 98961147199504))) (node (node (node (lf 2751668233) (lf 810733699934355484) (lf 2751668233) (lf 2751668233)) (node (lf 64324987412501) (lf 7231790284410349322248) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852597349) (lf 91266713714726) (lf 7852597349) (lf 7852597349)) (lf 3490139)) (node (node (lf 14161240211) (lf 138546787287080) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 945830694713180168) (lf 136902151184567) (lf 136902151184567)) (node (lf 136905641320629) (lf 909834884116725828) (lf 136905641320629) (lf 136905641320629)) (lf 107212584894488)) (node (node (lf 8043618171440365453450) (lf 105558754033728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15302435010) (lf 909804097791148044) (lf 15302435010) (lf 15302435010)) (lf 1007727) (lf 136352529055820)) (node (node (lf 127005875364007) (lf 90167202013220) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045589) (lf 1098959680724369428) (lf 64327672045589) (lf 64327672045589)) (lf 3391789) (lf 83565836828696))))) (node (node (node (node (node (lf 90119) (lf 83568521183256) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 1098969576328912934) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248573974) (lf 747687704271306788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522863)) (node (node (lf 10201669766) (lf 85767142080540) (lf 10201669766) (lf 10201669766)) (node (lf 11363716797751741530132) (lf 666607518889443336) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7315693605) (lf 828755796904312874) (lf 7315693605) (lf 7315693605)) (lf 3293533)) (node (node (lf 46731190542357) (lf 95662746484780) (lf 46731190542357) (lf 46731190542357)) (node (lf 9150449853405433594008) (lf 74774039199752) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1135043461982863588) (lf 107759388033092) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135014318682636312)) (node (node (lf 51129237020685) (lf 117653516173388) (lf 51129237020685) (lf 51129237020685)) (node (lf 6912925767) (lf 76973062455308) (lf 6912925767) (lf 6912925767)) (lf 2056439) (lf 138551552344142))) (node (node (node (lf 1597587) (lf 810731500911099928) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 107758515617860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003407855819) (lf 7453313358275015016484) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 1155085) (lf 138546786959400) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 7231871349203642138632) (lf 31339772796967) (lf 31339772796967)) (node (lf 66527500754985) (lf 882803390747803698) (lf 66527500754985) (lf 66527500754985)) (lf 3178869)) (node (node (lf 810733704834072708) (lf 1116998268757737516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109979) (lf 9002677717688710758412) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577650871) (lf 945866978596896842) (lf 16577650871) (lf 16577650871)) (lf 10939367464)) (node (node (lf 188431) (lf 630578720997998600) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 7748380189865518874644) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 3244301) (lf 85764591550480))) (node (node (node (lf 13221568645) (lf 1134990677303197720) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 115455701016658) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 909817290856939556) (lf 68725718556701) (lf 68725718556701)) (lf 3293511)) (node (node (lf 10470137988) (lf 864791188308672552) (lf 10470137988) (lf 10470137988)) (node (lf 9076653868811560468630) (lf 801715507442368520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13429788191944845590572) (lf 7748515317645549535288) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3441021)) (node (node (lf 10330320810210796666888) (lf 1116988373153251374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138550948823196) (lf 7305676342096147333132) (lf 138550948823196) (lf 138550948823196)) (lf 2056315) (lf 1135014320159031342)) (node (node (lf 4362346513) (lf 882782499154460684) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 828743701471100948) (lf 51132458639373) (lf 51132458639373)) (lf 3473689) (lf 138546786926608))) (node (node (node (lf 13355786375) (lf 783712100156801052) (lf 13355786375) (lf 13355786375)) (node (lf 6863008549520194945170) (lf 7453115184498247565320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925351) (lf 828753597075750950) (lf 1925351) (lf 1925351)) (lf 3227987)) (node (node (lf 1204243) (lf 5637767208) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 882780301003620360) (lf 66524279119913) (lf 66524279119913)) (node (lf 16309182643) (lf 101162318266424) (lf 16309182643) (lf 16309182643)) (lf 13086867472)) (node (node (lf 1269787) (lf 9150566944242804670516) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 882782499758440460) (lf 565315) (lf 565315)) (lf 70926889558125) (lf 107214866645050)) (node (node (lf 125356406513826) (lf 81370840555540) (lf 125356406513826) (lf 125356406513826)) (node (lf 981902380672499858) (lf 909808494763917332) (lf 981902380672499858) (lf 981902380672499858)) (lf 3326245) (lf 1116998268757737488)))) (node (node (node (node (lf 1138821) (lf 810731499300421656) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 97862910967858) (lf 57727112241189) (lf 57727112241189)) (node (lf 16577650887) (lf 7231889378995314442276) (lf 16577650887) (lf 16577650887)) (lf 3424565)) (node (node (lf 5033271307) (lf 1134992876326453276) (lf 5033271307) (lf 5033271307)) (node (lf 16443154611) (lf 6567779555349635563528) (lf 16443154611) (lf 16443154611)) (node (lf 16443547845) (lf 882798992701292586) (lf 16443547845) (lf 16443547845)) (lf 3162467)) (node (node (lf 83418980732527781374738436) (lf 864790088797028396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 1098953083654602760) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135041812513980596) (lf 1098986069003436100) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107212853313564)) (node (node (lf 86322065875085) (lf 117653516222540) (lf 86322065875085) (lf 86322065875085)) (node (lf 117661100425350) (lf 1098955282677858316) (lf 117661100425350) (lf 117661100425350)) (lf 8658067521) (lf 138551552344148))) (node (node (node (lf 1409359877) (lf 819738700702728216) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 1098986069003329604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410617757850) (lf 7305793448880598712356) (lf 120410617757850) (lf 120410617757850)) (lf 3473729)) (node (node (lf 42334217707533) (lf 95662612267048) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 747672312182259720) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449976939) (lf 891810589734125618) (lf 7449976939) (lf 7449976939)) (lf 3252619)) (node (node (lf 5838675991) (lf 119852807847980) (lf 5838675991) (lf 5838675991)) (node (lf 16980123835) (lf 6789140486433576091660) (lf 16980123835) (lf 16980123835)) (node (lf 66528440393785) (lf 111057923014730) (lf 66528440393785) (lf 66528440393785)) (lf 117660831105064)) (node (node (lf 86441664369572614215221262) (lf 828737102455177224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 765693307761541140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3408145) (lf 85767007469584))) (node (node (node (lf 11074183301) (lf 9298275989428408090648) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 134148203970623) (lf 11745452199) (lf 11745452199)) (node (lf 778331) (lf 90166933553188) (lf 778331) (lf 778331)) (lf 3162443)) (node (node (lf 3154239495) (lf 963870381587218472) (lf 3154239495) (lf 3154239495)) (node (lf 31339772813337) (lf 7305739390291907379208) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990771) (lf 9002893914660080746552) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 10330428900450345582600) (lf 864790089602433076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516151) (lf 7231925394598193938444) (lf 516151) (lf 516151)) (lf 16980599027) (lf 107214463991860)) (node (node (lf 417827) (lf 76972190040076) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 7305793440084505690132) (lf 61028197556295) (lf 61028197556295)) (lf 3473693) (lf 5100634128))) (node (node (node (lf 13355901063) (lf 85767007600668) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 630578721870413832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 7748515307749944885286) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 10134659219) (lf 138546787221544) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 891787499184635912) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528305913909) (lf 1098979471933669432) (lf 66528305913909) (lf 66528305913909)) (lf 107212584583192)) (node (node (lf 10537361555) (lf 9150449851752004452406) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 7748524300655548481548) (lf 1614019) (lf 1614019)) (lf 14020102025499227553884) (lf 107215269249088)) (node (node (lf 1368103) (lf 765702102982148132) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 945837292588253204) (lf 64327672045651) (lf 64327672045651)) (lf 3309863) (lf 136347495530512)))) (node (node (node (node (lf 1138823) (lf 83568118562840) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 891813887665029176) (lf 31338833158153) (lf 31338833158153)) (node (lf 2040023) (lf 7231925407792333471780) (lf 2040023) (lf 2040023)) (lf 3473719)) (node (node (lf 10403029131) (lf 100059182366760) (lf 10403029131) (lf 10403029131)) (node (lf 12416622741) (lf 7453223270889304653832) (lf 12416622741) (lf 12416622741)) (node (lf 7449944167) (lf 93465736871978) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 99516071190675) (lf 981883680853491756) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824107) (lf 6789068428839538032652) (lf 12550824107) (lf 12550824107)) (node (lf 8121147447) (lf 945864780647383110) (lf 8121147447) (lf 8121147447)) (lf 981891931620196380)) (node (node (lf 86321998758028) (lf 1117010363385823308) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294601) (lf 7231862348601457147924) (lf 4765294601) (lf 4765294601)) (lf 3195139) (lf 1135026965952036954))) (node (node (node (lf 2483134469) (lf 837753099212242968) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 108858899685446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398294605) (lf 882795694166409252) (lf 51133398294605) (lf 51133398294605)) (lf 3178821)) (node (node (lf 81000834017453136398098442) (lf 819754091852234792) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802102669463) (lf 7305676339897124077576) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181262891) (lf 9002920932959310135346) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 14429659287) (lf 138546787287084) (lf 14429659287) (lf 14429659287)) (node (lf 12953493661) (lf 738667311682322444) (lf 12953493661) (lf 12953493661)) (node (lf 13872496543863466164280) (lf 1098993765584699474) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10939367468)) (node (node (lf 1237135) (lf 945830694914506760) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 7453286327881157722132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3522833) (lf 95660598951952))) (node (node (node (lf 1105927) (lf 819740897712603164) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 5460866824533992112136) (lf 1581231) (lf 1581231)) (node (lf 876645) (lf 1098968476817358884) (lf 876645) (lf 876645)) (lf 3342667)) (node (node (lf 95667109314694) (lf 102260219002920) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023607) (lf 828737105206640648) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577896691) (lf 909828285973217336) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 101715094462601) (lf 1116991671688069172) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564855) (lf 828739303424589836) (lf 1564855) (lf 1564855)) (lf 16846315739) (lf 878307492667850806)) (node (node (lf 1466531) (lf 738671709124853780) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 882786897804951572) (lf 50033618231379) (lf 50033618231379)) (lf 3408159) (lf 138546786959376))) (node (node (node (lf 22541666230281) (lf 1116978477548273692) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864371) (lf 6272559592575707807752) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929278100447367282850) (lf 9002920926362240368678) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 12013723795) (lf 117653516222504) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 909801898499457032) (lf 101717107974297) (lf 101717107974297)) (node (lf 112434528969722038816768052) (lf 9002902928456405270596) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 878307490654584856)) (node (node (lf 14698111123) (lf 1116992771199762486) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9002902897670079692812) (lf 1613893) (lf 1613893)) (lf 1056887) (lf 13086916684)) (node (node (lf 88859811084653856798556166) (lf 90166329573412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 1098959680724238356) (lf 64327135158293) (lf 64327135158293)) (lf 3309867) (lf 702645107706527768)))) (node (node (node (node (lf 1204363) (lf 783709903146827800) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440712) (lf 1098979471933562936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794139) (lf 801730900873592868) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 13624270987) (lf 5234851880) (lf 13624270987) (lf 13624270987)) (node (lf 16443154581) (lf 738665112927502344) (lf 16443154581) (lf 16443154581)) (node (lf 16577781959) (lf 9002839868166017318962) (lf 16577781959) (lf 16577781959)) (lf 3309933)) (node (node (lf 6641530511650192507012) (lf 1116992771199516716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845856939) (lf 7748299120674179547148) (lf 16845856939) (lf 16845856939)) (node (lf 16712130775) (lf 1098987168514932806) (lf 16712130775) (lf 16712130775)) (lf 107214061027368)) (node (node (lf 778273) (lf 119852807913550) (lf 778273) (lf 778273)) (node (lf 180326886850568) (lf 738671709997269012) (lf 180326886850568) (lf 180326886850568)) (lf 3293443) (lf 864774695634010128))) (node (node (node (lf 4630814725) (lf 9298023787849274884120) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 111057654505546) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398229021) (lf 891802892347424804) (lf 51133398229021) (lf 51133398229021)) (lf 3342661)) (node (node (lf 85771370446980) (lf 98961684070440) (lf 85771370446980) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 6789203534629336137736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137454725709994) (lf 1098976173398753330) (lf 137454725709994) (lf 137454725709994)) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 864786791604420654) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565599989916) (lf 747674510937079820) (lf 105565599989916) (lf 105565599989916)) (node (lf 136905775554745) (lf 7248609372) (lf 136905775554745) (lf 136905775554745)) (lf 878300895061114926)) (node (node (lf 2214830097) (lf 1098953083654496264) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 7231952420594004721684) (lf 59929625469003) (lf 59929625469003)) (lf 3326229) (lf 105557411561488))) (node (node (node (lf 4765048839) (lf 963856087935942684) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 6567671468958578475016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925349) (lf 7231925408891845099558) (lf 1925349) (lf 1925349)) (lf 3408207)) (node (node (lf 1224988445433233416) (lf 105558753935400) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542185) (lf 7453367386077380771848) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577880275) (lf 945857082992246840) (lf 16577880275) (lf 16577880275)) (lf 107214463729680)) (node (node (lf 10268876937) (lf 981883680853753908) (lf 10268876937) (lf 10268876937)) (node (lf 11806492703664705568800) (lf 7305793435686459179020) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846119099) (lf 1116999922186387510)) (node (node (lf 88255274378863047984037892) (lf 891794096455729172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438020455122562727954) (lf 891794096254402580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3195173) (lf 1116991671687872528))) (node (node (node (lf 83572078723204) (lf 9150395794262824747036) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339638464533) (lf 7305577260705321746440) (lf 31339638464533) (lf 31339638464533)) (node (lf 7047258181) (lf 1098969576328986662) (lf 7047258181) (lf 7047258181)) (lf 3539291)) (node (node (lf 14161436819) (lf 1135024762163740712) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184565) (lf 945830695518486536) (lf 136902151184565) (lf 136902151184565)) (node (lf 139104664576181) (lf 945863680062013508) (lf 139104664576181) (lf 139104664576181)) (lf 107212584943640)) (node (node (lf 1286173) (lf 963875879145537600) (lf 1286173) (lf 1286173)) (node (lf 13222035588) (lf 945832893736435724) (lf 13222035588) (lf 13222035588)) (lf 1007711) (lf 138551552344140)) (node (node (lf 127005338427527) (lf 1098968476817285156) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135043605) (lf 6272640672762163413028) (lf 64327135043605) (lf 64327135043605)) (lf 3457325) (lf 810731499300388888))))) (node (node (node (node (node (lf 155655) (lf 1116976278524985368) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 882798991828877354) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134471) (lf 747687705076613156) (lf 14430134471) (lf 14430134471)) (lf 3162419)) (node (node (lf 10201669764) (lf 85767544733724) (lf 10201669764) (lf 10201669764)) (node (lf 12416622771) (lf 9002677715489687502856) (lf 12416622771) (lf 12416622771)) (node (lf 7852564549) (lf 828755797172748330) (lf 7852564549) (lf 7852564549)) (lf 3342685)) (node (node (lf 46732801155093) (lf 95663149137964) (lf 46732801155093) (lf 46732801155093)) (node (lf 1116998273120780440) (lf 1098953083654471688) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9298276040563618513076) (lf 1098986069003305028) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878297595318222876)) (node (node (lf 10477894764999764770828) (lf 119852807864396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5839052807) (lf 1098955282677727244) (lf 5839052807) (lf 5839052807)) (lf 2056383) (lf 117660831105108))) (node (node (node (lf 7158066364012550996100) (lf 810731501447970840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 107759119401023) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855771) (lf 828752497564123172) (lf 138003407855771) (lf 138003407855771)) (lf 3375425)) (node (node (lf 42333143932939) (lf 810743593928343592) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407855638) (lf 7305658325498614562824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8121032745) (lf 9002893911361545863218) (lf 8121032745) (lf 8121032745)) (lf 3277173)) (node (node (lf 810733705035423876) (lf 5235114028) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9224227823600260169882) (lf 6125057699778824273932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150697582724241866934) (lf 111057654480970) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086851112)) (node (node (lf 778263) (lf 666607518017028104) (lf 778263) (lf 778263)) (node (lf 99739700883462732043010058) (lf 747678908983590932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293453) (lf 85764859985936))) (node (node (node (lf 10000375941) (lf 83568521494552) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 115455969452114) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725718491165) (lf 909817291662245924) (lf 68725718491165) (lf 68725718491165)) (lf 3375433)) (node (node (lf 1171471) (lf 100060658843688) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 801715507710803976) (lf 1515577) (lf 1515577)) (node (lf 13429720636300764741676) (lf 882806688208945208) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473789)) (node (node (lf 10330428900450345598996) (lf 7084369478396991160372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138551351476380) (lf 765688908641288204) (lf 138551351476380) (lf 138551351476380)) (lf 8389615707) (lf 878301994975412276)) (node (node (lf 303139) (lf 891789698409218060) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 828743702276407316) (lf 59928551661581) (lf 59928551661581)) (lf 3490073) (lf 95660598984720))) (node (node (node (lf 11208351879) (lf 810733698323677212) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273753084066) (lf 7748263089678137262088) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990887) (lf 828753597881057318) (lf 1990887) (lf 1990887)) (lf 3277139)) (node (node (lf 3422724115) (lf 117653516156968) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 9002893888271801679880) (lf 66524279119897) (lf 66524279119897)) (node (lf 2007157) (lf 1098979471933538360) (lf 2007157) (lf 2007157)) (lf 13086916624)) (node (node (lf 3959660571) (lf 9298276004821570879540) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 882782500026875916) (lf 581699) (lf 581699)) (lf 68727329366109) (lf 981891933633462330)) (node (node (lf 125355399856260) (lf 81371108990996) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089988771729391762) (lf 909808495837659156) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3162407) (lf 5235114000)))) (node (node (node (node (lf 1204357) (lf 819738698689380376) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 97863514972210) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036119) (lf 7305676355290286866468) (lf 14430036119) (lf 14430036119)) (lf 3359031)) (node (node (lf 2885804043) (lf 8043744272225569259548) (lf 2885804043) (lf 2885804043)) (node (lf 99517816152213) (lf 6789140484234552836104) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443547813) (lf 891806191687614506) (lf 16443547813) (lf 16443547813)) (lf 3260771)) (node (node (lf 83418980840614172431630340) (lf 98961147199532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909034) (lf 6051198665889813790732) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1135043461982748852) (lf 7748542346939895201862) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212853329948)) (node (node (lf 10537361557) (lf 136347495596108) (lf 10537361557) (lf 10537361557)) (node (lf 126457193447558) (lf 6125057704176870785044) (lf 126457193447558) (lf 126457193447558)) (lf 8658034753) (lf 981902379597906006))) (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 945864779774967878) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 137453652033690) (lf 7453367401470543560740) (lf 137453652033690) (lf 137453652033690)) (lf 3506497)) (node (node (lf 42334217805837) (lf 95663149137960) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669491) (lf 9002758780282980319240) (lf 135802102669491) (lf 135802102669491)) (node (lf 8255283307) (lf 9002902918560800620594) (lf 8255283307) (lf 8255283307)) (lf 3375481)) (node (node (lf 5838921751) (lf 136347495530540) (lf 5838921751) (lf 5838921751)) (node (lf 12550840477) (lf 7231862344203410636812) (lf 12550840477) (lf 12550840477)) (node (lf 70926621122617) (lf 1098989367538286666) (lf 70926621122617) (lf 70926621122617)) (lf 119859854393384)) (node (node (lf 1269911) (lf 828737104602660872) (lf 1269911) (lf 1269911)) (node (lf 128657491845314) (lf 9002776801278559600660) (lf 128657491845314) (lf 128657491845314)) (lf 3440913) (lf 1116978477548142608))) (node (node (node (lf 13221666949) (lf 85764860084252) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 7248609375) (lf 11745452175) (lf 11745452175)) (node (lf 778327) (lf 90167201988644) (lf 778327) (lf 778327)) (lf 3195211)) (node (node (lf 5301985295) (lf 1116992771199516712) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 7453313342881852227592) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852679251) (lf 891813887463702584) (lf 7852679251) (lf 7852679251)) (lf 3383707)) (node (node (lf 84122774184073) (lf 864790090139303988) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 9002812825677532119052) (lf 516143) (lf 516143)) (lf 16980599019) (lf 963877534721294388)) (node (node (lf 1351843) (lf 76972794044428) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 7453367392674450538516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3490077) (lf 5234851856))) (node (node (node (lf 13356032135) (lf 85767141818396) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9002641686692668473352) (lf 1482805) (lf 1482805)) (node (lf 1925315) (lf 882796793409601574) (lf 1925315) (lf 1925315)) (lf 3408215)) (node (node (lf 10403094675) (lf 5637783592) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 891787499989942280) (lf 66524279021593) (lf 66524279021593)) (node (lf 68727329169461) (lf 7748524331441874059332) (lf 68727329169461) (lf 68727329169461)) (lf 107212584615960)) (node (node (lf 10537361547) (lf 9298023804341949300790) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 891789698207891468) (lf 1630403) (lf 1630403)) (lf 16980599029) (lf 1116999922857476160)) (node (node (lf 30239724216359) (lf 882795693293994020) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995624981) (lf 9002956945263654748180) (lf 51132995624981) (lf 51132995624981)) (lf 3326247) (lf 138546787221520)))) (node (node (node (node (lf 1204359) (lf 83568521216024) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 101161445851192) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761433) (lf 7305712384087305895972) (lf 1761433) (lf 1761433)) (lf 3506487)) (node (node (lf 11476770955) (lf 102258474057768) (lf 11476770955) (lf 11476770955)) (node (lf 16443187381) (lf 7748371176069194350600) (lf 16443187381) (lf 16443187381)) (node (lf 7047274567) (lf 93465736970282) (lf 7047274567) (lf 7047274567)) (lf 3178861)) (node (node (lf 86321931657349) (lf 1116991671687872556) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824091) (lf 7231790286609372577804) (lf 12550824091) (lf 12550824091)) (node (lf 7986667575) (lf 9002956972751445442630) (lf 7986667575) (lf 7986667575)) (lf 1116999920441557020)) (node (node (lf 270363) (lf 1135024762163740748) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 7305649324896429572116) (lf 7047012361) (lf 7047012361)) (lf 3219847) (lf 1135043458626453624))) (node (node (node (lf 4630618117) (lf 864774696439644184) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1098987168514957382) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605909) (lf 9002893903664964468772) (lf 68725718605909) (lf 68725718605909)) (lf 3227973)) (node (node (lf 81000834017453136196747268) (lf 864790088797028392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617327796375) (lf 765686710423339016) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846250187) (lf 945853785262669874) (lf 16846250187) (lf 16846250187)) (lf 3506553)) (node (node (lf 12282159251) (lf 810743596075876398) (lf 12282159251) (lf 12282159251)) (node (lf 16980123829) (lf 738667311950757900) (lf 16980123829) (lf 16980123829)) (node (lf 13872528070710259417144) (lf 115455969525842) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086851116)) (node (node (lf 1564823) (lf 74773166784520) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 7748434233061047418900) (lf 51132458688581) (lf 51132458688581)) (lf 3178773) (lf 98959536488464))) (node (node (node (lf 2617319431) (lf 85767007567900) (lf 2617319431) (lf 2617319431)) (node (lf 1573038) (lf 6051162634893771505672) (lf 1573038) (lf 1573038)) (node (lf 942183) (lf 1098968476817391652) (lf 942183) (lf 942183)) (lf 3391821)) (node (node (lf 9346855575561) (lf 1116994970222805032) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772715033) (lf 828737105475076104) (lf 31339772715033) (lf 31339772715033)) (node (lf 16846332147) (lf 909828286778523704) (lf 16846332147) (lf 16846332147)) (lf 107212584452112)) (node (node (lf 10268893321) (lf 1135006070465986612) (lf 10268893321) (lf 10268893321)) (node (lf 1564847) (lf 828739304229896204) (lf 1564847) (lf 1564847)) (lf 16846315707) (lf 107214598144054)) (node (node (lf 1351717) (lf 765693306889125908) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222141603906) (lf 882786898073387028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3473695) (lf 95662612267024))) (node (node (node (lf 1677860873) (lf 783712102170083356) (lf 1677860873) (lf 1677860873)) (node (lf 29140480991253) (lf 6567707497755597504520) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876069) (lf 9002956955159259398182) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 14161207443) (lf 119852807913512) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 909801898767892488) (lf 136901614297269) (lf 136901614297269)) (node (lf 112434676543674628493180980) (lf 909834883042984004) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 89620398833688)) (node (node (lf 14698111115) (lf 102260219150394) (lf 14698111115) (lf 14698111115)) (node (lf 5704884293) (lf 909804096717406220) (lf 5704884293) (lf 5704884293)) (lf 1056879) (lf 117660831105100)) (node (node (lf 88859811120682653817520134) (lf 90166933577764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045637) (lf 81371109064724) (lf 64327672045637) (lf 64327672045637)) (lf 3326251) (lf 702645109854011416)))) (node (node (node (node (lf 1335435) (lf 783709903683698712) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378424328) (lf 891820484734795844) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51133398278219) (lf 9002812838871671652388) (lf 51133398278219) (lf 51133398278219)) (lf 3440955)) (node (node (lf 11476885643) (lf 5637505064) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 9002749773083725561864) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577781927) (lf 7305793456577180106802) (lf 16577781927) (lf 16577781927)) (lf 3342701)) (node (node (lf 702645114753925252) (lf 102259682132012) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16845856923) (lf 666609716838957068) (lf 16845856923) (lf 16845856923)) (node (lf 16712130743) (lf 108858899759174) (lf 16712130743) (lf 16712130743)) (lf 107214463729704)) (node (node (lf 221207) (lf 138546787287118) (lf 221207) (lf 221207)) (node (lf 180326886834184) (lf 9002749779680795328532) (lf 180326886834184) (lf 180326886834184)) (lf 3326211) (lf 83567984181264))) (node (node (node (lf 9463472261) (lf 83568118824984) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 111057922941002) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 68725718605853) (lf 891802893152731172) (lf 68725718605853) (lf 68725718605853)) (lf 3162439)) (node (node (lf 9463480452) (lf 963869282075574312) (lf 9463480452) (lf 9463480452)) (node (lf 9076653869361651925158) (lf 7231925392399170682888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68726792478765) (lf 1098976173398786098) (lf 68726792478765) (lf 68726792478765)) (lf 3375485)) (node (node (lf 1253401) (lf 95663149383726) (lf 1253401) (lf 1253401)) (node (lf 138551351525556) (lf 9002758782482003574796) (lf 138551351525556) (lf 138551351525556)) (node (lf 16712130745) (lf 134148204068956) (lf 16712130745) (lf 16712130745)) (lf 107214061273134)) (node (node (lf 4362346525) (lf 666609717040283660) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688525) (lf 7305739396888977145876) (lf 51132458688525) (lf 51132458688525)) (lf 3375385) (lf 5100601360))) (node (node (node (lf 9597689991) (lf 981870486713860124) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 6789032397843495747592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990885) (lf 9002812839971183280166) (lf 1990885) (lf 1990885)) (lf 3440975)) (node (node (lf 1224996691971784716) (lf 1116998268757737512) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542169) (lf 7748515291257270468616) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577880243) (lf 945857083797553208) (lf 16577880243) (lf 16577880243)) (lf 107214597963792)) (node (node (lf 12416393365) (lf 1116991671688134708) (lf 12416393365) (lf 12416393365)) (node (lf 1441222253865320480) (lf 7453367388276404027404) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 9298289549712696230074) (lf 1135014320695902262)) (node (node (lf 88255274414891845003001860) (lf 909808494965243924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222074355730) (lf 891794097059708948) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3227941) (lf 100060658843664))) (node (node (node (lf 83572078723204) (lf 819740899189112860) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325255864357) (lf 7748299118475156291592) (lf 64325255864357) (lf 64325255864357)) (node (lf 7047258149) (lf 1098969576329019430) (lf 7047258149) (lf 7047258149)) (lf 3178845)) (node (node (lf 7748434236364146507923) (lf 1117012562409111592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280857) (lf 945830695786921992) (lf 136901614280857) (lf 136901614280857)) (node (lf 139104933028069) (lf 945863680867319876) (lf 139104933028069) (lf 139104933028069)) (lf 963859940656201752)) (node (node (lf 15944730714125) (lf 1116998268757835840) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 945832894541742092) (lf 125357547602052) (lf 125357547602052)) (lf 974959) (lf 13086916686)) (node (node (lf 819750800901554310) (lf 882796792805621798) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761367) (lf 6789149506826970382372) (lf 1761367) (lf 1761367)) (lf 3359023) (lf 819738698689347608))))))
set_option maxRecDepth 524288 in
private def p19905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d636786748cdb1b3c336465b8d9e196a30dc6cf0c35183e367860e8d431a8435346838d421a0a30cc6a10c311a0635686808ca31ab432845a58d5a1692346c6bb0d19164635d85908cc71aec33145838daa160a349c6d10b051a4636985828d1f1b342c144598d1e1162346c68d08b1176634984588baf1a4422c41ad8bb206b22e9c5d70359167e2e981ac8013167c004459d8b3a00222ccc599001116562ca80088b231644004431186960c42189c34b0625108622684208807113c2014401889e1002202c44f08090f4622883d0874f0da41d343ab86d20eaa1d2c36907490f761b583dc86ff0db41bf4de183a237826e6c3731bc907ae0e781ea83c7073c0f141fd896a3732069c0d303f936961b88da49b4f0dc46d34da186e236826b6c3651ad9360e2428d829c0b01946c34d9d869636726d1c3711b45380e0258d5e9c03013c6b3425386ae094a0f2c1cf03c908b60e9822c8463074c118422f83a608ba1bdc36d06f50ec61b883b0875f0dc41d742bf86aa0afa161c35505850b161aa82c487c70dcc1f1432786a60c9a102c1d1040908060e88200840f0744103423383a608ca132c1d504c909a60ea826887cb0dcc1f241ff83a207fa15ec35505790b061aa82c084db0754136426783aa099a135c1d504d508d60e9823487230dbc1c8438f86de0e3a1c5c36f07150e361b7838c87670dc41d943b586e20ed21f4c37307d12dee0e98b7a853f123c14f41e9839e07a26ccc1d51b3135ce1aa8d729bff013c1c04db381ce09746d981108b871ad42e145d58baa06b22f8c6b50be119ce34586728c271ad43094c718c761aa25d1cba318e137f62dd86a89bf7127c2a14df981a603440134c6d802611840f34ba588d2006c10143e786e60f9a5d1cba3174a0ff46364ba387ea0fc45d14df7837e059c0c44df587ea33f26f9c3fd07ea33fa2e8c6330ba137c60b5854b07aa10821bfc04506fd37be1aa813305791ace35a86b29bdb37b46f7880105aa1ffa6f7c2ed05b623126f6c2ef05b20bac4144deb80c6010403e4dc38922370a6f3cbf51a0e0fcc69a4c778b0a15c21f3c4e507cd25b64b68de698e32ea463b83f318e10f9e07e83e69bd306bc0b145f78c4a17da4b6c96d05d20b4c467496d91be0b5c4b64de7905e201c168883a9bcb03cc1f44de38026006c03e4de180c608126efc49f0b1109760e6825c9bbb0dcc07983e69bb70dcc1f3476d8e521bec174876c9bb31be4174876a9baf01040ae80829bab03241254dd388b207dc2d0869296f712ec051823296ef072c045822696bf2d7c5bb8b6307722e125bbcb5f16ee0edc5b34b77877a2d7e5bd8b7707862d7a2d1c5f30b4537461df83bb1a09373e01b8dca9b9b072c04882269b97120c1bc463b8d1218ea0f4c49100a207a26e4c0e900720a0c1fa86b70b72043a2ddc6890b75078e02481e283d701240f54dc7852e15040af80870a120ce41844dc58c7a16f631285bc9b8701440f34dc195f62c1c1f88ae09b7f0f0c1e28a6c9b7b36f41fd83ef160136f657d83f5160d157e23284670abd36ee22e845f0abd35462508d509b7304240c44dab8b0e16140fd82c5036a094a0fec58703fa094a14fc1cf053e36aa6dbc4850966072c0458d83044a36d62f985da9b67181c2db4db1818a16226d7c253013a0eca6d6c0910449181e35d86069b5701340f44da99b5212242428d0c9b5330d42408c36854f0d341534da781320ec26d2c17302de0ec22ffc6cf0bfd172e36185ca818b153c2a684748183030400680c4840707441014da381320eca6a8c1d11aa1368604c83b49b3f01240f34d9d8a9605ac188455b86a6156c2c44d9b86a615742c44d9989ca03f41344d9785d20b5c4b44d9588fe077a6c9c03f0179364602381930249363e2a985889b1b1a642ef4d8b843207726c4c567079213226c3c46108b60e3a6c2c56707f613da6c1c1c7006a08f40f04d818962131a6bfc03f017d35f6259823b098d35ee0c681b89af30c6c0dc4d778c6e1a6635686989aeb06440dc459b8b361a9c27b4d738a4a04ec160464d8c9a1aec31a437d804200341be4d71802a00340404d6f8c9a1aec2ed4d6d890e00ec1fe83789ad70fd407481108d6f122414181e08b73178435085b88d5f14dc2e3868b0d6d049e1a6812b0a2a0aa429b860f0d9e1aba090c551085d021e093800f02410216043800b010935a61b884bb01460eca077c097049a08c2076c0ef01da06e26a6c1d5052235322f7c13305ea058a2d0c5a10bdd191634486448c7f1aec32645938b2618fa2f9c6bb0be5359e1b6837c8007000c00084b30449359609a81b88d2b073c6b246678b36199a2cbc5970d29359614c81e28c83165c32046bd8992193435d86968bd31af42f4438186da12341c04d63839e078a6b0c0f10249079e0e781e69abf0db41bf4d599ab22cd22f3c6bb0bcd35760e781ea9ab703cc0924d5989222d922d8c6a30b61355e2a88d5582e610ba6a9c0c901c135460378204835306a40d08549062615b4287c61b0d9e1afa1afc34906bd036605480d88a13143c22f85089a9f353c17082c905ba233a6a7cd4f12da0b2c46f4d4f859e0b944624d4d81e2136c1344d4b87ee0fac67041dd838e07726a4c3d50eed351e033806b037135166a28d47005600bc5874d479a8a29c401a8a549a8b00b4019803914ad) (ReplayFast.packedGroup 6 0x3b960e1835c9dc7163c29986b90c620d72047c3c30d45016e0e4808f00b60022770c45d08da141276fc5e703e93b7625984c69db7005405f4ed986f235dc2634ed780ca375a76ac53109e93b4e007801d01793b4611e81dc8d9f12cc3674d8d9b1a131a767c00b08b6357a34ec4911b3d02ce059869c9d9b018c6eb40b38b4e02ca765c4d91bb53b2613f81de83fb12d46e481fc9d8f002c0f34ebd86a60d541ab822f1d7a08b24bac2d112e93a4e74988b48a0f11b4283459d811616722cbc00b002e048a254c597095102ce04580b29d8b00bc13c86329d373a6c3684ec388ca0eca760c5db0bc616442dd80a702213afe33485e28b3b16742f14ea1807209f40a18ea09d7b119400a82069d77005405e40b7811a178c2d380b69d73101c75bc06507213ad6246837a9d67023405b436786ce125c34644f38bc21a842794eb18d321312302c5a50165160e30285829d5f123c0f34ead86a60d5c7514eab845e08b4754c45d001a079a753c35706a2095a6fec10f1bfa13d2133c4db04cd3a9604580b68b4b16942ef4ea3812e08b2750c10f0b7218ca74fc039021e16e40ef4e9d880e377274dc6a10bc13a66246837e9d2f134427a4e9589b23732749ce9305a20b5c4114e938ffa0b4c45b4e918086123c6ae4e2980c607fa4aac1c512a9138e71481dc89bf138c26f4e8f815606f40c54e03891a380a721c0cf1c853a360bc855d085d3846708835c9d17148c1624e89844638ea743c12d0a26100a742c51505513a0e09d84129d03144c2994d2996be1b0c67b83c71a5103de07d80f7037138e62c68547087638e273fc35302e206e273ec0771ca536e60b484391b71174e2e980de9ce339c40ba82649cf7015c0fb4e7980ee052a738cd991ce2099a73bc4b9046539d608181bb031139ce2a3856c8c2f171c30b4e7189c610ba09bc137057939be00280b69b3b096c6ce4e6d86e60dc42164e6b89de04245fa4e319c62197a2e6c0e10b9a0622734c9490315399e2e786229ccb057c0434e638696186c2cf8311025209641604e618b3a17d272fc0451acd39762e1862b06b9396e2e5818a9cb31174236850a9caf123c0f24e559ac60794006845d0461108e312842286bf0d7c0c585cf0c5d05b60b6816f004d394e095814a9ca3037c32cc5b50cb1393e2da864a9c9b13646ee4e4b83720adc12945d38b62174a32ec6770cb939262d4869e9c8f196c1e74e458746390e26583ce89bf137c2c44e41899609222cbc5970bb938fe01b80b6873b19241ce4e3d8192037a71dc1670a920c4a71cc35f0ada1a9c3144e37838a02b44aa4e35822e044c0134e3384460c4a718c671080938be03b80e09c5b012c6b34e2b8b8616ba714c5e50c79389e2ff85aa9c2706d40b14e0b8a960e8c21149679c12052a4b2c0cf07a1258e2ae843292bf04cc160495b808e02f24aac35f1c22037a4a8c6750b91252e2e585d49293174436549178b9a037a460c16b084521f609982c28fbb018c10142439182090c43e895112aa1f744ad8079038a032c07085ab0b62196c316835b06be0b442bb8949079e0f441aa83a3070625944b185510a4a162243ec243067221f4196894b02ce245c46089550fba02bc0de807901c616b42e58e0b0315090e121896692730584042424391821f744ad80790196090c4a8858d038a384a32bce1106bd090e46089550fba256c065865710fa01e419589171296130405680dd0b5a17ec12182231271195e03c8447037a02ac06d85ad0cae257c48b4e258b1a0d7a4afc4c112bd388e0b984309c4301e40704e1f89420e4270ac0791c293876242823d1b06386e6c684c89c3305e42ae84309c2f04140c4495f87960ddc4af4e158196384e1af80e11c2316cc3174e0f82ce062a706c5510861382e221895e8b8306242e585c09c13171c3174e0782ae06e26f8c153037137b61c1839c9bcb00fc6eacdaf010137460b4854707aa10826e7c65b0b5517362d885cc9b97199c31c4dc98bee17626dbc0750152038a6d7c05f00c206e22ebc59d0bad36b60d686909273095449c407d802a01f26cac0cb01c136260218d629b0b03f4272826a92db002c00b81248dab0d5c2c446d386e236ba093c2db024d1b462408d848d9f12046c440d9837a0362366c44d1be11b0e1e08dd08d830f1c6e746bb8a9e162235bc34f1ba91ad66f6896c8d5b071c6e446a386ca372a345c23d1b6d1a2625a8dac8cf700e435b4633838e36521d6c03f010103be0e980ee84930d3c12442278396089a114c1cb045108960e5822486d30da41d642a9869a0aa20fbc1c903ed07d60e481f484970d3c1254247869e091a1d4c36907510c3e1a5830e83bf071c0ef41db838e076a0f0c1c703c1097e0e6825e86bb0d241ae435b86920d6a1bcc36506f10f6e1b583da87130d9c1c443d786d60f5a1efc36b07bd0f661b583d88847113421143cf88a20f3a318c6330c61181631986048b6b18cc2da41ad8d1606b22e7c68b0b9d198634586608c4b1a2c33d45b38d1616ca2e3c68b0b8d002631280088bcb18942f245a98c4a16a2305c6250c151676344859c8d0b1a2434245a78d12169a334c6890cd1180635186008bfb1a8c2fe460d8d6a1832338c6b50ce1192635a86488d4f1b0c36046778d8619da32bc6c30cad1876361861c8bf71b0c2fd468f8d9e1a3a2cfc6cf0b3d)) (q (ReplayFast.packedGroup 6 0x13dc27a84a5097e116202dc283099e016c33586630bca1a9431984a709e9016e35684cf01d20f6c1ee83ff083a0e441da8af115ee02341c38bf68013133c074845f08ba11dc22d85950012016c141860a80b7133c074845d08ee116c066827b00b616ec3348d6b030a0e5c03940cd88b60e5c1c78c1680b71aa402d85b70cc6177202dc6a9099e13d429585310a52016c27b85630da203a41b58d6b021e05fc09f81410306199c60c8609039a0974066825e83070f6c1ff841a819b129c18585ed019a126402b81f508b209142598235182103362fa82a90c22185430e8601062612cc11d808b08b208942cc8495019a092a02dc4cf01d20dac4fd89f9183a09ec0fe825d04be168435484f709ea162c2a4852b0bba19ac2de8d6b021e060c0bf8185028215b436286c90c2606b40d4805b0a620aa22d0c5bb1ad6061462741fd8c12181c33486a50bb9002623b845b0bb2002410d821303fa30ac5578c0883fb084c10d84cf01d2117c22e847708b61aac1cb81fd04d6168415582031846091412683911de2302c1ff8c25039608ec34483db0cd217d2355c45f08b609a410285a1850e2ffa0fec21304360e5c1b585a10bea19a41ed83dd07fe10741c883b503f9168618580a70d560aac101824d1815002622d84770bb2133c074845f08ba0dac004826f050209a413585a10cd60f6c1ee83ff083a0e441da839703fb0c2c6118c4118720aac18a83c11806303c3b98499047607f22d0c30b054617dc2d085e90d560aac61580a7062a302a355c30b1812029c18a8bfc814f12cc11d8b7680e70f6c1ff83911879002622d84770bb2133c074836b014e1a9435486ab0cc616ec1ed8d6b021e0ffc0a18391072e01cc61182870011029e22d84770bb2133c074836b09ea14c42ee866b0b7a35ac087818500e600241438c268013254c3a580a70011177626780e907b60ffc1c885dd072e31022eec6d1072e30f22ecc0e906d6071c14182191575165626780e906d616542ec85dd0c1708640ef85db0bc6178433185bb0d422eaa2eec5dd0c16086c1098b2d164e2abe15582048bbb133c074866b0bba0f6a305c36b099e176407485bd0b42043c0a18b2d1dee0a8c1558b270bd3126473d45d984de0a0c140826904d62cdc59682a305560c545938b290392126410980570966374a2cac59504f60a0c5954595899e03a41b58595042608645938b2b166e081410181cd0546093412e8b290c0e182c25986a50bb2129427a45dd87fe0e441cb8b308b2b133c07483970b2a0f6c1ee83ff083a0e441da8b6b083e2dba2cac66b0cc61794352863309ee2cdc2b38b3280b303a422f847708b600a4007800b00b22ce453782190b2a2d3c269827703be176c33183db07fe0e441cb8b748b2b03a459c82191d422d6c5c68595050e22f22cac21904de09a413582a305560c5459f8b4b0932015c11c81f70bba077202cc0e908be11dc014800f06d6016462b8b0d038e08647508ced155e32fc583826f04d209ac15182ab062a31fc64d849900ae022c0fb85e90b292c1e62b81c7161a2aee59081de955f0864074802904ee077c2f185bb022206146a0405981d2117c23b8029001e016454f8aaf1b06178c2dd8111030a2c1a557c23d04de09dc5648c7304d62abc1858315041a3bec55d4c7384de09f413482ab15b1016622f845d08ee116c0058059072e0e3c621405981d200a4007800b06d6071c11e821903ba3a842ed8b2104de09dc63a805700b20e3c63943a987820ea2639ccd3195e31cc649c2ab04d131d633185e70052003c006800b06d61644045808d1ab209a413582a3072e324c1c883ff07b60f6422b841d03ee0ed463a82ab19b5324e18a8c929ab300340058cb5076a10741ec83ff0722311e1cb8cae9643178c2dd810f00e63b04472438588be11dc014800f06d62c8407483851a8631545c58b0b047a311c2cec1c70052003c137827704fa3bcc65e8ceb055609ac63e83150416015c64c859d03b9311e07480291b06178c2dd8111030a34fa1c2c0e908ba11dc22d8029001e0034005838518a62c245c48283188e133c0748029001a002c1ed83dd07fe10741c883b51a3e34b402c808d17ed0e1626780e908be117423b845b070a35645358e6107ba10741da8b79083e2e0a730c283188f19ac2de85e5021e01ec0ef4bf78506071c26780e906d6164400485b70d4a19ac5d5c10f09ea0f6c09f8bf6870b03a41b586ad15360e14137827b0502306c614826904d60aac1858315180e304c0e48057096608ec0458e6116ed0e163568a9b099e03a41c283db0cc61a943688c4c870b1ab426780e906d60ffc1c88c3f00b23be43b9838517560f7420e83b5188e023425885d6975719ac33185bd0d4a043c27a813f17553be61e48c4c9deb16f408746ad899e03a40e3823d05061ab433d813f0bb6178433186a107b613d45fbc3ff175714a420d4b2197ee2fe45cd8a8316423be411e826f04f209fc77a8bb9178e09ac155830b062a2e9c5d5820b1df712cc0ee8db516ed3be62678d830bc21a8427b856717e13bde14382689deb09bc13c826917713bce137827704d232f2741c5251d053bc622e845b071e3bbe00a83b28d7b023425883c10d7a0ea2776c035005e29822eec5e90bb93bae00e80be9dd3150414b850886bf06fc1af42f1854a0bc2773c6310d71) (q (ReplayFast.packedGroup 6 0xddc2218b62880b04b42024b3782562cda218c431085605d46ed44058706144c2024b9796262e6a58ccb19172d30b61cc83971859383e01e83789c1703e40dc4deb96122bd41e08a6a9ba7126c1c44dd187721a8a6e4cb0d0e962a126dbc13b058536d601e81de9b233b7c2ed4d6f97122d9c1c98b729a3f2c2468483951a3d1a7e75885de80071a5c34f85f30bca000c0ee4cf999f20f0c6934cf381f233ca2d2c0f707d1000601a80010b4a07721c2c1d7070a2a1c13b8ac8833335bc1d5414d807207720a4c14d033205220d4c28d0351310e6108a8f073230a260bcce915ae0e646654b9798862e5c13d8c169b1f0a4c6c44c4982f20c9a05ac0b5189230d41db8c4e9b1701bc1014d6b852e15041844c7380d631ca357c5150d5e2fda6acc385153d34be1ae8ee70a6d2bce5798b0b07262b9a1a2c17902e60d12679c31704d5336e5ea8b1b17f1326e2a084929933002c75d4c7d85be226263ac2e7112531ce1588204926b159c49a40c3812a0644061407d801a01f21cec39d0cbd2286450889c98a30c6c11948a18706228261ec2db05de225261cc3830809047644a88a305b61fea076c0ed023930be1cb839919e502e628a8536816b02d461883bd185d02d61dc83c31889000605c80010169309604b80be984701941c7425f89a2039c12f4c1d81ce09720cbc58d032d30660de8db6980711ec76a44f1890213c25fec29d010d2fde0e08e7c97c3111473546d386ae1b4a583c0f9160d1a5623f869497bb00d47684a77807229da2cec0370b392eae1a98d8e8753071c1d444a5806e12925ccc0cf1c892e360b58e0a971710e46e84b4b84762d2a2fac02f0be917a610985e896ef00f477646c1837e3892344c3650d81072e0e586888cf7071c33d4b6b867e0d1c0b883269697022c2598224967f03b40924b398082057409142f1841209c41784b378a2a0a9a595c27d05022a7a594c06d07192c8603481b896370fdc1fe8bf096332c6413c827717c52c665d98283195d2c4e5898cbd05062ee2589c27904ee2fe2583c1b30e03137c13546ff8dfe1c0423a46658d021992142c25b0509108e04b8232832f10ec2a38e731c721b240cb8422922f06fc05480cb122e383a12ec4d104b92aee247829b03c929de13e81de94eb00fc031807e94e700fc4fcc06301011dce14d8e908e97071c33d8db50d11191632285e28da3064c4ad46cf8086079a362c193010d1ab600b82688d570a4c0f446958432077a334c0f10522364230ac26f1b21056e0ad8dea8c23123c024829b1ab9182e14c81e28c130b7c72e814689e3159c27845f786ca0fdc2ca8d770d8117360de85cc8beb11fc6c545ed88fe07722eec04d0d2917660ae80848baf03c413545bb88fe00d40f045b789b603c4148826a8b4308ec752459b8b3618e22cec3bb06f1166623382688b2b08ec367456d9dea18f2295c4db04d513d6006845d1abd07ae24781ea89c70c5419e44bf807a138c1bc44a5878a0de224cc0f1024512560678e4088ef03cc1f244598526079222bc28303bd107e032838c87ff120c76c43db80de387a1e9c0f71bb50ea611e867a870f08dc55c4385870a09e413d8a70870b29dc1418a8c86d701441bd41fd86c20cfa0fac5510855060e232820280b312ec1da405180960114028804f005200341ba83d3091a002402c8dbd00af0034014805900ae0fd41f78b8680af0034014805907de0fd4628800d0052016402b83f507de350202bc00d005201641f783f500ae11dc0c18219005208f40ee85df0d32043c6954183872e0fd41f78ef11a39015e074845f08ba11dc22d836b1a8631545c58b0b047a167400581fd1b06176c33185e7038e03a4014800d06d6060c63e80570b22022c0468c991a5e0ed420e8385048a07d422b849b07be34841ff8390870b003411841838016060a0fec20b18fa060e1018245049a1a2c64c405980b22fe41f68bf080b3016454383ed150103360ac81b880b3117423b8059019a060c22e83b307da2f920e6c173086503360668bfb07da2fca066c0cd173e0fb45cc40739b1a077202ccb2507da2c7a004c45d08ee116c014800f001a002c1b58385001201640398b23161e2c940e384cf039a176c33181fd163612c4346849716320e441ff83d7083e2c7a0fec3b5083a0f5c1cb83ff07222c620e6c21908be11dc76281dd0c662c4c11c826f03522c42039c45b00e60e3c1cb8be083530c54135407388ba11dc22d8073072e0e3c5cb407380e603340c1c3b317d105061cb8be2819b086411e81dd0bbe1a640874073843208f40ee85df0d3201cc066810f89620f0426340cd843223941e48be480e7133c10c823d03ba178c34285db0cc60ed420e83d707fe0e441cb8bdd0ace0f24224405b811a12c41d4405988ee0dac5428a71150e295426780591b06178435084f70ace2a0202cc1c708be11dc137827904fe29dc53c826904d60aac185831514e629d424c84b31b92029a004c45f08ba11dc22d8029001e003400580e900b2133c004805b153a295c039866b0cc617dc35280cd04de09ec546826b06160c540538a8a819b2a7426786d1153101ce1b583db07ba0ffc20e8391076a2a4c54a8497011a12c41e08773070e175a02dc4cf01d20dac02d8a6d00e60f7420e83b514ca107c53440738506071c33586670cc6179435286330cf6) (ReplayFast.packedGroup 6 0x10e40b485750ae60f5420184210cdf19dc3374f558aee10544738e9111c505de0bb8f549eb302741d94e699cd215aa6aac44f1111135e26b84d91aa93d560ba80268d5f0b6c357496382f2258a75cc451089a267237ac00d0de912d61268d8a86d3272c7aa89c7134a119c75c409188a2113404884b506d13d1e7a78f471ea13b2610b8ec89eaf0a0c34a43a788a211341d34f55939626fc74e89c69ea311347a843d7889a113c26783d68ccb113422784cf07da3d5433283d69eab11342b383ed08913d4e00b8dda9b97113422783f1099e372c3514f518ace11226e5cdcb07ad3d3e228844d09620e927a6c21714ed0e9e04683a69e97061422543d9889a113c07483d89e930e9c7a3c63f0cfd3d160798026875712c41d54603819e180a4fcc04313f13cfe1aa851f0b110166051805880df01bc79f4f438a3a150a775c00f1dd53d06008801f017d39de6a38206972b2e5414182791761322e7008194991332246458397156530fe0d280da985b39dc6168c3e9e7f12841c74e7795362a441c98a929ccf0c7473b4b95972a09ec60a4bf3971a2544747479782ce38ec7338e8e89d713ac3c6879709da1d4a275ce7b0f1613ac3a64be797e62f5c1db8be69cf713a473d44dd89c213742c44f3d9322254c275898e9e77260c1c1898c9e7306ec0de879e8a1f162c2a48e3b0a1e15aa26ac4d709aa1622740c1c50b1e3a041ae418b837a02a40c543278aa60c9a710c1c51c4118a626581ef0d6d172e2e5862906b53cde28d851908e93cd61ae81a50c56170c73c4e11838a384229bc5130a6d3cce0e280751c2338440704e79838239e2219c04d1ac50f861f084329e630e2c795c49d0b113ac67588f2a9dff3bfc6694f2f9aae154472685709e5b0fac1fb8d389e13045c08983571bf206e40b78e349be73c246f98cda9e57090c47c84ef12013ca6034838c9e4f088c33046038996390c301824a9a6b10dc1ea8d348b0711441a784cb0b06092a2dcc13302c5042e01c81df0b72042a792cd0307de33fa784cf091a15195e32b80e29e47019404042a7896e0eba093c4a7024d067e31586270c26186c0cf82a69e4304cc1844661892a390c301c6610c053c7e24583f301d23a7a783c48b1e0d2cde16d8b3692cb132c4b24695805e1a525eec48517b9098e29082629c4715447114db78a4a36da6c5c4a11b15392e1ab8e4a9e270ba44904c299e263c7c614897e9e3f0b44175897098530b644b448a184222282606cc291e3e30344bf4f1f85d60bbc41b4c0b847a302a602c211042e3012632cc6519c608346134c0d85d2210a5a1cb43047a08ec6064b43968608e45974f1d847608f46094c9798a6325c5c44f1b82963826704835a8d031a0431b4f1987ea2d82784cd3907e62fe2465c2d511952aa65548f090432082c63c4aa1956e08445504a5994d6084452c4f179006236c16988c69e2b226445182d511293c4e47588db05aa231a643c8990ff60bb44514aad990e2c241088aac990f086c1078c7a951730ac5ac8237190d296e52d823b047a2a2a603cc0718f6314c1058b08980f301c54e820d1559301e10c8c069e23297c1cc8b5094c7298c1c98a6a9a430e641ca8d2096030fdc1f58b0095532aa454c820d16053c3e59a820b16793c3652c820d14d53c2e59a8213164d3c266268213180930a640188eb05da236a603cc090426314a5e1cbbd17960fc45e14bff85d60b6448c4a8997fe2a8c54d8a8904222a3a551caa3042e08245554aa395462b525ffcbff0436083c10a8c0697ff319c5ff82131851319e10c820b18cd3c1e241847d18a53c1623f848509163422551c20d15453c0e78183fd07e63382781cccd07ea3312780cf0114f629fc1f88a869e033c041fe83f316013c0657383f515bd3bce26884f694b7296c11c8a56992f08dc64b438794da0e1c54e4e1b847a386a67dc4e51e012fae2418da88c432ac411c8a8e8c031884300849496bf144c779475d84461252306c6490c191bce5f583f117a5192637982ed0c911c0e1ca8b708a0314042a1460d8eba1c0a142c60d0509067e0cf83108d872d7c69486c307920f1467d4ee79b0a3a0a0fbc05d03ed385e2228e169d033b9c7404f0181fa0fa277fcad9072a333277eced508253bee08c81629ba701746e94ef9807e01fa379c64905aa1bca3b7c39316311d763b782d30eb93bde6748b57078e332277ac0f3023d3bce2c78d2e9ddb00741354e7d89da39f44254d199a320e546814edf812a024c0dc4ed98016003406a4ed580d20e3a718c09f03711d561c18e308deb007408f465f802a0e3a324c6f505b61d52200c1c1073701dc1c1812d12ca197c2e186490ce205141cd83f30801098e17a82629da30b7c121413985820afc09c8202929311144a44e618b1613a4299426384c6257a61fcc3f072a30ca29cc0cb1cc114d629c85750a693b160b981949d831524274856a9d7703540dc4eb189da13ac47d4ea1933213b44ab465d971a19745cc4e91819e39860978e609cfb13a42758826929315ac4a481889cf713bc1214e6b89d613a445e4e618706145c718439f894e0e7a722c491091e3432720c44107970ddc1e54d5982760b1262acb1316320e5c1c24c1b825e100a5cbc2fb0a852c4e5898b97183631521c2c3851ab1306e13d8283183538e6196833704d538c671883d09c3f)))) (q (q (ReplayFast.packedGroup 6 0x1dd4371870d1d420cec19c87490ed60b84276858f1c223a0403b8777082e1bda0c4c771017300841858025017205f40bd877b087a05ac226834b003606241a8825501aa06e40948305171a197433e86db0ba23a3a182c6e51cda1d020c4c021002605f405e843d06da0dcc3b583050312104c372878101560ddc1ea8b60882710f41d18b8d0cfa17446fb81010b9d0c1621e816b0efe2fcc37340b98ef61ba405c84350e220ce439c876b0efe163c37380cb1c6d02e63bd830b060a02e465b876b06721c1c32e870e860b11cc012846100260dc4388833b0a1609ac6ae874d0efe0e8c6598d2b04f2311205cc6e906b21dec1b783730c1a104c33e86b9060a2e3436681290c4a3a0c20b86490a6618ac2e186e90b1e0db41b786fb1e060ddc0e1814b177202e2299c6e91e0e1bea209c78306b21ba41b7837308363a0c32486310b1e3c3c77286fa860b1ba42c783590ef60dbc1b986b90c4a3a0c20b84130c92144429984e719560cec1824783882e18961b6837306ee3c3c67e83d50f0118363bd836d06e6183420b871307aa0ddc67e460d804a004c08f85cf07461c3a2e7c36d06e20dcc67b8d2507e62f920c4c76b037e1ba42c7816b06de0dcc74184170c1a0d7431785cf0c4a06245c681050df51dee010836d00260dc405f86c30ef11c5e1ea8c1a8dd31dec3c1878b0dd2322c78787928dd31e2c374802106da004c38b80bd1c3f02ac70f4f0f86da0dc421a83a306ee33da785cae115da0e4c5814f078b1e3b92773c36f06e6144c7734f0585c60bbc12140db8b56036a3c7c44f089a1e3a781c36f06e61d6474187809bf70dbc1b9812d025637ea773c5151bf53aee1b783730e5a3a0c3904eb18b1a3842750c0cb0ee139f6012801b0042004c37b4e6d837a032405585d29ca70d241a78cb70e7937f61b0876a9b6b122c6da42bf8a3e0afa3a1ccb70e850f7e227844d07bd0bc629482f0897f122c25f4073805e12140394dd98e5a0e0c39444c789620ee426347279bb21c9a0fbc49b03ed37ee3af8e830f2135660be802106da004c1b880bd0d85337e159820499773c2c10c8f0e996f09543b54cb186e20dcc0fa476b8ed632c40108013017d32c61b683710d8532ae1b68373198e33741f88ce6995334c41f98bf09943338c1cc8ad2991705cc7364c37888210d43ca4c359a062b845dcc39719e12ed6065877e8f0f0dbc1b9812b025a1d6c7418786824314ac6c280f9024104e628f82bf1bf604e2270c4e107c52ece7168c8a884b162421283e8972b2f1c66483f319bd0d161a2831f0abd2d9e24e85251d6d0e761ce89648ff32e543fc48c585be0b344624ac39dbe3aea425c2e7116d212628184928a0f117428348479e0a3c1c61a8479186520e61ab80d1014206e241ac1a1107120b61b58d66904f0b644a3479b904e1ecc03d879a904f01e403b87fa902f14946ac47f996ce30da004c3c700120f2465047a1872e2afa1f4c4dd07d11b1e04e83b0801338040048bb907921b1c1cb800907821e8402b8e0117651e867008bb480af3bc46af805180160034761838e801300240078d6680131fe43d080711b8604041e083c70792029402b881706f63ad46b3800900a232c202bc7f90f420f2440b87a102020f04052805706f601467788d6700a232dc1cb8ca880af01c46e18cb106f63ad402b8d66902f376c2038cbb072e32aa3fcc45f06f51e861e486c79cbe2b0a32bc26f1d6117f60e280a90cad16467738d72892b1174236850c86bf0b4c729425d87ee12920f9c60703921344073868d0b2207cc12e426d89be09b2189c0af06bd0c3e26780e91bf9066e128820283070c5c13640ef80823d12071c24d030603ba06ec0dd0336038a0d0c8050f42095440f80c903421fe403c8085102e02a406c85ab0bfe0304420884714da1254260884b04460cb441a41a184aa0684420424788b6119c28641a1902e201440f833910961304195833506c220d441385490446076412085f90bfa17fc30d86c706260c3c0d0825904b6091c124882d03da15dc15f85690a3e39f442445a589ba1692718c22d013638c25e1c2f31b6d07be7818bc2824f07bc0934e6b9cd6230a73dce7b04860bbc45c4e7b85c60b9c47546f99e7a39ec75046f78df21bdc0134e919ae6106a72ece5d1da2210a72ec2e105da2092646c149038639724ccc58d0b1e26625b3c1d7172a329c13b8bd8832f0e8c0cb4b439686323461a823716cd39262428d8d17b9364648d892105aa24ba65cc13306aa162443e82c505ea0c945834bb789963a42264c4b30991254604c8d7e8eab392475243dd81d20fd426783dc8cef19dc5dd83f1176d19de1fe83f3197115d66c881dc850b0a1430f4573886e1b32201c4391b722544366439b825215d42bb839b11b6163c475841511ce1efc47180cb0ea90e6e472839b11da19dc12a88ad036e06d40d784031aca15cc401439b8b1623ac3df839b03821064401439b84aa22b47aa839b118d3d562c58f5511d50e6e4728f5b11ce04cc1cd88029eb7162c20a88ea8cef0ce442b440391ce15dc20188eb0b1e236c12a88ad11c6106c7488133118d15ce08281bb02521efc03b80c91136051471580d88807239c20188e90832200c0dd81b7036a06bc1cd88ed024203de07b842189ba376a1cdc5770b1a236c12a88ad11c60e6c3df44038252) (ReplayFast.packedGroup 6 0xdbc103854115e607c40e48aef154e08346368a9283e30db45718aa5041a31b454841c9830e05a400d808308d208141c98aab039207c4584837315fa0fc4267837115ea121c05c852906c612c434686a509e22c0a103c1870026006c040830482d3061c04187210db2081c0b486ec840f00840958e79038217142d88d950e51061e05c84190696061c37640838172081c17b82fb02d20dbc1b98e830a820d243b581c30026006c0418021046a1c7c3a7812d00f63c6a11ac46100263574010836d06de08d431585c306960524616828315e508d63b581c304690d2e03d80770db10d2610380b9002605a400d808308c20bdc6ae836d06de1bb43788c2d03b21bba189c5b10c5a0d6a11ac02106b5081e0b48de306de0dcc741802108e611842378469046a0c4c37f86d70df601e4103431380f60c16010836d06de062c56542359bc600841b786ed0db2376403b8acc840f0e0c566418b959a0e4c56a4189872a0e6466840258c422b5a010c02102d21bb4012818780f21b5a012c46f08d205a4010846108e602e420a86ff0df60e0c009801b01061bf4012835906da0dbc56d83770e4d05a620c80b8804b02e420c8cb7174a004c163801b010200843768c6d15110086010802508de05a411a801b002604fc03f836d06de061c39186d90e3a1c6c03b8223156a2acc1c98ab6830f05a46368ba50036004c09f807f058e2a220b4c01b002604fc03f8025196e0d6416982e90eda3aec36c838300ee0084237836f046631b438d8ab5152608e4578414794b60e1a08fc399191d009601282d305d21c8408f802505d21b6208fc36f06e63a0c01282e906e2258c09f872f0e5a378c3958dd900ee0f5457541038a3e0b0a012c76b06560094388837306e2258c1b78cb70ed6062419580250652047c741878f0376051c17181030e5e05a40c58dfb0e8a1cec375834f019202a42cf85c9030d062e0dd8169087e39d42e4878706261b9c5da859e828f06ec1b9837112c60dbc741878f0ed60ca40c48cb70ea61d4439e8e530e661d3c21f8169025a1b74064894b0315047e3ad82d7059a1c7a012c76b0652009409f8013023e06241b9837112c611cc230836f0a1a051c7418207020e0b8c18287190e2a1c4c27783d517dd0c160128013023e11cc230850d17c21cc2103c7530e121d443a781bb02d22e2c33e85d11c2d051e239818908c21434012813f0026047c65b801b06da11a41b98269040e2e8c0a382cd054a1c2433b81051761051e239802504d20624230850d027e004c08f875f0e161d1c2778105177609c46ae8b9e824f13b41708e808173049c012801b0042004c18284170dee0dbc1b983051d060d2409380b90dd21d843ba843b0eae0ccc09582db0e1a06ec082843902d217040a34305824e1dc418281270eea352421d4305824e0c141c18776860b0d24093836f06e6344c3ba843b08720c121a4c1270efa10ec2a38349086e11cc230850506921ba42748a4d0696104c27583cd0b1611441b783730ad61afc34785130a2a14cc74181270ead14ce093877689d70dbc68e443b824e02e41b883730ec2258c3bc4413824e1dc21a4c1270ee90c4e1a4834f0e8507361b78373039a0fdc1f88d12839b0dbc1b98d1707d63472093c313039a0db41b88cf706ee049a1a5c3711a550c4e09380b90dd211cc230802100260dc41b981cd0696258c6588c8b0a0a1da427480bd06250d2e0e681270dd211cc230836d0696141420984e90a650c4e1b6831288271e541d18784869702e41a5876707461d8a1a5c1cd00420db40098371066602f469441cd824e02e421a8443039a32c43b383330e290c4e68383bb170d07362098441039a1c62093c7390dd20d2c2c781270f1a0dcc1b880b90eca258c3c4831306661c42189c169087a0c4a1a5c1270f1a02e43b28189865a1daa093cd5908e611842b0850506e60dc405c876512c61e2421d87110a8a0cbc27540b9824e0d2c05c818909821ce20c4c34b024e02e40c486e90b161c446458789087615242b988c10cea1afc73945738e22322c3c483a30efd15161b683711a5614ce2998d0681730d2c09384410dd213a42398461017214141b683771a0d14ce1dc8d4086971ba4093847308c202e4282836f06e614cc64587750ef213a41a58e831a6a1dda1a5c775024e14cc3748c8b0ef21d5c28a834b0eee105c21b858b1cfa0b6c73086b10d4e3b02299c1890e190d2e38b866f0ae5049e05c877d01720dbc1b981271d061e440c487190dd21e340e6834b0f2a1b341ea86790ce23a1c2998704869702e40c48c8b0e3107366458c36824f02e40c48719191602e43af81890e321e343748795024e10d43be41278f2a049c2c78cb70e8a1df432e8784824f15143a2812709961e12093c44d039a3b9c1a586910ce61c5c3c884170e0a049c3984545996e1e1416a85450c4e0d740e286ea8a8b19d45c6877c839b0dc41b985450a9607343ca45338f1a1e0c3ca4189817206242a48d590ef9062605c81890827104c22384430f19104e3be84450ee9062605c86e91ab21df43ba858b09d215ac35f86cb0c3618c43608cb70e7e3a2439b40b999621dec05c818908261dd421c836f06e614cc20b877707aa0e0c68945338dc61dd40be802500360084009807f0dee047c08280771501104e05c83058dd2009400d80210026)) (q (ReplayFast.packedGroup 6 0x5cc6dd477189aa14123b5cf050ed60b74172883a8ed71dac121476f98c230841068cc88edb084410b8c008ed70bbc175882288df11bc59646259a9e18923b4c8e112020bb44044767847208f45a4460183ca358c22d8600861f116c2338504805b00b418747659b6e106a3b1cccb16a208ec6414761897216223afca5f151e08f456b475b8436085464b8759966a08ec60946e9845a1ba471846c189761b040dc40519de201440f3475787160e343a9c45b1d8d1d46381811f04761b823a7c1e51ac61d3622e800d07651d26144855c8e8f0ebc75483b08e8b1ff440082e1100d1d0e461880905ce2402312c62504860bac41346f591a2238416a89008cbf2a2c32f823b1815197e5968239168113d611784f5045904d609a852686370c7432f83531e56197c18d86208cbf08bc11684650cbd065e26081968da31bd4368474185de0b6c3dc46f38de6257a39fc09f18a11cf603b87a48e7701dc3e14295852a1b1228bc3fb15c112f61fe8516804712f401141b7836e058a39cc09f0465122e243848b17d6315a1c2cb190ff20e541c2426184c20d0a2adc3530b12155e2ad85568e6f35e471847359c0e01f218ec4b9063915762ae8c488dd30054374473383223b7c5618731801602fa397cd7307b50c7618e822e8e5b12ec1c8472b803a0352394c4d50a16116c29346ad9a8e07fa2ccc6ad1aba002c0078599071d1ab622d845f0d5a0e3a153c551054e1b0a393c62d0d851c9637985888e33161418c82c08e071c6453183990e050b1616182c5050e0c22391c51f05ee140236ec00b0db91c8617a895e8e3f0b4c468471d9bbe081238dc39316dd1c665ae8b65072e298238bc3f90c911c5632483fd1bcd155e2ab80228e270e641cb8cef19ea0fb4678471180923092387c41b082206e2386cb7516d20e54537470b84661bb623286ec8e132d645a983bd16a91c1e1f983fd17011c1658b8b2507e22c7237fc6ff07f20fec66646ff998e0ff467346fd87ee2f1237dcf2b071d1bde37b8bd515060e545ef46f78dee0e641c98a7c8def29ec1cb8bcc8de7148c29080228de33bac05f813d1dbd1bbe25b85888ddb11b4293453d8a7a1622375c7f9070a0e6458946e9803a04f2373c10702911b9620885888dc714fc2c4411b836a046c0b146e19a3e30bc572839315e1047e64486e1023e2ad2370c393072a2ada278c4fb09e2150a36fcf1116ad1b7622d82048db7127c66f46d98a622e1a36bc5850a851b363f687e909d21fba365c04b18491b06207838c8d7f055476f46b99dbe02fa358c0c50ae1115e407880b102a2edc40c4039891200e422b419989620662353c4df04d11a4621486908987130c3538b73046e3242353c239047a2d12348c4b70769109e21384688d1f15440bd4605811a1812346cb2d184e06145c944c39662310411d8c0e831b3044599823b189d053e023814f1dbe130c05e818d1b5d19f61aa81330371046e08a811b086d19e617a8efa8cef0c546c244c380323b7c02384c3017919d62458e0e8ce710dc129466f9bde36dc1f3466d84f6307232ec01d02451926324865d17de0fdc5e8465d87d60fb45ec46498de62fd2318c51f172d18b61d983b1096e10ba312cd4f116a090c16a88b68b97059c2a48e6887a306fc2e583d081db0634076462189760e3a0d4c4db035118166c180350c091836233850a8c03002c10145d1808204922e7c48904f23bca2b6c47d00760de228bcd6d007615b212dc2eb12e9067e28b82c904b6067c1ae45c99cba25fc41b82e71299170672c85708b3700fc76d80808aff002c76d457b9ace0dec0058d8681b7070406d4573842e08546f544fb8a0613ec011430f8502050c187456b890e0fdc1e185670b361a8a2a3c2490af638ca2a2cf21058914ce11186011d1112ee0368b20874702a44aa423182da0652051c0a3097608c2142c0cb038a02b471b83a301bf037c2bb8e470b5503be1428d9c81b7032c09680770696036a009c01301dd05de009817682db004c0b644f180263cda275c0131e11130e0098e3488eb004c6d840c580260312013c013004d008e00984748023008c0088122873b0e0c1ce44a3978e08345c9447386c2095a238c361060111be59d820d16ad11a60d9858888c711fc7644413819638820c1c4131545000e11c800281f303e40c1425d890e0972230c2f90b710f8623f8f4c82eb05d41f0443b812e399a21bc013003237e2001c4850005104e10a8c6687ab0b6c5fb43d1837e36e21e6c48309850e1e652800916990dce1de8ae086e30c9c19e436f819638421b6cc6919d2083461541d381960d6200fc8170835006600c8f4108e2007c1d984630022357c36141cf99763c3452b40199e821b8400c81cf03a6004404087250e6a01e40a3436385d23cca1adc07502910d662c78e1086970e0c32d866d07a215fc61c4349820a041c43d4305880e0f6a103c53b0b1107c604c895a839b0f6c5b3887c83930fe41f98cdc830f146c2514169808a020205ccd3316fa0f046924083870629f2010c3971981006e3fc876f1625004e0108169030e006c0418469040a02e41b6801306de1b7c04083050a822bcc0f881c9039a1b9a010c1870036020c0098081040e0c140108dfd06b2095a010c021196e1d6411ac1c506263652103c013003602040b48187010611a410280b906da) (q (ReplayFast.packedGroup 6 0x5405f86df10621d5c3104021804206240c543cd994220841e68ad9073233aa283c5071062305c36f86210d461bac4148ca1006e2aec42183f7079a1ffc2588d6914990f361fb856707991a8e4188c170dbe188455d89470d4625ac6508a930bee210c44d462195121efc401889b00ee2312283cea701823bac60b850704ae1c4454486eb0ffa368c6b48da508ca1884551883b0f360f0c56546eb8f7e23ac46d88031516238a283cc171dd60304753833506720cac0c8819303c61c0454486eb0ffa368c23285070c423bfc1c2883b0ace230a375c8b90a121baa3cec8e70f7e200c06d88e28f331e743cc442588121092107c20f03dd06860d087c1154f23d406d88ee841f3c041078ba294fb2ab4190823b14f914361c7845b0a192a8e370811f047230b2191c25704a60c8c79f451d8a361472166c2cd11252a366ed81ee94c715bc10346f1817e005437847ff951a0c823dec7bd10ae02a43df47638dde368237fc4b30ffd1a8e56587630f350ffe1e383fe879b0f3435146fd8dfe2ef437e8bca8ec33ab43b084229017202c52f40219992008456543ff806e0ffa38bc71714c620a44088037154312cc1ff496b8dbe1d8c549823b12d52a4e642839915612a365318829102200dc11d84b30f360ffc5654a8b8b1e01dc1b7474180ee1d0253ecaa10436083c62d4831906229f41e283c719c929f65ac83c316a929ee14c8a5b8ae2154c19e47498e920d1a526ccd718c6084c567484399d631ac1098ad8905f39ec526882505ca210a415ca63102208ec19048199056200a3a0c7410f851ff63fe8a5b078620623fecccb19ca0edc66c47118e22012433942d785ae20bc3fe43cd9aee0f32532c099017d298e56b8c69042633a252dccc7077a330a05ecedf017920c66658cc707922d423ffc4851b1a07823f2cad9050629e23d1c4dd07c51e763ce82e90fc91e763ce82eb0f4509d63ff827f04ea2a323ffcac904e22a7a16bc7ff0ff90b4616882d71d251e1e3c38f1488071f34495886d125a24a4487891f037a100a3bcc92f11360b6448d471f8ef220c438f4a5989822022415c84305b220aa4a3c255128e39523c6c77f0f1925ae674839915ad0b0e03782c292c702b4381494d809e2cfa394c56f0e521622376c25506560c74376822e923b032c1d1489591462254167889290370c742c4480f823e08e437047918516138a3bdc77b14bd1e263c48791121908ae11582528ef72d5c10c8b2c85970b94165891c8e2f3bdc190877b10160f1c1098c68884f109c0dc449d8e2e206c16c880e858736dc1c58b29093a0b0a3dec0af015a1e92398c391002a1cc228ec51d07211cbe3978d5085b723ac16d88c68e631cc41c847998f321f0c17687bc86430c8452c821b041e2cf23cbc2230f2d251e12a83291d5521ee1268257065208bc43d822c8eb71d6c32f48c5847a2a3a414c77b1991208e2c48f2b0a4d2086018803b14f120466428ab104263162190cb5714be084c59d417b864205ea406c0f11c71200612a8d8a8fff200440382cf0ffd2006173881085af231440042d190520b5c41182d110410b5e17482d7128d1d6e3ad81468ff7258c782881b05ca2032166c2cd05c60b2c40742cd8ff60b3444a476b8e2a09aa16ec94d05ba1daa417cf0505ca20ba0edc20d03b505de0bb878e8ffb090c4b58243116a0b6c3fe4717987a0b5c48e471581ea382a324c7150c920fec38b4a4d9cf6200a400c7ff059220024b5c2ef12d5231617188c492eb07ec0c348cf92ea233a4c0c6ef075d109e21385a4929b243440682e91125233e41282e9129920be165882e90233c1416688ce85bb0b8c16e881090530b8c16e82cb1051258e4518c750ff5249666d8963124925d617182dd106d212e0c28e6e8ed731f43fd47458ed61d1442582ed1da1212e42588de8e3b3cfc38e496f9e7e0c0241ac2dd05c620d24b5c2d91041258e66d8b1b07f234fa4a5c3c5078635ba48ccec318451c961aa872490630ba416888308a7b0ecc1d885590a791c7e38f87788f17204c789889a85a71e2c16945238a461f723c5c78b12320b5c408426184c20a82376c6ed0b11000623f8000902b205478b49259a160fec681402d87ea00b2200c4cb08011b9e17386e68f2f111c3cb4679826619e20bac55502e9232e144831508be117477682328c13070c30448c1847a39223f2c2ef0fc91e163c28c8680470064011425b84b625ac16c898081f303e415048159b2e205245bc8b711820b843c488ea9183236c172897e916f22e43c4894c8e2f0fbc38b8d0090f7119400a8202907b0c8c380483b998e333c1ca8ad2904f23e446588dc90330ee466a4815906e0b44415480b95960f1c56b47f9878233523bcc77910791c7e38f88088c0b0f0430247958f2a29941dc8a6c8f2b0f1c1dd8af68e2b379c38a8df50c910a3e6508cc6809b01341478d628ea708043a981fe8f270bac490479185ca1e24492478f81420ec23c6cd4704051e2e17482d1101d1e2616e82eb048502ce0598d7c86e30dc41a3478797fe2494168891c8f0b1e1449282e910351e1617582ef10211a7e34f81e085a722643fd82d311291e0e74683e70ab91e06100877f9d4e377a3becda50d851dee63082131595160e2c58513019e160a3bcc8e105ae25ba3bbcad319c608646134775895218ca18fc31f0686) (ReplayFast.packedGroup 6 0x11fc23d847918ad027e04f817a88573a345bd82330ab210aa2ebcc970eb21d9c64b45a3989a082463c458386aa26041d883af05660342067cd9501c2033c48241cf9552073c1e48c0686e72b941b98adc8abb0f0c1dc8be481ff2b9456e83c114c102ee00c802701fe02ea132c2650d4d11c602386b885f70bec23840cf8192033c3e744dd89ba208a157c55d055e366a2a2c3ef19890c862a48582863708042af8dde833f0c8418d416d833e2c0c10b8a9881ff05b407f40ed836603b20edc47f03b508ae11e860481a30344115452181421a420f9c27b03e514360c8877c83df07bc6f9821117450d6e177835a87eb2c7c5c383f516f908960458ea50b460892283cd4b199913ce055889a89e3376c32442e185c23702275cb6f17060e5c53444e180c605a225dc18f1b5d109e2058409084d0d4e07d802686330abc18c858884cb0d4c13244b98976068224ec3931581115e5748af507262b72212c1f9060504964b68b3f0e560492192c0f308490ab615682af064a11a40dc44338a8a0c0a208c415082e0c221e6c00d0cb9082e55f8c5d041630520f0c48909e6078200fc01f060d0c960dc83250ed50e6e2a884e086433cb419043238646111422188ec8647218c2208856864333fc1f68d0a863734fc68183f11a610b865808adf07da2b9a16dc17308590b5652b821b16690b2e0fc82ca85a71e2416942cb826613ac0b1428f896e368a00ac2010efe154c00a420f88b6119423385d70de50056753820103fe1ab43bf8015002e1a3a0dbcdbf15ca0f24530419f842a086c626405195e6348467a83971a150136026841900a104c632b8e6b04850136028804d0262067c08b811306720a3a0cfc04d00a237a40ca8051009a16e410781310672189410781e300a201340b181b71bd2384c6b285b9041e04c419c8a8906660b2c71187fd0736236c47387bf11d222e446988c7038a152c0cf42cb96f60b5a107c13106760132098c051009a04c408b8113041e0a3e0c782d9086e095a107c051009a04c408c835104aa0cac219819302a62a24718820f06360b52107cc17188620c436f865f1182224444e84b309621982098c0510b720b2c098862500a201346f48e1302c606dc6b28195059604c42dc82bf0dda078c5948aa282630b2c028804d036e37a47098d6502c604c42dc833516521b84210828f041e1e1c26086f4851f01440268335051d0b2e0288163036e37a47098d6516520082147c5b91851096e38287071e322da2107ca891576083a08dc25b104d0136165804d01820144147811b1bde0b0c2dc82db05161e445518457116d046e028841705960a3c0608c290d8635a4166811b0ea20afa147c04d018220c41478c170dbe0b8454488291576210c2ee83cd18ee17dc2588bab10222dec52642cb809a0304028832305960cdc20882be8597013419b80c105960c8208dc0510d8635a408d43239bde21f4290880d08c10b6e14f8a7a859701441a88a890866358c55d81e51bd2384c00782db08be3594546404d81820144191804d05aa0b2c22bc05104ae1e1c36181330cde35a441c825303621c9a165c2cb1b2237bc14585b885ab014420b80d308ad0136028841706460304208804d093a02b405787b10f561ebc26082d50dc20b0c3d4449d8e060b34361404d80a203042088323093a30a43de8def009a16e224ec051018210441918703058630a222bc779113637bc230804d809a2a22208c25506a20c6c4a385dd0ea237a470986c08637104422b831b1686051c1cc8f1d192d115e370823d18591046381831b1686051c1cc8b35169208e45c4432381820c840288a89082e1d5c010432190620b8644d87bd0dbd0b6e5448321128e20ac38b42d99d4e37c216bc25304ad046e08d8256813b06e4210809d0c590b4e44c88a305c2224a04dc09b004d049e487892f0f9a24ac49081271251046e08d82528597243c49782e11241083e107825a857f2254165824305b2242a0c5c15303133b7c4ad411d81e21c02069c6c3059a0b42028c0d300a2062420a811d031620543c58355057e040c16180f5036a1b843818323047a1c041448c2c823b1b0c6b482cd023a1b84381875106ee0f243cd8ae083170954028841501a606240c58a890eae251c55d8751023a240c3e6892712561004318845685a31b8438183c9078e30d2166c38b071a1194777405181a6062402886b50f321e1460682c312c50146069818904aa1d94028411d8e061b8408f875109661e6c1ff8adb15c62284552405185ae0cd4194833705a20b3436182d300a21d4424e811c85a70b34544811d0f7a051c5a183990e8229645c442d186a238c440d84110dd10b3640c877914fa0b6a0d0c4150719034e0c480c11dd63a9c28384150342095c38880d3059a0b4416e82bf1e7e20f455142cd830e029420a8eeb0e222a243ce80c10312006442484f1059a040c79f81b50972094a166c6e105a6130419d871e81a73cc41c5838d1652161406980691cfe1d820d0ceeb0182105421080a50312095419a83390656064c0f18ea30e022a2415f81a10de20b34324800b1546135428645079dd603040c4850704ae1ad43a28c0d0f0a1c441618a890dc2130419d87688a0f095419a832b03c60b5c3fd8ea305862a8a0c5c8e70f7e200c47188e5080222b20c4c507182e008420a838d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x5360fc8c1f029a2d3c0a7c23d197d05360fc8c1f0d96320411c8cbe81db07e460f847f0176317c50885f503b617b437a814d159209bc0148b4f1776053c076807e808301040ae8ef4817732f4105824d190207e460f80bb1592055411b8231169d05560fc8c1f01762b24105824d190209142fa85db0be6072c65a8399072e329c02b8cae817707e460f847f041609346408251048a284465f823904d602ec5a78b4b001217cc34b8edc8177018c0e8803f14ea056c0aa81eb01760d4c0dc426b997e018c105824d1902091464e808103f2307c01f8041169e2eec13e868a841732f41058085197a07446c58caf072e2b243ee8e2908b611940b086f284630e647168ca684172b246c58c4683f309ac0fc8caf04160e5456441f9841607e41188dc3009909ae6e18ca6846307e4397420b997a010c6e18ca71e460e4c65741f9997a0a4c6c78ac9073207a465341eb8d7e01f2076c05f001603b46d741899bae2eea0a8c295032605440c441d39b6e362c2c84187810a0132008c3310611000e008800302d73a9c53140118006105420c83330032004419d8c770ae20ce42c385510a9e15340c3839b02d609ac077893909f6091415383011b5611d41c58c9b1c5a359c41680b58ab21e6c26586a714ce0f2437540538af601bc026401b80ee1efa001c4fb0676006c75a805303d6211c2cd857f00220ccc1ab84d504d60e3c12a82450ac215bc0c886fb03f206d41278251009a104404e8231075e02d440781d304ee1b8408f84b3098a000c55483c3041508c6551812683f3006c2b786d500a606441ab8d750dca0d5433e870e80a7006c75a82550022065428681f91cae22dc0298433010a24e420b865f024d07e600d80111d5e006411881951d6a06c412a843304a601bc0fc8063084a18c2219c3330032108c0b5438f8032003c00b8eeb0461006e008833b0ae20ccc2a682a7003609ae1358b070b690a9e199835718ee1aec0b585710aa20cec0088dc303c607946b18d89032a0a9c22d800b03620e3c2d286490ea224a200dc33306ae31dc35d816b0676095400884ed0036094c21981b1009a37940ca401b89da0ccc1ab8c770d7605ac2b880110aa2061c19d8255003201bc24986b11b560c0c31286fd0ffa006c4a944ed9c5a15ec199835718ee1aec0b58011067609540ca81b104a613842ac8c5503a70b4c48882430f9224342d181d289973154487416b802205aa211c46508ba3964358416b884605aa1d7cbe70aba2f4c1de8bce864b113c22689928467132c29c41878a421d8c0ca416b8e7e0652008cea7002205ac6ab83251e5d05ae19d8011130231dc5318e59075d026e74a8dcd0a9a15c2011c68106f100460088dc7067600440af85971bae0f3436283331c02177471185710a9e15341198dcd0d86051c40987cd0dd224a2008c33b0136106400883cd066603bc29d84ff004608cc116846506ae11d2011c09b01de15bc27c84ff067610642cb841500460e343bf818681df1b5c2b8409b867617747008e2303261b0c0c7819306660ce470080ef022e057420b8113009a0f6c04d8559024d03be08083cd0b9203bc32f8e670b8208ca077c5c9125e204c4878921125a247c494858f09da070c226816b0a9603bc1ae86091dc6246c31381a50a22398a05bc035016e1bd2323cda70f1e06522daceeb0329168e3e48079112516266328c050b4510060218f22873f36647468e70855b3a9c2c440c7818e1fd4200886d10e20ab41bb85b5073e213a2dac0c70fea21bc2da83830e3d16d632585b50c8e196c3d3886f01960ab44b2886504aa21ac0e280e08803106443a42ad8e2e1e9a063c7a7055a2194063887310e2100443744df825a39e21aac7290a110ab63d3825510d6031c439812d109e0ba473c85c50b62104c43740c7818e105443a40c7818e1e9c176886b04aa2194265886e818f1e9c03b81c105da21ac063886907aa171412a85b11aa62192063c2ed10d6070403b83550d6e07b46db88171786137c43382ad018e03842d785c30dce21c235bc2ed10d61adc064825510c91ade176886b038201dc07085ab04aa17fc35b42ed838201dc2c782ed1e6a384238fc41710e51c5e03c884e8e27032c6ca834b0b551ade35b88648e23399c2c442df919e236c40182df1171089e25982268e0f2c445918239161d1c161f586748e030a2c6b046f5806a077204dc0191d7a351c04d8df084bf09ec12f46f1849a21ec72a46ed801e005c04040d580be035230bc3d50c2e2cda375c36b15f50b861598200833f0b84389819e8dd301dc17044578772115a36fc86d125210e449646b5956e2a6c57a8a830e962c2a353ca9d15ee372455c440b88160f4a351ca5d00122b1a27dc33904ad109621282568853116c21440d18032061c06884fa8a470af4291895e8d23121470d8bdc88d3205c745839081ff1e5407f43b581420ed4234468f80de0082337c38d1d9e0e2a1d5c08d0755122e2458da88a1f088c2874661998e07245e244299d4e16e46f48e7682db05b43bb43b588520ed20a3c14716860e642eb465d8ab23154449460d88b61832218c5510861195e1048c6e8c63008415f8621985a047c11b87028c0b18145b28b8907862e0a302c6051a120f1469e460587920f1c681409f86aa19f438a809e8b47168c63245598bae051c1cb84c282f7) (ReplayFast.packedGroup 6 0xc02684a3013a0d6a1b6c113022e0b647ac84371c02057c0ae815302321064001804d00a6128c1adc4910a121b0c37c8050832f244c4a9896112ba25640cb894e843f1c2c2b240b386da02ca10ec21f103e0d6c202835b043a1f6410f881f115e241c41a8415126e250c19a88790152036c4a04405927a0ba4457435b927e087c40f87d9043a01dc20a894309be17142d885b4843f106410ec9450b82207c3ec80771282032c2d283650b5e170c33885f10d660f54202893b128622bc25382ef06b6087c10e8535050607b45e189368b83105c4a187d91282251449f88af120e01e425380ad1bda393c06e414d838a05322d2c945127a163c3ec8941019616947088079115d16d606e80ad120d169617588ae858b08740f682c48b470ab42a885068b2315bc156446f8e0e08ec11e8b9082ff2a140bf8a6c833336f401781991501072e2c8846e816702cc3b74141839605042cd8d710b4611741d986c28b471b3c0e5c9390b46169472f80b3839602ca2d2c5a31272397c3b745a39272166c1b645918b4a082410b8b3c812b024c04a859086db0db42d185a5078e314c1088c088b4b2cd41088b2686db0db41e3846e8b47082410b8b3d078e31ea2cbc52705590fd675383f484173a9c10545919d4e1cd225dcea7097503b675380ec8b0f3a9c39944b99d4e12e22bacea71bc9159675387108ac73a9c4a643199d4e0c6226ecea709b90c6e753831a884f3a9c21340bd9d4e02f2092cea702490476753811c8abb3a9c3d145579d4e1d8a04ecea70139153e75386b88a9b3a9c3c6454b9d4e208a210cea7084114f6753871487a73a9c1e9452b9d4e35d228acea70ddd141e753898089ff3a9c29e44fb9d4e1c7227ccea70e6d13de753877089e73a9c36044ed9d4e1cb226acea71c0d132e75386fa898f3a9c37144c59d4e1ab2251cea71a8d124e7538f2a840f3a9c10344919d4e2b0a1f4cea707d1033675380cc89133a9c718426d9d4e09b223acea71dbd11c675384d488d73a9c79841b99d4e06e207bcea701ed10fe1488d6088670e4c261427f84fe00ba205c1b51df90d960e08e2e86bf070c1af431d8b0a155a03ac83700ea236a0dfc1bd037e1f8a04dc5710aa2026a154c0c70fa602ac497425f9d4e37520f5cea703d50626753824d063a06243c641f380ee171c2d98c3f1cf10536253814c83bf136474e41bb880e3b2a0d6c4a3174105fe0c28b0481cf01e403d879e81130ff401d836509a2039c1e3840b0d1212f40ef85650ac618d431c81bb02fe181c350866d04be3a5c0958e3b0a2a187c311861d0c2606b434982a9011212b40f9442589a236ca0f5c1eb1afd10466b889188817120427b8c710d110fd615886ac875f24c4301890887370d4c6b3874d06f50dfe151866c86af0a34295435386a60ee41de8d03078238b45c1435386a62de41e48d2686a738b467c4073890a01ca0c4c1b10311062e753818a82a33a9c0a8419b9d4e11c2033c06703350d467538d7a85c30d4440d420f88d6083a16fc5510ae10ade0278d5a854f1ef406384f30f650a561fa8295005e0fbc5c0429587da0fec58e419987da29fa05bc2df181a1c8c40a40b38cae30ca051c407083d01ce1e0808d17ba066425883c1047a02dc21f869080d70f1c24180b2805f00bc5ec80a3150e0e645fc402f97f201ac5d78dc3173e028c543802f072e12d45f1406b81462a1c5fc8073164a1a745cf802f072e2f8c0358d8a80e72fec5fc84b3054e08ec15b8bfb01462a1c039839707820a545f142b79b862e7a153cbf901462a1c10c8b9f01462a1c6e182a681470b8415b8b9f17f20d4c0318ba9041a01945f1849700aa11fc5fd8357164a00d4460823d0aea12cc258824501450d5e2bf835386ae2f8c0b4835281472ebc0518be886af0b841ab837f17f60adc5cf88c1096612c45d78d6917d10dfe5fc82b7173e085c49c8bca85c3397c5ec837506a62f8c1708357964a0d5601f8f2286a72f641c98bf885c30f145fa429580ae2fa2035cbf90182166c12889e91aea0644543824d052a01ac5fd42958432075c1cb8be3094235446398e4b052a0a84449406b93d208e40358bae856f370c5ec8bf900863c8c1c98be2828312441bf402f805e2c941cc8e2d17b100be5d482b7028200bc10985ed0bbe1a6423f8bfb054e015c0878be8856f0adc592823d17f50ade5fd8239175e1b2c153c39917b10a5615882b7179609c4004426b96da299c1cb8b7e84631bac69883971a25082e26c840a83f307e42838ce683f307e466e83f1198d07e66a583ed1989077e01d81111b8a0de20edc24f08e5072e3b6876e8367175c2618393168506260d781b30e6d056e56c8279157905562698ce0829f16143bf82e0829b163c1758d2e80d70934071806700d61cda076c18b0da102ee244802f04fe08540ef400983f2307c05d8c5f0012083465e400981da05345a781f9183e177c34c8cbf047a12140878cb5001235a46be8c80829b053c01f8ac9029a329c1cc8cbc829f053465381f9183e32fc24280ed0bbe1a646128c81047229942638cb4829b05347168b4e829b053472f8ac8829b07e460f814d01da177c34c8cbf090a043c65a8057195e0e5c65e40ed997a03b40a68ca7029e2d3c0fc8c1f07260e646578ac900ca3be40c4816102a9053e07681f9029e307a0aac3e11939)) (q (ReplayFast.packedGroup 6 0xfdc1f88135136e290c020cdd70082018402f83508077056403f8a4b136e00ec4f1860b13ea00f402c8a3b02e3064c0f8403b949600ec02c8951147501fe0ac8055031e00ec01189bb00aa00ec0118a4f007e015401d802300320e4c51a806500fe04fc0ab816108ea286c013828102e2039452384bd02de087a0c7c15900aa064413c803d04ba182c4f383c3031e199433f89e10c7e0e4c08d89dd02de277a13cc05500460e4c4f389bb1dae28d20c8c055149e064401e802284bb01544fd89d51352063c6eb8ecd0cfe01944f58593045e27c210fc3b7147d06464f2860b13ed056602a801313a227344d283c307ee19947a881590cfe00ec01e8593138227e44e1822f06d1008e2438022831f0f0c7a8415980aa121c00989d1139a008e1e180231ea1029e4db83c31375024604c80970121016608d864d1ba1004e02a81910902004c02c8037078e372c1bc86390d06087c521801300b201540c8803709020f1c1bc86390d06087c31e85e50c6a164c2f9818f147605646c1826f04f228346c286770616029c504415982de28c44fa8395045e26dc4fc8a0080b3097415d8013032201546e18e0100b227544f18567043e1a1c34186850bca1a6c3548d830b2a173c13789d70cee276202cc0550322004c15b82bb1b8638040ac805913ea0a0c15a40598026064402a85670792087c34386830bca1a6c1d4859500b227b20acc9f31476277c10f81590751097615d82b70026064402a825d14720f5c33585e51c02370c4ef83a913e5097615d80571cbe20b4522825d13690aee15b8a210026064402a8a250ace0f247a886830d361654503805980b20b7c4c842b7802601540c883c108a2016c32986831ea228941e0845100b6194c3418f510cce0f5c52182b71b8627d215bc45100b619542f285a9078200d411e83a91b063acc4f1826f02fa0ada117c451089e374a009c2bb045e01540c88a25026a00dc1e38dcb1486004c4db807d87322922009c0190082057403e84bb00250b861e083c714410b6626a8084857708bc0c880551b860aec27782b588a227d46c185db0c7e016c15a42bb9b8608bc02a8191090211444fa823d0d7a0ad651d80571cbe28c45248397136d09761cb8a2e845f01541fb83ed07f608bc5118e0113c108be0c883c900aa159c240845104ba0ad46e18e0113ba275402b822e856b113c50f89db080e11dc16f899684bb09744ed82b50bb226c215ac397145109767008e5f13ca0e5c4d3422f93be08f435e4191845e28ac1bd8d671cbe20b422f8a4f001e26ec5238ddb080e0e5c51a408d811a114422683bf1e920642117c055090e08bc51a825d148e05bc51f818f07ee292a12ec25d00a908be02a822f148e09761f883d70cce18e412e8a4a845f0e544dd8a4b00aa113412e83c507ee18e4341844b02fa061402089e6843f0f247a8420d847a17d2048ca07012228820edca29072e26c20c8c44d077e3d2a0c7c3bb074e19342ce417187ae133c33186a5180505be20382cc82b31794343415382a626a410d89f682a7085c10a89b8826b0fdc1fe89e280ab294c528805513fa054c4de83990269054e0a98055080227f20a9c05513fa28dc5288393026b370c516411b87723d3a02aca51023628b41cc80548237046c71689d28237294411e805508a217d42ed863f072e016c51b80571481015652889bd00aa274c08d8a2d078e04d45ee82171272287209ac5db0c7e0e9c5208393082228da08dc05513a600d411e848514a2046c5208057146e01742708a0480bb125c228844f041a01740ee86450711046e528805513a6114402d86550bca13845ee820d1409015602a8e5f1459015602a89511481015601f8451089a113c25883b9074a193c3208f23075a28dc02a80630712126c502411385760ad402640cd845e0b84244846508da04cc09a409d882e054c2ae8113013a1064001818f019a09540ed82d902de166c2bf811b02b214aa08dc04d040a0c3c324811b004105be0018419082e0274066825503b60b640c781530c8e15740ca86c302e205bc19f8191043e1924129830f052e37846f442d986f62ecc22d845f063e165a0edc0cd04aa063c00181331cfe076c72f8679067d076e0c78133019a076c129867d02de39fc12a8153013a191c20b855d0226106400182d9055a36ec27b86490a1a06460c8898d0a26263a16cc511056616e46bf89f90d860644172835b1136239c16c88e286b7129c2eb879317290b96497899513120b661c184c28323064408b41db831e04cc73f867d019a09540a9809d082e157420c8003049a1ce465c845d1dc214441bd8649022e14340c8c98f0fd205344bd40cd88e60274066819502a6191c20b855d022610640018de91cbe064419a82568323142432486c30a121be479d88e5131e254c1728cd2819b38b40c8818f09aa033433e84c50099063e04e81b1036a06542c3809d036206540da8bb3082e054c2ae81130832000c12a85751dd6153c0b18049031e0a5c324811703b609440288aa9032f2a8c49a86e0831f142419f8649032e0e1418c826482a702747628173082e3bac210842f051e10b208cc5310952118a08bc8ef11ee23943e088dd050a227a089c4171e5213cc20b800302e205cc1c5855f08d502760c7841706da1194276811702260b6421b8e0102be05740a981190832) (q (ReplayFast.packedGroup 6 0xb2448d40278dae13ea011c21914f1004e12b89750601001e2958342800b001c0028013004601740038023008228ca011c03b0046016c013807100b211440238a49143229140a983eb11dd011e02080228077008c013805900760e644fb403b804e01c402d803b060a060a01dc02300b6009c01d8399143100ee00981bb0046009c07980fd007636d42f083990c322794507830500c2050c1788a02807709f413889d88047016c01380590026113c0118a2913de284c51282190076288c20381bb060a0f9c4ff813714160a94466403b804628a4013805913de086423f805b142601f44ed803b01e2282c13880551d7e1a5201dc02313b6001430a80130046276c00280471452009c02c89ef0d2a176c33180550076282a03ec27d028603a41f78e9e80b7009c02c80050026016c2a08023145227bc6e38a2513b6018451180eb0cd6179434a85f504ee282c7758a2b035208e450340618026136420381bb02de0f8c00b80fb1c1a0c3c1c8405b802611442278dc7008229244f283f900b62914203899a80b70fe4013803100fe199c31c808f149d01061cc802780b2004c2268041004e016c4d480a71b8e26dc4d383f90cea18e434184490ac23ba202dc1eb0009009e0038005004e26bc1aa8a14804f010402d847d00b2001c0098027136626a40a989b700c2178c31d80a70cea1c141fc89b503be269a030c005002636d453b8271134e19a44d5405b800e001451983551371010602c8007000a004c0308e99143e27bc032804100b6375c0b0865513b6284c2f283e11451018600280131c0626c202ece03143d016e0028041012202746c9404180ca3be201ac6ed1d95009e2cd8004800f001c0118060800f00d402e8023000e28a4510847900b608bc02089ff02c2284c4fc802713dd016e321865100b63d3a013c217000a025400c803f00c63b3477c802713b604fc072827d021605f47694007800a00d402e839306a628f47a7864f0c8208bc003405d80ba00d601a802303b501860308a2a80bb2544002405b877a289202cc0130c220012020c22f13fe0014514839714ea26c201dc43f013a0014009803b008e048c1488dff141500ee00280131c06276a01ac395072626e2003ca731405001605d803b006a113402d83c5000a001c0c2844b0cfe1a0c331863901d61a2402c8a3502de291a003c041006a277403e89a707322792002c04100ba279401d8035078a00dc2c0857d08a211340d1819d034e06ac2278185089619fc34386830be6164c2de85a90c720e5411786890cea129422a8453071200140038e3f0162044408680e10b5e16ac2d685c30bfe186c2fd8e79049609cc18882290481016e05d803500b601f45188393149101f600980651c0a068426584711d721544282405b936e01f401a4059811a010401d8035089a016451d89df030a0fe422586830c7215b451e4059808200ec01a80370176016402d40bb808200d405d89e307d627844f28399134e0e4c05189dc817700d41fc83f31486292401a8399136e0e4c0518a3080ff0fcc1ec40618726293a020c04100fe027403080130176105c72681f50202004c273857d034606742bc844f131a35544a4899681770184046404180fe027401d84170081023601a808d007501fe0308035007601fc046c3bb078a28ea03fc08d00c2004c03f82db09ae3774711829d082a1422046c451089a261a03fcbfd00250186009829d00c21144227807f010e105c4c2407f8026000c04e8495079a0eca030c03500760f1c1e28a4a80bb0e4c01a405b93ce292c0468a3e806b008c5148a2b0076004c01a85e100b626c40308bdd042e017202dc5eb0bc2004c1cb820d143e27bc037848f053627fc2f482a308b2166403f8a12806b199c02d8a211456289401d8013023626c405d8a1f157627bc01a805d9272284a01ac49708f20f24228844f006a08f410b85ed00ba176c2f189ff0b26169c76683891096276a08dc01308a20e5c50f806f02de27fc511821301d6276c6e38a130586353403f88c880b70e8402d40eb87de0f6205dc013184602ec2b7849280b700ec02d8a2a8177004c611841f082a0c3a03fc2a51415016e009805b00c32aec4f7405b94420b84228805b0c7e1a5c242823d1b010106226844f111e0c9405587f08077004c01d89bf008237fc4e2405589a603ac1ef404180aa01044d240558732273a020c03b0bb226fa01dc9cf0076271c0208393138901060098e99072e269201dc041134a004c1cc803a80832734009844f1d3227141fc80410ada18d433183d91396101c4c6404180263a644e283b70822272201dceb51389008e75a8013889a01540098023008200ec4df8dc31cbe27044e789a51eae176c3318397138e359c1bd800b08b60e441ee840713950106716802280773804011c01300aa00ec0118041138a28ac51283fb13b6182c4f780610bb602ec0a88a1280c318fc0b88a21077a3d3a020c0230076004c02a83f707e204d452589cd1486182c4fa80610bb618fc1ca811b008228c2030c0bb02a2285a020c16f1475008e020803b0732292401d8041006201540118a4e808301545158a250ace1144226899d05be267a01dc01300aa00ec4e28a2b144a26c4020806112a22882030c3bd1e8d010601d89b1144a004c4e2805507f60fb44ed8041144500ee02a81590076) (ReplayFast.packedGroup 6 0x2bc0538255116238f42d5865b0bfe23c45cc8e430eba025203ec8eb1146029c04e8003100e240426082550f8622c405680c900fa23e2053c0a710c2000c480809d100e23ac46f87c3038a228c0568e250c5e16cc39d80dc814f228c46f88eb11f2110c3e188f101520a1406f8917012b23fc1d08e1911ad02463cf8091014e209405b832d067220cc02c88130152095440e88030192088c0ec80950bf208fa05bc845014e20940488255016e021400d80d909de210206cc803014e209404883611026000402681d90c022a7a05bc81301223ad405388251dd2200c72b808503b201344008c2c814f1e7c0488255103a032400d833500b20ca4409883301b202542d54091907e024441b879f003608d2048c79f106e071440180b7108a163470a883e80f73804214837a80030dec22e8d67001a0ecc007882d1d6a380403d88e51cbe15ec0008091013a105c6f48059084210b4118843911d1024647287bf003603a420d819904aa3b64213407b9cbe00046e18a891c02359c1bd8eb51c5a002c006845b08ba0ecc1018205048a09342dc875b003603f435a4001882a359c007837b08be376c75a85430a3e1b5c4168e5f083238b46e18e010af615c409080e3023a08c4091800101f2029c21786de800320944a98957052a0664222809100f601dc000412384de099462a41219876312c1cb8a96823b08f41354097803a025c339411b970a08dc64a41178b0a1c64160828b023900c676c8124805700c45bb8a9100562cba088ca5b068d02562ff861b0129043612a832b03a5042e28a83b4820702ac05680c681fb129c49740fb8dda174207ac66103921512079cdb3084a0552073c15b151d037e0e280cb01be255200dc0e70036200a02bc46f0e0e2e7411b8bac807f00fc3468283011a015a01cce9b007103c6289814c81d7061402c40e991d6200c17688da81cb0d4c69e4091812234e41fd8bec81c7345469b839715fd038611c86fe81a325bc18440c5898a05cc18d40bb819203846e78e4280e71d5476e405780ae397c56c405799d6359c1bd882d001e117c6708ddb080e0e5c6694023807e2ef40628022807f370c011c057177e2f1401f8b1500462ef45c98bc9178e0e6453c80bb00e610445e040bb80de06b202bc023177a0e4c5e3402397922e4c01f8b15178a008c0398bc100ae2efc5e38e5f072e29e2011cbc71cbe008a01fce2d177a2f1c01f80bb14f100fe5e3803f1e460e4c5df40c5978e0e641c98a7908022efa05dc399177900f610084c5068a1e02018c037006200f452b40b1816202343f240b1951e2cac538409582ce088c2a3405d825a070403b871280b7396c02d40598f5a215c04a80591112144c2538079029a220c12a8877073a221202cc09500b2220c20b87f705da1eb202cc7ad012a016420b805c80b3105c3fb8077012a105c3fb805910fe215c04284a7110e2b541798e6506922a0a02cc059082e1fda02cc09502560d343d683d50382185c2df82590bfe02c42bb858f0b16220c446825510ee031c064824900b208841118165064e2202058c0950f5a1abc2538856812b222c20c87f70f5a01dc0e08415111204b43d68713110901763fb82ef10ad004e0b3805c800f02540f180c1000e00640588e2d1936000c04e84c708e60954009831d03f902c6716859b009a02542bf80b102d602ec123820281770954058853b02d6166c026857f01c602540f1800708320cfc6cd85570189025604a80c1066a095c0038e2d016202ec43d8611040e166c04e828f018b1b840108aa30f361e2c22b8372817701340688d7e816315fc013859b009902560608e2d00063bac2bf82fd05fe021414982f7000e150429f841500a20ab409e8421051e066c23a864905b60cbc7338197022e157c1028aa880db150c36b851f0f0101a624b8aec800f001c0348e2d0a3a0ab405880950a3a0ab41b0806c812b00640f184a1096a20045578c9b018a0252058c3551c5a01341ed84a1060a103c205852b0181001e1aa80690a3a38b400c80b1009a14042a183db094220041828503081e156c2058006816301a428e82ad05ee0bf46a8806d88760b5c0d884b880d301b4034852b1931029e150832f04d9025600c833f063a2daa048c3ed07de00ba046c27d04fd01f61b286591c8101565e98bd707922c5a01dc1b3008100460088091011a00ec2c882b9030d0046048800300aa0a3419e8541002101561b084db1c7203d400e800f051a0cb40908091011a0224001803b19e614f4363807d0d86015415c859080ab3abc196856f1b6e100c02a865e812300ec26d828d19e602441968e3905f216dc007825f0b71024601d8419011a022400184db051a33cc271833d0122123c18c85910a4a0ae43c1804d09aa073436386c30366049a02ac2c7105e147c02a81028077136c146826904ce00741968333073e36646798089011a1c9c04a80c7124224b4487892900760f4204ac4db051a0224134808d001e099c75783150ade2d0c10385d70ade1644219840d0a95024626d828d0a150236046800f0701023626d828d04d212342b781d51e7e108c39240898006030203fc77f040501f6127822c80e30ae424f8205002e09b2002c005011101860028dac80bb00142e9405b800a175202cc0050b3d015636a854c808f128c102404185ba1064169403b9242)))) (q (q (ReplayFast.packedGroup 6 0x24a420c898f0b1e17f402f405791ca015c1748419012102060d2836280ff094433e804680f703f444d4077924624cc175889e80db1d241a1406580ca12745624065872a0e64656405f813a016202dc2fb0025015e47282eb131d00be04e80fa8013002462b8d43008602040328d23005e0e4c722402f80121b3c62b4009801205a46868085027e05740b0802f19da023402b8f1f1a76350c1c980a31a45015e042816119da085c6a140098bb2018c63f80651a46017c042813f02c2135472f8ced011a082401781d70916343453b8f1f0bb634ec2f381f705460a9400484e501f23662029c055017100fe1c5838d08ce3d4a018c2d5042e0854535401587362e22009c01504aa01dc1448329066e0cd46e1809315761774009803f082e00c402189f90d9e048c376845d08be376c791814103de02dc79d809916e100c66e18030807f005412a80770512370c55d8085007d004e00a825500ee0a241948337066a1774009808504aa00542ee8077066a0cdc19482890026370c55d803f809a1d4c09c8e908027370c20b841900fa004c018c04d0bde1d4a009c1230025005600a808504aa00540ab8d7101aa13e420b841f0b36057404e80311cbe0a9c01f80110c0a1c6c5b1403f9136239401ec0a700ae0fe45a14031802a09540428e5f0bb2166c6b886ed01aa027407b84d5006238a43ee812308ce127c0858e39062e0d5c361864900b208744c18991125214cc4bb40318b1202cc07180eb0395005600a809d06560cd4001825500a600c40008e011d6a13d47168ec5032a0e3c58383e90cba35140be8a890eb60314036879b0ff60a8c05886a3033203cc0114031802a014c04e832b066a000c12a804d018a062408680bf007e1884168889a802b00540608053006201340c4803d007f00ac0b6875b0f3606dc0488c2d023e008437082e30dfd00f606082a70e0500c602980c1002a09540008e01006200f4153801109d500f6544816d03da06243ad80c70f36111c0bf83bd075d00c675a8e010002030400a8255065a0b7c19b80ef09ea00c43ad816d018e1fec21e803f122900c606082a700fa0044052803c802b0954018807b009a016c00a407b80f62a2202dc25508320ca40668337018200c402688010c42106420b804d03da030438182a9094e016c08187c70fa21f2c3ea83210f9d016e48187cd124e24ac03c839c8063106412a807d00620cdc19480cd00b6118414e818b051637bc40082a71c0201fc31087b3113e387c44d407f90b6218c274870c80b7095420c803106520cdc03e84170027025403f80130f82087447d88d50f2e2392009c2a70646004c27487c51166234447e88d9037a0d3c064812f02ce016a009c2a70646004c3da87c50a1e1eea009c1bd015622cc46888fd11b20d3c064812f002502ae0de858b0b9622ac46980c9098239441e54095818e1ecc44f88a5112e06f4222858b09d20a9c2e540318832095400a804d0062118404a82bf018e224c44f81090045025612a8015009a00c423081630252106403e8417012a229c45f87b7116a08cc45d409580fe02543dc88cd119222a40de80a901960d2c2d58e3c812b0b3c0118109043a23d45db88ee80ff1e94428885d10aa08cc42c40318062158a00ac255002a1184099896d022e01fa03bc1e91b12180402640558022000c008805500ee1104470809d10121f14176807d082a025203bc0550022027440288dd0f8201dc176807c80ef105447a87c1013a201402e88ee80ab004404e832b066a01dc22088050f82227c46a84c1015a152402a81c1117a01f409882e70b1615a40f986c880ef004419a809d11f61f1440488a5118602b4083836100ee14240988743005e1b145ad40778382105447e8077025a036c0a2401180220c8c42d844711f50046008843d088623dc05580c104aa0cb416f8eb50d860e8444f821d11de3c9c46a40ab8022110c46e87c101560374402841900fa163c47780cb0746227a06ec2ed00fa015620a8aa68023216c21a885f06ee046c3f980dd0242214c09281610dda35c459c8d9305be20c402a801104e60e1a092c417024a07d421881750841049606e84170249048642d843510be046c3f980dd082e0ddc09082df09fa10c4092c2cd01820b42090cd711b260b7c36183310536031c5bd8b428237216c1bb813f010a1cf415380c114c2037675a82de81b738ac06e40bf800e106a053c18d023608e411e8b46814b1b640534099882e35c406a841907a6096c1d986c311ca129c4c7409383c6030419d8dc30132078c14980c10afe367c22d8049017e024c19a8c2505ae08144fc82891ae61cc4010409983c60a4c02480bf0126030419a8c2505ae27e4308857f1b3e116c10282570242026400380a5181a1e143cc82891ae61cc4370805106a6130429889a1109a036c4d140b5835e0fd2035c03700d5025e0068096808b011405a406b847601aa091c1330a4503de21380f682430744165411d836a082a071c02301c6085c1088b8e81c72e6c1048ba681bf037c5f88bd507d62fb206fcf2507f232a206cceb7019f0f6c026403d86c22d5200ac015007902de02c80b701521f5c3f087ef0a661f9a05bc7cd1236240c4938079037a18a471380ce815f040c3e980af0f5d029e5c4839b0c0902563e288f300ba23f203ec8a300fa21843e181bd11d6) (ReplayFast.packedGroup 6 0xa60038028808f24e402340498b063cfc1578551067d011e6b480070052010e149874e804320c4003c59b0086001c716804d0182024c009806f04ae09340108aa3013a1e1201ec68f009900e652b83c1152900de0388709077e3362019ceb518ed00a60a3857b0ab100965378009047a2a7a011c06f1daa094a002cad7000a2b2c0118dc3151d008e024803314be075c0128ad9006e008c33d85df0d3200a4558859515a500a60eb8025008e00a201bc0051596013c56c803314be075c0128029090a071c01b8ad5030616ec2ed80c5008e2af455884d109661a2c1228d8b06ce2b32019c0051c5a2b2a012c00515961d7c365802480530014565803d00722f742f185a700522ac40028acb009e008c56983c9006500a60148039800a359c5654029890a075c0028acb0052013c02581dd0046297c2ed863f00922b641b58ad100c619dc55e84d100722b4a031c2a119f610740318d69159d018e1e083aa8093001475a8aca808f06240c14033830a00cc2d0403784de028c04b400595ae0dd40028063006d00160638004806f0dd4026400586ea01ac0028abb15b100160358023159626b40238a5f006e08840028abd0512232c0f240479596011c1e18ad2808f0134035804900462b2c0398ad91ada18d430380c303ce078c22d8289008e0dfc55e40738c2201ae035802503120132035cacb1042008c241804d15a60f0c1fc808f0c6e1a640c48edd156100de565803700d60fe4569406b9596297c558823b09660ffa01bc08715b22ac452f823b1596202c0118037053e2a3c0318183097d00de5658a5f156208ec25980370906202c0358b4b044a17cc34b84c9088a2b4a035cacb14be2ac4241880b00d61a5c6be406b94be2ac4565806b1562297c11d808b0be6089c011808715b20c2c2db8abd061a2b2c01b848310160324039802103be17341f58ad0810f297c5588acb0bee2b4a031c80b14be026c3af8acb01362a3c03181891561018e01b8483011635f40398aa101c21a5c0be826f021217cc0118b4b044e021c4b682450616018c0ff409b9596120c3788ab11afa1a5c2f98b4b048a362c0104061826600bc0b1401586a6005407283bf1a5901467ac81b8805f057c015c15d013a105c015841900c2000405483db005e015c02886f90136067a030c0a702ba105c700804d07b60b42015c02b014e38040ae8417053a034c02b80cf033d00ae05580a708320454700815d082e027407583e70e42377423384cd1d960f94137829900560b7c05680d900a21b8438180ef185a0b44296852f0a62159c366856b1c3a01644cb8973037a289c57184ad095e060409780d700c102b605683db151201f2056c02b00a21b8438180ef185a159c11e81e08157106408a8e0102ba105c05583e501d637741f387210aaa137401040ab814e38044188057053a07e203ac07512fa02b4048841912fe236c25387e300f2027402c81bf015625e2056c7e300ea25f402e897880eb105420b87e311b601d409d852512fe25e42538091181a01e406583650b5e17c4162407592d2105c40a8075082a0c1a03ac09102561f8c0e08075029616fc3078415010a25fc74281ed01530004026408985a21bdc3818059030a03ba01dc83101f500be043802f12da021c284860d082e37fc1c8829f009a017c0448203049a00ec0104099842e0262053c09d031500260048b0c808b012c022409f81d21efa002c481000901ce11d8072813311ec08c4039850600e204bc27501cd01d603a87e2810303dc7414077815e016449780a90fd901a60348b02808711cc775857f03d60d84060819302fa02747168d6b000e0c24183826f050e010c29582b102260b5c04b856480870a8c0da8251086e11a401486f700a2010c04c842480e31c241e487f880cb02140b0801080c725b410782028087019465187a1193d00f67168a5e806b02040a5401980e2042a008c0131cbe021404e8419082e107c01a86ed0842166c6b8872710621b0c0d88d690766006425580290086181407a803b1dc209bc2b0803d0022252c10b84a7015e2cba01ec0a701ba01dc05983771a09006604284d51cbe00d40ab809d0026006405e86c31ad205dc03182d6806b021420b815d1cbe015c01a86490dda108201ace5f010a057420b8057006a055c20c809d00261bb476580df015a166c3b9807b1ae222dc614803d10f60af4215824f013d02b66b88c2901aa048c16c831706ad00d637e8035015903ee056805681eb02143768d711cbe166c009841901ea02742ec841701fa015c07d86fc81fb1b0c1d983b10a2a119422e846d05be149c367826081f730a402b826309e103d60098085013a0442079c7cd00f2226a077cf0b1a320e645dc40ed88fe1dd2075c4090841038e1378ad5161229ac57a829304562a6a06ecc4f16660f1c61840db85563152066c04708b60dea063c19301d9031614580a38146126205fcf431bb5001613d8004816f311462783c1166500c6018877a8167121434f40ad81ea008a055cded1c9e3652052c2970b220d02051c09d0e0100fe203803e8133249402886f707fa0fec5dc80510a2e1bda02dc2fd00b50256298839714dd015e02b897b00bf0d840094057925223943f481c500ae017c048809500b20c4c60c409580ae23943f48079000626442c6836f1305017e47287e900f2)) (q (ReplayFast.packedGroup 5 0x1d40e1858d06ba323431581070b861f6c1af82f70fbd0086000802106c201d2010c0910382006402c801b00060004163802113161634758835d034a259a010c0cb00ba3ac420a8996803b006402c801b0006000416388e30f7e23b4065801d00b63ac403a401d80020d8404f401981223ce402f801b00ea00041638057020a38240a4401380020b1c00680070f7e038c004c4a70fd9001615384a700ed000603280090002001c0098019000a006c01580570076058c08e86fc8033006420c80611851006603a8091181a0ba420a88e30f7e01744734009801a0024003803700e23392004c007001a1b0c0068007002a370c004800d000e086c02a80b70012086c02a857b00320e5c68d40198af63ad40328dc3000e38046a28009043605ec02a808d003200341e083971a222f6c298802d1ace0dec03e8d0f001e117c05f401980ca001c00c849716dd0066003809901da02545ba400980ca003400380ff1bd6370c00c857308fe015475a8e010162351431985df0d32007404c802514de00240878af8803b0034003806501fe15ec0344019800e00e454e4017894e004406d82428023001c0e7400d802e0b1c0088029074200343e6892701e6032c00c809106c20bfc03a8359125d00663e6892701960d940e085ab0176196c48183cf04aa15dc7088074801b00342398016801b01946b48007001a0ecc232845d00460dec168400d80ca35a4003800d003a19cc0378d6705a1005e014800700ca004c00b804d00de006420c802105a21e2a010c065000a008400d401980ca005c026806f000e00f404e802b0111005e00980650052005c01380190a5200ca013c06500c238046f480cc8033005c00880431c023ad415080270f1e05e400c40279d6a019400384a3032a009c03e80770061005e032801100862a247008eb50542011c020807d082a150c36b8f3f0a32359c1f380f9002d011e20b8de91ace0f9c00b40418a5200f60098065005200ce3c28046802f00343164011807a004428a837d0765004600b803d0022004c0198346807b005c00980290082005c032803c8023005c00880290026027402080478f36001200bcd69000e005c1b084730da6119422e84b701a20274017806500460dec0444017802e09540a780b50a2a042c02840179ad2095c00b830900920c0200bc04b0606005c0508da509fe044200bc04b0606095c6b4804f0a361b6c28c8047002e324c1b8404f8a0e168c6cd833e8097095c6b482b3055607ec02382ad0a420dc2023cda500fd010e021874f0e8e35a4009804705360b7c0364047800e17747624029808e01946b480291b86013403780070ea1) (q (ReplayFast.packedGroup 4 0xbd43558003001e00446b386dd06f5003e0048003001a001c02a800b882e359c416800f084202e2004c001000a0d841848287060e15ec1bd841b003e116c0338080800b000c20c8065000200340038541082a1b0c3378d6706f6380441686ab0016003c22d845f1bb60014008820504060aac12682f7048a0112002c00d000e014a001c003083200040018361013a01640df8065000a040403a82c7082e015c084800906ba18ac35980130f7e1fb43f584a70a6d004e000800306c201d404e8059037e0b1c002810100ca00241ae862f0b66105c009801911c603c44c240198002000c1b08075013a01640df82c706ba18bc2d9841306de0064079401380fa104c4c44009882e15dc2c787ed1312265412185390bde25c2002c00100060d8403a80050b1e266403e87ed005e015c4c48065082e002403c89950af6020a004c02f00ca105c04e800106c2001c044803f08d619242c2855301490016009800100060d8403a82c7013a00bc02c8417037e001400c807900121fb45af87ea8033238c48e87be801301e4004400580ca001c541800514a9004e001802f00ca03cc03d8a828007017c010801d0032016400d800301220004163808500ea0c240e1801313320d7431585c30069008600c80590036000c0488001058e015c01087ef00be) (ReplayFast.packedGroup 1 0x3400380010d86000a000c0010d560014001800d000e0d8400489390af6057c00783031d6a002c00a801700a9003e00080091272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19905 : (runProg 6 (evenMask 217) (s19905,get4 s19905 0) p19905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h84 h86 h88 h94 h100 h102 h104 h106 h108 h112 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4926 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R Z6279 u110 110),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2211 u44 44),Z7178,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3540⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5129 u102 102),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1304,(R Z6744 u110 110),Z1304,Z1304⟩,⟨(R u49 Z2546 49),Z7422,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3745⟩,⟨⟨Z459,(R Z5312 u84 84),Z459,Z459⟩,⟨(R Z1441 u84 84),Z6873,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z3004,Z7758,Z3004,Z3004⟩,Z4100⟩,⟨⟨Z680,(R Z5736 u106 106),Z680,Z680⟩,⟨(R (R Z1763 u102 102) u106 106),Z7026,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u63 Z3244 63),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z6539,Z1023,Z1023⟩,⟨Z2318,Z7228,Z2318,Z2318⟩,Z3594⟩,⟨⟨(R u65 Z238 65),(R (R Z5202 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1338,Z6764,Z1338,Z1338⟩,⟨(R u113 Z2636 113),(R Z7593 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3823⟩,⟨⟨(R Z508 u106 106),(R (R Z5364 u86 86) u102 102),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1490,(R Z6898 u116 116),Z1490,Z1490⟩,⟨(R u127 Z3057 127),(R Z7795 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z5837 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z7056,Z1871,Z1871⟩,Z3328,(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5022 u102 102) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z6627,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2365,(R Z7263 u118 118),Z2365,Z2365⟩,Z3644⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z5233 u84 84),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1390,Z6809,Z1390,Z1390⟩,⟨Z2773,Z7643,Z2773,Z2773⟩,Z3874⟩,⟨⟨Z567,(R (R Z5481 u103 103) u106 106),Z567,Z567⟩,⟨(R u94 Z1549 94),Z6934,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u108 Z3113 108),(R (R Z7851 u110 110) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4340 u103 103)⟩,⟨⟨(R u15 Z763 15),Z6035,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,Z7110,Z1934,Z1934⟩,Z3433,(R (R (R Z4777 u72 72) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5071 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1262,Z6721,Z1262,Z1262⟩,⟨(R u113 Z2528 113),Z7333,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3686⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5267 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,(R Z6844 u110 110),Z1407,Z1407⟩,⟨(R u113 Z2955 113),Z7677,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u108 Z611 108),(R Z5571 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6995,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,Z3177,(R Z4480 u102 102)⟩,⟨⟨Z889,Z6147,Z889,Z889⟩,⟨Z2128,(R Z7143 u118 118),Z2128,Z2128⟩,Z3493,(R (R Z4840 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4936 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z6335 u110 110),Z972,Z972⟩,⟨(R u108 Z2218 108),(R Z7186 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3560⟩,⟨⟨(R u1 Z195 1),(R Z5159 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1319 94),Z6748,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u49 Z2550 49),Z7444,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3756⟩,⟨⟨Z478,(R Z5326 u86 86),Z478,Z478⟩,⟨(R Z1446 u84 84),(R (R Z6881 u116 116) u118 118),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z3014 u106 106),(R (R Z7766 u116 116) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4136⟩,⟨⟨(R Z694 u30 30),(R (R Z5794 u102 102) u103 103),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1791,(R (R Z7034 u116 116) u118 118),Z1791,Z1791⟩,(R (R u127 (R (R Z3263 u111 111) u119 119) 127) u128 128),(R Z4656 u106 106)⟩⟩,⟨⟨⟨Z35,Z4980,Z35,Z35⟩,⟨Z1049,(R Z6559 u116 116),Z1049,Z1049⟩,⟨Z2341,(R Z7235 u116 116),Z2341,Z2341⟩,Z3615⟩,⟨⟨Z261,(R Z5209 u84 84),Z261,Z261⟩,⟨Z1366,(R Z6775 u110 110),Z1366,Z1366⟩,⟨(R Z2669 u56 56),Z7599,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3848⟩,⟨⟨Z512,(R (R (R Z5383 u86 86) u102 102) u106 106),Z512,Z512⟩,⟨(R u94 Z1527 94),Z6902,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z3071,(R (R Z7813 u110 110) u118 118),Z3071,Z3071⟩,(R (R Z4224 u84 84) u103 103)⟩,⟨⟨(R u15 Z738 15),Z5963,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1894,Z7067,Z1894,Z1894⟩,Z3380,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5040 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1153 u24 24),(R (R Z6691 u110 110) u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2369 u48 48),(R Z7270 u118 118),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3654⟩,⟨⟨(R u15 Z308 15),(R (R Z5239 u84 84) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1395,Z6817,Z1395,Z1395⟩,⟨Z2778,(R Z7649 u116 116),Z2778,Z2778⟩,Z3878⟩,⟨⟨(R Z589 u44 44),Z5519,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6943 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3128 63),(R Z4388 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6071,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,(R Z7116 u118 118),Z1944,Z1944⟩,Z3451,(R (R Z4785 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5075 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1285,(R Z6727 u110 110),Z1285,Z1285⟩,⟨(R u113 Z2532 113),(R Z7341 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3704⟩,⟨⟨(R u1 Z415 1),(R (R Z5280 u84 84) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,Z6848,Z1411,Z1411⟩,⟨Z2977,(R (R Z7685 u116 116) u118 118),Z2977,Z2977⟩,(R Z4044 u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z5599 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3199 u30 30),Z4512⟩,⟨⟨(R Z914 u84 84),Z6166,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2134 u106 106),Z7151,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3500,(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4941 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z6446,Z979,Z979⟩,⟨(R u108 Z2225 108),(R Z7198 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3574⟩,⟨⟨(R u1 Z213 1),(R (R Z5193 u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,Z6754,Z1324,Z1324⟩,⟨(R u113 Z2577 113),(R Z7459 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3773⟩,⟨⟨Z484,(R (R Z5332 u86 86) u103 103),Z484,Z484⟩,⟨(R Z1470 u30 30),Z6886,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z3018,Z7775,Z3018,Z3018⟩,(R Z4164 u106 106)⟩,⟨⟨(R u94 Z705 94),(R (R Z5801 u102 102) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1817 u103 103),Z7038,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3317,Z4692⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z6587 u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7253 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3619⟩,⟨⟨Z269,(R Z5220 u84 84),Z269,Z269⟩,⟨Z1375,Z6781,Z1375,Z1375⟩,⟨(R u49 Z2706 49),Z7606,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3859⟩,⟨⟨(R u79 Z539 79),(R (R Z5396 u86 86) u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1533 94),Z6908,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z3086,(R (R Z7837 u110 110) u116 116),Z3086,Z3086⟩,(R Z4252 u84 84)⟩,⟨⟨(R u79 Z748 79),Z5991,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7097,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3395,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1161 88),(R Z6707 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7289 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3665⟩,⟨⟨(R u79 Z340 79),(R Z5246 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,Z6823,Z1399,Z1399⟩,⟨(R u49 Z2921 49),(R Z7657 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩,⟨⟨Z594,Z5540,Z594,Z594⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6972,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3153 127),Z4404⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6095 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z7131,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3458,(R (R Z4793 u72 72) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5081 u86 86) u106 106),Z141,Z141⟩,⟨Z1290,Z6731,Z1290,Z1290⟩,⟨(R u113 Z2536 113),Z7361,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3719⟩,⟨⟨(R u65 Z440 65),(R (R Z5290 u84 84) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z6854 u118 118),Z1418,Z1418⟩,⟨Z2986,(R Z7737 u110 110),Z2986,Z2986⟩,Z4068⟩,⟨⟨(R u79 Z647 79),(R Z5623 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7006 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z926,Z6199,Z926,Z926⟩,⟨Z2144,(R (R Z7167 u110 110) u116 116),Z2144,Z2144⟩,Z3510,(R Z4889 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4946 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z6483 u116 116),Z986,Z986⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z7223 u110 110),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3585⟩,⟨⟨(R u65 Z227 65),(R (R Z5197 u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1331 94),(R Z6760 u110 110),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u49 Z2598 49),(R Z7487 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3813⟩,⟨⟨Z497,(R Z5341 u86 86),Z497,Z497⟩,⟨(R u94 Z1480 94),Z6892,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 Z3045 127),(R (R Z7791 u110 110) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4188⟩,⟨⟨(R u15 Z727 15),(R Z5816 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),(R Z7049 u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3323,(R (R Z4734 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5005 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,Z6607,Z1083,Z1083⟩,⟨Z2355,Z7257,Z2355,Z2355⟩,Z3637⟩,⟨⟨Z273,(R (R Z5226 u84 84) u102 102),Z273,Z273⟩,⟨Z1382,(R Z6791 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2744 113),Z7622,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3864⟩,⟨⟨(R u79 Z555 79),Z5429,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1542 94),Z6916,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z3097 u44 44),(R Z7841 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z6019 u116 116),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1930,(R Z7104 u116 116),Z1930,Z1930⟩,Z3417,(R (R Z4771 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5065 u84 84) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z6715,Z1235,Z1235⟩,⟨(R u49 Z2524 49),Z7295,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3679⟩,⟨⟨(R Z374 u24 24),(R Z5257 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1403,Z6828,Z1403,Z1403⟩,⟨(R u113 Z2946 113),(R Z7665 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R u108 Z601 108),(R (R Z5559 u103 103) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1606,(R Z6980 u118 118),Z1606,Z1606⟩,(R u127 Z3164 127),(R Z4440 u103 103)⟩,⟨⟨Z875,Z6119,Z875,Z875⟩,⟨Z2105,Z7136,Z2105,Z2105⟩,Z3465,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5095 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1297,Z6736,Z1297,Z1297⟩,⟨(R u49 Z2542 49),(R (R Z7392 u110 110) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3737⟩,⟨⟨(R u65 Z449 65),(R (R Z5296 u84 84) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1426,Z6862,Z1426,Z1426⟩,⟨Z2992,(R Z7745 u116 116),Z2992,Z2992⟩,(R Z4088 u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z5717 u102 102) u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,(R Z7013 u116 116),Z1737,Z1737⟩,(R u63 Z3235 63),(R Z4604 u102 102)⟩,⟨⟨Z960,(R Z6225 u118 118),Z960,Z960⟩,⟨Z2154,(R Z7171 u116 116),Z2154,Z2154⟩,Z3527,(R Z4914 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4928 u84 84) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z6283 u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2212 u44 44),Z7179,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3542⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5139 u102 102),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1308,(R Z6745 u116 116),Z1308,Z1308⟩,⟨(R u49 Z2547 49),Z7424,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3746⟩,⟨⟨Z471,(R (R Z5318 u86 86) u102 102),Z471,Z471⟩,⟨(R Z1442 u84 84),(R (R Z6878 u110 110) u116 116),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z3006,(R (R Z7763 u110 110) u116 116),Z3006,Z3006⟩,Z4116⟩,⟨⟨Z682,(R (R (R Z5789 u102 102) u103 103) u106 106),Z682,Z682⟩,⟨(R u36 Z1770 36),(R (R Z7031 u110 110) u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u63 Z3247 63),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4968,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z6547,Z1025,Z1025⟩,⟨Z2319,Z7229,Z2319,Z2319⟩,Z3595⟩,⟨⟨(R u65 Z239 65),(R (R Z5206 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6767,Z1341,Z1341⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7594 u116 116),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3830⟩,⟨⟨(R Z509 u106 106),(R (R Z5366 u86 86) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1491,(R Z6899 u118 118),Z1491,Z1491⟩,⟨(R u127 Z3062 127),(R Z7796 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4208 u84 84)⟩,⟨⟨(R u15 Z734 15),Z5862,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,Z7058,Z1873,Z1873⟩,Z3372,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5027 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6659 u110 110),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2366,Z7264,Z2366,Z2366⟩,Z3645⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5234 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1392,(R Z6814 u110 110),Z1392,Z1392⟩,⟨(R Z2774 u56 56),Z7644,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3875⟩,⟨⟨Z579,(R Z5488 u106 106),Z579,Z579⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6936,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7852 u116 116) u118 118),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4344 u106 106)⟩,⟨⟨(R u15 Z764 15),Z6039,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1941,Z7112,Z1941,Z1941⟩,Z3434,(R (R Z4782 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5072 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1265,Z6722,Z1265,Z1265⟩,⟨(R u113 Z2529 113),Z7335,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3697⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5277 u84 84) u102 102) u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1408,(R Z6845 u116 116),Z1408,Z1408⟩,⟨(R u113 Z2956 113),(R (R Z7682 u110 110) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R Z612 u80 80),Z5575,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1659,(R Z6997 u110 110),Z1659,Z1659⟩,Z3182,(R Z4484 u103 103)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6155 u110 110),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2130 u106 106),Z7144,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3495,(R (R Z4850 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4937 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,Z6411,Z973,Z973⟩,⟨(R u108 Z2219 108),Z7190,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3561⟩,⟨⟨(R u1 Z200 1),(R Z5163 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1320 94),Z6749,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2551 49),(R Z7450 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3763⟩,⟨⟨Z480,(R Z5327 u86 86),Z480,Z480⟩,⟨Z1447,(R Z6882 u116 116),Z1447,Z1447⟩,⟨(R Z3015 u106 106),(R Z7767 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4140⟩,⟨⟨(R Z695 u30 30),(R (R Z5795 u102 102) u103 103),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7035 u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u63 Z3265 63),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4982 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z6563 u118 118),Z1065,Z1065⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7236 u118 118),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3616⟩,⟨⟨Z262,(R Z5210 u84 84),Z262,Z262⟩,⟨Z1369,(R Z6776 u116 116),Z1369,Z1369⟩,⟨Z2700,(R Z7601 u110 110),Z2700,Z2700⟩,Z3849⟩,⟨⟨(R u15 Z518 15),(R (R Z5384 u86 86) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1529 94),Z6904,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z3073,(R Z7814 u110 110),Z3073,Z3073⟩,(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R u15 Z739 15),Z5979,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1896,(R Z7079 u116 116),Z1896,Z1896⟩,Z3392,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5041 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R (R Z6695 u110 110) u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2370 u48 48),(R Z7280 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3660⟩,⟨⟨(R u15 Z309 15),(R (R Z5240 u84 84) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1396,Z6819,Z1396,Z1396⟩,⟨(R u63 Z2826 63),(R Z7650 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨(R Z590 u44 44),Z5530,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6945,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3140 63),(R Z4393 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6079,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1950 u40 40),Z7117,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3452,(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5077 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1286,(R Z6728 u116 116),Z1286,Z1286⟩,⟨(R u113 Z2533 113),Z7342,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3706⟩,⟨⟨(R u1 Z426 1),(R (R Z5283 u84 84) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z6850,Z1412,Z1412⟩,⟨Z2978,(R Z7686 u116 116),Z2978,Z2978⟩,(R Z4048 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5601 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7001,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3200 u30 30),(R Z4520 u102 102)⟩,⟨⟨(R Z915 u86 86),Z6171,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2141,(R Z7159 u110 110),Z2141,Z2141⟩,Z3503,(R (R Z4870 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4943 u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z6455,Z980,Z980⟩,⟨(R Z2241 u111 111),(R Z7199 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3575⟩,⟨⟨(R u65 Z221 65),(R (R Z5194 u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1325 94),Z6755,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7460,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3774⟩,⟨⟨Z486,(R (R Z5333 u86 86) u106 106),Z486,Z486⟩,⟨(R Z1471 u30 30),Z6888,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 Z3024 63),(R Z7783 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4168⟩,⟨⟨(R u94 Z714 94),(R Z5802 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u36 Z1821 36),Z7041,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3318,Z4704⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4993 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z6591 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2347 u111 111),(R Z7254 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3620⟩,⟨⟨Z270,(R Z5221 u84 84),Z270,Z270⟩,⟨Z1376,Z6783,Z1376,Z1376⟩,⟨(R u49 Z2707 49),(R Z7608 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3860⟩,⟨⟨(R u79 Z544 79),(R (R Z5401 u86 86) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1536 94),(R Z6913 u110 110),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z3094 u44 44),(R (R Z7838 u110 110) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4260 u86 86)⟩,⟨⟨(R u79 Z749 79),Z5995,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7098,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3397,(R (R (R Z4768 u72 72) u84 84) u86 86)⟩⟩,⟨⟨⟨Z87,(R Z5059 u84 84),Z87,Z87⟩,⟨(R Z1181 u119 119),(R Z6711 u118 118),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u49 Z2509 49),(R (R Z7290 u116 116) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3666⟩,⟨⟨(R u79 Z343 79),(R (R Z5249 u84 84) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R Z6825 u110 110),Z1400,Z1400⟩,⟨(R u49 Z2932 49),Z7659,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨(R u108 Z595 108),(R (R Z5552 u102 102) u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6974,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3154 127),Z4420⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6099,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z7133 u110 110),Z2083,Z2083⟩,Z3460,(R (R Z4797 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z5082 u86 86),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1291,Z6732,Z1291,Z1291⟩,⟨(R u113 Z2537 113),Z7369,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3722⟩,⟨⟨(R u65 Z441 65),(R (R Z5291 u84 84) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,Z6855,Z1421,Z1421⟩,⟨Z2987,(R Z7739 u118 118),Z2987,Z2987⟩,Z4072⟩,⟨⟨(R u79 Z648 79),(R Z5624 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7007 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3232 63),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z937,Z6203,Z937,Z937⟩,⟨Z2145,(R (R Z7168 u110 110) u118 118),Z2145,Z2145⟩,Z3517,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4950 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z6487 u118 118),Z990,Z990⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R Z7224 u116 116),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,Z3589⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1332 94),(R Z6761 u116 116),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u49 Z2610 49),(R Z7488 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3814⟩,⟨⟨Z499,(R (R Z5343 u86 86) u102 102),Z499,Z499⟩,⟨(R u94 Z1481 94),Z6893,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 Z3049 127),(R (R Z7792 u110 110) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R u15 Z728 15),(R (R Z5817 u103 103) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z7050 u116 116),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,Z3324,(R (R Z4735 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,(R Z6615 u110 110),Z1086,Z1086⟩,⟨Z2356,Z7259,Z2356,Z2356⟩,Z3639⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5227 u84 84) u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1387,Z6792,Z1387,Z1387⟩,⟨(R u113 Z2745 113),(R (R Z7627 u110 110) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3866⟩,⟨⟨(R u79 Z557 79),(R Z5436 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1545 94),Z6920,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u108 Z3100 108),(R Z7842 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4312 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6023 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,Z7106,Z1931,Z1931⟩,Z3418,(R (R Z4772 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5066 u84 84) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,Z6716,Z1236,Z1236⟩,⟨(R u113 Z2525 113),(R Z7304 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3680⟩,⟨⟨(R Z375 u40 40),(R (R Z5259 u84 84) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1404,Z6839,Z1404,Z1404⟩,⟨(R u113 Z2947 113),Z7666,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3992 u72 72)⟩,⟨⟨Z605,(R Z5564 u103 103),Z605,Z605⟩,⟨(R (R Z1627 u24 24) u30 30),Z6981,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u127 Z3165 127),(R Z4444 u106 106)⟩,⟨⟨Z886,Z6131,Z886,Z886⟩,⟨Z2107,Z7137,Z2107,Z2107⟩,Z3488,(R (R Z4817 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5106 u102 102),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1298,Z6738,Z1298,Z1298⟩,⟨(R u49 Z2543 49),(R (R Z7395 u116 116) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3739⟩,⟨⟨(R u65 Z450 65),(R (R Z5297 u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,(R Z6870 u110 110),Z1427,Z1427⟩,⟨Z2995,(R Z7746 u118 118),Z2995,Z2995⟩,(R Z4092 u103 103)⟩,⟨⟨Z669,(R (R Z5718 u102 102) u106 106),Z669,Z669⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z7014 u118 118),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u63 Z3238 63),(R Z4616 u102 102)⟩,⟨⟨Z961,(R Z6227 u118 118),Z961,Z961⟩,⟨Z2155,(R Z7172 u118 118),Z2155,Z2155⟩,Z3528,(R (R Z4921 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4930 u84 84) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),Z6291,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2214 u44 44),(R Z7184 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3543⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z5157 u102 102) u103 103),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z1311 u30 30),(R Z6746 u118 118),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2548 49),(R Z7431 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3747⟩,⟨⟨Z472,(R (R Z5319 u86 86) u103 103),Z472,Z472⟩,⟨Z1443,(R (R Z6879 u110 110) u118 118),Z1443,Z1443⟩,⟨(R Z3012 u106 106),(R (R Z7764 u110 110) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4120⟩,⟨⟨Z689,(R (R Z5790 u102 102) u103 103),Z689,Z689⟩,⟨(R u36 Z1773 36),(R (R Z7032 u110 110) u118 118),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u127 Z3253 127),(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4970 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z6555 u110 110),Z1046,Z1046⟩,⟨Z2338,Z7230,Z2338,Z2338⟩,Z3613⟩,⟨⟨Z247,(R (R Z5207 u84 84) u86 86),Z247,Z247⟩,⟨Z1343,Z6769,Z1343,Z1343⟩,⟨Z2656,(R Z7595 u118 118),Z2656,Z2656⟩,Z3842⟩,⟨⟨(R Z510 u106 106),(R Z5371 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1492,Z6900,Z1492,Z1492⟩,⟨(R u127 Z3063 127),(R Z7804 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u15 Z735 15),Z5955,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,Z7062,Z1892,Z1892⟩,Z3375,(R (R Z4751 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5028 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z6663 u116 116),Z1129,Z1129⟩,⟨Z2367,(R Z7268 u110 110),Z2367,Z2367⟩,Z3649⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z5236 u84 84),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1393,(R Z6815 u116 116),Z1393,Z1393⟩,⟨(R Z2775 u56 56),Z7646,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3876⟩,⟨⟨(R Z587 u44 44),(R Z5492 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6937,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,Z3124,Z4368⟩,⟨⟨(R u15 Z766 15),Z6063,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R Z7114 u110 110),Z1942,Z1942⟩,Z3436,(R (R Z4783 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5073 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1282,Z6723,Z1282,Z1282⟩,⟨(R u113 Z2530 113),(R Z7339 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3701⟩,⟨⟨Z406,(R (R (R Z5278 u84 84) u102 102) u106 106),Z406,Z406⟩,⟨Z1409,(R Z6846 u118 118),Z1409,Z1409⟩,⟨(R u113 Z2958 113),(R (R Z7683 u110 110) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z618,Z5579,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6998 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3188,(R Z4488 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z6159 u116 116),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2131 u106 106),(R Z7148 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3496,(R Z4857 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4938 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R Z6435 u110 110),Z974,Z974⟩,⟨(R u108 Z2223 108),Z7192,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3566⟩,⟨⟨(R u1 Z201 1),(R Z5164 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1321 94),Z6751,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2575 113),(R Z7451 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3765⟩,⟨⟨Z481,(R Z5329 u86 86),Z481,Z481⟩,⟨Z1464,(R Z6883 u118 118),Z1464,Z1464⟩,⟨(R Z3016 u106 106),(R Z7768 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4156 u102 102)⟩,⟨⟨Z702,(R (R Z5796 u102 102) u106 106),Z702,Z702⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7036 u118 118),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u63 Z3268 63),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4984 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z6567,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7248,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3617⟩,⟨⟨Z263,(R (R Z5213 u84 84) u102 102),Z263,Z263⟩,⟨Z1370,(R Z6777 u118 118),Z1370,Z1370⟩,⟨(R u49 Z2701 49),(R Z7602 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3854⟩,⟨⟨(R u15 Z519 15),(R (R Z5385 u86 86) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1530 94),Z6905,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z3075,(R (R Z7815 u116 116) u118 118),Z3075,Z3075⟩,(R Z4232 u84 84)⟩,⟨⟨(R u15 Z741 15),Z5981,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z7080 u118 118),Z1897,Z1897⟩,Z3393,(R (R Z4759 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1156 88),(R Z6697 u110 110),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7287 u110 110) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3661⟩,⟨⟨(R u15 Z317 15),(R Z5241 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1397,Z6820,Z1397,Z1397⟩,⟨Z2912,Z7651,Z2912,Z2912⟩,Z3880⟩,⟨⟨(R Z591 u44 44),(R Z5533 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6961,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3151 127),(R Z4396 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6087 u110 110),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z7128,Z1989,Z1989⟩,Z3455,(R (R (R Z4790 u72 72) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5079 u86 86) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,(R Z6729 u118 118),Z1287,Z1287⟩,⟨(R u113 Z2534 113),Z7356,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3716⟩,⟨⟨(R u65 Z434 65),(R (R Z5284 u84 84) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z6852 u110 110),Z1413,Z1413⟩,⟨Z2981,(R Z7687 u118 118),Z2981,Z2981⟩,(R Z4056 u84 84)⟩,⟨⟨(R u79 Z645 79),Z5606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7003,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3201 u30 30),(R Z4524 u103 103)⟩,⟨⟨Z917,Z6175,Z917,Z917⟩,⟨Z2142,(R Z7160 u116 116),Z2142,Z2142⟩,Z3505,(R (R Z4874 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4944 u86 86) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z6459,Z984,Z984⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7217,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3577⟩,⟨⟨(R u65 Z225 65),(R (R Z5195 u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1326 94),Z6756,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u49 Z2595 49),(R (R Z7484 u110 110) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3794⟩,⟨⟨Z488,(R Z5335 u86 86),Z488,Z488⟩,⟨(R u94 Z1478 94),Z6889,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 Z3025 63),(R Z7785 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4172⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5805 u102 102),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u36 Z1822 36),Z7043,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3319,Z4708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4995 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z6595 u118 118),Z1075,Z1075⟩,⟨Z2353,(R Z7255 u118 118),Z2353,Z2353⟩,Z3632⟩,⟨⟨Z271,(R Z5222 u84 84),Z271,Z271⟩,⟨Z1377,Z6784,Z1377,Z1377⟩,⟨(R u49 Z2719 49),Z7611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861⟩,⟨⟨(R u79 Z545 79),(R (R Z5402 u86 86) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1538 94),(R Z6914 u116 116),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z3095 u44 44),(R Z7839 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R u79 Z751 79),Z6007,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),Z7099,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3399,(R (R Z4769 u72 72) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5060 u84 84),Z88,Z88⟩,⟨(R u120 (R u88 Z1217 88) 120),Z6713,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u49 Z2510 49),(R Z7291 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3670⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5251 u84 84) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R Z6826 u116 116),Z1401,Z1401⟩,⟨(R u113 Z2940 113),(R Z7663 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨Z599,(R Z5557 u102 102),Z599,Z599⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6978 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3162 127),Z4428⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6103,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,(R Z7134 u116 116),Z2084,Z2084⟩,Z3462,(R (R Z4798 u72 72) u86 86)⟩⟩,⟨⟨⟨Z158,(R Z5086 u86 86),Z158,Z158⟩,⟨Z1292,Z6733,Z1292,Z1292⟩,⟨(R u113 Z2540 113),Z7376,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3733⟩,⟨⟨(R u65 Z446 65),(R (R Z5292 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1423,(R Z6860 u116 116),Z1423,Z1423⟩,⟨Z2989,Z7740,Z2989,Z2989⟩,Z4080⟩,⟨⟨(R u79 Z657 79),(R Z5636 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z7008,Z1712,Z1712⟩,(R u63 Z3233 63),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z940,(R Z6219 u110 110),Z940,Z940⟩,⟨Z2146,(R Z7169 u110 110),Z2146,Z2146⟩,Z3524,(R Z4905 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4957 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z995 u24 24),Z6491,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2295,(R Z7225 u118 118),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5200 u84 84) u86 86) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1333 94),(R Z6762 u118 118),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2634 113),Z7577,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3816⟩,⟨⟨Z506,(R Z5350 u86 86),Z506,Z506⟩,⟨(R u94 Z1482 94),Z6895,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 Z3050 127),(R Z7793 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u15 Z730 15),(R (R Z5818 u103 103) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z7051 u118 118),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,Z3325,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5011,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z6619 u116 116),Z1095,Z1095⟩,⟨Z2357,(R Z7261 u110 110),Z2357,Z2357⟩,Z3641⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5228 u84 84) u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1388,Z6806,Z1388,Z1388⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z7631 u116 116),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,Z3868⟩,⟨⟨Z562,(R Z5457 u106 106),Z562,Z562⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z6929 u116 116),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z3101,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3101,Z3101⟩,Z4316⟩,⟨⟨(R u15 Z760 15),Z6027,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,Z7108,Z1932,Z1932⟩,Z3420,(R (R Z4773 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5067 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,Z6718,Z1259,Z1259⟩,⟨(R u113 Z2526 113),Z7322,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3682⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5261 u84 84) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1405,Z6840,Z1405,Z1405⟩,⟨(R u113 Z2952 113),(R Z7674 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3996 u72 72)⟩,⟨⟨(R u108 Z606 108),(R Z5567 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1629 u30 30),Z6992,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u127 Z3166 127),Z4464⟩,⟨⟨Z887,Z6135,Z887,Z887⟩,⟨Z2108,(R Z7141 u110 110),Z2108,Z2108⟩,Z3489,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5113,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1302,Z6739,Z1302,Z1302⟩,⟨(R u49 Z2544 49),(R Z7396 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3741⟩,⟨⟨(R u65 Z452 65),(R Z5302 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1433,(R Z6871 u116 116),Z1433,Z1433⟩,⟨Z2998,(R Z7755 u110 110),Z2998,Z2998⟩,(R Z4096 u106 106)⟩,⟨⟨Z671,(R Z5719 u102 102),Z671,Z671⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z7023 u110 110),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u63 Z3239 63),(R Z4620 u102 102)⟩,⟨⟨Z962,Z6231,Z962,Z962⟩,⟨Z2156,Z7173,Z2156,Z2156⟩,Z3531,(R Z4923 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4935 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z6311,Z969,Z969⟩,⟨(R u108 Z2217 108),(R Z7185 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3553⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5158 u102 102) u106 106),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u94 Z1315 94),Z6747,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u49 Z2549 49),(R Z7432 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3749⟩,⟨⟨Z475,(R (R Z5320 u86 86) u106 106),Z475,Z475⟩,⟨(R Z1445 u84 84),(R Z6880 u110 110),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z3013,(R Z7765 u110 110),Z3013,Z3013⟩,Z4132⟩,⟨⟨(R Z692 u30 30),(R (R Z5791 u102 102) u103 103),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1774 36),(R Z7033 u110 110),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u127 Z3256 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4972 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R Z6557 u116 116),Z1048,Z1048⟩,⟨Z2340,(R Z7234 u110 110),Z2340,Z2340⟩,Z3614⟩,⟨⟨Z256,(R Z5208 u84 84),Z256,Z256⟩,⟨Z1364,Z6770,Z1364,Z1364⟩,⟨(R u36 Z2667 36),Z7596,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3847⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5382 u86 86) u102 102) u103 103),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1499,Z6901,Z1499,Z1499⟩,⟨Z3068,(R (R Z7812 u110 110) u116 116),Z3068,Z3068⟩,(R (R Z4220 u84 84) u102 102)⟩,⟨⟨(R u15 Z737 15),Z5959,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1893,(R Z7065 u116 116),Z1893,Z1893⟩,Z3378,(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5029 u103 103) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1150 u24 24),(R Z6667 u118 118),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2368,(R Z7269 u116 116),Z2368,Z2368⟩,Z3652⟩,⟨⟨Z300,(R (R Z5238 u84 84) u102 102),Z300,Z300⟩,⟨Z1394,(R Z6816 u118 118),Z1394,Z1394⟩,⟨(R Z2776 u56 56),(R Z7648 u110 110),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3877⟩,⟨⟨(R Z588 u44 44),Z5510,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z6942 u110 110),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R u63 Z3127 63),Z4372⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6067,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,(R Z7115 u116 116),Z1943,Z1943⟩,Z3437,(R (R Z4784 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5074 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1283,Z6725,Z1283,Z1283⟩,⟨(R u113 Z2531 113),(R Z7340 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3703⟩,⟨⟨(R u1 Z414 1),(R (R Z5279 u84 84) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z6847,Z1410,Z1410⟩,⟨Z2965,(R Z7684 u110 110),Z2965,Z2965⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u15 Z621 15),Z5586,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6999 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3194,Z4496⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z6163 u118 118),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2133 u106 106),(R Z7150 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3498,(R (R (R Z4868 u72 72) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4939 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z6439 u116 116),Z978,Z978⟩,⟨(R u108 Z2224 108),Z7193,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3572⟩,⟨⟨(R u1 Z206 1),Z5178,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,Z6752,Z1322,Z1322⟩,⟨(R u113 Z2576 113),(R Z7458 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3771⟩,⟨⟨Z483,(R (R Z5331 u86 86) u102 102),Z483,Z483⟩,⟨(R Z1469 u30 30),Z6884,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z3017 u106 106),Z7770,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u94 Z703 94),(R (R Z5800 u102 102) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7037,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u63 Z3271 63),Z4676⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z6579,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7249,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3618⟩,⟨⟨Z267,(R (R Z5215 u84 84) u106 106),Z267,Z267⟩,⟨Z1371,Z6778,Z1371,Z1371⟩,⟨(R u49 Z2705 49),Z7604,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3858⟩,⟨⟨(R u15 Z531 15),(R (R Z5388 u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1532 94),Z6907,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z3084,(R Z7816 u116 116),Z3084,Z3084⟩,(R Z4236 u84 84)⟩,⟨⟨(R u79 Z747 79),Z5983,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z7081,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,Z3394,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R (R Z6703 u116 116) u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7288 u110 110) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3663⟩,⟨⟨(R u15 Z320 15),(R Z5245 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,Z6821,Z1398,Z1398⟩,⟨(R u49 Z2920 49),(R Z7656 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩,⟨⟨Z593,(R Z5535 u106 106),Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6970,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3152 127),Z4400⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),Z7129,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3456,(R (R (R Z4791 u72 72) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5080 u86 86) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1288,Z6730,Z1288,Z1288⟩,⟨(R u113 Z2535 113),(R Z7359 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3718⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5285 u84 84) u103 103) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R Z6853 u116 116),Z1414,Z1414⟩,⟨Z2984,Z7735,Z2984,Z2984⟩,(R Z4060 u86 86)⟩,⟨⟨(R u79 Z646 79),Z5607,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7005 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u94 Z3210 94),Z4548⟩,⟨⟨Z922,Z6195,Z922,Z922⟩,⟨Z2143,Z7162,Z2143,Z2143⟩,Z3506,(R (R Z4875 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4945 u86 86) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z6479 u110 110),Z985,Z985⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7218,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3578⟩,⟨⟨(R u65 Z226 65),(R (R Z5196 u84 84) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1327 94),Z6758,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u49 Z2597 49),(R (R Z7486 u116 116) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3810⟩,⟨⟨Z496,(R Z5338 u86 86),Z496,Z496⟩,⟨(R u94 Z1479 94),Z6891,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 Z3037 63),Z7786,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4184⟩,⟨⟨(R u15 Z726 15),(R Z5806 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),Z7044,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3320,Z4732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5003 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6599,Z1082,Z1082⟩,⟨Z2354,Z7256,Z2354,Z2354⟩,Z3635⟩,⟨⟨Z272,(R Z5224 u84 84),Z272,Z272⟩,⟨Z1381,(R Z6790 u116 116),Z1381,Z1381⟩,⟨(R u113 Z2743 113),(R Z7620 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3863⟩,⟨⟨(R u79 Z550 79),(R Z5424 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1539 94),(R Z6915 u118 118),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z3096 u44 44),(R (R Z7840 u116 116) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4280 u86 86) u102 102)⟩,⟨⟨(R u79 Z752 79),(R Z6015 u110 110),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,Z7101,Z1929,Z1929⟩,Z3412,(R (R Z4770 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5064 u84 84) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z6714,(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R u49 Z2515 49),(R Z7292 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3672⟩,⟨⟨Z354,(R Z5256 u84 84),Z354,Z354⟩,⟨Z1402,(R Z6827 u118 118),Z1402,Z1402⟩,⟨(R u113 Z2943 113),(R Z7664 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u108 Z600 108),(R Z5558 u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6979 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3163 127),(R Z4436 u102 102)⟩,⟨⟨Z864,Z6111,Z864,Z864⟩,⟨Z2104,(R Z7135 u118 118),Z2104,Z2104⟩,Z3464,(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5093 u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1296,Z6735,Z1296,Z1296⟩,⟨Z2541,Z7387,Z2541,Z2541⟩,Z3735⟩,⟨⟨(R u65 Z447 65),(R (R Z5293 u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R Z6861 u118 118),Z1424,Z1424⟩,⟨Z2990,(R Z7744 u110 110),Z2990,Z2990⟩,(R Z4086 u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R Z5673 u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1723 36),(R Z7012 u110 110),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z3234 63),(R Z4600 u102 102)⟩,⟨⟨Z941,(R Z6223 u116 116),Z941,Z941⟩,⟨Z2153,(R (R Z7170 u116 116) u118 118),Z2153,Z2153⟩,Z3525,(R Z4912 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4959 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z996 u24 24),Z6535,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2300,Z7226,Z2300,Z2300⟩,Z3593⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1334,Z6763,Z1334,Z1334⟩,⟨(R u113 Z2635 113),Z7588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3817⟩,⟨⟨(R Z507 u106 106),(R (R Z5354 u86 86) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u94 Z1483 94),(R Z6897 u110 110),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 Z3051 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4200 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z5822 u103 103) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z7052,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,Z3327,(R (R Z4742 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5021 u102 102) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z6623 u118 118),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2358,(R Z7262 u116 116),Z2358,Z2358⟩,Z3642⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z5229 u84 84),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1389,Z6808,Z1389,Z1389⟩,⟨Z2762,(R Z7632 u118 118),Z2762,Z2762⟩,Z3873⟩,⟨⟨Z565,(R (R Z5474 u102 102) u106 106),Z565,Z565⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6931,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u108 Z3107 108),(R (R Z7850 u110 110) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4336 u102 102)⟩,⟨⟨(R u15 Z761 15),Z6031,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1933,Z7109,Z1933,Z1933⟩,Z3432,(R (R (R Z4775 u72 72) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5068 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1260,Z6719,Z1260,Z1260⟩,⟨(R u113 Z2527 113),Z7331,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3683⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5266 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1406,Z6842,Z1406,Z1406⟩,⟨(R u113 Z2953 113),(R Z7675 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u108 Z607 108),(R Z5570 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6993,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z3175,Z4468⟩,⟨⟨Z888,Z6139,Z888,Z888⟩,⟨Z2109,(R Z7142 u116 116),Z2109,Z2109⟩,Z3491,(R (R Z4829 u72 72) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5118 u102 102),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1303,Z6742,Z1303,Z1303⟩,⟨(R u49 Z2545 49),(R Z7397 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3742⟩,⟨⟨Z455,(R Z5305 u84 84),Z455,Z455⟩,⟨Z1436,(R Z6872 u118 118),Z1436,Z1436⟩,⟨Z3002,(R Z7756 u116 116),Z3002,Z3002⟩,Z4098⟩,⟨⟨Z676,(R Z5723 u102 102),Z676,Z676⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7024 u116 116),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u63 Z3241 63),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R Z964 u84 84),Z6255,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2189,Z7176,Z2189,Z2189⟩,Z3536,(R Z4924 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19905 ok19905)
