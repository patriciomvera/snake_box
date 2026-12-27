import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 7969885250431186681906) (lf 57349)) (node (lf 4362346525) (lf 622608) (lf 4362346525) (lf 4362346525)) (node (lf 16040714439) (lf 13422395464) (lf 16040714439) (lf 16040714439)) (node (lf 16980582643) (lf 972878680487821320) (lf 16980582643) (lf 16980582643))) (node (node (lf 10403029131) (lf 10939662352) (lf 990902981850005578) (lf 10403029131)) (node (lf 32439284424723) (lf 10201169944) (lf 32439284424723) (lf 32439284424723)) (node (lf 136904298930329) (lf 9298276029010826690656) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020102025499227553884) (lf 8117396131735627300876) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 86321931657363) (lf 963877534855512118) (lf 86321931657363) (lf 86321931657363)) (node (lf 67624059232307) (lf 8265069172313467502620) (lf 67624059232307) (lf 67624059232307)) (node (lf 17248821469) (lf 108864469516324) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 7969840197942238478356) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 1135007169977614390) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044872) (lf 972888583004946506) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473723) (lf 909835981346619428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7305757431078695960632) (lf 1597575)) (node (lf 417827) (lf 702645107840745496) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 8265123239698251857992) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 120959433146376) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 13087473688) (lf 7969939304621831503942) (lf 9887797105876965343236)) (node (lf 1466517) (lf 1008889886931681304) (lf 1466517) (lf 1466517)) (node (lf 138003407855819) (lf 108864469516296) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 8560181039900245147660) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 9298275991627431346204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 972882534013272102) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8117477200926966628372) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 1135043456478969976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 1116994970222854202) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 909804095508938760) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 882803394639970342) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8707773031077955321912) (lf 13221666949)) (node (lf 15503515783) (lf 1116976278525034520) (lf 15503515783) (lf 15503515783)) (node (lf 135804250415255) (lf 136347495825484) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 6789068428839538032652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143082815497) (lf 85766403784732) (lf 8707908156658962727000) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 891817738975625228) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 828743699055018004) (lf 1958111) (lf 1958111))) (node (node (lf 48929945329673) (lf 136352529055808) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 13825065006) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 909832140035276850) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 107763548373028) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 1008892084880637968) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270277) (lf 981894675969933376) (lf 14564270277) (lf 14564270277)) (node (lf 16980484331) (lf 93461307228168) (lf 16980484331) (lf 16980484331)) (node (lf 3227987) (lf 8707755006783841157158) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852209159) (lf 107214866432016) (lf 8707755018878469062716) (lf 40133852209159)) (node (lf 1548459) (lf 900803493190172696) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 14630649946) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 1062926485121433612) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 107214866432046) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695606) (lf 85769423683612) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 794719) (lf 107762072150036) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 7305712375291212873748) (lf 17249018081) (lf 17249018081))) (node (node (lf 972878684850667668) (lf 138549404860492) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 96718788228421268288241696) (lf 100060658925622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 115461875032146) (lf 16577798375) (lf 16577798375)) (node (lf 3440943) (lf 1062950674377408548) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 900822184887795728) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 14630469696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 990885382684229640) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342685) (lf 8560262121186212380714) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 7969903264829696196658) (lf 155655)) (node (lf 6509830169) (lf 1135020364117164048) (lf 6509830169) (lf 6509830169)) (node (lf 15034073288) (lf 109958679593032) (lf 15034073288) (lf 15034073288)) (node (lf 2072825) (lf 107764756480008) (lf 2072825) (lf 2072825))) (node (node (lf 13624270987) (lf 138546787147792) (lf 990907379896516690) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 1134990677303197720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1117015867454570648) (lf 118760074371160) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599021) (lf 7969840193544191967244) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537345173) (lf 100066497790006) (lf 10537345173) (lf 10537345173)) (node (lf 67623924949035) (lf 119857237147676) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005191840) (lf 118760074313764) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 891820488291565588) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 1117010366271782998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 136351656640566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 990910678095855704) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 1062958370958917668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8707709980683172020280) (lf 1335443)) (node (lf 160531180961796) (lf 7379400274593406222360) (lf 160531180961796) (lf 160531180961796)) (node (lf 1089988771729391762) (lf 14362001484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1044943972181000200) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771370446980) (lf 1008913529116033048) (lf 8707836089169320017990) (lf 85771370446980)) (node (lf 103366442500244) (lf 1134990677303492632) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029675210) (lf 118760074313736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 8560199054298754662412) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1135009371618508858) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 102258876825646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 107764958707754) (lf 1925351) (lf 1925351)) (node (lf 3277083) (lf 8117540251321749930004) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663780156267462668) (lf 83567178874896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 12482871354) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 1044912086343319560) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 7305739406784581795878) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1543577607) (lf 113260637044803) (lf 8560280143281303289912) (lf 1543577607)) (node (lf 15637880999) (lf 819738700165857304) (lf 15637880999) (lf 15637880999)) (node (lf 9076798002144061571270) (lf 13825343566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 7969660049559096819724) (lf 16712130777) (lf 16712130777))) (node (node (lf 1224996691971768328) (lf 927831143905607708) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 837755296893321244) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406604316) (lf 945860934504169484) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067577) (lf 945837291111481364) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 917550) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 107764488331320) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 891810587452260388) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 4295344144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044953874296258756) (lf 622656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211023) (lf 13153632264) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 8560280133385698639910) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 109964249595920) (lf 8117540273311982485564) (lf 9739988966106397196292)) (node (lf 1548429) (lf 963853888912883736) (lf 1548429) (lf 1548429)) (node (lf 12691900407449987498056) (lf 136354475212896) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980598971) (lf 7969741114352389636108) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 1335342) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 7600959364060951412764) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 891794096455729172) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8117369114535909539860) (lf 3195139) (lf 3195139))) (node (node (lf 1946378259) (lf 1117005970372755534) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 981884780365217846) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 120959433171036) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 945859281344233508) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 109955995140112) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 16912449600) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332435) (lf 891810587452260360) (lf 8255332435) (lf 8255332435)) (node (lf 3440993) (lf 7969822200036403380274) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 8560235103986494619698) (lf 1106053)) (node (lf 10805813401) (lf 917520) (lf 10805813401) (lf 10805813401)) (node (lf 15034073288) (lf 117661166649416) (lf 15034073288) (lf 15034073288)) (node (lf 2023543) (lf 972880879511109640) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 1044953873959944280) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 9298086838244058185752) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 81370235961352) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 945863683283238924) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 138548935098396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1044942875622440980) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 123158389456992) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 9298167919530025418806) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 666609712007053320) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 972892974139195428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3506557) (lf 990899682509815864) (lf 872488965)) (node (lf 1315106069256880132) (lf 702645112269930520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48934106587207) (lf 16643981388) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 990907372917112840) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 1116999920173121560) (lf 8707809069770579001418) (lf 5301739535)) (node (lf 31339772698647) (lf 85767007617052) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8117540246923703418892) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1335360) (lf 14429905047) (lf 14429905047)) (node (lf 1423172670715281436) (lf 524334) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990891) (lf 945860936517435434) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 1008889885857349648) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745161) (lf 12483166266) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930661) (lf 828743699054886920) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490125) (lf 8117414160427787976742) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 89620398407696) (lf 909834889485434940) (lf 4765048839)) (node (lf 32438747488267) (lf 819738702581776408) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 981897975981359182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016089) (lf 828739301008506892) (lf 16712016089) (lf 16712016089))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837755300114546716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 105013292859412) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 882796796362145812) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210760) (lf 109962102440008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 1117010363385823278) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 107764958855228) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 990889780730806308) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615890572) (lf 100059853537296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 136347495530560) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 118753161674760) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 7969822195638356869162) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205143287027277828) (lf 1335312) (lf 909835989533933638) (lf 9740205143287027277828)) (node (lf 129754989936780) (lf 1116976278525181976) (lf 129754989936780) (lf 129754989936780)) (node (lf 123709622509769) (lf 138555109113976) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846250171) (lf 8560054939110678544396) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 136352529055790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 9298059818845317169180) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 972858889748545556) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 882806691966943252) (lf 3293443) (lf 3293443))) (node (node (lf 3959644171) (lf 14631329882) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 900819986133090358) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 129755526979692) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1062952873400696868) (lf 3326259) (lf 3326259))) (node (node (lf 1237135) (lf 7516717072) (lf 1237135) (lf 1237135)) (node (lf 1495254456089550922) (lf 1117012562409111616) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 2056435) (lf 990889780730806280) (lf 2056435) (lf 2056435)) (node (lf 3539297) (lf 891820490304831538) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8560280139982768406578) (lf 1597573)) (node (lf 1335331) (lf 1117010363385823248) (lf 1335331) (lf 1335331)) (node (lf 12470404365078690807826) (lf 136352864600136) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 108864805060616) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944059559941) (lf 89620398735384) (lf 1062977068562481256) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 136349643374616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 105014769303560) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980353213) (lf 1062957273595084812) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838659603) (lf 927843788759089210) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109979) (lf 1008892085954936860) (lf 138001260109979) (lf 138001260109979)) (node (lf 942147) (lf 107764958674982) (lf 942147) (lf 942147)) (node (lf 3391763) (lf 8117459186528457113620) (lf 3391763) (lf 3391763))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 927843783054721082) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 828739301008310280) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 1062968266563715108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8707755016679445807160) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 83567179055128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 135804250415315) (lf 1008926169741606988) (lf 135804250415315) (lf 135804250415315)) (node (lf 66527500640313) (lf 1044956066809085960) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 8707836095766389784658) (lf 13892706443)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 860280996711710732) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 8707908114877520871436) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 119857706909760) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548475) (lf 138546787123246) (lf 1548475) (lf 1548475)) (node (lf 1990819) (lf 107764958773298) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 909818389160312868) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682645) (lf 85766202163216) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 1135009369001164858) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429734148749317144652) (lf 990873288056143880) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490127) (lf 990899681301856294) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 13086605328) (lf 1044942878306795580) (lf 13355901063)) (node (lf 12550758539) (lf 102264782405656) (lf 12550758539) (lf 12550758539)) (node (lf 53332287348761) (lf 14362214486) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 945832893064970252) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 107212853608476) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 801722101760671764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 6567806583544469602324) (lf 8657969217) (lf 8657969217))) (node (node (lf 119309428072601) (lf 123156241842252) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564855) (lf 7379535399074901999670) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 108864805265478) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 891813885987192868) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 100063074762768) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 113257214492736) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 107763279904776) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391835) (lf 990899681570291754) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 119857706909712) (lf 1044943978355294278) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 7896107267041817853976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441666201) (lf 1117010363386036310) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727732019293) (lf 6936804511016068513804) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1243008891927830546) (lf 107214598045750) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16711622809) (lf 85769423781916) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 105014769303588) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3383707) (lf 882808890990231572) (lf 3383707) (lf 3383707))) (node (node (lf 10537361547) (lf 917571) (lf 10537361547) (lf 10537361547)) (node (lf 125357748953282) (lf 9298059833138968330294) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751488355205487820872) (lf 972886383981690950) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211577) (lf 118760409858084) (lf 3211577) (lf 3211577))) (node (node (lf 8191210140627507527822) (lf 13422362640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339913230) (lf 136347495825472) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 107764488011784) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 990899682107162674) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 8117459203021131530290) (lf 90117)) (node (lf 6509830173) (lf 13825064976) (lf 6509830173) (lf 6509830173)) (node (lf 13893165199) (lf 963880277192048712) (lf 13893165199) (lf 13893165199)) (node (lf 2040051) (lf 990893079265738760) (lf 2040051) (lf 2040051))) (node (node (lf 11476770955) (lf 13087146000) (lf 1044946177378549834) (lf 11476770955)) (node (lf 63225878470707) (lf 963853888912982040) (lf 63225878470707) (lf 63225878470707)) (node (lf 136903761928345) (lf 1135043453861691504) (lf 136903761928345) (lf 136903761928345)) (node (lf 14020102025499227553852) (lf 8560117989505461846028) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10268876947) (lf 981891933365026870) (lf 10268876947) (lf 10268876947)) (node (lf 33539064422427) (lf 927827292662120476) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304993) (lf 108858027065380) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 8117414150532183326740) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 981902377450422358) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 9150512902146787754038) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 972892981051457618) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178813) (lf 972886377069330468) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7969840217733447778360) (lf 1204363)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 13825065036) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 127556503011336) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797112474035109892) (lf 963859940656201752) (lf 8560235114981610897478) (lf 9887797112474035109892)) (node (lf 1548473) (lf 9150593950447406153752) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 108858027065352) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 102265521045562) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 12214255662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 990896932522786854) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 8560199058696801173524) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 702645106632753168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 1135009369000771642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 945832893064773640) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 8707664934791293583398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 107762072780933) (lf 13086515216) (lf 8117540271112959230008) (lf 107762072780933)) (node (lf 1035927981061849222) (lf 1134990677302951960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116164807) (lf 138546787516492) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 6936642381429482881036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224988445433233416) (lf 900827138327379996) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 819740901605031964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 891789698409218060) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 846758097832935444) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846101) (lf 138549404860480) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 14362001454) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 945860937054306354) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 972870983906312228) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730837) (lf 1116978477548142608) (lf 121508719730837) (lf 121508719730837)) (node (lf 15638012101) (lf 109958679560256) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 97859890610184) (lf 16980484325) (lf 16980484325)) (node (lf 3277139) (lf 8560199068592405823526) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 10939269136) (lf 7969903270327254335548) (lf 13745036271621)) (node (lf 1400973) (lf 83567984508952) (lf 1400973) (lf 1400973)) (node (lf 53332287234073) (lf 136354072559706) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599027) (lf 6936723446222775697420) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 109964249595950) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262908952) (lf 1116978477548437532) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778331) (lf 107764958527508) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 7453286327881157722132) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 972878685320454294) (lf 13826023502) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11806492703664705601568) (lf 927841584031465526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 118760410701912) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 107764756480036) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 12482723856) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 15033172032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706664) (lf 1044928579017981960) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3318163) (lf 8560280135584721895466) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3375473) (lf 8560199075189475590194) (lf 548871)) (node (lf 4362346513) (lf 14362001424) (lf 4362346513) (lf 4362346513)) (node (lf 15034073288) (lf 1135017065582264392) (lf 15034073288) (lf 15034073288)) (node (lf 2040037) (lf 891816085010481160) (lf 2040037) (lf 2040037))) (node (node (lf 11476885643) (lf 138551552344080) (lf 1044950575425060946) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 113259898847256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117012018962432152) (lf 105012755791880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599005) (lf 8560136003903971360780) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268876933) (lf 107214598438966) (lf 10268876933) (lf 10268876933)) (node (lf 67623924949019) (lf 123155772080156) (lf 67623924949019) (lf 67623924949019)) (node (lf 843877) (lf 118753631862820) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 909834886801080340) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 138550679928886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 1044953867785855064) (lf 15638241481) (lf 15638241481)) (node (lf 3375425) (lf 945866977925742628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3375485) (lf 891820490707484728) (lf 1597587)) (node (lf 160535408844834) (lf 7600761203478323494936) (lf 160535408844834) (lf 160535408844834)) (node (lf 1089990970752647314) (lf 14630469708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1062958370958917640) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 89620399128600) (lf 8560280150977884684358) (lf 1171471)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 118753631862792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 7969939272735994298380) (lf 909407) (lf 909407))) (node (node (lf 14429642899) (lf 10939367488) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 12482723886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 107763548807210) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8560262109091584475156) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 900803493189845008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 1116994970222952506) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1062926485121237000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 882808892198191142) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 1597475) (lf 8707854095871248138296) (lf 2617319431)) (node (lf 1908921) (lf 7600878297068635340824) (lf 1908921) (lf 1908921)) (node (lf 8191327264458147414166) (lf 136353267253326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 8559955859918876213260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7379535384781250838556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105181121531399715726917660) (lf 972882532268441612) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658067569) (lf 972858889278357524) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 981894683016511560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 16643981358) (lf 16980091037) (lf 16980091037)) (node (lf 1941733) (lf 972878680487878712) (lf 1941733) (lf 1941733)) (node (lf 3211559) (lf 909824986230177828) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 376848) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 117653516156992) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 108856349065224) (lf 7584210991) (lf 7584210991)) (node (lf 3473751) (lf 8707908129171172032550) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760533807327459983364) (lf 10939367440) (lf 8560262131081817030716) (lf 79791760533807327459983364)) (node (lf 1941693) (lf 981868287690801176) (lf 1941693) (lf 1941693)) (node (lf 12691792317210438467608) (lf 138553498501216) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16846315739) (lf 8117315066942334484492) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 1597486) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 109961632350236) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 909832138022010900) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 1135020366734786638) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 1008906378532094006) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 127556503724136) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 972880879511109668) (lf 3195187) (lf 3195187))) (node (node (lf 1269903) (lf 5100797968) (lf 1269903) (lf 1269903)) (node (lf 51132458688525) (lf 1008923970718318656) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332403) (lf 909824986230177800) (lf 8255332403) (lf 8255332403)) (node (lf 3473761) (lf 882808893003497522) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8117540267814424346674) (lf 1138821)) (node (lf 15100813469) (lf 16643981328) (lf 15100813469) (lf 15100813469)) (node (lf 1835208) (lf 119860189937736) (lf 1835208) (lf 1835208)) (node (lf 8121147479) (lf 990895278289027080) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 878301993096364056) (lf 1062968272469459032) (lf 1155085)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 12818087944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050813) (lf 972885281047511052) (lf 17249050813) (lf 17249050813))) (node (node (lf 3691192343) (lf 102265520652346) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 8265105201110486532124) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 860288695038050342) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1062957274131955732) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569883) (lf 1117015863829921888) (lf 51131384569883) (lf 51131384569883)) (node (lf 127007486189767) (lf 1116992771199991862) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 76968229961736) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 1062964968028782628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1044942878038360120) (lf 1409359877)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215151126) (lf 16912449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 990910671452045320) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3154239499) (lf 1134996726496591896) (lf 8117540281008563880010) (lf 3154239499)) (node (lf 65424767508519) (lf 927827290380156956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 666609717040283660) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8560262104693537964044) (lf 2105583) (lf 2105583))) (node (node (lf 7896026202252887867526) (lf 548928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423205656265465914) (lf 123151745286190) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925315) (lf 972882534281707562) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 828753594659684388) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 1116976278524854288) (lf 121506572230797) (lf 121506572230797)) (node (lf 1477237857281687560) (lf 136351925076026) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 62129722662989) (lf 846758097832804360) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359055) (lf 891820489499525158) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 107212584452112) (lf 945863686504464444) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 9297978751853001097240) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 846753699786424332) (lf 16711884985) (lf 16711884985))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 9150422815860589019164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 81370236092436) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 7969741118750436147220) (lf 8658034785) (lf 8658034785))) (node (node (lf 119307280507029) (lf 109964249923656) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 1117015860944044078) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 107764756766780) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 1044932977064558628) (lf 3162411) (lf 3162411))) (node (node (lf 270363) (lf 900819985864507408) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 138546787221568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 120952453365768) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 891820489767960618) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138699) (lf 1597456) (lf 945864786552963142) (lf 1138699)) (node (lf 25841409253391) (lf 1134990677303099416) (lf 25841409253391) (lf 25841409253391)) (node (lf 136904298930391) (lf 8265123247394833252438) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846119099) (lf 882803392895139852) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 10469605404) (lf 1515673) (lf 1515673)) (node (lf 12987084341976450695256) (lf 1044940126843371540) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326211) (lf 7305739396888977145876) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 15033983072) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 129755526299743) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359031) (lf 108864805060644) (lf 3359031) (lf 3359031))) (node (node (lf 1564823) (lf 136347495432208) (lf 1564823) (lf 1564823)) (node (lf 1495254455082893324) (lf 123152819290176) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1990867) (lf 1044932977064558600) (lf 1990867) (lf 1990867)) (node (lf 3162467) (lf 909834888814346290) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 8707854092572713254962) (lf 1138823)) (node (lf 303139) (lf 123152819290128) (lf 303139) (lf 303139)) (node (lf 12470512451469747699730) (lf 138551887888456) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 111063828348936) (lf 7986667575) (lf 7986667575))) (node (node (lf 42332338626565) (lf 83567380529176) (lf 7969903275824812474438) (lf 42332338626565)) (node (lf 1515699) (lf 138548666662936) (lf 1515699) (lf 1515699)) (node (lf 121510733439131) (lf 105015306240008) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 7453376395475658784780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691175943) (lf 12483584058) (lf 3691175943) (lf 3691175943)) (node (lf 138001260044443) (lf 9298167905236374257692) (lf 138001260044443) (lf 138001260044443)) (node (lf 942115) (lf 107763280371750) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 8560181044298291658772) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 136350381572208) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 12482773050) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 846753699786227720) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 1044956066809085988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 7969903268128231079992) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 10200924184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748119) (lf 1135026961187029068) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417176) (lf 1062977062656868360) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 8707908153360427843666) (lf 13892706439)) (node (lf 65424633258007) (lf 819740898383806492) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605901) (lf 860285394758287372) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 747678904554389524) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 123156241842240) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 13422362670) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 107764085678130) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 972868784883023908) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682637) (lf 900805692213133328) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270279) (lf 9298276008120105762874) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314408012) (lf 1044916484389896200) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539279) (lf 1044942876830400550) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 100066497314832) (lf 1062957276816310332) (lf 13356032135)) (node (lf 15772115115) (lf 837753101091291160) (lf 15772115115) (lf 15772115115)) (node (lf 66526426882121) (lf 136353804124246) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615707) (lf 972854491231846412) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 10469507100) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 860285395295158292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 882798995385434132) (lf 8657838145) (lf 8657838145))) (node (node (lf 828750302635278484) (lf 10939662412) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 70922862567481) (lf 102266795671606) (lf 70922862567481) (lf 70922862567481)) (node (lf 7986798631) (lf 111063829307466) (lf 7986798631) (lf 7986798631)) (node (lf 3326251) (lf 945857082320945188) (lf 3326251) (lf 3326251))) (node (node (lf 778267) (lf 1116992771199516688) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 1117005965339246656) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 828755793682972680) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490139) (lf 1044942877098836010) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885902347) (lf 119859854393360) (lf 1062958376864809030) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 8043681219631762702360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136903762043033) (lf 9298276023513268551766) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732019261) (lf 882806691430072332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1243006692703223812) (lf 900827140072210486) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 113260167282716) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 105015306240036) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 7305757411287486660628) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 1597552) (lf 12550643867) (lf 12550643867)) (node (lf 109964384813188) (lf 12214435894) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282196226605860044900) (lf 972886377539240006) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 120959433146404) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 963880277192015888) (lf 1318945) (lf 1318945)) (node (lf 13893198023) (lf 138546787516480) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 891813885987192840) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 1044942877635706930) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 8560181060790966075442) (lf 155653)) (node (lf 2214797329) (lf 963883575726948368) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 981894675969966152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072819) (lf 1044936275599491080) (lf 2072819) (lf 2072819))) (node (node (lf 13624254603) (lf 136350381572112) (lf 1062960575888064586) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 1008889885857775640) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1117015867454570696) (lf 105014501302310) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102025499227422780) (lf 8707691942095406694412) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537312403) (lf 1008906383028650038) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232283) (lf 9298086840443081441308) (lf 67624059232283) (lf 67624059232283)) (node (lf 17248821465) (lf 111063492804644) (lf 17248821465) (lf 17248821465)) (node (lf 3178765) (lf 8560136008302017871892) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 1008923975214694486) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 123157516910646) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 972892974609006674) (lf 16712016103) (lf 16712016103)) (node (lf 3244349) (lf 990900775847247908) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1335435) (lf 3539321) (lf 8117414170323392626744) (lf 1335435)) (node (lf 1400995) (lf 6862891440528599253016) (lf 1400995) (lf 1400995)) (node (lf 1089990970954113218) (lf 963883575726948428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 129755526299656) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 963877532842246168) (lf 8117540278809540624454) (lf 10537246859)) (node (lf 1515669) (lf 9298167903037351002136) (lf 1515669) (lf 1515669)) (node (lf 138003407855771) (lf 111063492804616) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 7748542315054057996300) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 107214866874426) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1008906378532012078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1044940128051331110) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7969939277134040809492) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 83565970915344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 109963645616186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 972854491231649800) (lf 16846250187) (lf 16846250187)) (node (lf 3424585) (lf 6936804525309719674918) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 10939293712) (lf 8560262128882793775160) (lf 1105927)) (node (lf 1515687) (lf 819738699360550936) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 1135043453861691468) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070709319761976) (lf 882786900220477452) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1224996691971784716) (lf 89620667269148) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669463) (lf 9150404801462079504412) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 909804095509356556) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 107762071928852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31338296188937) (lf 109962102145096) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548445) (lf 14630469678) (lf 1548445) (lf 1548445)) (node (lf 15906709733) (lf 972882534818578482) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 846774590507466788) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730829) (lf 1134992876326060048) (lf 121508719730829) (lf 121508719730829)) (node (lf 128107668906181) (lf 1117002666804314176) (lf 128107668906181) (lf 128107668906181)) (node (lf 138554371817700) (lf 101158828146696) (lf 138554371817700) (lf 138554371817700)) (node (lf 3293523) (lf 8560262118987189125158) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852209157) (lf 4496818192) (lf 7969939299124273365052) (lf 40133852209157)) (node (lf 1941675) (lf 927825091357048856) (lf 1941675) (lf 1941675)) (node (lf 66526963769369) (lf 138553095848026) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 882796795825274892) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 13086851118) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058732695576) (lf 1134992876326354972) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778327) (lf 107762072412180) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 7748434233061047418900) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320454292) (lf 113260637323342) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11806492703664705568800) (lf 12214337590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 118760409915480) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 891816085010481188) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 102262098051088) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 917568) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 846774590507466760) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 6936804531906789441586) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 7969939293626715226162) (lf 155659)) (node (lf 6509830161) (lf 14630469648) (lf 6509830161) (lf 6509830161)) (node (lf 1687752) (lf 8043708267617806041160) (lf 1687752) (lf 1687752)) (node (lf 2072805) (lf 909830483788398600) (lf 2072805) (lf 2072805))) (node (node (lf 13624369291) (lf 878287699444989976) (lf 1062964973934575698) (lf 13624369291)) (node (lf 92487031319406406267060242) (lf 927825093638864920) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1117015867454455960) (lf 76972189384712) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980598973) (lf 891820487754694668) (lf 16980598973) (lf 16980598973))) (node (node (lf 10537312389) (lf 1116992774085738550) (lf 10537312389) (lf 10537312389)) (node (lf 67623924883483) (lf 10469900316) (lf 67623924883483) (lf 67623924883483)) (node (lf 876645) (lf 127556167467044) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 972885281584381972) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1117012567442522202) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1008906379606097974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 1062968272133914712) (lf 16712016073) (lf 16712016073)) (node (lf 3408193) (lf 972888576092618788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 909834889216999480) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 85772107743256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 15033172044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 990902974870536200) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 107212585173016) (lf 8707908146763358076998) (lf 1140973575)) (node (lf 31339772796967) (lf 837755296490569756) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 127556167467016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 8560235083095773691916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 13086851136) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1116994970222805038) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 891817740988891178) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 8707836061681529323540) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 10200743952) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 119859250413626) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 81366276538376) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 7305757421183091310630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 10939662403) (lf 8707908139066776682552) (lf 4764803079)) (node (lf 15570763942) (lf 100065759117336) (lf 15570763942) (lf 15570763942)) (node (lf 9076798002144061571222) (lf 8043744299713359953998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018089) (lf 8707529812508821061644) (lf 17249018089) (lf 17249018089))) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 972854491702034444) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 1044916484390027284) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054144109948558278664) (lf 1008916278633300040) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 16912449582) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 972882535221231672) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 945853783786012708) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 136347495284752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081294923) (lf 123151745384512) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 111055640756232) (lf 7449960495) (lf 7449960495)) (node (lf 3490135) (lf 882803394908405802) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 13086851088) (lf 8560280145480326545468) (lf 9740205138888510980100)) (node (lf 1941645) (lf 1008889885857677336) (lf 1941645) (lf 1941645)) (node (lf 12691900403601495359512) (lf 16643981424) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16846315707) (lf 8707610877302113878028) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 117660831105070) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 7896107269240841109532) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 945860935041040404) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 8707664924895688933396) (lf 3260675) (lf 3260675))) (node (node (lf 6107144219) (lf 14362894422) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 100063074844726) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 127556503011423) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 990895278289027108) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 524304) (lf 1564827) (lf 1564827)) (node (lf 59928551710733) (lf 1135024762163740736) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 945853783786012680) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 8560136024794692288562) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 8560262125584258891826) (lf 1204357)) (node (lf 15100813465) (lf 16912449552) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1044938474622779400) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559947) (lf 837759151089598488) (lf 1044956072983199836) (lf 15944059559947)) (node (lf 12550824083) (lf 123155503644696) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 6375637000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484317) (lf 990899679557025804) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838675991) (lf 900822190994817082) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 963856089681149980) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 860290894061338662) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 7453376399873705295892) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986823) (lf 9298276005921082507318) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 747674506507681800) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 990910671452045348) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 1062957276547874872) (lf 2483101701)) (node (lf 30239724199943) (lf 9297861658262689251352) (lf 30239724199943) (lf 30239724199943)) (node (lf 103367511432038939215052822) (lf 1008923970718318668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 1044953867785797640) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3154239495) (lf 107212853067804) (lf 8560262138778398425162) (lf 3154239495)) (node (lf 65424767508503) (lf 10469359644) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332555817037) (lf 105012755988492) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 8707836057283482812428) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 1597504) (lf 1253401) (lf 1253401)) (node (lf 1423205656064114716) (lf 7516717102) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925283) (lf 828760194346844210) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 846767993437601828) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730843) (lf 1134990677302771728) (lf 121508719730843) (lf 121508719730843)) (node (lf 1477237858288345096) (lf 138550948364346) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 68727060930637) (lf 107762071797768) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408207) (lf 909834888009039910) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 89620666875920) (lf 972885284268736572) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 837753097870065688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348809) (lf 9298167932724164952142) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956054201) (lf 107761535057932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422740499) (lf 89620667564060) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 900805692213428252) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 860278798225293332) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034753) (lf 8117315071340380995604) (lf 8658034753) (lf 8658034753))) (node (node (lf 119309428007063) (lf 1335372) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 1135043453861691438) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 972882535489667132) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 846777889042399268) (lf 3244331) (lf 3244331))) (node (node (lf 270351) (lf 12214255632) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 13825065024) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131407344877774) (lf 127550328438792) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342681) (lf 909834888277475370) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1812045835) (lf 117658683621392) (lf 972886384317235270) (lf 1812045835)) (node (lf 61026049810471) (lf 900803493458673688) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709622509721) (lf 1008923971792142422) (lf 123709622509721) (lf 123709622509721)) (node (lf 9298289549712696230074) (lf 7969795157547918180364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182728842672787832836) (lf 878304194132918326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039993) (lf 963856087936237596) (lf 2039993) (lf 2039993)) (node (lf 106390194929471084095537184) (lf 1044916484390510612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957988797898440714) (lf 917539) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1728707) (lf 7896107283534492270646) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 909835989198389318) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 111063828348964) (lf 3424567) (lf 3424567))) (node (node (lf 1826967) (lf 138546787123216) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1117015860944044096) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 1062947375842476040) (lf 1990835) (lf 1990835)) (node (lf 3228003) (lf 945863685833375794) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8707908135768241799218) (lf 1204359)) (node (lf 319523) (lf 1117015860944044048) (lf 319523) (lf 319523)) (node (lf 12470512453668770955282) (lf 8043744296414825070664) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 115461874925576) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143965709) (lf 107212584779800) (lf 8560199086184591867974) (lf 42333143965709)) (node (lf 12685041813) (lf 963853890657894424) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139083) (lf 13154902024) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 7969885229540465754124) (lf 1056891) (lf 1056891))) (node (node (lf 5838659591) (lf 13087752250) (lf 5838659591) (lf 5838659591)) (node (lf 7010609527555859234970) (lf 1116978477548830748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 909832139229970470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 8707754996888236507156) (lf 3195157) (lf 3195157))) (node (node (lf 51131384569877) (lf 136352529055856) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486173319) (lf 1008908577555349562) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726091) (lf 107761534861320) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 1062970465587003428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 8117477220718175928376) (lf 10000375941)) (node (lf 12282290311) (lf 963853888912736280) (lf 12282290311) (lf 12282290311)) (node (lf 135804250415303) (lf 1117015860944044108) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259417144) (lf 666609713080860684) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 113259295359110) (lf 878304192388087836) (lf 8560280160873489334360) (lf 113259295359110)) (node (lf 65424633159703) (lf 7379517370382741323804) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398229021) (lf 107764958461964) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 765693303332306964) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188949) (lf 10939662400) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091067) (lf 622638) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 122608701292594) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1062940778772611108) (lf 3178789) (lf 3178789))) (node (node (lf 121508719763613) (lf 85767007469584) (lf 121508719763613) (lf 121508719763613)) (node (lf 15638012103) (lf 109956263641152) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944845590604) (lf 1062930883167813640) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162451) (lf 1062957275339915302) (lf 3162451) (lf 3162451)))) (node (node (node (lf 891803995751956615) (lf 107214597963792) (lf 8117459208518689669180) (lf 891803995751956615)) (node (lf 15771984011) (lf 9150422813661565763608) (lf 15771984011) (lf 15771984011)) (node (lf 48934106505241) (lf 138552827412566) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615675) (lf 990868890009763852) (lf 8389615675) (lf 8389615675))) (node (node (lf 82814444134824463330082835) (lf 1134992876326379548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 963856087936139292) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 801722103908155412) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 7305676346494193844244) (lf 17249050873) (lf 17249050873))) (node (node (lf 972865490711134356) (lf 136350381572172) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806208975238779568160) (lf 9297996782744185028662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 111063828521034) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 972878680487821348) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 1135007169977434128) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 1135020364117164096) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662171752) (lf 846770192460890120) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178845) (lf 1062957275608350762) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5033517067) (lf 123156241842192) (lf 945866985576218698) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 9150485864056349065240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930377) (lf 9298167939321234718810) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926889492541) (lf 7453313345080875483148) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1243008891726479364) (lf 927841589735833654) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064487979) (lf 7896134290838605381660) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474265) (lf 13154902052) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 7453331363877431509012) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 1008906378532192310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 1044943978019749958) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 127556503011364) (lf 3359035) (lf 3359035))) (node (node (lf 2214830105) (lf 1117002666804314128) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 1135043453861691456) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 909828284765110280) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 1062957276145221682) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 8707755013380910923826) (lf 90119)) (node (lf 4362346521) (lf 113257214492688) (lf 4362346521) (lf 4362346521)) (node (lf 15101190345) (lf 1008916274136842312) (lf 15101190345) (lf 15101190345)) (node (lf 16980582629) (lf 1062950674377408520) (lf 16980582629) (lf 16980582629))) (node (node (lf 11476787339) (lf 138549404860432) (lf 972892981387001938) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 1116976278525280280) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008925627905540248) (lf 13154902111) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852675792889672121417788) (lf 882808890453360652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321931657349) (lf 1008913531129298998) (lf 86321931657349) (lf 86321931657349)) (node (lf 32439015923739) (lf 117658213859356) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272225) (lf 115461539381284) (lf 15101272225) (lf 15101272225)) (node (lf 3195149) (lf 8707709960891962720276) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 117658683834454) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 12214730806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257865) (lf 1044950575089516626) (lf 15638257865) (lf 15638257865)) (node (lf 3277117) (lf 1044943972181000228) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8560136028093227171896) (lf 1597579)) (node (lf 1466531) (lf 702645109048705048) (lf 1466531) (lf 1466531)) (node (lf 981902380672499858) (lf 981897974504865868) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 972886377069330440) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 8560262136579375169606) (lf 10537246853)) (node (lf 1548437) (lf 1116976278525575192) (lf 1548437) (lf 1548437)) (node (lf 138003407790235) (lf 115461539381256) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 7969903243938975268876) (lf 1007711) (lf 1007711))) (node (node (lf 14429659287) (lf 1116994973108994106) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 1116992771199516718) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 8707809040083765051412) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 819738698689216528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 9298059835337991585850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 990868890009567240) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 882806693174902822) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 107212852977692) (lf 8707836081472738623544) (lf 1006706695)) (node (lf 1908903) (lf 7379517368183718068248) (lf 1908903) (lf 1908903)) (node (lf 135804116066455) (lf 117661569302606) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130793) (lf 7305577262904345001996) (lf 16712130793) (lf 16712130793))) (node (node (lf 1224996691971784712) (lf 107212853313564) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 9297978754052024352796) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 909832137485139980) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 909808493555646484) (lf 2105473) (lf 2105473))) (node (node (lf 48930482233353) (lf 13423370312) (lf 48930482233353) (lf 48930482233353)) (node (lf 2072765) (lf 15033172014) (lf 2072765) (lf 2072765)) (node (lf 1908965) (lf 107764958822456) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 107764085309476) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 102258474074128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638143177) (lf 1135017065582231616) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 103358119837704) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 8707836071577133973542) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 109962102112272) (lf 8707809062073997606972) (lf 40133852274697)) (node (lf 12684976269) (lf 10201071640) (lf 12684976269) (lf 12684976269)) (node (lf 66526426767385) (lf 15033303136) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 7305658327697637818380) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 113262784528430) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 900805692481929244) (lf 1515703) (lf 1515703)) (node (lf 778319) (lf 891817739512496148) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7969795161945964691476) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 113262784806990) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 963870381587300406) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 120959433957468) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 909830483788398628) (lf 3522863) (lf 3522863))) (node (node (lf 1564833) (lf 1135009369000722448) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 16643981376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 107764085309448) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 882806693980209202) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 8117513246216660074546) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 15033171984) (lf 6510092321) (lf 6510092321)) (node (lf 1835214) (lf 8265069196502723313736) (lf 1835214) (lf 1835214)) (node (lf 138555110080740) (lf 945859281344233480) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 13624500363) (lf 107212584632344) (lf 990910678431400024) (lf 13624500363)) (node (lf 12550856883) (lf 9150512885654113337368) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 105013292728328) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 909834886264209420) (lf 17249050861) (lf 17249050861))) (node (node (lf 702645114753925252) (lf 1116999922186387510) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 136349911810076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 860280998456541222) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 990899680093896724) (lf 3375377) (lf 3375377))) (node (node (lf 33537051025429) (lf 123156241973344) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768159698950) (lf 9150593966940080570422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 1062977068226936936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440961) (lf 1044946171204288548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3416479) (lf 972885284000301112) (lf 1089541)) (node (lf 1315106069256880132) (lf 8264843990133075312664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1761367) (lf 917580) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1044946171204288520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 1116982327987077144) (lf 7969939306820854759498) (lf 3154255887)) (node (lf 31339772796951) (lf 85766202310684) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 127550328922120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8707809035685718540300) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 113260637044800) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 5100797998) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 909832139498405930) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 8560280123490093989908) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 963853888912556048) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712141) (lf 801722100888010760) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375437) (lf 7969840207837843128358) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617434119) (lf 138549404860483) (lf 891820490975920188) (lf 2617434119)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 8265105228598277226574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 747674506507878412) (lf 17249018073) (lf 17249018073))) (node (node (lf 1812111379) (lf 963859940924637212) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 1044940126306500620) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 1062930883167944724) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 1008916280780783688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 1008923970718318638) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 1004421476508172344) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 972875381952888868) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 837769590141796368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435877294091) (lf 7516815424) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449731119) (lf 115454224138248) (lf 7449731119) (lf 7449731119)) (node (lf 3178841) (lf 882806693443338282) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143286557491204) (lf 113260637044752) (lf 8707908141265799938108) (lf 9740205143286557491204)) (node (lf 15906349197) (lf 83570400428056) (lf 15906349197) (lf 15906349197)) (node (lf 103972048137830297584074776) (lf 16912449648) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16846250203) (lf 7969759128750899150860) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 123158389325870) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 9150485866255372320796) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 972882532805312532) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 6936804515414115024916) (lf 3285391) (lf 3285391))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 1135007169977516086) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 129755526299711) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 1044938474622779428) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 123151745286160) (lf 1826971) (lf 1826971)) (node (lf 59929625468941) (lf 1008926169741606976) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023667) (lf 972875381952888840) (lf 2023667) (lf 2023667)) (node (lf 3514795) (lf 8707709977384637136946) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 8707836078174203740210) (lf 1335429)) (node (lf 123156108116120) (lf 1008923970718318608) (lf 123156108116120) (lf 123156108116120)) (node (lf 63227757748243) (lf 13422690376) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 1062952873400696840) (lf 7986896983) (lf 7986896983))) (node (node (lf 42332338626571) (lf 83567178965016) (lf 1062970471492714588) (lf 42332338626571)) (node (lf 16308986035) (lf 10201464856) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 105014500835336) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484285) (lf 1044942875085570060) (lf 16980484285) (lf 16980484285))) (node (node (lf 3691175955) (lf 900827140340645946) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 8265123215508996046876) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 107763280109606) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 7969885233938512265236) (lf 3522833) (lf 3522833))) (node (node (lf 33537319477269) (lf 1135030262339436640) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 900822184887844922) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 801717702841434120) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 1044953867785797668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7969885253729721565240) (lf 1409392645)) (node (lf 56628540203047) (lf 819738698689396760) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441748167) (lf 1117010363385823308) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621024313) (lf 1062968266563715080) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 8560280153176907939914) (lf 5301985295)) (node (lf 30239992635415) (lf 1116978477548290076) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 8560280119092047478796) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 117658683621440) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423205656265465884) (lf 136347495432238) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990851) (lf 107764085415986) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 107763279904804) (lf 3473695) (lf 3473695))) (node (node (lf 88521223348365) (lf 837755296490422288) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 9298167921729048674362) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 909808493555515400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 972885282792341542) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 107212852920336) (lf 990899682778251324) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 7379535382582227583000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769431) (lf 123159664394326) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 891789696731217932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3422773267) (lf 85769423708188) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 85767007764508) (lf 35737953558553) (lf 35737953558553)) (node (lf 123160135155868) (lf 860280997248581652) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 8707610881700160389140) (lf 8657969249) (lf 8657969249))) (node (node (lf 119307817394325) (lf 1597516) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 837769590544482358) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 108864806051910) (lf 7047274567) (lf 7047274567)) (node (lf 3260715) (lf 107764488011812) (lf 3260715) (lf 3260715))) (node (node (lf 221207) (lf 1008906378532012048) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 1008919572671742016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 129749620129800) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 972885283060777002) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 117660831105040) (lf 990900782826750022) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 109961363914776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136903762043081) (lf 9298167937122211463254) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 8707664920497642422284) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 100066497396790) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 1008892084881031196) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 105014500835364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 8560117993903508357140) (lf 3482023) (lf 3482023))) (node (node (lf 10537361555) (lf 1335408) (lf 10537361555) (lf 10537361555)) (node (lf 125907571875973) (lf 9150485880549023481910) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 945864786217418822) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 115461874925604) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 927851479636181008) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339945998) (lf 1135030259721961536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 846777889042399240) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 972885283597647922) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 882808893406150712) (lf 1335431)) (node (lf 352291) (lf 1135030259721961488) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 8265105225299742343240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 118760409858056) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 900827138058944536) (lf 8707773038774536716358) (lf 9887580933094851559428)) (node (lf 1548467) (lf 9298122867041077215256) (lf 1548467) (lf 1548467)) (node (lf 121510733373595) (lf 13154115592) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 8117459182130410602508) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1008908582051905594) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1134992876326748188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 945860936248999974) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7969903248337021779988) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 138549404860528) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 102262098100282) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 891789696731021320) (lf 15906726059) (lf 15906726059)) (node (lf 3260743) (lf 1062977062656868388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 8560199078488010473528) (lf 13221601413)) (node (lf 15503646887) (lf 1008889885857529880) (lf 15503646887) (lf 15503646887)) (node (lf 119311441649815) (lf 1135030259721961548) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259286072) (lf 6567707499954620760076) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9346855575561) (lf 89620667170844) (lf 8707854113463434182744) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 819740899189112860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 107761535541260) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 801722100888141844) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 136350381572160) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 136347495530542) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 891817741525762098) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 846770192460890148) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 10469212176) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668906183) (lf 13422362688) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788193594314358860) (lf 91262015537160) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3195219) (lf 7969885243834116915238) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271623) (lf 102265520603152) (lf 8560181066288524214332) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 9297996766251510611992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882073) (lf 123159932829786) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 1044912086343516172) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 107214597963822) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937331224) (lf 1008892084880932892) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138553499295900) (lf 860288693830090772) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050849) (lf 882803393432010772) (lf 17249050849) (lf 17249050849))) (node (node (lf 7969822190145161576596) (lf 136352529055820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11806492703664705601592) (lf 900819985864589366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 115461875818578) (lf 16040927463) (lf 16040927463)) (node (lf 3408175) (lf 990893079265738788) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 102258876825616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 14362001472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 107763548373000) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293533) (lf 7969903260431649685546) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9597722763) (lf 123158389325840) (lf 972888583340490826) (lf 9597722763)) (node (lf 1466419) (lf 9298059816646293913624) (lf 1466419) (lf 1466419)) (node (lf 123709622395033) (lf 1117015860944175200) (lf 123709622395033) (lf 123709622395033)) (node (lf 68726792364093) (lf 7969822179145682452492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891927830532) (lf 13087719478) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 33539064487963) (lf 8043708243428550230044) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890961569) (lf 13154115620) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 7748479269057321205780) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1116992771199696950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 1044943972181205062) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 129755526299684) (lf 3391803) (lf 3391803))) (node (node (lf 2214830097) (lf 1135017065582231568) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 927851479636213832) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 945857082320945160) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 7453376416366379712562) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c8cf4ed386ae3b4a87fc4eb21fd43261b790c8a2cf13b48b34ed5844a3b528c1c357230546361ba918ca37308348ad51298db644a285fc597217d45161b99144a28f0dcc8a3512f86e644ba8dbc543046144de1b99136a24f0da4893437d86de0df287ec35721f9436e26890daa36b01041bd440589de10128d9c373219112a627584a886f30dbc1bc43e786e60f9a1f0c37307c10f7e1b983de859b0d6416642d186b20b42169c35905a510961ba8424864b0d5c192431f86ae0c7a18ec3570639090e1118242a1b3089486c442d86ea10b2213c375084d0e961b883a488a313b4228444f89da113a226c4ed08990b2e1ac82ca859f0d641674299844e0a6212fc22504bd0e9e1b883a687470dc41d1439f86e20e7a1d0c37107410f8e1b983e287cb0dcc1f2442b86ea10aa224c4ed0891112e276844a8a1313a428444b189d612c2256c4eb095912ae27584aa895f13ac25751a386e2468a8d0c2f12341442e276910aa21f0d6488751b1807e43b28d7c04121d546b60a787e90e4b207c39247338e66077a3e6c7ef0f991dd640f8774a357014c0fc51a9842a11fc0b151a7830a43fa8d2c05b0791468e02d856d074d198e11386690cc60a628d0c3590c460494167519f89c21b6c27a442986ea10a27d8c201065205ac0d2472f8f2e1cba7d7c20f1f613b4e334831e89f3138427c4e699da63ebc0cc8e68a33b0d6409282caa3371fa440ec81f103936ee70a8da9033236ea8ccd199233606740cf8d90a33736e40cc8da6a33336cc6cd819b1c2510a62ff8428a32f05e405281c6a32b13b43148397089d10a607784289f63138436d84f522560d8a76ac3730b5214ea735ced51cd606647d8519389d211fc10a86df0a110c861ab8320a32307840f4815aa31f165403b851d04aa1fe43adc7890eb54636072842aa31715ac2b386c48513088414451898422056a8c3cb0f17660ca45f3518586ea039421451838cd20c828c0c375085145fe2ab804d0afe43de03787ff8ffe1c063f187008ebb43dc3ae517d815e09f2191c357064545ee1ab8669064545e60bd81cca2ef10c42365175843e01dc12b5173879210041d35171a1220ebc83a516fa2de05240a08e40a2df39fc09f8e48a2db3a5474c83e91d1d45ae35b86af0cad45a63658684a2cf049c226509787d6425a8b2c1e103d205728b1c3570be217d418f50bf843e01f412b47f583c207a40b14755a20e03ea390c7e30e411c8e3c487228e9b14a429586748e27148429186748c3342fc1f6908f21923ac208bc20d0dae13842e58355015e0bec3f287eb106e204c398875d106a1c4c408916104fa031406385df0bc2093c2ac804b00ee00c42ca853f04ae1d643aa87e310321bc43fa874d001e147411d81170c32077c35681670cb20c8a8b0c5cb06aa02bc13d515f8d96196c2da84bb0d0e177c416882f101945763678360a2b7138436b84f6a197029486580530059456601a822ca2af150c2ca821f00ee08c412a91558ea61cf28a9d1390dba1b128a8c14902823bc28a7c14101f5453603e82548ed3209c3b441658a7618042e2416182c2078c0b242c186a60b028a5c459150144a61a79128a293116454d5147810a0f828a2c17d02f20f828a1c78b228320dc3ae513f8fce1cae417872aa27b049c0b1513ba1ee1eca89cc6650cc614ea89bc08507c544d62d283e307be0094335853aa267199c268869aa263172c2f0512f810a0f92896c4e1041e44a427b912b8f261fb63f787eca253083c1b241d189d60d5c33986c4839f073c0f081d0a233147488c85bc845f150411751278aba01441c65125845a448e03691218e7e1bf641486fca23f062c247867709b944761fa840ca23720143a051199006209c3f9422b843608aa118c21b007208c288bc5950b71201640c8804a22b1d1411651138382444601e80a8a21f18b409882cea21b1cf411647a78f4e209c39e510b8c5a04c4226510981fa441e3a1871f90121c7a382c7a7104e1c12882c6470c9a1b121bec03f06f9440e39387ef104543fe33384ac8b7f0dcc87f45bb8b7e14342dd51018b260fa42de50ff8b52023c1f150fd8ce20c7a87dc5110af9038607080df03f1432e0d681b7014a07e406f8223015200b40d681b721951d4609282e902b51bd637a8750a1f31d3c3d0c7e30f410dee1b7837aa1ef20dc4054799904e1e9a373c6e70f311d4e413875286f70f041bd50f5824e07e23e1c5950b263f52377c6ef0f851ff62ab838a8dd71bac3fe476f8dde1dba3cdc6eb0f351f061b7837a8ed71eac40c87c086ff0dbc1bf474b8e9620a43b5438186de0e02879c5bd0f4e209c40150f18d961782877c8290e9543b62a4836f07860df2875c36f0a9e0e02874c6d10c7d1d2641387488edb1db4873c8190ea943963f590e390261c4a870c12b025e00b286fc12d025200b286ec123024200b286dc66702fa12b237cc0af018d0d8e1a783628def172c36b84e3015e083427b87e50fd61be437b87d70e26204424a80c507da177a86cc08704bd435e0f181e90399435681883eb205930de5438c3d08b230da869c211024a058a868d02d07da40d2010c223004214b412150cf83ca07ac0e6422d843608b2866c0532197015c0fc50c9807e0e02863d0c5218e00c401a8e3ca18f43146d680391b21431601980370076364a861c20f06c1) (ReplayFast.packedGroup 6 0x50c07d52b58be64632959c5cb0bbd4a2622f9288a5630d4432e8738a55f1b648eec20b23b917e62fe85f8a55b197434352ab89f6102a954c03b04514a9e04e81ff034d4a9610a81270a121ac422752a38c26116c31d52a18ae20f2290ec0b724394a7e093815ca53b01bc94dd12104594a660c3867309594a5e3709290a52b47041b2430f82d619741875293868245ea948c2130a114a3e36d928d841a13e2945c61b023e0b0a944c1150c2610ca8edc4c7065a476a63dc46508b231ea943d0df005a0a44167528585b6044c30a82c2a507117c62b5273a4e62a62940c19d033e392293fc13108a149f6309863ea4f745b440c9080a4f3119461b527781da03a40fc527588c63062939c46114ed49c626084c3162149be0bd833b038d49b60bd8322a46f019c91b5255823e49523bfc77f0f1948be1a1922ea37f083c8df51d98cc24762935c17b230545e6269821322f149a6105916124cf1b648a0878b06c949960ff86cb013a48ea918c7392461498e87280c4a46748cc062483d89c2116408a883d09f14986025823a82a3019c0a852038406480a92fc65b0d0d4976098844e8ebf20243af525b824e113a92cc37506e612aa92bc17b0395495630d82c08f771ca43dd5253823e186c41d52518e5e069a927c5cb0466204a8edc16b0cba476c0d3524d824e20da925c3510efa1bcc187811104fe0b3a3acc6f10eb1492635d869aa4370d5c90d52478e4a1e3c1b252458ad20e92921c17d099e0732920c7d90fcd48fe1b181a7247b1cb43c9523b8b6a4822188c16b062148e60bb817900590c461968310a46f044c0a852358be64612919d0e30e611ed63ec87b4a463202c2ef522f82f645ea916c1730def198437b522b8d621adc34d522984be09c2913c6df0cd21a6a912c6cf06564772911c7b307ed488631286c4a43f0f3490ec5cf07ed486e33683210bf317e436252198b9e09ea90bc57f242b1bac39f52138f261fb427c5211a2824582907c5a704bd48363388322a417199c266869aa21b1b948865209815e172c41c520782d60ca40d351d3865e474a902c0af0189480e26286cd09ed479e19791e6a403093c8b043118cba0c4287ac4ed21e9041e404878c8203041c080802ca3ff11d489e51fd80ce031a383c0a30afe1bac383518f841e463a8a6d14d0bbd47ee01f87c0a3f31c9438851f783b247728fad0e509f147ce8a0870ea3e319841e68494a3df085428451ed86c21c9c0a851eba1be0b428f4c0b707f1479e10084c5231d479633984b0a3c70494167517f8b9245fa8f0c0b107f20ebc2f051df815e47761b191c101891cae3958732a3b71a1c397c72f106547660b98494a3af049416851d58a9a0de28e9c6cf06c547460be84aea39f17241fb51cd8ada0e928e5c65b092947262a191c7a36e178e88d85bc8bbb178c35085dca38b08048e1c6d906c5470638a8792a37f1b6c1b151bd8fda1d928c7c6db06c644ac27b517f81620fda8bec8110bc144fe0d3913f09ed45763ca8816a29b44b427c47278e4e1e4a89ac4f7225b1fb440a51258e2e031a865c5cf04f9430e06387170bc1425e32d8492908307c40b1483f8e721f9241ec6f30fc91cd637887349077077c3f94839818a177c38bc717102d20de1c8844e906b02c4063411786ae045a417c03d219520b610f918e82cb152c0b246f7896a1bda414c3af22fd209e01a9124903f0d3c896481987da425a409c35522f91ff61a7915c8fdf165c8a647e386d21ff2117c21b045d1f6e1b99134850b08841424229843608a21b2c34f06c909ee1aa827a84a7087c1294257843e095a12ac21f04a90f5e1b583d68df3082c37c44f789c213da1c3c369070d0e361b4838c85870d4c161423b843a08ea11cc21d047109f61aa827c84ef0d5413b43d386d60f4a15fc353057d09e61aa8278851b0884146428b84420a2a143c221050d1e5e1a790c286c30d3c1b0435f869e0d7a1aec34f06b9106e1b6841a87130da41c4438b86d20e2a1c7c369071d107e1b6841e88330db420c449589c612521fbc4e707ed1ca63cb87288f2b1e5c3ca47678f2e1d9a38bc7970e2d077e3f781de8e5b1fbc39647b18fde1ec23dcc7ef0f711e263f787da8e2b1fbc38a47278fde1c9a007c789001d1d1e3c487468e1b1e2438647038f121c0a3b8c7890ee11bc63f186f08fbf1f8c3ef47d38fc61f4a385c7e30e151f163f187c49023204c40847b790261eda3b1c8130ec51f2640f87c88f4b207c3d240dd905e0372404c82f10591f6641787d88eff20bc3bf4739906e1ce2379c8370de51f5e41b87d68f6720dc3d9477d906e1df23b9c8370ee505d640481748fa320243e8478790121e1a3bdc8090ef51eae40c87aa8f0b20643c2470990321c223bcc8290ef11476413851c8dcb209c37247bd904e1ef2356c83d0d591fe642086ac8fef20e435647f3907e1ab239dc83b0d591ce641a86ac8a3b1fcc28e47378ff2147239ac7f70a39077e39c81de8e631cdc0ef47298e76077a38cc73503bd1bce39881de82eb1ca40ba40dd8e320372007c6f3001d1bc6378800e8ddb1bb400746e98dd2003a372c6e5001d46ee0208380861f0d44187431186a20c42249c4e3092510ce2728432886b139421a43f989ce0fe21e8c36b07a10f561b583d4883b0db420e44f589c213d2279c4e109e5469e27591a6a33f)) (q (ReplayFast.packedGroup 6 0x30dc61a92791505322e54388c119512a1e37d80b50d6a0d6435f8cc911820de41e18ccf191646ec67782450cae353409f8a6314920b645434cdf950e336e66d8b7e991746ec1bc83c30752348467c8cdf25be33b40a08d051afa34042fa8c8a9a0b4b7c026843100de361c68386fd0e7e08ba676cced0862339a66fccdf19f300d40198cd099bf34841bc83c3199e33e421883a9085e34145408149048a337a682c04d028201bc37e873f1a0a08a46864d05845e341c2f99181002a0e0267ccd7d19ce340469f803302821f1261bc42f186e115c22f8a8499d714a41f14cc99182332266dc2d705b62f4266bc24300220e02667c1f303ce46ec0ae4cc98df61afc05a8d2103e6113c61446fb8df602d2663c38d0a26106a660c6ef0f3d32ee2a09217045d32d6890806e9963117c2328a16943328644d984591439329627380b703bd32663cd86e8934f269c16c89a899170d5c1ac83c11af205043e28d3f0532032c96147c581a24b0a37dcd2103e60d5c0f383590d7e0e041bc8011002600540178041007e090c294852b0aa2161c12f8ca507c60f941fa848f0782113c0ae91810df6332c6588cc91982322c0a0843115251bee35f81f3089e46041ab835905321f141b486fb19e6323c6688cd719b633b42a0804d043601dc06d910c8df70da48c08c9900ee1bec65a8c9299330da48c08c991a6634c437d8431012e282a65ac369075201dc11486fb0e7a32a465386e708620e1a3e2cd7d19ce340469f8d770a8203442f6822d083a1f143a24ca586ae0d6414c81f30d7e32d4652836b00f232ec66386fb1afa34b46808d3f0a82087c2cb83c1045a113c39e91810a3a17b46bb4cc786d60d5c1ac829903e61afc6498c99195a326c1e0821b0b2e1504227822d23021cf465c8ca699770dac1ab8359053207cc35f8cf319a2335c66d85410782086c2cb844f045a460439e8ced197317b428e46fb809a0d5c1ac8299075232e467c8cfb0782087c0688d090dca050437d806e997301341ab83590532086c65c86e70dca0e3406980d1085e46046a14cb98e7a4aa2652cceb1aea34bc6528d051a820da410f8077009a034469192a8996b333c6588cc11976331c6458cb519720da411080d1009a01f41178d238de21d12690c3591a3f15b402d82429a3b16748974d198a8608b488d9100816b02d49624d15803602a2689c747045934463a3822a99ef48f40d24cd5829201ba65bc079192f1d1438580a2990b0fec2df4b5b8aae0e1a499c497225d23061e083788a7b01e405143c589f6122205acd1f19ee00ec4608d2312661d1439080fb016a345434c82a31a26050c29e8d20816b32dc68f89330e7a1da467b803b0e8a1c8407e80fb078a325c6938d1d0e82201405a8c8506ae0d34194832f0b6e1b645ad8d130536344414285eb0bce044c16187751656172c39d4b5b9a3e24cc67b803b0e8a1c8407d80b506ae0d6416b8b5a996f347c499873d0ed233dc01d87450e4203f407d818b016a0d5c1ac8cd51a2a0ca40cc828b196e34442fa82991a1f005401180a899ab02d4151829f1a26344416b8288992f33dc01d8d1f1182348c49987450e4203ec07e80b506ae1a5429e8d210286344c1518d15176b0ca41978bb48a7b347c67b803b1182348c49987450e4203f40c58300878b33dc01d8d1f12661d1439080fb0a7a150468c8d2506f2325c1e281411a41230668f8cf70076325c49987450e4203f407d819d027e2302499d2a919ed230668a82a31a2502d646080b525c5230667b89331a4a150466a803b045a1d143908d1f25d203f2180c4fb09bd02d666a80f306ae079c0f68327016a34449778cb7038e066456482fd1a1e099405a8d1119aa03cc0f381ed064e4bbc0e38357196e066456482fd06020d6455d828319ee24cc6928541007608b43a18787066e2304557873d043632141a68d271a3a19f428e85530aaa4b3a977c0b51a224bc417e92eea5e30d5c5cd52eb85e6295205ac0b525d54bbe1318d0e816b33dc4998d250a82335401d822d0e8a1c8468f80fd19ee24cc692854119aa00ec1168745065a02d2976c54f21914bae1ab83590bea0a64011801519ee24cc692854119aa00ec11687430f0e0cc40c58199015232da66accd5054a0934499d2c51a3e33dc01d893301fa1c7c3a192a8926724cc68c853d21924ba665b8bc9013a27b2972c3c306f124ce67b92c5007608b43a292e5016b1c8468f8cf70076086c6428357069a0d6407d80fd03fa2fa45cd8b3116ca24cc304816b02262f9c942877703be02d405986f0a5cb33dc962803b045a1d143908d1f01fa4b941ab835917362d9419682831a2a0a7c68852e78be6183a972ccf7258a00ec11687450e421cf43b48d1f01f603f49728cb703323454151829f1a2634440a182891a420b6c3288be6a5cb0d5c5cd832d25c709a468a4d1f81a6034468f92df1a214b862a48378a5bf0d5c1ac92dd81de17fc14c52db8b3a1712962d2c519a94b6627d848c9a3b165468e8d0ea5af20142db52d584524b1c05052d38006001412b876d05154b465fc82db16d94b3e13c87670ff14b3603b80a29a3b0d5c2c8859304be023c68e52cb85fa4b262ca9174a58f1c243a052c5a35e3462961c0fb220e08ba960c3af0aae01341c652bf807603ec95ed10704594aee2b183a4a57317b406d841aa56f) (ReplayFast.packedGroup 6 0x1ee440891e1018d4dbe2e8853aa4c702bc93191b8903f1b6c40f536d816217241fc536b8bea183a9b4c08d093e0f92903c201240d2a8e16c82d715454cee608845918294cce06992be832f00ec0cb52c5a6762c2a248c49126664b129b3c7a10e8934be0198d2e994f329c1165365807608b295bc0d3256d1c7637e871ca6c700ec07d53618e061e8a9afc03500964a72645c21f0a7e322a980c0db0bda4c029aec19f01454d6e0188828a6b3012c41342878ed20a1a9a5c18b26954d5e2ac857ca33f083c36d83652256467a3ddc7bb07ed13be27484ef081d4d562a08230a6a70bf485f535180a215741c54c479896117c623528388ca4a0a8d6c1150412116436691ad09e94d3e2a691ba885b14c4216534d811e16a41f3534b8cee13629a4c2cf05a20a4c9a3c23f0a75486605b9218a68b0d2c34d53438db217241059341a2fa0d9299fc6d723724a6e89685e086bf1b641af517da2fa1e42083c1070d0901c694d8070a67b16741ef523f8dbe134c94851f7898e02740ff86cb065e47dc91f533b962212dc58453398ce6061c1915337865e0cb452a51cd80b64732658c33d230528666588a18a66b014411c52c580f20fac96253338a2e1072998c56307454cbe99780fca22b1c2c88a5109a21246da997c41d0f7a1c6a996c66709514cae0cc8196a65316741f153279502119461653258b520f920acc747236d03661b680d900ea1b920aac15902aa07e2991c4d502fa137a990c17d09614c7e88e83d2a63b1564025823887a701e42c983d2a637155c1d7804d07154c662ac9260a62f155c1d7857e87a70fb41e947558eaa46da93fc62d24fd4c56290851f07f60e8c989c01b07c543ce03c859307da43cc1e94785845a0cd43c28740a2f30d0c8bc5311807200d46ce530f84b2060c18e530b81b60a2c975822ca5a74b4c287822b0e7a1d4c3b4930aa5a70a1c969876f0e8608a23abc03b05fa034412b87570ea61dbc39e828b0a1e08b2877d0ef0e7d4c3624b918ca6170a1c1428517001a095a974d3050c7d05d69748174a5d71da439e52e984d232f295ec02304bd19f68e986f30f15094e100923e832f4af407e41759aa232f467e8c9d19c600ec69c8c87055209b46b88543045a1cf43a287430e821d4c3b48721100a4ba43c382d501a202d41a682fd0b2a065c145828504a6095c33e867b0bce0adc13a827300f61fcc97581df03fa05d2984c14100dd065e06880b5069a0bf42ca825304ae0a2c1998335050a16dc13a827300f6179c2f586d9032e0adc41d5307801a0a2a0bac2fd0f0e0cc410386cf06ca1e4c3c581df0e72035c03d865b02e94bae1ab80f5065e4baa982c79510494c0e136869aa6030a2c3b88736a5ff1b5497ec63f25f720943ca8364a5f31b541b252f78a4214c43074b5d86ae0d645ab8b5d065e2ae2912c0af0416489297ac32d17354bce1fd840c99f70ef42c74c9d99fa0a6c1508d4719c600ec67d92a90e8a1c8407d813f19394bc629585230b1d33ee0658cfa96cb0b6c16e8b64a5df15142c74069809604fc03452e984c634a251bc2d905ba28da971c5b510714b7e025806ea59f08cc12652c589220f52689c3af1a81201e6898806a58718e42bf51598a864562944c2fd25a549e62ab857c9ad744849544d67807633e46474d578be646022cfc67f1a3102d605a82470b3d34965af82db17893486298825e9a0f19442c74cfb86ae0d6469f47ef81a2034c67d92df1a0d1bee03b80791a52333c6ad459f8df6167c6b5854119f9167e37d859f1ad51aee3ba87188b3f02d437d8cfd0d7634843f7854b0c12355c692859e8f9714a42e247b78f6e1f2a693c4fb081d1fbe05a86fb1a42349c6b3459f816a348437d8d570aae086c2d6835904561cf43a2873f0ea61c04375857f0afa1b442e285290b3a167c1218d5b1a5201143f78c9d0b9600d46ba806c9acf1bec67e8d671a2334444004d67816a1bec67e8d211aae155c2bf857d193a00d405a86fb19fa1aec11587450e021cf437386d11a42355c2ab85ad06b201346a0806d07160e3410285c908be35d46b380f31af20b6c5914d679abe1a546b386971aa2079c0f68ce30396067455a521781b61b926afc54b1abd440e12282a89b0f00d464e4d7d879e1bc26bcc11524fa35de881814e9aeb4acc3ae88129ac7152c34a8d5f8c1e14c42e24d4387ea103a6a0c04d00dd34c601d813f253934b62d7851c8d770d5c1ac86bb1ad634b469c8d31003a34fe2fa82989a6334e4690835706b2090c295829901c6355c67e8ce3053608ac01d8d470e8a1c0464e8d2f809a04fc0374d2d9a42349e6ab8d25875e327235dc6bb1ad534361fa838a9a0b01dc0504d0189f6104a35dcc9d1a42355c35d8cfc8fc714a412146bb8aae0ebc02683690442348435d86c303ee0d340f68035190e35c411687e30e7a1d1439f8d290dce1c043758ccf071a01bc2bf84051ab610bc22f85931ac6147420785e50bda13ec6af84af084933b601a873d045d333e1ab8cc98b52023c12f47e38aae01341108595045a1cf43a2873f0dce147438086eb0fc60e342f685eb0bce01bc2be857f0b924a2436887cd0fe51bee2a786fa994f48542be4c8b8b2a147261bc747150f00d411746fb816a1bec5438c8b0d7e34840f98453089e0d641c08011002a090c650852b2302329c2188c289507))) (q (q (ReplayFast.packedGroup 6 0x35da511ca23158949d610382dd1491190636a864106c9304693b842694470b745114aa38aee1782527ca7718223062487c20f040e229a458caa3121e0b745274893912622c2939d27324ea2a52524c6d906c9227616c82dd1491224e44982dd11390afe30a82bea25b4f0c89685dc971b2e3416b8aa0a427484c894514d8dae45329facbe727ea299aa1ac2dd05b22242a19c20f28631b6c27c912b237d4ff60a08eee98b7316c22c8a98a69345748e152fd8daa18c430a8aa325f94a0e94193fd15294d1e173882b26910a4e173882b02624eb4149934697771b642ef4bb786e20dbc1e44b8f971e0cac1978ace971f2edc1948b1a8d0f19740b586868e5f196c0b684bf09251a1e3978686958b2b1416b8a32921f2a8c5c748b1921e22c2590cb2106560cbc5694b2196420ca45dd4b9595560b5c5ca542f869644caa16c9b713e949ee0f481f1012243728b6c5a107fa0f7a89fc20d227d20668b6927b10320fbc842513f813a130c89f5305a74645c2320d3050c8150ae028823aa3a30fdc1e591d0936f26dc4dc832d13bd4ab62da92aca8530e4422851d1899e47424a0c6d51281509e26384bd18c926de195832f136d509623a815ea847081c0fe89b8a84316642e2432386720c8aa0fc20f09f150462e1853aa357202434046c18d861b04a0891ab0485493623c924c81df03bc215541d821246229fcc6b90d7a0ce49d9c28f27f20c824edc0512765269e4ed89a705ba0b6c4e849db93e626cc16b89da87370e6c02e5275826a49cc93a846718292d4622c8b50969f119422f8b4e943304d450c4395872a017268ac0111a29506e1a28105038d4f7627393dc9447289c16c8a229127227416c8892a8333b2c01c8e4892831b245fb490f92820b5c487541786720a3c98753458d721acc2699344a82b1b541b04c7995be2e741968bf681cb03940874acb86562b2a54ecc79282a2a74550541588ca117c63a4a9d88ae2a72968c6d30daa2fca528ca5105b229ba5c9cb9325a1504e2a18d30a24700d48918228a823015c9ff406d80da3efe026804b1f7d503e9529286a81b074c71b53f189ca4fc2a05d05907623822608c45f18214e8e9d1845d08ce316a9d1d3a3153150262d1825ea80f151c9f554058aca0e7a8edc5b523b52e7e5fd8ae1065a2e7a5bac11502262dd2a01c5591f7d45ce8b98565079130e626384bf18714ffe36186b90d821acc9ff5401810201fc0fc43f98022004c05e43858c260e141fc8434a7ff462c12153fd88ae2a4a9fdc28f19624fe60f482cea4eb49d463453f78046043a9fac46517c523e640585da913b227416d88f88d3f0ba434f51f18a5614c42ea47d989ce47c433087d89aef044c30a8d76a74f05ac6524719a74e1c629f9c3bb08a14fc630992b0a603088498053ef82f60cec9f6c28f064120ae111822705991fde958865d065a20ac34247d98fb21fda9f5c55f0b1d4dbe2e9936e852f0a5c19053e98aee4e429f3c03d021d4f961ba837108914f8e2c6865685270a4c167539185b24e4234fc29323c51916330817309251906322869f0c814f860be81c8a7bf080c4dc53dd879a1eea9edc3ef1d254f3e22793cf08911ed68f887b5243d1cbe39781a4a7b3034c0cb53d789a247426bbcd770c7d4f56147910e85a704c416953d3809a4b049b0806ca7a31d3c99a4b9385ba0b5c5c953cf825610aa9e6c28f19614f2e0f482d2a793044c9c353c78dfa1ba2254c4af095206048c053c58dae13e29e1c6d709e54f060f484aea77f133425743f983ba0fe28b8d1711c3d4ef61d78f72a777155c65d53b988b231629dbc0e1026501c601a8070a1a3434473d53b59c7638bc1f68da8a76715741c753b1830e05fc21553af806a2a1c1d7804d22454eb609882d0a75711cc32b52d7a5ae1d0299ac55d26694ea6100832f0ff944563ec878c9a0b00e488a8d048f4f38940e9d07b075a424a0d5c7a707a906a60d481d303554e9e3ba938698f331fc553845918f14e966368be505b22e1a9d1c45b152547b610391eca73f4e7c63653a1830e0c929c7d38f1efd4e7e54b846518cd49ce93a9272a73b1854089883aa7371b4c104846509f11d3e3a787a1224d4e667bc8dc9075a3dca9cbc3ed07ed4e560198dc8a7270ebc83d53918c2a190a9c7cf7b07d23dd28cdd19b09f14df67ba83ed1ca91dce30a8773103618fa417c223105d4c061b69300a61717b49855109807244223aac0390ea935e622f8d78907b082441e535d80ee4d72995c03926551f1601d87c49aeb172c6ba5237840a48da8efc20b23bd4de62af937ca4c708349314ca586aa329293ac46524e9487e05b921ea3e305cc8f8520584164812952c12d26f1490e23a92a4861f0cb418751d38402474a8ffc2132485436e10a91fe8f2f1b6c3cb44eb89d6436a45dd38f117624a419488da91770cac19788baa71f244c4a1832d117d4e3603b859504a94e2e24b83e4a4bb18b492e53898abe158436253878c2a0b029c2c023002a06ec054538382fa12b2296c52d0a4a163a9c0c05907414dfe0f481e303914df62cc85450a754dee2b283a280ab01540fc5379847a0b42452c9f908c626b20a7c207029d228e45188a50a754dde100820b040e268a4c4c98908b2264a9bad05707d241429b9cb53015e28729b8c5a9011e13441f251e18b9202c43c987910e2a) (ReplayFast.packedGroup 6 0x1cf43a9821d271a0c1c1848273009e0a0415c82b7046a1bc408388dd027a028a083c5950a8600e41148741100a1d14385810702ea02740ff911703be1b2c3f9417581420fbc3fb86cf10c9041e2a18174809f16542a1803904521d143858195009e471c04e89dc809f013c1f7809d13a208043fe86cf020d013e01c82290e7a1d4c9c682730b2a150c3a088050ed21d243a3821d1a0a445c0ff86cb050a08ec005804f29fa1cda142c5130ab60a243f980d503bd06560518ac70b6a2b0a0bad1c7013a222209ec5b511ad00160028d5104c234a41358d710b2a09a465e86fb19fa46dc39e875304ae1d0440287430ef61da405a915704e609d42a18039068e0874643834d06b20a7c15382a31a72338c6a383070612034415682890a32179c372804f02ea065409e910682eb077c3c987f302ea2dbc8e185b682eb1b3c36482e0800b33f405a8357000a34a4664826504c6356c6b88cbd0b260fb42a191b70df600e48e387450cee1c2ca7d80a319c6062c19682a505422d74a7c8d46800b001417e8174800b00140bacc9d1a7100160028cfd1b0e08a467e400599fa02d439e8769000a05d46a34005855a0a1c002828482eb1cf4a81875322ea0a940ba55038e7a1da428b828b01a20a946715501a59253fe3a9873d236d53f62f3883aa9f700dc0cc80a2a9f30ab469c54f7840e082c4d854f58b2a16f2a79caf31866131461654f1843e01dc37254ef88624b02a76c54d25b553ae01f80a8a94f3fc47fa83ad294d06060c080f0a9d315045439215262d44aea4e912b1491539e0be8213099e072aa72c0af246553563108448830b0614a6a415d824e08440ae54dfa9be1a0a928d2510d09538e88780ef22154e0e1319338895f533429d83d9095d17c62f885f3270553860c386730641537e419879506c5537629385390c1d536e2a585c4a9b3153c1bc54d78a8e183aa62c3730a965312a6ac1810059534e17b8160a47b45049004361a47a0d82a68c1eb0961533e33384b0a3cb061c8f254cd8cd619bc29d54cb99820e229fbc01327ed53262da8d72a98f1d1c3ea54c58b3a14ea2cbc4e709c601f42cb83d6a98709ac6a954c1803a043a1e8c4e709c60f42a5fc14108d52d6e27384e516b51f463e8846a87a301e41e844c983361322a5ec4e309ca034c20c47dd87a21e643ee54bb8dce4b02a5cc04d071152de3a9807b04ae05bc37254b58bda0a22a59c6390762160a213c49b0856109c312925aa963164c1ea52d3986e1e8a38cc47b2925173e05b85ce850f0ab411492d30e7a145c14340cf819e03340688718a95f1804303936ea95b0d6431186c4a26308042e586d9015e44c440a917d0e2a077c0c89204a64b023c99254a980b652a2866d0cd048552ae7e98fdb075e377a9decdc9277a3df2a54c56d0745529e21893d08bef17ec2fb86c4a94b17c42f786c4a1970c8407886730cda10926a7c0b7219535366a78d4d03f1484e36d820f2425187630f861d0a75528e36c86f90e2e44c2923c36503ba1e3c3928150a46f082c16b9247246d50462e09410a52b082c94a54a1824a08548d082f10542057a861c20b01621b642e490c2a93f0bc48eb5295a52a031a0a8c20502a11c9e3938a48a93b1b5c94643db87b61012a4dc6d1251a1fa43f5881d102218eca4cc6a90bc1525e16e9128a92b111402c83a4a92718842275491807e15241bf5405873e5014a47c5690d8952369c4858e870b116c1c2548b8dc212042845489848a056aa43c20b28a952162e58aa2a907082c1b15481868a04240e7547f84161b648f083628ebb172c13e875d154548762e585df0eba09f2551c6d11545173e2e7921d01fe09f21c2c5c90da215dc2f0880f102a1f241c2547d903a1c42a3dd295018951e6092815aa20f00ec116910701e951de1058640a8eb092c0ad43858f720e12a39c5f3084951c6295858ea8df1724a2a546d81624abaa35c0410f8151a62d283dea8cf16242c29138a8bb486490e80ff8f721d9207cc0ff000a03e2a11c21b0096348e69182288bb70f342e486cb0b6a12ec32d85db102a1e243dc849527af07641fb4c7981a603447fa4b1f86562c7a5c7cb8f18f101a6019806884b30964a2e45d58b4617524a0c6d312814f261029422a5a31b4496853bf8cce4efa9d6c2db279147a62e791e88d3f189c34f537b8cce4f5a96ac62d275949ae1a1926a8f77139c3dd5173976e45ca8e2d1c527894a0e200937a98b71b4c27a498980724b524c2d28318b631a2451c8a3131222ba451c8a3114e117c4c248a388ca115c45154658b420f7aa31c39124b94ee69dc8c66a8c312f42618c5ea8bf2cac5988329156951760c18322a8b7116c62c5459840251429dcd3b9152d2366492832911b144d636b91350bbd5146a288a48a8af0a3c76945d58ace1752a05d40b20a95156a2891c2a8a718242465451a2ba2eea8d3d1a726513ea60268fa8a2434484114544f8a82150c84c544d81a2034c6f6544b854a05729e1c3292785292e16c8a4aa893150c29f8f96a88f3b2c09f8f5ca88b3c3409f902ea88743740b15441809a012c73345ff809a012c7e040ef8bfe03ba96ac07725a950fe01d8db4a87b150c11653a38d320aa2527d3a3149d50ee16e8a84a38b1b5c94d517d8db245f48e25439878e0932a1bc4b918554f0e0b5825296c70b6c5b14ac585b6)) (q (ReplayFast.packedGroup 6 0x3747fd80051a7a0fbc7fc83ed1fe60fec998801b00b20f8424f81f90a06102a20ec0dd1ff60fb47f9841d1f42144c28e84691fe20fec998801b07c1152604483ff07c111a606e85131f420fbc06e8ff9000a34f427d8ff707da3fcc280851d22da11a47fa8431081a01442ae83f5071e1e8c3a380dd0af1147606e83ef1ff213ec7fb83ed1fe6125c7fa840d07ea0fec7f8855d00a210c4399451381ba001469e83ef1ff20fb47f98513093a147488280dd07de3fe41f68ff31f42144c24b8ff508160fd41fd8ff10aba01442a48733871e1e8c2f4c7470af346dc7a34549885e10c42428ff68a3b0ff4204451381ba0fbc7fc84d50d22144c06e83ed1fe60fbc7fc84d522da001469e851d0d161b1228ec5610a37151c2c745138c8e03741f68ff307de3fe469e800522da135436e83730d8a16941f2802528cd11a62fb930c883b03741238ffa86ff1274a34437b893e06bc26b40dda9b20dec1f680dd235e3b8a06ec3c107860dfc1bd91af1dd636bc77380dd1dca53bc9698ebe81bb0dfc026803106f60fbc7748cdd19b20da420a8497264a3afc76c821b00ee16549d78ced25a61b9406080bf296e4b0408c80dd0e650dfe1bd83ed06fe0edc8d78ee086ff0dfc07b946b1dc10dfea358ee281ef4c541fd837f0022004c67583a280d70504069836d006e01341d68431083a146c289838d0f461c8c381800f01ee0254035441d8282034c01b804d0862106c28e87c688330fec1d1437b87da0fbc20c841d002a032c01187c1070214842a4837b08d205043aa8f5127163d2a234c3c10af10dee20e80150702152429087c1004610641f6837b08d215e62bc901488d3107400a87c108320ea41c0854906f60edc065814108d21d547a9437b883a00541bd441da9b20f0420e94d9075210641e183b708d240548088f530282034c3aa4469806e11a47a7900d1a124002234c037028211a47a48f4d009a10c496080d30f461476391870301ee0274035441d8bd2107420c83ed07de46046778ca9085e05047a5851d25c2402c1d884688a3b0f0c1db851d201517a620e841907de34cc8098d45201e460421785e89a8b17a421894d9076e400a699c3c129b1342610d8a8706da034c02693af0e7a025c3724cefa01232a4809451d9e9614747ff45e99ea253641e183b72032400c28ed2d32581107620c85310a460e041bc8013083a14722f2d2d3263514761f6851d0af30edc1e090011e9e40241f192d307ea4c6a28ec3c30782405220ec5230702004c1bc85310bca10641f683ef0a3a0ea41e183b72032402c802938b07c60f94026901107ea123c06984312996107228ec4190282148c1bc83a90702004c29885e507da0fbc2348f511e960f941db848f1e9214749c58f4c8a3b034c20e8cc129dd11a629f8037150e1d1403887210e020274037800901ed10661f683ef29b20ea46e18df11bd60f0c1db83c11be637a46f785570a9e43ac0098015199637b4069843108321794298841b07c61efc1fa879b070d10661f78df10a860fb46f58ccb1bda034c9958de50d32183c31891b70e7e1bac3a287d30e7a1ef4373855706d2150c10d83ed1bd60fbc6f885790b5e176428e85e5195237b4069843122ee17a48848387083211a40fe818d0929332e2f98ca9892e10aa644c48302c12b4e10a812505da058a567c623293d2b268e080c28d77044c35d93ac957307fc04e92088eaf0b5ca2841a782d60cb40d3434d8a924b92143c54f07520de20fbc5232375013e0278d45000a0d5c1ac85f505320054875404f9a12013c6aa8005069a34cc0fb828719de00ec9768ccb00ee360c2868756850f00149a792ed04e107de0fb8d8903ce1ad4284804f1aaa0d3469982fd04fe02d41ab81ed06b233bc15481cb033a0b545648ab9159e0ae410786db05ea0d949748ad283ef07dc01a8ca883ef079c0278d55069a34cc17e80b503e607dc0f68286869b0d3401c826319950d361ab8cc91b0209941a68d8c8a2b01e40cf83eb01450d360278d550a8608b43a2870b0a8600149768ccb00f20fb4a7d8d7119dd013e1538269199633bc0688d0900760c9c64480b5069a0d641a38345195208a439e87530e9209ac6c682611a6601dc8ab92c9284609d428a804f055a49826c1c22d0e7a1da43a9807705fa095c98590bf0a2e360c6c0828b0be6125c6a6c0cb08550a1e14382a51a9944ee2a285c4a26702140544d87a9fe4b2a6b8c0790b2646dc8e3873d0e8a1e6438583d50146123c19692b52616360a276c4ed244117e62fc82989ab71b2c9714d518a4617126a3c447074d34e65c98aa68193034c995850f265d030e06181d50191190e368878f0f22207440894990c851ca61a981130e5134a60f483209a0b1b3c0b684bf04a5125625a83cd09ee490424a4cfd8776101214bc66d052d338e36592ac997b44ec90f4c9d82fa1344899826d0399321e311865696bb172c36b929b293924b6077927e925724b4495802c958f443c2454ac386de16dc08348dd81b652d246bc0db25d652d2444c541045521962c285890a751ff635b83208fef4edc0fc409f807208b4963809e8e6f317422f8a9a8df72a04614845f1861179e29a85270b8916de29985250b890a1629485210b1d08d631182ce832b0a441654175a472071a09ec47f02c1041e27d8818809f00e411487450e16) (ReplayFast.packedGroup 6 0x434c14788d88b6725cc36b85b3283e24d22d9c6d706e20dbc1e485710fd6438c40885e10bba171c2e585c906de0dc41b9840f080a239442c80ab0b6616d410680c521e641fa772c55d28553b8e1a9835511bd3b861b98375299d3b660578def841a03126f6c4cd1b5d2ede2c68bb690ef217493f8876932b37b44ca86d7133937b636886d3132137a645c927f11a136be1b9837526593636093844a834f02740d34d898c424f9247cc4cf11f1360e1b88375024e11e42254d81842a522a6a6c62108e64f92677c1e903c6072a47cc17d24b11dce84a8e21075e41da24ac8cd092a25cc6778d370ee605f44b884e302f62474330835103d607844bd8d3d1a9a3604450897b0b5a0dc4921948b0b6e25b44be91930da2184c4a387390aee23e26c0c20510e53536439877302ce05ec48e835102fa25c42718cef039e07ac4bd8d3d1a6e16b43cb8d4d1b1a04244504d4d83be20545dd8934892b125449a4d3d86e20dcc2e385c9080a258a24ac77303d621cc6778d3702fa25c40bd891d0cc2059c24a4d3786de0dcc40c8956892b16b436d820d06e20dcc4ab897b096a12544b184050b8e44d2677c77302fa25c40bd891d1a6e25cc67788729a6f1dcc0d681e106e221cc49a8d371b1a2284921896d023e1d4447f4d3782ce082c0bd891d06a21e5c0be897109c6024c9194797815e23aa3b9c93512ae34f43b989810d9e35dc4508207012621cc4bd85b5241223aa3b9cd7711421dcc4b98213039603cc91f84530f2e081c1b883750c1234dc4be47978db225ea3b9cd7711421e5c62d8d83123a4f3465888ff126a353436d860912fa1dcc6c04d83926a49644b88d83096a255a6c1c6db24b225c40b983511aee228462d87970412363469e84e31b1213d43f286f31b061acc9814c5b88ca116462d897d0c4225b26c6c37106ea044c08a8d089b1305cc1a8820909c60dc41ba86b70d72316c27a87e51b061bcc088811508a225b26c1c37106e602ac20289631ae302c44394c5b88a611649f2896c8f2f35dc450925912e214dc1b88981096e35c448e879712fa24d41958faf08a611644b68621279d1e5e6b8891d24b225c44c084b71aee2284104846518b61fc43ca893506560b743cb4d719ae224d26c0c27f051e4eb447f4d71930235dc6b888a09aef084408481ca9ae349644b884b7103e3536278837106e60b5416e82d712fa23fc9f7828f0d7208d40f88d45880a103a69ed25912e2435c0e781cd01e6042410988a1126a25cc69e891d1a8a260425b8d4d05aa0b7416b897d11fe355614782349a9b0dc41ba91ad12da112c229919e9a8b0a846584d3d839a084c4b9887324b233bc4b84d3785ba35dc6bc8d0991fe49fc4b64cef92ae25ec91688ea99db05dc08281ca99d716d489a4cdda6fa3dfa66cc21127c133562308be69773193c3714b9f896a130c58445998b32166c3624b1f868a073a568c6dd0cad20b65cf882d15a20cbc5dc482d86522c7a3e8c5f308551ede04380890b551e8635e86b30cad1d6ea278f7f0a7e3df23aac12b08991cce9b582a88deb17cca6246f1814a4fda2f4c2fd260e095a23dc69529b511a6093862108f61132186c61308be04542e480b107ee1edc21942d38c5a0b4a06ec49701dd003e06e85e901ba379c00783ef1ff21e8c18683c7077613ec7fd8ff11a864c6a186c80101ba379c018800f07523fdc7a391b70e8a1c041868ffb077a092c234430d81ba3d1c7fb800f07da3fcc2b883c9190a0fec7e6830d05aa09348d283df23450c368db873d0ea64e3496487450e021d242a180dd1bce00c400783a91a6e34ec7f382451f421564025926126b209d4139857d0afe01bc08993870182176431986bb0eea0c3439d46e98ab24b0a234cff11fce10760a48d408813012c66a43df8ada09148878242801f03741f78ff9001e140c209400f81ba0fb47f984690112023400d80051a7a0fbc7fc81f9001e3fc41fd92830de20e8c223852907be127436285010811003e06e86f51f42379c1f68ff308d21ba47fb808f1f9a008c20e83ef1ff20e0c6658ff50862003a37ac0dd0dd23fdc20e8de707da3fcc2bc8ff1048a3d1c7f3863929d11bc61fd93808dd303741f78d011ff1003e06e8ff506da0ec4025803100ee087429f8d371a763fc4a5392c127a609cc3d186e701821d6c37a8703001e1fec96493191a8205bc35d931688d3103406e83ed1fe60fbc7fc841d0de23e842348fcd00ee156410e83f507f63fc402886e906d2125c9c58531231a3b7c01b87330f4635340074733871e10bc21246e981ba1bc47d083ed1fe60fec7f8805106d20fd41f78ff9083a11a47e680770ab208747fa8f47007246dc39e86e70dca322c20b838e88d31ba42d4936908d11bc606e83ed1fe615e47f88233083a3d1c6f391b70e8a1e842ab83690a7e0fbc06e8ff907da3fcc018804d26364b041fa85cf0b7e0f847e68497043e01dc4168ff5082e1bc220ec0dd1ff610741238fa08dd3169424e83e48af30feca54441d81ba0fb47f9841d07fe103220ec0dd07de3fe41f68ff3083a3f342d4932526d21274234ccc904c20c8220ec0dd07de3fe420e8edf006e11a47f8840d07ea01dc1f68ff30af201442ae8369043a1ba43cd838b1bce0eb46808ff68af30ff463c849718f2032c0028d3d0826140428ec5f70855144e3e8879e88d3)))) (q (q (q (ReplayFast.packedGroup 6 0x16ca43bc0af11dd1f9e1b8837510ed16de1b8837511be49fc476441ba3561f9a0e9c453083631e462d845306e20dd420d844b03c6074c9f286b10a1231e46c488a88837114c0e9841b0b6e26444af47978dc214222dbc96d0f2e106c0e98027003222f44af9193015216da4afc97312da115c4c6897c8f2f1e5c4b6845303a64a5c4b98455176e251a3cbc41b0316074c4b688bd191225cc24a887323260c9c4c08935080e255c4bd820b12c616d4a3745b78b6e34da20dc96d03a6114c4af8f49083633143708407126a14249bb834f03c2079492c88a1022a23344bd897110e6258c69e879712ae05b49ee495f9e92074c22992970835074e4b48d7112da257c0e989729ae3074c4b98453176e25a4644896c93331b6c3678998917b251c22d897c83a7074c01380190152255c229923f0b6e25a44b6897b130216d445e4d05865e34124b4c4531d4a25a491f8d709d4b23640e9476d8bda1db274dc211038e33de0f4815e98b7316c4504c8988ae25f24c6c98d12be25b24c6c453176d23c617c8c8883a726340e988f092bf11544a347bb8db21782395c5cb11dd074e0e9898d0b6e255c1b7837106ea22f44af83ed0e563a420e9c1d31bda101c4ab87bb19ee21ca3ddc7bb12c533de229923f013a23323ddc98d0f760f344b841d392ae074c439495f86de0dc41b9837512bd22f61b7837106ea4234218907a83a726341b7837103a622f467b85b7086225ec4c085b520f533de2db836f06ea26044bd85b521191cae2188e8c83a7263404e81ff19ee1cac0e9827f12e205b44a384e508b625f48d088ff1dc623ac08f94e499ef37b447c88cd130223ac932897a8e571cac662c8a108ba251a395c4070e5622823ddc37106e60dd474d84311d491cae08a84e509660dcc1ba895712f633dc439896303fe027405885c90f7625c48f28ded123a26041a8816b0e56069a3ddc16d079a33143dd4f4992fa117c450498d931a255a6c4cc5b12e526364b6896912da263445e8d7188a6362429b85250c1d22f622988bc931b114c4b693e506e20dd422586bd06e607c420281e90d6e12c47a48353022226340fe897112c625ec0b683cd1a7a35c43dd498d88a631e4450496988a631e4450896908ca25ca4b4c4531b1225f2160c3cd239d074e16081d312d9106e4b984591141074e20d896903a623c6259897308aa251c229897b06de0dc447588730b964a8499f41d388a6074c45ed23f1199074e4c0895711e20dcc1ba81d309ba479449a832b1179074e4c6845306de0dc42db887312f6251c47586cb0b6a074c95989350e2e1be24c6c8f9080e16dc4c68971079a258a4c6c98d1ea316d44bd498d86e20dcc1ba898c99ef114c1b8837306ea1174466894711f248fc4b88957080e26044bd85b712c616d41e6898da16210c484f496999ee25a44c6895699ef0b044b6498d813a21ca4b4c36f06ea25a42188e9092d30dbc1b88e8c92bf41f4218907091e30dbc1b8837520a610c4827489399ee520a3bbc09d24c51aee3c991d28583114c1b8837524fe362463c88930d76114c6c4837106ea112c0f8837327ca1af4202896903d21adc258898d0c2204447a482c10eee1ee44af921f11e11aee22993e50c220dc41ba927f1b1231e4225889302223d24160877506a61aec1b8845306ea112c0f8837327ca1af420281e90d6e12c4308897112c62604271865b0d921cec7a6c5c912f5259e2e589669e930dc41ba927f11fd1aee229837106ea112c0f4837327ca1adc2588c791b1249fc47f897d114225c41a98c5b09c625cc91f88cd10e607f40b687970d753bae32d86cf0d0931e61b883751b191dfe3bf830e88370a9c151829f06de0dd47758f4908623d1c7398edf1fce00e463c92b70e361c7c3de87430836143c9b24f4986de0dc47f84eeb86de0dd47fa41ef83de1b12774c62305991db606d82fd05161db485f4ee782f60c72694c0d3220d107e27284e3083d32d610d803900f24432485c2ab048508ee028855d04760ab41508ff691b3009c00c80a88b6716dc296d09320fe0fb47494069a11e41fc1f58e9280570dbc1b89075196a0dbc1b8890b22e24e64123824b00d2503470f82ab0a6e00ac1b78373006a41fc8178fb7055a3fdc14c82fb0a5a4554114452d84ca42fc7eb4069996a0d4c1b78371121645c42d99399048e092c29686310ae20dd446c80351aca421c8178fb7055a0ac47fb943d0e7a1d143a187490e421c043bd933505423c344bd813f00d2034c172913101e932d665a836f06e2242c8b89399048e236401a8fb71dca43bc1144cb586de0dc483a499d851e0b3416586b71a51264637091ee921716cc4a348e583d634f22d9c93506e20dbc1e485b3026a0ea4123837111b226747df8035196a08a22d9c37106de0f242c6890b11260aac1b8836f0792242c2b8824711ca16cc20383a911b23efc4ce8991224526761b78f7893231b6401a82290e7a1d143a4870100de0b7447889690b96178440a880b0f7245049b68ee51a9d242e1b8836f0792092c81748e586e20dbc1e48571110624d447288ad0b1a267416e947691cb0dc41b783c90b66220c2b8893504161634569899d12161b5416c92fb272123661b78e1e8b6724d41b8836f079216cc4c885710db6507c3f487f1103a1e548df912905aa1634123899d2722525c48588ad233a) (ReplayFast.packedGroup 6 0x89c112833f1dcd1de6261918e8e57042417982a886e7061c1b94727844e089419e8ed28cfb1194333467590ae4a3a333c615103a18fa2bac437239915ce23393e88a6f192432786c48a67021488845258ab215042bf4417a2224a7a1bac203040207fc4f74373844e0894339832486e308040ff886286df12c4255866709bd03260cc80c883a74ddc1ae409b8db24d02030ce09075e4162015d1e114910066030897303a600ac04d848106ea0bd43288019013618c41b78371049a08cc1b993bd206653a48154373926a0dcc4bd8019113e238c43482070b96499c409437581360bd400c836f1bf10dce03081d30056026c23e887f126a074c015809b090611f4454820712f61cac00c887714921e2c8a0858d05ea0934119827d11dd0d9e1038727029d0186030893485a30ebc81540618032074c90940218902528200cc97b126a074c36c8417041e4f143f5881100421f6400c85e08043105c0e98935041e4f143f5881121c650c419386d906ce0b5404d853306e20dcc00c85e10bba171c2e587f30b5a101405580c50126008446f8623234209c486c83172765008649a8417041e074c9e287eb10221b6400c85e10fe6438c1b883730b8e101405580c503e2026c1ba836708d2172c47687e5286213841a782d5023e1bcca0e81911169006629280610aea15c400c809b0c620dbc1b88021277a0aac16845258ae2125616a824c882f074c015809b06ce12044b94367803222821a1c5cb197a2eea168c22b03eb01941714061928e026c0308483176d018600c8853126a074c00c8061115222b4a4e87eb1022438c3f291410dae0834a188327111e4acc8b092050b5a05161278139812609c2030c09b08fa264200cc9350032026c0e9802b0b1a11f424a82d5040e018404d81d312e650c4304832b130101860e9886112421b6c27c87e522822384492924f0499009e2e5867c8033074c015809b0ca20dc409a88eb00c2026c1a1837524fe12540e9802b05aa051411a82d10c9e13bc14f8609090e009c299825f013614dc29280190b8a09c405488f90cea04e42e394ac828b07d40f48371026a23ac030809b06860dd493f84950a66074c01582d50a6e193c304848709f6496433a94ad0b8e093409cc233126a04e4441888b10f621b48af832b10c104e637c91f3102501963bc873e80c3018442c806711c5018643983430272019c01384950a66097c44185cb05561f9c421886100c201940a2836706de0dc41ba888d04a2091c9de89350db208a439e86e5102e17845dd83af0ae6322c20b9072902f026c40b879523860cac304888a911b091c1b78371295504e64398233027205141b88375068649fc24a898d122e21a44a484e512a602bc0e985cb04fa1d943f681df293a05cc0b5894f129623e4461487381360b540e9802b10bb19441264343926a12544c682d711ea23ec42e88df06861be4103809b03a61c3c87187eb251e241c6a6890109ca0454379817302d6240c47c88b890af439437c4495926a0b5c24a88fe907f16d490e449590e6125449a82d501360a3c77482330c464fec0e9883f133225cc94687e52282353c475483f907e23aa425c6e108fa4f8a41fc09b051e3ba41198d550222081c0e98d4f0ec21c94015896908fa03cc0a68067128d19f6119827c892b0b5404d837106e635540f8849512c516de1a7816d0cf912569fc84048687237c057885c85a3188c168409b8136255a08cd0951d2e0fac841409b92fa25ec36881191302026c48e85b711d60d0c0c5849509a625cc0e984b309e6212c62d88728b6f04644c0837506e6026c48e91e512e20dbc46684bd068216dc4b984d7040620fc46c8818907f25ec2d68265226a239494945b78232260436f88cd12f6026c48e866912fa2b0c34d85ad04ca4a4ca2b81eb11fe34f449a82d928b104661ba8373013624748f28971132a25f43648f5112f6196c27188eb06aa20fa04dc09b12ae3d4404d81190b6e26544be86c9119a23e44b884e30cba0d44475897b107f172c91845b792fa026c364865d06a226544b984e10b6d1f667a6896711cd16de0e988eb10e625eca4e85cb107d16ce1a886d10fb1026e04d8980823304644ab85b7013616ca2dbc18b11b113ae9ba905a8233026c0c58525004e14cc00c80a90b8a026c0c584df1a6d026e2db8daf09663b840b3837509d637b41a8897d03a6322446988570da6083427a87f112da046404d88478752104a08cc4e106e20dd441e87291bd1026e64483750b6e13ac461885712da37b4469820d03a625f43698daf096613d43f590e30fca231c27088471dc2059c1a88367111a360c46886f3018e0314024809701360464662d3c700dd32262db8ee102ce37b44be897312ae21cc369913f065224d22dbc9570b6e32244c880270032062c054897d06de0dcc08385ad10e623ac4bd86d1157132262db88cd09a60d2c24a4c79840e29224cac97d06e20dd44ca47d98b921f624cac6130c2a34223f9c5cb10b116de4ab897b12e225cc33084e3132a0d444be81d3096a13cc3f685b70fe6172c47545b78c2618542db922d0fcd316e1b38116958713ec4c848fb91f6019c42e499183a600aa160c0b1058126361a8835511c125b605788b492d30ce414782a8879b1ee43c483cd27ae472a4afc2331a9d22f619d92568b67074c1b783731586)) (q (ReplayFast.packedGroup 6 0x138c0b98661273a14d447b43038a4e23a411183030e5621744578885133608142e58371092a2922181c30308a6149c36a822704461cac2ad867d10a2081c16e8a490f1e2074333885b05a649f443a467d8ab6088c24a820b0e9623a22adc72b0daa088c44088ab04160b741b2878f0cce242429ac2e704990c0e0d0807b247e149c474822312ee172c395887f10ba0c1418188850ab6264a181c6d910ba1cac0d0807b247e089c1128ed30a6a0c0c524878f0eea213441e867d10a1213642688e88a6b1cac0d0807b247e089c1128ed311d2219c48f887d114e241416e853505ce49a417e8fe890cf20f442882dd08ca484a41ec8e90b96088c2adc371092a44a2182c85d0e56089c112807b1da624ec4898863113224fc2ad883d060a23da42ec60900f520f6232939b05b6199c3f44305927623a405784e10b960d54113822305a614d44418937293a24fc41e8613060a1f92426c91f10fa229c93482fd27591cae0d082270e55149e2b881a100f623a411385270a5e092c15486090212163c422887f10ce217429a939f109a172c04d485d91d2217432082dd114e21445ae88aa90cf23a449d8863127a4fd45ae485d91d2264c4428b5d13352136a1a8303121921161e3923e8343232c4388931034225da3ecc6df241506860ff81a103b7470c0ed88e88343068419489308343089c112807b1da600a411180170fb223cc17381a08fb307fc3ec474b8b961d2a3ecc8e9044e089403d8ed31226248c2e58609124e0b643a5c3711491185e8ce88988ae746fc8a1827c8ab71b6c36b893c8587244c0b588be851b172ca2a42038406456a0d0c2a9233a043a03dc8e903420b5403d8943133e221c2e586d904160b0a03dc1a1126201ec105820705e6214203dc9310d9e068416a8227044a0d9403d86590d4a197418f892306e2217a03dc1a105e601ea0edc5cb06e101ee49886cf03420b541b2878b11d201ec0ed828d0b960b54161c37106c90a36173890883b723a411382231102216c2e582d310da220c43a885f27e2221203dc9310d9e068416a836500f61e3c40e879311d2076c146888110a2044c652886f05ea22142b9866710ce1194203887c851b0d941b888e9015e0d943c983551156044c0ef8ca509c225944c79295080e019c4a841db91d20d5435585cb110222ac057811303bd01ee3c787751262068416a88e9044e08940eb8167063a01ec35485cb12462134195816f02e20b9c48482c304ea3cfc4458ddc80f7089c1128167063a076c0ec878b228224c436781a1049623a41aa827d04f61ce42ad807b0fb2186c309861710ba0a343a583071bca498487788448e9723cc4418926851b089c6e38f4524c21d2c146485d86560b9c479428d860e035c1464845806a08a23ecc87506e2261a03dc78b22820764474827b00f609f4113822502ce0c743ec884510be0cac0b783071e8a222c6f247d9844e088c169878b22820764474827d06aa1b3c0ed87390ab608940b3831d06e2242449188ab0c2a0ae41958f451bca3fb401a806719750dc63c888110f261c544748225177604e490241a191d20d541138029044a005c15481a110ba250c431893d122602bc2e586cb06e60c7c18e886d0fb224e495a865902ce23dc45f84e306e2494c49b810f08d2537242ec1a1044e0aa4474885d10f6223c2e586d9044e089445d831d02ce0c7c32c82a906e64ad443688e906aa00a400b810f29ba21cc234888d113e08041978887131602bc929489f91d20d5442a88cf015e082c929488f91aa0cbc4cf42bd8f1645043c98355015e082c40982bd03bd223627284e3130521ee079822704461f64084885f12462254a6e820b1dd223cc16b811314921e3c392814b00ce09342c6891490bb068442e87d9123521760d0897f10ba1e3440488cb0fce246c1b9896e90bb1b3ca4191d310a90c0e16b82d9115d068611382a901e623a4112885d1286267c44385cb0db2082c18194830f261cb443d88db02d6068404982710b5a515243dc8e910ba221c4cf89430db2089c154830329061e2c8a0916104a2172c057827d0f1e1c94105884f01e6088c08488b329ba3ba4488811305ae3f947aa814b0502222a181c943041623a405782fb06aa089c11188bb021222cca6e8ee91222044c16b926914920bf418187931a6a077a42ec931044e0aa407986cf0656223442e88330f2a520c1b18855040e0424428485d844e0aa4079888d06561b3c32e82fb044a1a1434185ad04e2217404988e906561b3c8ef885490bb024c25994dd10ba1b3c47491df10f61304435485d8446217494b488d86561b3c32e82250402474c0b587930f1a1cb440481a102721a0a445c035284521ce1138911055204244394883844e088c1778ee890ff243c49d8209113121ee474891f244a21f243bc5ed25124c2a439c8f7065e22da436c2270446089418f831d0d6e4f2a29cc5ad04e104e62d681388a6b14e411385270a6a088c29782d310da0ba417588a290db089c11182d30a72149c29a852f233a3ba44514305860a1ce238cc1270e3121a640882230b9221862f085710499216618482b7057220ea42bc0b1252900ae10586d90055214e1058a48902f205c46488db117e16d4421c20b28dd205e04e81ff102e1724058946d1ab6250a40bc96b23ee24ba3f9c32b29051f9e25f8eea8fb3) (ReplayFast.packedGroup 6 0xeec2ba46fd80ae014c0fc455b9e0e385c83088e10dfa1cfc2ad8f7091c301341d7813f006601ba46fd2d50851236e68f82ef221d236604581f890df0b9c43748d587c60f842d284ac91a7188423b865691a32344469814902823b02469cdc5028636b2468d4471ba1233ea38860e89df150c115405589de01522b2c4ef0ac914de27785368b3313bc2cc451d89de14723fbc4ef0fed055627781548bf313bc2fc48cd89de3042465c4ef2919232627794008bef13bc2fb48c789de529245fc4ef280922ce27790cc914713bca56489989de4e2244ac4ef24ed2246277921a911f13bc8c5482f89de20ba42ec4ef10b9221e277910481c313bc07046c589de1b120fcc4ef03f122060b5865d24a10d86100832906c23ec243cc4ef00aa0e8a43bca6715360cac52c48718e7e1bac93c486b8bda0a2a434c0351975217e2c3853a8f034d843c04855806a4b7a427c3ab0f9d21264d889af08ae26ca40bc0d101f512463cc87bd092120362b183a68f9f10c43c08cc1257110b617e887687cf10b41f347818862449a187c30f15e11dde17989848eb3012c446473580923312383c7eb21c637ba33cc2d716f912de25b8c2c898b452c61444b7986612dc61544b98972131461d465fa86e2bca274c54d11810256026809486af0d5c27486df0cd2159230bc4c1103d0dce2e985d104310c3e5658ad485874cdc512832b144d086630586030a7505a651d846516950256218814101a611ac3e786e70f7a331a014c299053e4ce200fc07b003e00a41a388868053007c03d8345068e00a446d899f061e2582014c07b068e250a012c79110221b2c2e591e7256608642f0401f8cee02540b4840706e6007c01282c3131d009647486cd041a130427b87eb1022149c30b401f80f600a400f8025002e25641a288c523ce24aa0b4c37300f60c9c474816912b60d1446a893d013a18ce36791de82d323a42e5807b064e00a400f80250446005c0b48633118a24ac4a2917d0ae215dc4ae82f5049918ce47485cb00f60c9c93285b5290e22fa1b9c07b064e23a443588810b961b2c2da915f0bbe21e440683731012217c67184c7068a215230bc07b064e0d1446388d48b0313048c745278d9616d4959430f8db201ec19388e9013a477a169c6d70bc10b0e47485cb00f60c9c4cb85b5290e24ea15ec5b528a10aee25f88a2834f07fc26381a68507130c3bb42198b62172c106888f015e1b5c27083550f261e2c3f687152282527427b80c7018a458413e867900620ec403b85590e7218cc3834095850608644bb809500f60c9c0b4881711890a0e04a807b05060d2c464428391d208640578977012a172c03d8327119622fc36c9487255e520c3c987b922fe0fb44624219812a21540b4c34500f50256438807b068e25dc466818b012a244c4a1892f0586139c365865d03fe23a405785cb06aa05a444c82f310d2185c3c087310d5a0aec187416989ce23a405785cb06aa05a447b8527022624fc39882f510d105a627388e9015e0d54113822305a60b9c49b8869022a1cc204ac07b031625dc19388e9102e02bc2e58219044645f436c9487255e520c2b8853f012a02643c9878b0e2a45043be86f922c209f402585950ab2093417a82e705e6197c0b48849123223f4187828105061cd20b4c8e9015e172c36c807b064e520c3c5914104fa1e4c38a86f9009645843dc92af01320254a4381ff0432139ca3f917f26da0dac15e816b02d21d6496442bd91d202bc03d832729061e2c8a0827d0f260d540ef8581112a0af44484581822604542c0465f83fe23a40578219125225ac427911913422444459816b09ce197c29348cd867201ea15ec2bd2561232e1a5807a918f13148c7893c80ab016402a48c3830e19cc19c93ec9177061c339929908520c8245cc4c122b522de06286a124461c3a45acd1d07ca169434d48af842246440e348ad817600b2455c25b0c1a14ea454c0a7014a1a02453c6990be64ec48c148a382da425c88a93a88003000400480fa91431b2c2da925e913f086c691488f898233aa3a7c20500ce449455145838696073a2c0c74f1dc9142e2c1850b0b01223601993088acb1594a47401980325042432c01910c912be00c84ae91170064a664185803206120bac01902e9221600c92388c3b006430e487f803247aa43ec019295d21ee00c944290eb006493d487380324d1a149c019052521be00c940e90db00649b7486780324de2431c019250d040600c81008c33006430c482f803220ba42ec01922a5059600c816490b7006489c48518032437a418c01921b91a0600c90e0805b0064016453b803214ea32dc57725450f3625d85c90b6a1b2c32d83cd10621a02426c3ed1f69185e11382230c2e23da41ec22704460ba48ce41ef83da07ba3f9c6cb24751f9e10583648f771b3c3f9474b865e1f9a395c5cb0f750f7e02d83de8d83083c89546878db6507a33ec5691a8d159e23f8ad28ab715049b24535841e53da0cac08529d504a60948194867b0cf4a2b40f7876e03da293c353273912561968686872b0ebc9e943718ace1b02182c17728350c0e05d839483b71b549c8407b90e224c44bb820b00f6076a0d0cffd001e39ca03dc1a1044e089403d8ed311d20d5411185270606244c431893d015e172c395885d060a226449f82130dbe08143688c9d1272))) (q (q (ReplayFast.packedGroup 6 0x3dd6906853a8c5f1b142b2862e9ea70044a604f51926a0b327a6c5a30b4e221a7a4c0e705313206640845f18ed1c7638e80f89e8b468c1e44f418722103a79fc5cb22993bae99c912e9dd3377482b8ef903363a1a773ce6103323b3a771cb0b17c60ca45d74ee194920d949688c7e9b5f36bc5d0832d17f9302e06880d320192ed66058bbd065e2b9a566cbb5159a4bd45f44d839b060e924b2c96504c25382758cbbf18360cbc5754bb5976a2b32505ca0b135a117c5094ca78a8215646534d4d89fa353426e4ea5a8c22c2a73ecbdf17ce117c5334e7388ee524a72cc6e726a12ace2e585c91565170e2e085c29bdb3d043b68f749bd33fdc843907f0eda3f5a62ecc6b229231726f2cfeb11ba414a6eecd891d2a06747224daf96422b8a6c4c19f03323c3a6c1c74d0ac923be0f488ee9ae3222c2564d55925a12225dbc02d01cf039c5db4d51872e216a6a6c88b0d89351e35f86b50cad321e3708c869a7b07849df4d399c8a34de78983ed1e1534d62da8c6a99534e2c2988ca8894b12945614d258b420f922d2d1f1118d16862d085a490bb4cec53b46078c0e21723e5c51f0f95348e86a8e7a8c3b4d9c89345c38b861872690cac115b628b458687571569347675881991e510c5618a8d199a420a62684c6231055341688780dd24fd33ae01c803b1c892bc60bd8af099b7336c6644cdfa64a5384664412b889e11240958cca99b753849a64cd5865e2e5a663c4290551187636e861c959b2b34588832b15b533164f6919f141d33060f381c68c4b183c97386248c4f0b34313860e997b2be4621832f179d32d62988d50993b506401b8e5a992f3dd47bd83eb1ca9322e147831e91df078c0e3441d875a1072420c1e5108116de10085b68eaf081c3ab417580f605d2450c54329e912e626184b88cfb12ec45040298bea00a232dc6d10cb50a4e31682928bfb174447743198bfa0c6202cc0590cf9322624b852107ca008c291842a98b7007c016488f8466223a449c1ff112530ee1b58cb48b6f138c2db47578b961d5a10fc21f296d033e1a980ce90c705fc86540c980760322213c0ed084d20ae415886297072b4c5c18b0a92ef25dc11182ca89634614258487f905621fa529c3ad20551896312844892330b7416c8a52916322c448c4b91954a0b5c5c846798cf22a12608c2d717092f6e89b938e976f03ac0fc4ba788ae30b25cfc3ed20792e4e081815e9707131c6354b7f852a0c725becc6b175e0cac5f14b779cb60fb47c64b6f99aa2efa565cacb1c25260e29885a713061b12593c329174d08261048a6295e3022c12f4ad389e249c4a794acba0da3db4a74905c9587225428e4abd957a0cbc5af441b8d9a106c27b4aa389822fa230cc619216513b627686c48c3b187434486c494fb02341f04a7b89321352528c6b90d352896082810d005928660858103005927c696b822c911f02d44474957a28a255a4ecce09203e04fc77c49b383d2024442849af910a1fda18cc31901d60a624d0c54b0c1d267e070810e93372f24a198c2c92a70a3c4a94999985a197e5cf865e932f1b549e14995918e183a4c9c6290add0e5e314839693234c9c618498f8a3e14ac307498d809a012c7d6498b93163a1a21fc055087e07e24c5c3ed20a1261e261881e930715843174981858628d24bfc05d110925f64be8a7d148e0b64530497d9a4a0b5c16e8b7692f729fc5308a291a0a29ea44eccdf09fe227453144ff89fe336a4bbc935059d24fe49a91e291ef24fc47b497388861b124b8ca3f169e2d4a4b7c5470d1a232a4b6c085080925ae316886e92cf19b4338886492cb19cc9d049638c3e090a32ac01b0ca925862fb918092bb01541d2495b911e22ca262c4c518592566295918092af06d440c495385d2478a4a8ce8d1d2e0ebc6ce494f886239624a5cbe1179212d45f1494981e200b2276c4ed0c5214ea22cca6717be11645f1491d923a2ff21cbc3970add251e4f68a1305b2275248ccb6b12322fd24a2c2091351250e338853a9237246c6de81431c6d24fe8b78d910286369249ece851cfa0fa4740493b8bee22548c048f7a2de366227fc8f705b62d820dec1bd09fe085a49ccbe5152e0b5c5c343a38aca0e8a49bcf111b6a0ebc78449358c56189c29d4849943221222d2c5a50d8924c6298862e8cab008c099464b8c961954362491985b629b248bc9190292245a223c059088d24be59382d7148124ae82c83ab209d24a684c93931c49156e2ad9028924f054c0ab81f880c3018482749259236411a491c9d905ae27c2490c08d2651247e2df852c923b2dbc16d8a729237052409f8f2c923336cc0a18e10922f04fc78049159bee4ff4811455b8ab641ba489c36f09ad24460f581e50395243e0dd81b303f1243634788c6887f10fc1d04909911e090a483c68108a1241607381329207325c11449019726294469c48ff97b60b5c5c148fda53233220d5c59303550c4e189831504e1129625281ee86370c6c12f471b80723462248c0d3033600dc248871b01f923ee7288f5f03363b020c1c18311f305fc0164447888e491247bc2d705ba2dfa47ac46324250d661ac812503f10bc617886230906163456848f3a67203ba477c3d90cde534420248ed8dbe133428448eba896058a473c4430932126c36280552505239610a81272849238e1fd91a28aeb) (ReplayFast.packedGroup 6 0xaac16790d70cbe40c46f08069098a2ae2034c069023205240fa44b189aa137c99193210962331a070d3f701c2043a5b1cb631abd3196a1c906d1abe08cc05a8b638c9e19242cc94da896b12d42608c6492e3025c02f889e9107220c10c48ff96c623fa25cc4b912e141b611190d8a01b16fc806431581160c52684c2eb1a11174e2e990dca04716a48364ee989e23ba26d7c6e12045260e3388dae92df12cc40c485986a22162333c2db0ccd12c644584b092af168c4c141b18362255a467c69312dd22d62a388ce9157021445a47278e4e22aa8a2c199033e3ca22a2c54510bd450e1de805c96c70b745b1492f925e2cda048c1e903e20242720ceef033e0674720513f87821b0a481c0391205409644281cc9ddf3bbc812819b1cf1037e06f8450a273443c2444175842605d24d9c9b3059d0c0e181840e92ff433c86b897f039944d688d840ea26322b420746bf8d621afa895c40f224b0ef4202511b847a04b41815119841a4f7a560cac1161e0b6456d5115848e44368d28242926b0494439c93510e544161e48407074d3a7e74f8eb71cba53a46d34c39934e027451149e7848e4b524e2c587047e09324b8cc3912e126dea1689b713ce0ca44e25089a3aa1b0a79fcaa914620cbc537483983fe027441c4d4599aa137a63ec9851e7d242600e8908969f2d3c2094c3f876e0f0492e4b51963a2acc8448ae2969f0edc6a2492b92564152252c5050dc510ee21d843909492c1e10981c694832c1c5164971987e12f463e446592e22d3c2328a40969f25c45a78b50947b1a2434788ca8e3b1c7403747078e0e13ca4d7c10d135d177e36885de88cb115c2328a3ca1f31b4c31f50f79802304c25e8aea92e717dc4b950ef86562ef2872cd0f27cd2e9e6188ba71851438665a87cb0a965314a108404a1bf0294053802ca1b31a24347860521a920be11980b5105d3e2e8e6910b1a3d3cfe8668ee328be08349098f3f17c933f667e840e99ab07ac0f281c6933308cc05a408981124ca2187c30f1332335417d832d061d3d162038f449dd3250436686d7190522b605c88ac9bd30a6c7694d6390da4372593c0e70bf12ae66f490549327066476646c385ea092c1228d630a9609ac03d826504da0b5415282f3039e2ae4361940b1326183c8b18acc932700141d486890c0a1a3c86c80190aca4c12361c3a900f6357c245848d0a0a181486c80190d862c9c4c94ab99ac6073c03d8ee91abe3e2c6b185ad0d12181434780190a12079c2b283c915713ba66af807b1ac63e2c2a5860500322c9c774848b081a21b44c94ee98b5a101c7745089a6ee5142774c1cf1dd24222858d1a726793e2e8588d5f0c0a104c7c58018a163123424483bb1abe152c2e086050d1e103c35f90b0a1b3152c2e086890c0a436420650dd8732264a86cc86d09d94356447801897034da45c050d3837206bc0fc4973a31a12644b98e2c86874354a2f834304020ca48698bb0a1ab2f845988b9b0f6a2f52869d4510b9617245a050cd93da26fc19489e295732bac5df8c1718022cec55c89f8942b27b450a832f137d02460488680a19729c4555832f146542c600c886d0add42265868a2d15b62acc9e494509aa32b345c1905695f71ae46a84119992e4c44116854102310d0e56d8b0d15e62bec1a18b089c5b17dc8c24de19c6237c47098de10eda38b2752cff91fb242243b69080964f0eec2458399081926665938bc68cbf197c7528998a13f30cc5e4832b17511ade35886b6a12f2f8c585832f18d517ee99c80ef063e0c742fd93b097072e0ca794f8b9f160f2235bc6b70d7a13b27c5c393081d3e061aa94e49e970274061484f9e723d2c7c78f81109e3e2a583cb07161d3b9687c8ee4a0fb1e1c19b46bf8d6e1af435f84ec91e723cc96e50739eda3b0c0cd8e52a0db023c18b825ea0c30a3c4a986b7063d322e3388c8aa0a738941f78d9ca05b40b44574f75a42630b22bec04b0ab215f252fcbe3170a0b64634463b8da6466c369863a9123224452f8f74a07b414c81e505d87b2135a43cc05503f221e405c802ca07b0d1481e5053821240b2828c93523ad40f608488aea05b029c05288312311236604388d89eeb22447ba45bb8b76446c27750238c424eaa80cc92912a20fbc3b95015873e0e842949312941b26fc50684bf1429404e057929497132e2416b8be694a7294c8174b8187fe07e2544cbd317020b5c54446798cf22f325bccbc714fe0b5c5bc4b918d9e537a55dcb9117ed25b62d0912e817704bc05d439b80fe25b205dc0bb073527f64fe82dd1355288e5118abb144e0b6c5715011983229dc16e8bbe85a340cc1688df8a01f17e415449b383e226ca806d26d267251a261ecbcd287630f2804d00920692a7e54f8aa508ae2aaa2bed0f70af91d5614c92dd0ea9402e05380a510fd402681883e92059401646480a8a00740d481883ef1cf540065798bc906522ea27ffc8c729ad36be12d832294bf096c29d4a5394a637e2417c105105d038605e80e093032e3c161846516410b0e161898114e60ca452f4b21964236ba55cc6d915711fde2a48a7d07c2006c3fb406585ca01941164b0788be2c1a7fac3b11c31111e22384049fdb153c9734feb8d32137a7f4c563080908961128f4d04313f962b1895c9f9b46ec0b044a5894a07e27dac8990a753e866e883af1f05)) (q (ReplayFast.packedGroup 6 0x6b40db80a7115207e438ec105226105de1a582a9048e1904455834b0a6a294491580a50a8e01ec4f8858710b616341d48179031617d429d8263049648bc2d5900b05420a6496e8cef019605dc46a8645285212244c28f0d128a38dc8238fc71236012c38e49459ef2150c0cb46f7805a08f414c4641869627c405280a700f6084412583c710f514d605280a7069601ec0e081bb0a6a20c4a3a453584c648bc123824b09a212cc04989f10b1a15c40bc86f70c221aa480589d10a6a19044a28c6d267e284a320c9d10a6a1aa430a8641170a4cfc4ea4641a73e240432049d18d5227cc30a89d116d64cfc5b649f393e62fe499f8bf48def05e437b494598fe4dcc50e8b53018a1c5c39546f7998225145938c311766318c5098b4b02e631b437b8c68964f0b745934cc1952e26b451d92631529251659893f517ca2f8c4a28b698b964712593d2d10c7a208c41287ed0f2a2c9c9fa8be517c652744f64b278a6a0d924f8c179082522ae1a5817900d2104a0f6c1ed19812116348868b118e3ed2322c0a70701134e5ab864516d107362a189f082f305e426981cd0b050e765408c01186228047ff8bc8839b211400f81cd02f248fc28386df09a650bc1a59345014e072c34d88ab03d62214202839d0c1a216a422c40d003e48fc1dd86df108a07340bc850709a60d2430688bd19de072c35a869b2456294442d81eb0cca15bc4398b27220525fe1a5922a839b05e4269834b04da073a0bcc6090212043486a817920da0d2c269923f0a0e01ec812897f077642920bcc34b09a648fc28390d5039a05e48bc86df0d36199491450d5869648fc28384d319da0434084860900f61b7c0d680a5105e00b413693450d6a1a6c915860d00aa216c2b78845214b122c05d840c92ff01ec4bf4cb7807232dc1184fc58b923f12223c1f1088d422608680428c0f12042094223846602d41118606a0d31e9c4d983ad20e20fb474646438c86214a832c24f046609da0a8c11508ba0542831c20708be184c16e92fea09302bc2e5874e857b172415e4fff840a019c23386d505ba491c94a4fc58162081416e92751f4351443c987150f724e5c0624f3d8b2a095a79cc8871ffd1dfe3bf91d29d9b4d243954bcd8e5645748df420984122f341038a848413083c10449078c42241a755cea7211d29463598a5098fb4aec63e4ea7a7b6424a20cc563077a1062744c4cf25213a0e01a929c9ceb19441e388b491bf237c4794e6f9d564c2c73a4a7994f2500c85343998732113a38ec0330e3903c60f580f09cc715148444e4fa222444c9484e31a63a387a6f8cdf1261638c20d1c1ff013a068a6f4c48d27e612226f0c9850a5903fe8f480ff2431372e514832f14c134766e592811a39372e7808e89033641a2584c3e920fd12ee25d9427161136366ea81411d992dd629689b3028234e253cc5570aba3f12523cb7514f2047c5234d639b2e003c6fa4b9384ba09c2431c1211725129e66f8270884f490c2138d8c863715941d241ef852a218a046c405011a129c0f7408b811607bc2d3831a925b24b48874d51878247ea5c5cbe917160b646384d4796f630c416c8bc89a8b0934690c22300b600b2688c233016a51e48c888b2894f129c1f24cd78d7e1142627d0fd189d1ad635a9248893f127c53e4cc787da420a4c5cdc907623df2251c98b20b50f9e74b909907de4252076c0ed011a128c1f34c8ba0923bdc0cd8e8298fb47341264c658b2a10b2321c5770c85313e8b1853a975b3e841d883ab1b952d4679c8f3d07da393a58ac1f901ce0c5256ec0d122112ace29a8944954714d4551820513dd03c60f880f111592a8e29a894514d9292e1028f809367389470d83ed1b3926365f18aa3179125161068944929331ac25d8c5e927f27b49098a0e91f34ddc513476d94962992361c7470451170e66b910c8a9b138427284e7189d15161358068892b131c24a44b98d1e1a242e0854b127e41442fa90d48963223c12144918c4626ca1a1c56d07910c764428948847312e496241f5863a4c3c47c41d38de2444a034c0690d86092c12282d504da099400f91af09620bd417382f30536357c34a85c10b0618146f480190aa215341c080130d121a5400f83b703a61afc6b19195279e0f8c9e041d3876e15341c080150d1e1a548d790c70b5a0ea46ab85450a12101c0fd81e121624efc1a184910df639f40fa81d3233241cc3c9898d04521c54891873d013a1d24731920504710d0e2e186fb1cfa07d41948343097a2eb22e1cd21228a39d47378eab0eda3a9a2a2c98518fa41a48358e8920ca3dac780854103364f620facb5103ea2c5422f8a30896344fc034c069003e46bc15485f50a8a170483684b08a8b09b4034826518ca15146af4491a0d24194744906309223c022a2c54d0b5a18c42c687a10c12180c8b5824d235e0e04a7687cb29b608cc00882431146321c6458545039e1b1c0b085c3187e0edc5a784a9277202ac32f921d28be2b2a2e1cc3f076e12a432f90bd1c663e54a7490a48a8b53b43d08d45169d01a600f80690b8241b430284b18a8a0932034c0691abd07d65599451144e117c56e41198a8234442bf40698b1a31946a3801f0f42170c8b586310a9609b4132824d079215b468f8623190e180c9d994c5081e0e4425884a928e6046415091e300d104660e78d5080d3) (q (ReplayFast.packedGroup 6 0x3d40c58ab31aae1f44380873d0ed21d4c28184cd253e110c819829b0546099c16190588887424424d8005083a41e4222844311ce07e441b80bc92b71d14380873d0f320014006800901a603448458ffb0fa20a6c247849920660f5c69883f507524aac20590910a0210741d1907884cf3fec17d828b217e17b47ed908b0fa2099ca70442d96fe2a8c9768e23006a001466385430b2608b439e86e70f3235346bc8f111a1e043c15382a112ae41647fd91132122020c4ad8fdb085a422a6bccd4d16fe150c55192ed1c4600d4116873d0f32331c6f78d79212137be2a18e23006a08b43a287210e7a1e64373814126c6034c845895b956600140548d0f00e602046ab87d11a8610bc24c8503200a04c4222895b20f23eec1d691269af313ec05480731a8535365bf854325da388c01a822d0e8a1c8466381c11e2203e60c580fd01f2034409f8ffb053640ca6a1c59309ae123c6a183d68e1305043844cc795460fa484a83ed25da3ada5bfcf7d15460fb49768e5e95473e3c5bf8aa31d520fbc85b8cc70a86349c81f90b529b238bc1d483b718c6013484e4b7f95463aa466391af15463aa41f790b7198e2dfc69390b496ff2a8c7548cc71f1e150ca6c8f231f1e38bc0a08b7e9a4f0f046804b7f87524d7c1228fc2882f049c46484169567140434884de95474bb4841493582823a0a110c36d044106ae2a181aa907b20f449a442788ea109a04ac3ad0129111e35e844687b70b5401643998c520e6205cc0b907b505fe0bf8b7e862b2a8c2788ab281d703ac18a420f841e4462683cd4d09bd26be08489ae90b30c1c42c4cfda2523b82667c3c11f99310e2f390e0912301ec4484bd380f64092339cee526a10c8e0c386730645258e3708657190e258a42fc2e712d1162e2c5885e83fb07f40ff8201135124ce7208eef1d02066477a45358a8605049af420d841a47d429a436785ae0d9a44ac8950db21b3c6214895979e1b2c5e94549a2d61e842d545319266125c298854908564e1444a41ab87da01e48db81ab0b260fb465b84bf23911ffe1d78c988dd30ec437487ff0811330631c81491051326602680351d0608b441394e910e2081439e86d11af252ea631c1491d052ede0268c9925812ece1f68f1e970b08cc05a8d1500a6015c48742218442485a5b6d1a305992c9e9f58fe90b1d04b609682ca95930f1c2064a3da35e00123f1c7e304bd28de36586d9066527ce80d8d27202d27c611f905093ab152c51e49d1842204244e882f902be084400f833f24de465c053883090f7007c43d49d18906181a073c0e71e921bdc16388c89333089c667808f176d0f560fe93a6814746dc3a2870b0e7a1e6401c859300f20f548e480a3091e4d2a35bc6b7089125ae17d8cc880bf002402f910692af055c0a99004928b0f7c8e6492f8ac624b62a38d069213067407c430b86160a2a186d31724f24c6c960830d1a8123561dd94a891570edc8fd47cd809a2232219c3bb0af103663e681df01b210ca438c541150e0ebc43847558a820ebc384c04d1d050bae2b6805b07be0eec1d2423585d608d203bc07721ce1c2440292c901460cb4a7a471d8a8e194442294d68a3b3494011851c8e371e8c3a38a871ead1ad656488528d030eec246464187f60f222c1ccfd08250c168de916083771134056c07b115223ba016c0ad005a04a4455860903e60d2c0bc860d0c0a1a443458413055209344cc807b049a0c1444784890a7606ec138908904ba096c4b589090ded0c1612691a5111e090c29d840f0592174436241bb849a029c05281b3037625ac4ad41e7814e4222056c02d115618240f9834b00f605e4915858319de181405380a510de0aa405681e7060a40bc4c289910eaa20dc8069008860b48ac3048de904c623ca0f3c48d24e640ba056c129115618240168583014e0d2c03d80a5245621bc0bc88b1134e0aa40f9875b01261814677818b04c648bc47989010826103c14c8de9075250a40658985293a3c343f590e31bde030c0568d31128a3e62016c129005a20bc126402d915600b4150926b069648ac082860903e605e433b90d704e20b3c664937b10321f444c8889d1bd2079a016c10d069601ec0828681005a05e409481f308261904294840f049a0c1488d91148d030d2c45581c1172619060bc834b025207cc209807b081e0c141e4839306e31834302853a860b13440bc834b115618240e0841307761224496830526e209c2182c34b00f604340828179081e22b40dc81af025210141b8824c83e707cc181c54523a907ce0f9854f0c8907ce1a591af039e09c42a78381002601ec66a94d926e207cc0bc840e83e7153c1db840510da50242fa926a83db24bc51b8b3083cf411c7ae903b20861c6c73f4177936229b451f9269154104a60bb8547069601ec4f885870b1a22ac0bc860504e214ec125824704ba3b54320869103ce04a41a69089226a00b20f3c2710b46096c12e81e712ae07b400a810d201d07b603d868103da335489541ed8e3a434a0f3c07b03ce07cc0f68305021a0c0c016464182ee22ac1a5807b13e2161c2a3860504e214ec12e82470b06433c86b8105021a450c0164177849605da29ac0c51bde2a8a0bbc17702f20d2c03d88ab13e214d491586b50c82091c46a91af201616342b88489130a40bc4588901134e526c5ae892e91ab) (ReplayFast.packedGroup 6 0x130c59e436196622ad4595945f0c862d341b08b470ef22cf21b0c13d06c2464a321c9cb10a61e4c39681a716790d8607984b306c112f655a802b16622d2c16a82dd05b228ec5918567138a2d1c8f38b4d084e517ca19845308ae05845a1845b8542443a213c3470d3e1c9c8304385880e00aa081c407168100ae5a589cb1676040c5a080b1005628ec3a78b48805700ac5a58b3b168e118425e402b82062d2c59d8b41169200ac1c282d521b62d0a081cb4b1676040c2338a3b08b62d0c2308b47167a109c4e58b31169215dc86d82d510a61e4440885dd0496099a213c127042a0fec1ff842703f1040e59d8b4b02062d1c25ecb490aee526c4e5418596622caca2f832b02f22d32081cb491662272c59d8b4b0da223a47ff864314760b5416c821516460494a0e87510216040c4568359030a08f4150812c830b059c08588e901e62ad44e58183030a517c5a28893097a2cf26bcc5a70a6d2dce16b8b729823304454a4d678a0e10fa6a6c5931fbd178e2a185e30459264e332868d245115be915856f071900ae5988b49168200ac4e544179cbe264c7b74005800a105a24bc005092d2dfe0028b7e871b00141c64531800a14c2692c0051e91267e002899e81cf001407349d5800a27524abc00512ad236600288d8908b0014422471d800a1c7235bc0050d6d344e0028f388637001418d4b15800a2c525b1c00516c5038600280e08877001421d4d07800a38b24d7c005135d25ce0028972970300145c0496d800a25b2487c005121d21e6002887899f300146c1462f800a18ba4b0c00512c11fde00287f699e700147f24ce7800a341a112c0050449315e0028f4c9813001469245a1800a16822d2c0050b492b0e0028ac289db00142764995800a265221fc005087d233e00288ce92bb00144ae4927800a249a1d1c0050745192e002864a921b001448648e7800a239a37ec0050df9015600280548acb00142b24537800a14da2ccc0050b31055600281548bf300142fc48cd800a2332465c0051195232600288c88bef00142fb48c7800a231a45fc005117d22ce00288b296e3001487a4899800a2262443c005110d1b1600286c483f300140fc4a7590ba2a5422e8c569277001449d4367948e30245de8b7106ce29d2668c005035a28940db8054995b001446c825e994308148fe474f8b921d3a43ec87d0821326e10585c901623e844294c9382123a6a647c13f11fd108e13f93ac8303108c0c0492b925613ec82b4b89842a1d425b2c85f282e286254cc2f506721f123c1c3fb2029095e068819901e9000e17e85430cfe165419a87830f0e1d4c3a18257000608b23c2c03b0f09293668f910b2345250e82a904f075a382247fcef911fe0d3478248ff9d863be447f8f071b66250c7818a991c8646dc0d5873d149a3bf437380f71df6447498d4a999d8636cc01a8a991df1250e7618db3006a3be44a18e43153308bc52691fa92873be47618db311fe3c1c8db873d0dce1e645268d01263e3c044a18efc949b1cfc37587450e021cf43738ec31b6600d447f8f070a863be41e083b71e023bec51ed2c11a26117c98b494381ee0e2c77d94ef1dfd23fe2a291d51df11fbe002865113aa22d23e2c07b0c4626749d9823f0c16180c4a1476d97922fa42da8be48eb33bac1384673855a19ca38fc71f16ca293416c8a668e3f2e2454c404f87de2bca002c04f29b2001229ac8ff0eda2a3a05ac54326bd013e2a28005076e0f041e183a9016a08cc126804f000a1c7c8d780b50eb2363c656853519e51d666b380b50ab208bc65d873d0e8a1b9c38087c508be449c650875919cd1f1605a854126be323c14d87c519351c7e02780b51926012c51e8cd119f2050444687ef0dfe1c7c07d48f983fa4f2447c4d438c2a43e2663c639197532a606880f4991313ec1dd841298cb1a2c348888e96ff226432b4aa3886e355a4adc3b1111924d61e38d648dcb04ec09b883a8aff0fec89b407d85fa01f479e45219fde066473b451d9c2206646d2449b84024be224bc49722da1472221c5cb04f910b61a38270879f155c1d5857e871b14ec42d85990d3507de0fb83ef04ce153c8d7838d079e42ac87588c11c520054853814119963e1c851854326650f3e07b8266871b03dc78d41f783ee397a1c5cc890702004c00a8ca884ab150c63241f784ce0e2c72580f71d42150c0fb804d1b5107de07b8ea1236a3acc0fb83cb237651ac6d48521075200d4116873d0ea61b9c1c49127071a0fd428885bf07c639c403985cf04a907de21784311d5a07dc8c2438b871634cc759438b8a86099c07b8ea11b5201341d6893486d701341d6838a84cf2a8c1f680f91d2e331c5bf854304ce46bc72542679a4e3acca6c83a9076e36a43848ea081f32a8c2c98b7f0a86331c976842d00220054017803d1e22388c116895b0e8a1c8407c914f212103e69768aa304ce2dfc663842d007a3c44711802f0a8608b439e8799002613ec07c8d4309ae01f41b791e51fb607aca04858281f31d1439080f884cf2a8c5bf8cc725da10b401e8f111c4600540178543045a164c008895b0e7a1b9c009821b06d6355c217826709f610dc83c804d0dca0f3c423838884cf3c447118543045a1d14390859312b61c0439e87992122050407a818b04ce350c00388471119099e7888e23045a1d1439090910282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c57b819b033235a47f58d52899f007c27184e1099e2c5c58c85451ae60fbc26485b51ad20ff41ec849d16361a4430684ec899f13840cd8199013a35a46a98a1b0d321514a648a1e836307942fb84e509c206c42678b13186a027450b44cf89ce13942038afd184a027450241b183ca1b0427384e309ca06c42868407099e3132286c4e309ca138463984d1186a31dc2a294c918e906c60f286c1046235a435581cf09ce139420382130a8a30940d881c883cb08c42fb84e309ca13840f28c1d183e300c4fd809d15da1286267817d042607220f2c1e50bee30044fc809d15d5079627081e5182a138c2678c1283cb1b042fb84e709c235a40f284a1181e0fec6ae83eb180d12863608d69046217dc27384e3042607240be8c0d07f630141f58d5c83cb1b046b482310bee139c27181e502f2084c0e481eb02fa30346028c4307de35ca0f2c6c11ab208c49bf85f709ce138c2708c21181e25342f8817d19b207240f284a10a96151c28644a1895e21b42948399080a335c24684a10a6d1aae25981cf064e17dc35584e509c230d41f78c75142e521c5f546c184621b023cec6b729aa4bda382c7050a79190e04285130f3e190c6c246c1a9b20f041e183b7218e1b042fb879d07820edc3e68d030a26342a3e6c3c1076e139427087cd0f461f5404294bf1af51f361e083c3076e1c0c61b8d7f0f9a362a3cec3c3076e32bc64a8ca316b61e8c3a393548d8332446788ce919ea334c2a08cc119310f461f583d0846317dc36087df0462139c27184e1181a303c2678bff15d202744fb423184621bd41fd88e91ae61bd434a8401112635b4644879c91d3132460047df8bee1b0411886f511d235cc67f8d6907de46dc3a287df07ae0a9c6a948e984621bd467f803904621bd46b4851525e6357228ac3eb07a21eb4386851529851b062fb82310dea0eec360879d9aca327c237c4e509c20a946a48cff0c72052454394c708dd1bd61db946a846308c4265d1af1ab10f5e27184e1033e19fc2654231a35e0f5c2a387ab0f461d1c3ce8d73046235742ce92db08f61a2434b868f00f6226437a94c521620ff448647ab810a327a3ced1af0e250f5e8d783d70a1b23a46b943d7921246bc6b68b5b046224c46ae42318f3a1eac3d1874709ce138c03c83d70a1a08c2498c59d0a96139496d847b0d121a5c3478d6900f6354c0cf8413081a05e41fe84ed15d924268d788e711d335b45ad87a30e8e14fc11848e78a8a35ca45fcb5b010a32ba2fbc5f7196646bc65f441f8bda036c20f48b98b3a275489d4893916a44ec418c59b110d17de65f94d9076e0f046468cc3199a144e27284e102820eb4289808589ce1394a5c4083810a020c2fb47dd807a07043bcc95721c91d3e1fd8d590e9b0eb464f4713a36e33fa2a6c4e709ca276a264c3ed1ab90e8603c84e709c60fac3ee84c881db10dc1fd83a10a9a03b42838054846308c467f46c1876e0ef46b645f79a56165e2cb8d5c893317dc683918d0872126436246b59ada0ebc64f44c989c613841f584c88d070504484467d877610dc3c146438dde52f2291c3a90819056627383d302b21eb2255cb09212510fe23a916724b6085437088e71b0105360338ca123f205321cfc54504b609c219fc46308aa2a4a02bc057047a2c52090c2bd09f652041348109014a029c00f8121057a20c427d821103962444442948900b9071e8978529225e24c44b6418584c2098c57881c682430af427d82bd08fe11d4108812103d6100c0c24121857a11fc23a87830a0a04240bc8211073e07e421f805503960484200896109560cfc67c439f857a141423f847502f205ec0be8523073e1d3445f4523857a14140bc840109022654200810903d2084415e850508ea05e40bd817d02b61204291871305da18ba260c20b28f50d0e1a19104897b0d148cb43858bfe01ba1aec35d22e10d86135900286bb0d741d683ab1c450d767fa9078857b04241798160830b01541d0402b80560af451d818516620b5c5918609169a2d2436c89cb15322cac19587bb0cba1e3440486830b6a2cf20c2cb3113960af451d8205005606141ae878f0f261e34392871510120d8437083851676019c0a88b4308e6030c59e809d156a05e47448b4d168a19f45a44361897a2d1a0c2c3610f261c543c7872513960af451d8205169212f45a38185070a2cec03380c70d6a0774049814b01e6066455a821324dd0e1625e8b471692101c5a08385139512f65a483610f261fb44e582bd147608140158609169a22e459e4361857a28ec63c8b48868321948b542bd966200ac17c8b49139623a4304903d169a190c55a4103a1920f22015cb31169200ac5a589cb0a8a0d040818a3b057a2d1c25e8b4106c21b0440f845709662cf45a184c1249a25fc5a644bd93962d241a0810314762cc41b0838599362cf21b0c8e905aa40f215ec10314760d044e58b3104162d24015847f02f22d3459e85b5070a2d0405885c9057a210c6ad82d5064e024c6494103967a2d2c5a48b3105ba272c09a874f168e040c015434196622d244e584bd068204d41b08b470e9f05a43604361897a2d2459889cb00562cf4081cc9b02050d0651d8b49097a00ac5a586d105e62cc44e58ab506c20d045a68643a3ee2cf21a0c3410c862d1c23f813d0fea0a848c146439396214c3c987ed2372) (ReplayFast.packedGroup 6 0x42641d88e248a2b1b144458c088a2738f476783ed1d8d14365bb8f9888333c346da83ad1e1104be3c1841907f6004400e812f0816127c281887889cf00d4a1f44af814e010a210c88b095a1084257405780a6015a1acc21506b1139646b84ee89c70a4c41e848a81df03bc45344e19c1238840ce8db4899f414c6dc44cb9e1e3c4c1f78e448993141c10b44a186961282255c45328c649ca250c2a1053611ba24ec0af0419121687580151aad11ee1ee840e88df01ec816802c80ff01fc37240d980fe036221fc07f149510f603f8f80886f01fc42c441f80fe20ea1ebc07f24610efe03f8728819f01fc06743b980fe4ac21d5c07f24650e6603f924a871f01fc39d437d80fe1cc20efc07f03bd0ab603f86f284df01fc356423180fe1fe20dfc07f0e7106de349868d0d890406302860d10d9038e0bc848c811312ac84740838a8e231c29d407f80fe151c0418563036e19441df858e810b10f43c14083810a0404044407f80fe021404480831af635446ac4083846206dc13780831ac215d41264083836e09bc6b681bf19fe15041188d4906fa339404180e31a760ab420f4083836e09bc6728089007a35b40df8cff04622a1c39e8799010635121bec13f266508c60df81b70ca609bc6b68cff054a33941188d61297a0ab661b87c684df022401f83b90f8108c61dd8089086e2a8c242848b002a008c09080a8837f02140448ca31156327a0dbc07f1aca153c03f8085011235ec0408d64835b1c8c3818001111901fe042808900fe04069768d5880ff040464f810100fe022401981b71ada158c67f824904da089400f8d731a5650f439e81ad0f3208c42cb41b7820233fc1d88a87035b01fc0a084e509c21d143e9846a820322ac044407f810a022403f8ce5115633a2040c3b706f901fe044826f00fe020437a808319fe327c3d680350d85020604481b7222101fe1378089037e007c03f8081035a01540804081837e0224888807f811201fc0408b71054248d497680831ac20e6469d41bf81121bc413781bf0dea022401e80e51ac20a841528d3b1a9209bc044803d01b617b420f87c70ee20a241568d0f1a42346a0dfc26f011206fc03d8cd084df021426542498a8e158c67d4085871e0f5c6b280851ada0eac64f851308de33920b2c2490d2e059403d88668493179c3e5847a82cb27543448886810b09242f98089087e0214137807b10ce11ec29485610f96059434486c488f7219c2a392ef106214ea042c38f010a35ca21fc085071e239a042c38f087e327c1c780850f461d1c23d443f87ae0e3c3a68d6487af092421f83a9093a16b41eb838f0d690f5e73a85f301120f5c1a38d0f08561f64209449d887e0ea41c78d73193e1fbc1d78d6c84930e3c1248d60887f0e3c64f80850f461d1c21f8d7308f7456467f443f84da02221ebc1291ce90e3e2a790c901110926044841507ae09242a7838f235e0df467883a90c8632aa1c7c0891aa20926124838f19c909261eb8d6501a652f43df879b04920f5c1d48935117d09262a68d1b087e1fbc1248c9f1ae6352409f8cff0a864afa21fc4e71ada4c6c64f438f87ae359421f841f0f7e1e6c64f84e709ca013404292c1071e0ea46b68551125910fe1508d3a87af0f5c21f847b19ca144c64f447b87ae1efc3cd80890a9e46c41be83a9117d10fe3df879b235e1d343d543d7a97a107c1eb82a1235e34ea1ebc08925da33921e8c4390d890e862a2841287331dac20f412788ea049c47541e58c4210fa0d8d27f11aa442a0b2c54b0d1e17120acc2a704e102260448287036103b64678e74811306c41d485f703ca35a40448d6d0a8e091c68d80ed1aba0fac1e887ad0f521c343cd854d1ab2158c2c78cff044a00e40ac8d2b074235ca076cd6902ca03b41358d7281db03b400f823081db091c68d85631ab2153407687a28463151c1d4858f0c9a191c2d0821882cb0ea403d8d5302ca35cc1f7823082cb151c2ce88b925b619340b28689113108c61eb87e101db1d1c3894089811235cc2fb80ed0e861c4a076c6ef0732357411881b1193e15c41d483af1ab215e40768d61297a3394152824c873317dc04483991ae5022611881e51ad206c41d485f7193e00c41d78d59011214546ae43a1a6ba530a044c3fb011224846b3840a846306c424e8d6483cb06c41d481e51ae6152c34a8cb508f650842cd82311aca0e846b6849d8762327a1d0c695112508c634a8537134107960d881e50a4505660ac8d5c83cb06c41d48413036217dc0f282311aba0e660ac8cfe8463133427d8d650a020fec1fe849d1ab2344c1d58d6c83cb13ec6b285f70362138c615874f099106c636081e50a8a35cc2fb86c1046207940d884cf09420e641d084e309c2317c63384d11a690e862708c2c87331b040d881e50a1a0e446ac801f094217dc11884cf19ca13846b481cf26fe1a1441b83990bde0e846ae94c51ae60fbc6164685878e327c6b688bf0f461c0c47082a31a91143620784a18bee08c436081e50362133c27384e3080e05e42a28d730942314461385b518a5133e67284e7099e101c61184e709c6143457f8b030a8a35cc1f785b51ad21334582450d89ce066c0cc809d1ad2354c50386990a8a532450444cf89ce13842678b0103321a9c351819b09ce13846b48d530d32315434288330f2a474c5eb44cf89c2)) (q (ReplayFast.packedGroup 6 0x4bdc6af83be834723e407981a5164226dc161882d0da20b74361829d0b9635d440985b50eca2e8c572872d02d6068a0d2c1a5053a18dc82c429d95b6131c5f441a585aa03cc22d88f9034906a60db82d5049a08cc0c88041007a03cc00b801300220c9c13583471432289419c829d11f2443c28f85e707ce069636e87830f461e4c3c5872d228206a40d28fb1013a07644e3844313c91e8e1b191c30ddd1e0e3728b110d9e0d8c3c6879110122044671852715591b9658e82dd14611b7647c86c3092a2b944dc8ae315c202bc347c6c9107d125624a8a7317f62fb44fa81150dc912565f2849524ca277a1f3c8f9046612cc4b783e711c60f2c80c86370d861efc2e7840717322b645ee849517b118de3478b0f0c6e0b7451089a314621eb451a468f898e31c416e8a9a8bcf2f2461885c585ba2a0228fc4df091226147558c3d15a63ebc5e443e589f640621dfc3e51031080e4d381ed113a24045118283116106de0c880170026004450c871e83230b54020803d01e6005c00980110f06114c2f387a3049a090c9ff8d1f0a3e14a430f81b70b8a064423e84810dc211cc15082a7144a09c49148cdf03a2041c5798367151212fc495832f0f822cba0dbc011049a090c30f852927fe00f400986dd0d1e06dc25886692451064602082d50bce1e8c3c187c70022093412185290a3e347c9ff8631007a005c00985c51432289418a815904c21f8c3e4841308ee22ec1f282391032160c74f8af30cf22a2465e80ab065e06441018a6316c20efc3f847c98c622b2c209865f08ee22ea3e3c011049a090c020803d18ca422426f47a38ca21e0a25fc4bf1855179e3c186510f0600443d187c70bce00f40098a990c120a9ca048b6304e11f1e16a87830c46093411f86b904462d8c01e801315320a9c90782708f83298c4f58bcb177a0814057811502991efe5e189e9178e16d43dbc6cb1ae91eb62da8d748f47193c3c1c60905aa1eb400880170026289450c8041007a09343d58413081e137c15385450c820f2440c8d1f0f462a643c147ad8c060a9c01e80170b1a05944328c5704e11eae4b1824c8f532e5c52b82d716b11e8e7a084c48f3f181400c451587fa14523cdc25b063d1e0e80090548f03506401d8c9c8ee333ac72a80371d891dae00a801105e60b9c099474f8c4621fa3a6c19f15e51cee164824c8e7318341c64731876214b224ac6cb0b6a12522d4c5bf0b522e0227fcc3909fd1ca6327869125cd1c8e31c93ba8e2f31944c7437d86fa1d8c13d468f8d121a3a358c1cf23322bca336c5dd0e2e3d2a300c48d24e603622c5c20f06ea2b7a006c19929f6003488340d981b238020b2c16525e2180465a40d981b241141a6902e81b3352c2c590470cda1ac42ec902f076e40dc3918e7f1eba00c4026821b150e4ebca7487550e7a02fc06086e72582184c08a80d9104649f2391c66d205e0edc81b804d06d2162c8238d4b0126098c7ae8fd1006a2a1c9d787550b2a1cf410286e7043e4c6c96080b1022a0eaa358d02f0cda0edc81b88711eb919b6a6c902e8b170c0c81745738ae24b3a190c5432069076e4d68a9714ce4d0c545408398da2f9416a93a505ba2a5c351808318ce159c2c78247233a0a3c5d8827f02422c343bf832081074e946368be505ba2a5c09282d51422082c36a808318b24f5431692d5176200ac11980af03b50c863068c6e81074e946368be505ba2a5c09282d51422082c36a802b015e020c4a991d7176208cc0edd41d161a0ca40b594830ae61e2c3528398810731b49d28be505aa0b7454b86a3003e1ac435e81db050a020a0edcc6d08ae2f9416e8a97274a049416a941d161a0c840ed832728650c861478bb1065250ca0edcbe518da0b7454b82d5055216346368a1117ca082c2b881db0ace478c8878c670c22316422b863a83b72f942c68c6d0daa28442b88b87274a0c8422981db104a1e543f343218b1a31b45c38615274a2f9436a8a11041615c43fa8321176204245868329282a1e3c40e863c8643007c15083210cda19c42c54713880e3122386c20b016222dc8ee47038b1a321a07cc0f91e611bd601d93948de71f6c53e83e128ca1edc0fc46f1967e2d544e68ab7034e2cb2377c6d50d9e320a372c09d24ca10f40b58ba28d872cdc4e48b3516722cbc5578b290da202748ed46c1807635ac03746b580a20eb43c0888c839328940e4459f8076167a27ccee909f10d4e44c856507910d461a9834f06a22d5a356c543196d1a9e77886ad1dee36c476085410d4e5362356c34d1de11aae3b382308d4f0ea41e183b71dee3264779468f8d1e1b12351c01f0a3e14a44f846978c8e168404143a7a21e0e9c2b48b6c8d271a2c34886c4825b08f4096468d92ce45aa342c3d90b5510d656b84350c370be4240840d109623c42c691a9235e01641e444358dc20be46c088c506e610d438c846912e6239221ac40715ce26f457c8ab100422afc36c820b15ea186c08f868529063b343c984350e2a0ec437c468585f20c9c8008481042a0584085887b05424c3a21ac78f0f261e443e48715102210d437c83af0e55194e0f08cf68c97249c4cf46438dbe47ba2fbc54504e117ce834852c8bdf4714a198bce8bcf228c32584b10499166ea6a85f3279d165e9cc803b083115d61e4854f02050bde17b8549043115362d0857e8a47) (ReplayFast.packedGroup 6 0x300422984c513221884617858d15a230cc0128a008413081c1a7809b180230bc36c839d08a608245bd82d702260d943c787930f161dd48a081bf0b1a1b84469916b140230a4945925504fe00ac2e580af22c20c940ef41bfa2821ee4089809b180230bc618845f0c2a4eb49428407184617240df8659086a4f449b68a00886b09fc05b9219194a0c96127843702ce0c945d44209873a114c1038135013630043818c310df60b7497c840725aa1e2c611820900550e7604d8c01073a30c416e80d908e2418c614439d813630042c6847d190e036416b8b7a8423026c600851b021208443a88d46813710d46178c310aee2f24500820b073a0b5404d85cb00550e760158847075210d41ce812115e630bc61885771792280410585cb0dca3b3404d8c33200207246a34435985e28045e488470f8e0be43e484348f8f0bd45408bc9140230bc3e38af30f9300ac372860918651f1e5008067185e2f2436c884702f230cc17a87c7246e2dec19d8ba90f761e4c38a86f900551f1e17a8a0100ce2f244238c2f08ba30a46d78571294600aa3e0ca99213d19d633a802a8f7f021c04784048f5b1fd44ae41658a8a05923d5c10902c1133e755900302860524267479b8c6a155465d4729814e029468446f797c62a5416e8c688da70b745ea466f942626b416e89ec804f1c7c4a3801f05aa40f40138ac10dee4e92013cbe70e3e251c00f82d5207a2b049d2866f1716480c3f5881105aa00ac05785cb004e18e4878466f928e4e945f386d305aa0d1c0158729015e172c013809316de18e42fb866f0bc11ca64a3802b015e0b543944795928e00ac05782d51a8e1e5452f879b0e534e9436b87288f371c7c4a3801f05aa027481e8ac08f2b351c9d2871f128e0484560809d03fe00ac05782d5018a0a7436886d917cd1e0e057829d24091bde8f38b8b068e1bdc049802b0db202bc394c29d1db11bde36c820b005602bc1df8183053a1fac76c819f09ed1b9619783be8cdf48f4405427b83fe02740d14145a282051413d466b978a0cbc577430b91124aa478840d781ae0c2a1a0c66b0cde0d02338c6e515c111e648b891487a329ec1e8433da84e0cf2214c47908510cee19d899d27de08fc33888828de3092c4f340f1808603c2377c24b081a343c1cd85f922220aa236eceab12da0222364c2a30fb10d663fa884106b11ab6084902c836f04845f141838b961d8c4089161036e2eea096c339051e217ca0b812d007a060c3fe882a8d4723f49924679a0a6388231bc0af005518ae1dd84030819179e2079463082517162fa8d248a730f040b043818702254a28fc3ed0d5910d60908434810b0eec042451b821223c20adc12302b5102e30f8b7e81d303a420545118ce21e6a25fc6d90ddd0bb617686a2844f169429d40e7844e039a051c3ed014503867a980e089770da45db449f844e1bda046c1eb011912562a38844890b01ec62741f580f607d221dc43b1275116e4c58f78888b00f44ab4427851e0b2a205c44512b25252204c40904d209b483744099d1609ac75c43a38a4e1fcc40580932282480413843818c56109a19ec4bb162108be57984bf186508268a0895e839318149fd833d0c561c9a095c1410d4d005e976834d29b20f042a7838100221eac1a694d9078246bc8638161076e0ea43188303002e131424280d90256072479590a7218238d402694491a61072665d822f2776150428887431c4e42a474e8f17214247243bd813f05ca2a148f38d28825723447cc8f831f2e3744a248828802f0d34a6c83c10c12103c2a78381002e004c00891af02c21e841db83a90c6230fc3108e7311a6166c0f481e303e21b1c5a78209025610840e4855115e62e0c1d18679151213dc3f8879523a62f221d1cc8b11f621a4701437f87f6102c24f837f0a06140402a83a286db0db465c43e7815e009e5ae949d0ae2009c3f243bf815e082c36c94831d9a1e2c2b88027a282009c126429d8b961c3c38a9141102a0a7422143438b1a17dc832824c853b08cc4304191808200f484481908353082c1028a6e834b0d542e581a30416081452a8a7314e229a432e86c90b6a184c1eb41a38b9602bc3f980c50e2a205439585e10da22ff20c8c191002e004c0088a190e3e0a8416a81a3048e4b540088017002628640d28191008200f4079802f059a0b2c35e862b03e20a741a181a90a36099466483a9224a33744d9880d04520f1c3a2891f0e02052420e8409070a213473343438ae2020c1a3832711f20d0c1df82dd1d9a269451091f714850efe1a388f90d86125456d434391f20d0c361849515c50d0e3d187930e5a3b34378429d848e0b54166862b0c224b5447c9001053a0d1c44a8bc90f461e2c2e28c41167e31145d585cb07710a7637d82d50a3650e482a41a58672068c1238571032200f40d2810b05aa23e44ce89a703da240461c80af018a1c3c38a9141102a45842ee81b7849e14e20d4c2710bee4bba0d2c1a3048e064416a80170026004450c899d1139068e08581a30322179a0d1c10b03520b5412681b7047e0644020803d002e00440d186050f3e09c43068ed50a76069408382a10a5a443c1a18a4e834b09c42d183db0c0a3b5440c84d7081e104c0d283c90bfa1ca424c41a587760e446f041a3835206dc16a824d04660644020803d002642240d188c309ba))) (q (q (ReplayFast.packedGroup 6 0x318490f8712829f026c5f281b72426185c0a78c6e82df1a1c633415d98de185c04d414f89e2053c304939e829f042422994d302ba31b422b8c5882972f9401583551422082c057816f152e182463682dd25f21e4c0168b0d029e052c0ef416f85da2f94508820b05d219dc00f83810f3e2ec43048c6d01061b5497c87930e5a1ab40158b0d073a053c194824720523d548eb85bb245612cc953414f82ce05ac9e68bb0829731b416e820703ba075c08a8c5925aa4f54316823300562ec419494150f1645041cc86a504f9049631b8a10823b1e3c3ba8793065e2844105834f023604745c3863703be045462c93d50c5a0abc5d8411d8f16082c1a781130c6e0ab208dc16b02da2ec46308339118653842118b8681ab284401580af06aa25e4318860917ca31bc10580d5023a1b3c5d88365065604940a587930f162e1c54b87150efa053c1a28b0d0efe05ac188920504fe0a040ef82510132046c08f82b7113e316479983df0e31053e8138f551112150439f86eb0af615542a983b8823b0354508820b0c1231bc36783650f261c54318802b015e2a6419c8b8702de2c3419790271eaa053c4448541152e1cfc08e86eb1f4a08dc2bd416f95322e1c19c80d51422082c00f860918de1b3c1b2878b22821e3c3ba8725005602bc4e88a9702de305c1c18c4902e23164967928a82e30e4473988a9068505be1d48151042236bc62c414fa04e3d54444873f0dd63284285414b8416182463786cf06ca1e3c392878b0c620d3c1958125170e044c156816f02d62c341a290271eaa22242a0873f032e1bac0a7814b0762142a092c65d0656082c36783650f16188c1cc92a502d605cc0b88b0d18c20d1439491ff1eaa39e4633858112050356508802b015e082c16a81b701062c343048c6f065e03548e989390f16188c54c8bb10cba05ac1cc40d5942200ac05782d5010603545c382011762093408ed1d30f1645040158b870466347c13b8719049e3164191811f0b6e318206aca1105562b3c11180d50055020e0db8b0d05aa31b404193a505ba0b6436a8a97024a2844015839d18de03548ce842704fe0c9206acc6f23a61e2c8a087930e2a1cb419780af04160d3c4ba8979046609dc13e824f0d4a17341d9833917621dfc0b581a704a20e640ef862d01aa316408e9205013253c437688030ede0a2428785b917210ece63791d30f261cb48308bb1034e026a1cec0af0d3e0bb4105801f068e0e0400c8bb1065205aca4187930f161cb48a0824d046609dc13e824f0d4a09c41cc8093245612cc9034383a59e353a192c77f17610bc6178863707050bc616a8125283a0c94586422380422b3c11f8623003e088c178887c87070b5449c8a9705ba31b431181b715322c345d8816b06520b04157c20b0cba1eec1cc878a8403474c3c58201069e1dfc0b582af05590c9654c91a1176209fc3bf82c18c1231ba0dbcbe5068a007c16a81b70d5a24e20dbc345142200ac05781b71762082c00f82d50d5a2a5c1ed82dd18de31b416087bb0cba188c3c592a507321ca40b98c6123fe319c2c0809a836f0d140db42c1864e0cbc1958b0d176206de0db810913a2217c9d241b785aa24e454b87c505ba31b2061c9ed17ca15c404d838309e20ecc0618a67036e2b6c336839d0ed9030e1c182c1177e0ecc1a6809b17ca15c4192845309f6030c3d283b48707026c5f2857108262f8c1e3858d086a4fd41c14435849605840848adb050600aa1d9c09b17ca13c41608bbf00ce299c0db8adb073a2fa4932802a873b092c86d8bdf05822efc5f2839d09022f9c32d882110225214015439d89e206dc56d81ff0136027410a816311da04445f0816d087a00aa160c09b17ca15c41e3840717aa1724058839d02f22b6c04e81ff018a1c3c3d983f705820f2c5f08d3d11d90e760588be50b92026c5f4876d0d96176c878883917c2205456d8e890f721abc8e8438396ba00aa192c3a90826019c192863719410c961a68be5026a15c4388870f0e2a1e943eb88150bba1db40bc8adb064a12cc2668be102da0e742498e1f07661174233838317be2f9c20a94d4873b1a7435285e0864b05e456d85ad013619e413490e509c1030e388880f0186177404985ad0cf1084663388f5182d0826530877f14ad06fe202849708a1026e5008c2f004a0b545e488530f1e1b6417982f505ce026c5408c310cce2dea04dcbc9004a0b54500820b05ea30c497c878f0eea1e2c3c986d505ce2dec1798a81069e06fc4c8402580562f240128a01041630bc52487911022172c36c85e11402009461785cb1792082c524878b228215cc4094025804a2a045e48209064a1e4c3c587910fda1c548a088111792026c61686db140202bc61782110b96527476c84430df24acc2f08af3013214fc374409b813630042b38d47080e186a192ca010416470c6174209804a2a045e48955064e1ab45799001065e30cc30483811a8d00965e48207041230b436d802b004a45043c58363292e0d9461882d716f618243e040259792082409a809b180200941198d4f18460c9422984c513220e442c6801707910c965e48209185a484c5e4820905ba0b5c618839d16f500965e48209026a00945bd92d5098a0c9416e8c31073b182454c909f13350c9609a820925aa13147ba4025841230b416b91292426082461681350136) (ReplayFast.packedGroup 6 0x16341258609003e069c125808d11a20d34273850302ca1634078891b09de1d143908585003e086430486470c9a062c1a284af097a09c423c82a90e9e10340d988df06e6260c0dd85f912ba032c0c180fd0831060e5bc87a90b6a43ba0b8c58d082504be1a2827081e3092c04681728157007c2c281708123019c04884f102b202ac18a857102b226942e5858d114a4712055c09102ca0564125857100561b5c2e580af05a60a744058ed92282024c8b0824f04e20c9c5e68a66812305640558091064e092c5508a6d13620efc51f409184d20244078858d081903c62c281650c9a056400f8a81069a03c440c83fd0d2d03c60ac8699069a2a042c681650496023426e8341110e0ff420085f314ed02462c6864d011a3a2494b8213053e0a9c0da81c5081a007c2c692e10086092c3238247059a16140ac80f1044a04bc2018cf3012207e2078d2e10c8e193404685470b3651cc07881f90caa14541b9840481571614123858d02ca191c0ac824b011a151c03d808300ce060c30486030432315c0d28379252e084c2068373110e1a3413880930382402c1548d250156100c43b92af128629820d2c64d0c8e161403d82190b42315c304858d02ca05640468271292206dc3cb81e1034a483416141b78c121634125808d034f103426e83730682221a0d2c1590a0613ac540418382b226b20a2c0af0fce13040a2878a82e7045409580d882cf0364353814103b50566125808d02c2059c0b9810902b2007c125808d0b0a060c0d2888706824ad42348d150749060e0c181a582e6059c00f83730819060e0b981670b0a092c046801f1082193434b8405081905ce0b385470212056400f824b011a0a149f588b51082125432184110a662c9a0acc16702b205cc304940682e7059c0ac8173050a1994443417382b202340b3801f092a190c209415982ce05620b8cc5704310566046824b02c222d42c28165044a05620b3c3c302cd05be01a912110a9059e0b382a10b1a091c125919d02ca0ea409a83bd0f2a092c08a8f5706424d7c7d48e8282d70cf41174167849602340b0415da5ce1e720a8c07b092a489a0a7cdd91c3219cc6f3414ba87a1d1438080b51a823eca093c7951ea9049614e80c481db1bd476240e3934e240461c81a503d902361e3865101da0f1c496855f0a5e1944142852b0e3a1584497812501c6104c2828507159202340e540e38212038c4c74125878e24b4328898f15920f1c496865113aa157c29782850a561c74497854709c6104c91386df11961bbc4c987bf04e1047e16493a2823b4dac313411b8d221b8a08ac34d1bf103565338a59065228b2002c21508ea0012041c60901062ebc0338be3141e31ac06a87ba8107020c5f180670c1231ac08a80d581aa026a08ac13518f22a6460840d58f222044293802a8107019c0158a9517c61b644e88b0b141e0ce43048c6b212e474c8ef87910126060a033cbe5004e2c3403382d50106045406a8c590c1231bc35d860918de11a420a8621004e2c343f687890e5e31840a78027161a480c633411580ce020c50882f11271035603380831422035463386db022a1e4c3f6811b023a305a08dc455251903560338083069e28440138b0d03fe00845c3811f024a180c06a81df0f2604560338083004e2c348e982c081ab019c04182d5004e2c3400f816702d62ec44c1886501a9019e508806718b2049c63681150f261fb40a586370235052e633845702dd046e0938c6d022a1e3c3ba879300ce316408d834f1422009c58681ff0296516c60b8567170e047c92a81df04fe05ac0b68bb112ca31820a5c12718da1b5408a878f103a019c93e8c58824f046c0338c5905f2047460b80d50b1216140938c67042a12043d6837914a5049e22a9212823b0be40b9411b823631b417a811b18da1824013811b18da2a5c0338c59161a284463793a90f1e1c940a88173182d046e54b834f004e2c3408a878f0f261dd408d814b023a31ba033c34f004e2c340938a9700ce31b408a878f0f261dd40ae811b023905760338c6d022a1e3c3ba8793024e2a5c1a78c6f0296046e5088027161a07fc08d82e702b9052e54b8a11004e2c340ff811b068e052c0aecb87022604940ef4067824e0b04310867702ba319c03382f51095019e17a8a971422305c033867702ba319c23986e1004e2c349d4878d10121b3c310801f1b5e180c432874b18c20d0436285d110ae3122093c027161a049c17c84690c4210543048c6f02ba0aec6338c61029f212c0f241279422009c58681ff18da1b5408a87930fda049c10a814f18cd049e63681150f26049c63686d50fda319c5088027161a07fc0a7c4f70986026a08ac02709362c32013c14f17ca28440b88c1700ce009c63384630ce9009e5f28171182e2844033802718de1b3c0d382f5036e316422e811503ae0cec5d8832b05e247b20ebc171182e11745f28a11004e31bc3679237170d06de5f281a70dc2084c0b88c171422019c09a802718de1b3c00f84730c423a24301860b0b36103443684031586442c01589392025069e5f28171182e28447ff8c6c804f05c460b81790c12319c636846117ca484ca1982d5004e0c9c0a5417182e2053e54b8121029e319a0b9c58d01a905c6015814f18ce05e404d8be518de1b3c5088205015e0d140db84c106ca024c3c991ff0f72)) (q (ReplayFast.packedGroup 6 0x398c2d685cb1aea48744f489ab03aa0a343ab945113a627f43e2860913c20cac4ff42318a8a1b6436586d1178e18245e2422f80c609320b3c167145108962a78732809f0aac68f403180620c0c7b84031a9b2013c7b58dc70786084429f92ed1ca600c41db8f6519823d5411782251ed108be122804f1ed6371c79a86b5235e23fa112d2ed1ca608941c58f6707da026a112d2ed1ca63db41f7809a809f013c6a88e52809f0f048da84e91ee234040498f6d039e41cc0274211a0b2084411290271cc641bc7b7854311fe38542a794d911820ea41db906b0e12417a113c1cf009d089682c94d9044a151483742259c2a0edc82f804d0752084447f94131edd088e0a088fe834734040d14211a35e4162104ca75067e2172103d2cf0b9d08061d881410af9079604e805e8117022c0fc41dd803248ac36f873883af0d541be411d8542183408e41cb847a071600f8b6481331b3c10583630f261ee438a85c928da210c41a936d22fa02642d88828838302bc118841f0ece0ac440941bb8452222401c8e96836f27744fa82d7136906d61ef91a28367398c12641ad85f206b42a78cce835b181ca358160834f37a422641a387520dfc1ae4183953e31ec64041738b6a106a0b8cf8b0892442c225862903d222ca0aeca7716e62efa087c063190d0396133909881bf043c07280df0911056608483da82a314fc87d81cc829f011c95740db81b621aa0a5c53f150e4ebc3aa93bb19321cf43a2873f05b61b9c38086eb09ca0c32093d20f0d8904761678977046a48ac97b40c3828211ac0d687d48123183c348868b063501ee801854500c6348c6fc9033081a1c6c1fa83fb263640aa031c24b02b20244123806325aa1c7c031842f00f6030c1e18165075202441248247049604541908fa7205600d430e822c80c704740a88159012239f4033806314150476061815102b202444c284071cfa15c408e8067135a430c545411d80f6030c1e18165075202441248247006a05bc0a58fbc80c7054406183c30752024412482470ae2018c0a181492186053c1508db480c701ec06183c302ca0ea40488249048e092c2b8811506424d0c031822d0e7a3e9c72c902a8157337404d407b80f6054406183c3049602aa071c6d90f0502ae6e481491ead01ee061858702e205441e18165015601ec0ac8091048e092c04680e3023a0a849fb83710a2205744c292d501aa049a0aec7d90dbe101c1f08e4f02533374540411d81c605640488547048e092c2b88173023a288c0f68901134e09ec54040e3825205c40a880c307860594055807b012209242a3824702b2092c046860f25ee04740ae898501c6101c109850115024e3c2f887f682e3030c1e180ab02e605c47b1417381860f0c1258f5682e3092c04688d102b2092c05580910a8e1ccc1ed82470e3e267406a415181860f0c0468f790122091c124808d01860ea40b283c30496036470f8fbf006a054439e87450e921c04037813f1e1a41d411d8fb682a300d4a1e90928187023412580c301b202440ac90110122151c0558285011a092c06180d902a205942c785510492091c3ca82ab133a05c48d890ed002648a20b8c59727321e9ca1e873d0e92387c9308fb682a3023412580c301b202440b285470b1e15849f58285015601ec0ac8249048e15c4a3588b5054219dc1ed84951ea24fdc4be890127321e9c2a184ef0e8220144d381ed16ba22c43ec86df02a21b74914825f114216f42998d4c8187030c04881650a8e163c2b092f1015609240ac808d116a293c3ec93ce82cf082453f40c38122056493940ab8122059c048824b048e030c96a8159011a05c406c8901015622c41e181650ae22274134832728663aac7538699225a16d448e417182b2024405589910156056404893f5015602440ac939f0156056418a824b0122091c06192d50786059419385710db2470c766878f0f22207440885dd0bc216d435481ed04d218f4801869916a9030e055815901222614055840f02e202442a3829f01860f0c0b280ab064e056412482470496007c18a8173286622c415382cd05963d4435e81f1080a11ec4288269008505ce0558159011a05cc5f98a6d054e246c2da834717ed05ce048829f048e092c2b8817317f247142e58b3682e718ec30886130c2a0b345b34171818602ac193809102b215c45418315187a17bca1986a90c762f42061c0ab064e02440ac824b011a15c406c93f5153a0d7c3c888110e561192055c2a701860244124808d0a8e007c055817902b902ae134826b003e092c2a38091048e030c96a832704920564046857102e20f0c20388f902e62a040c18361103224044d3853518720f2c1a383390e1a02aa0c1c69902b905ce0ac80910496023447b84ff02e505c60488167919e22d2071c547080e161c11340c38122151c123824b068e04741a38339068a02440ac85710186038c44e40c3868e030c2038159049602342b88167022903c60ef87650885030e04888b48157068c361409180ce03c405582a7003e05941388091038206da048c0f1054e02ac15085470b0a12142c68609012202342b8817100562b349e48ecd018505c694b841281e3161400f82190c1202ac048824702b2092c046817101e24a5c3cb81e11306060c0d2cacd08f1060e2c6809102ca09a4046824b25c2133c01240f1811a) (q (ReplayFast.packedGroup 6 0x6c41de83bb234a03741d340419bf201041818e06808337146fc804125da3662020cdf921d646dc3a2870b0192376c6fc80410d4e045470183ef006d045608a8e05019204e48db873f0dd6150c6fc854f29b21a6446083b7199e03646fd83cf0c62189414240c99bf2098403c82631b32072c00a80410d4e066428f8dfd264a123c1598e03199603246ff42b389660fbc35841cba1d637e201bc19b006e4b320b1c39b06b9048637e8372823b0f4c70d40e98ba216aa012c2f3004903961f2835c81730acc0724025817213ec01280b90726054c2408215054e1e54074811d05424bdc8ce8271039632b2074c0b9090200943ca83411abd009605c839328d6009205cc10b28d6436c10a81211082058c3fa835910f60ed46c0864323de103435786b30f2a02e4256816b206102e646680e901710ed610a810b10f6048486d83c30dc20ed430484dd081a0bb405c43c380c60d643fa8215049a1c5c45943b99032026a1dac7ad0ac615a432b43b3930608621d7c5850c3e195a1d2c47523dd04462c6811087370f9449b895109f62bcc0cd8772804b01ec012431b8db20c6a1cbc01321d5045e5378a6d135228e444b889b14aa1b5c08b84f6835b0ce40d6434b9cc609c2096c2e7025909ee13d84b68683398c1a0401f8696007a1c9c10908890c361d7830c871f13c424e420d89e208321c6c03512e10e0e2ce86f2829b08140a6437f8d12264a196c32d11010dd60c58acc86a312ac4c242ef85de1f121a7c13f257d0c7e6bc8218856b16d453742b38e6226ca078c35505660ad4078420f9ef642549dd907681230dd410780910b150c7626481f885b3085416c8162852f22bc1ed428193de275c16b89b0833f067c8ad41dda86627b20e3c0311ec506b614b8983059504460d683c882072a1c90a815080ab441402a83c8800b009c304800501120bcc244409184162702044c0270c120014179848b0c0a09a4731824b0c1a09141dd86df09f629441c14027804e1b7c1348e630fb21824002808905ce071a044c2691cc6009c3ec81790222101c976824b000a183430286091a2a0bcc527808906ba43dc081829b012610140f59183072d022620383fb0122022404d411185e6009c002860504d2398c3ec842525da0a6c30482d5228e098c1408ab8820745cc080840c804f0bcc00292ed0c0a18341258413081e19041e482cf07260b3404d8e630c12261430280890d220b9c3174005800a05e42078005048a183412585d3004e13440be838c804f00140bc84130c0a1834002824504960b3c05d82f302f20c5417382a525da0a6c935860904d2398c16a83910736040c2298111122233bc9158383080a114436383cb082a009c0ee831d09e61fa43f2881d0fae134c6a18ba123b22fc218ec35117e62fbc5ce8b6b17ea29b459986610c2a199c2e5838e83bb398c16a881f03ba2d4c18e8c7e804f0c5473182d51296484c01381dd16a60c7650e831b8b9605120eec2d52426398c97f92fd0d52275c0a28b2482231a4c2208439095e0c72002c1dd0d1612cc3028d0f04d2398c18d87d908560014131831f0c1a0d3c165837f08e2101c8a385ab0d7a171c226811104d20ecc03388f9013600ac1d28be10f6a2e6a076c4e701d90ece47c806700560e945ea437f8c0a183412592ed04c60c6c68782691cc61f6421581dd0d160d3c165831f0c12024c20685d10b5612cc27d837f06ba0e5e5d28bbf15d6265c60c434f8dbe14a42b284fb069d077630282691cc60c6c1258a5103ba09142e9839708190c6e1348e6304c618341b183b324560c6a1d9c68b0d22135c17885ab07b2103a1b1c101081d0c6e731826914a2098c122831f04964bb4302860d01260b54209840f072e0c6c1c882cb06c615d42d586c708a60f6432f802b198a415c05787071dc50c7e14d82690cd2098c18f43a59cc60b5436c8a49028a1e4c4df8a03135a0f544f1424984ce430200fc01f0491077600f81dc863b007c18e439d803e35c21b8c01f06e104b600f812c8733007c34642f7803e0bda1c6c01f08410e1e00f90de8707007c2b74381803e1ab21bec01f0f39040600f810086e7007c5124363803e0e321b0c01f14310d7e00f8cd6869f007c35b4343803e241a1a0c01f09710cfe00f8490867b007c439433b803e22b2192c01f135d0c6e00f8afa8623007c35f42f9803e339a178c01f09d9086600f821885db007c1b942e9803e22a200cc01f00310b7600f888a85b7007c44242d9803e21d2169c01f10dd0b3e00f886c859b007c42d42cb803e14ea160c80711410aee0a08d9285630c9c9c1830e855f1744342428d98961b4c54542898e6e31c2142c0d9130a293c203828194161bec73e80671936311c545427d927a0fbc5cf427b896a252203cce0900f20c0c70b407984f6366c03c8e1307de38248d786b080f33824a6c8e0921d6004c1db8e0b04fa101c1d4827b1b36371c01c85ad1a4e384403182110a7e46dc9dd873d0e8a1d0431886390f321c2c4028df70502383403c859307da52c429e911f0b790a061f183e10d924bda13ecdc71c12349c708827b1b36018c1088413081e0ea41db83f51c16155c8db80a30e7a3834373838b070e10c4707427ba5da382212fd02319bd094631c83ce84931ab4016423b9ff63fc41d78de6846f1b548ef423180c636ba0eac2310a8a) (ReplayFast.packedGroup 6 0x22c000829b196207ac1518ed30c0a01642068101080a0d5c39340d581f250f43a187870e7a1da4061806909f6022c00084cd01de026c17d829b004e0a8c02c8e630cee0ea406a84a31a720cd40cc81a101b63a4206ac059053632c40f480ef07ca4594225824b04ce0a8c3048e6305aa19dc505943d0e7e1bac06a815081f3030c03484fb0116000426680ef01360a6c65881e90546009c12580590c12398c16a8cdd0a2602f41f290c522ca112c0358a0b039614fc1228b51040203560908e7c818701a427d808b00021334077809b05f60a6c013824b00b2398c259852d0f020924a6c84070a1a1504116873d0ed239bc06189f301b642e2061c00f07da036c85740159b2236dc1f68dbc8003022c14d806909f6009c12582a300b2398c266850302f213c4138824f048a026c07c90eb29b20f9400980150752101ca0487d103120fe434981f90c220b14000851300d62ddc0e5884f01860fb44a78e56800353641d483e50136019c14d802704960a8c73182d50002070c1248a792552302c2a081190e7a065c368863f0e9239a428e881b263a48449ac4001a9b20ea41f2809b0536092c731800104ce3f2c856901d0f9e42ea000d4d90752005400890c707ca026c14d82a31cc60b542a0822d0e7a1d143de87210e021f4c00083d501aa10bc3b540018a8203ec2178133026a4d8c000806f289903ee235814100f2358ca2692b92656368a07cce630eb61dc466e8d39045a1d1439081a101a22dd407d406b9f32375c0358e6081ab08a439e86e701aa0fb40078db702963c5206acd912582391a05ec2671f3d02c60188079042205bc14b408b80d213ec28186df0d321834058834d06f20aa4203808a816302f409e806901f2182427d82850f2a182407c806909f60a1405880bd274605e4034809b080e1a6402c86090d2a13ec26684b3051e019c146866f0246050c73e8a4101aa0274a3641238cde019c0319055049203548c386351f8a2e6c2d98be081f302f4058806909f6133436f8179013603e4a7183e081f30ea434580590d2a036486880411a2a343c0a087d11eae442c190935f09623e9a05ec6050c1a01a4345869900b2182434a84fb0a061b7c20688cb02021a4c223815f013602f43168629074e1e5413190d0817b0a14154873b0f2902c6302860d00d20164304869509f6140c058840d29b20404349844702be02f45278f0c817b1a9c3168629113a0e9c1318d3881631b7c03484fb00c61a64281840701620aa4045d0eb00260044976860d0d161a54126888f0b8610b405e82c70592175404540b18c121a9c034869911fe048c203817909f6018c302868b00b21a542668d371a72345468780f90fa23b1444487430f0e0584058910b00d213ec36f8353220902c647c82a91a1e240414c89a70a6a0bec0588a37024a07b2091c179200204f40e4889c82430c6c015408982da10f2034c347003201a436f869b244e02241bf82710026023c0914069868e006491386df0d3605e403483a502424fdc888837e82431b7c1a38019244e1a6c3ec8121085a4c949078013024743ac1dc41218dbe01a41a380190d3605e468786650c1a0aa4149866280d30d1c36f80190d3619940bc806903820484687860d055220f4331412180d200648c986df068e1a6c332922714a209c42068215195a483c0918c7d0f7d01a61a38019244e1b7c34d817900d24fdc888899280d30d1c00c92270dbe1a6c0bc80690552198c0118d0f06fd01a61a380190dbe1a6c33280690c12122c4e2837080d314240f1860d06790066344834700d20fac00c86090dbe048444781b287d71704295837087cb0edca6c43e18c121e521eec3bf00550f6e7bd83ef1ca90f561258ecf1e623c746de85410ffd07068c9802481e3172c057835501e207021ccc91d12322e521cbcd41275e08149dd931b258249e4058861321d251f40624383848608ba13ec2ed0ba905561cc82588243151c465411f9efe3ff4985908c80b3048402c84cd264a1a64044834a80b30164209838328720e0c08f840f07fe0f54349860902aa0f6c244844104f90e0e090839707060f6e34c869526e2001413843978242047c34c829b23050e0e20783fb0826018c34c869507924bb41cb83db2451048602c822e823f047c34c81e103d216a434a8270823f4da40f4840f07fe243c1ed40598d221a2c447837100b212840bc840f07ba047c12293a2823f0dec0dc812080b31a44345888f06e20f6c02c83dd07aa231c34c86950d26183476a82711a2a4444002811f0485016627d8503099a0f54349860d048e1a44345888f06e210341f083830026016487583c887b7417420743d587fa45b4266840e879f012c4ad43c78436155c29f8a8710e234b439e43c39e8e3ddc6f681c6877b4ef403089370ee652ac494823b076b067400143a7859a16ac165439b8426495a15ac2b514e50c765408aa50b6a2a8201dc03b198d09f60aa831c837b06f413e904a80d73e240358f9287271a4c26f4341a71e026a159cced070d05f62598b8304f605f46bb42979f5a1d5479a4235a7ea21240c1863308c9072e6c983ed1b99070e7248bb31e5906f6259827d127a0fac820415985aa056414b41b18386249c0de864a827349e43fd88010dce1d1c9609127045a36fa08ac2a1046a44e206ec0910f560c52064c3fb11c6))))) (q (q (q (ReplayFast.packedGroup 6 0xeec20781bf0b8e09e43b287ed09ea2df437b901e824f00a40cb8b63053e182c0148649095e08bc03181190266098c05288f3024e084c23e8135052a22f45c28c5a826b04f46808cec824f0a7c1178029095e192430581191a3e18c40938197070204cc052834308a603b40158315090e0ea420782ed0a6e0c640908551048232ec1c3829516fa2da40334133853e12bc324860b023209c466a80eb04fa2c1c29b90230b05046616382d3067a02945c940e981d606b468c4029854200a202bc8c9172500a614f806301d208bc68f802906ba0f2402b80010232263c3ca824300821a9c02281c10d81046600085f50c16258c370801100360074120849f024207840c3813280af058402b86090f2a180202bc1611836076c6e581e2805308bc02b802900020854240898f1a2100a614f806301d208bc68f8057232204d4014860902a2046414f822f0c12183409087170cee0c2c3a1878702d20bec8bd833504c637720b4c30b0e8a1c041178d1f01aa4b7487f865e8243090c0d6801d0279046618587450e0203b403c8d41209d00a603183a10eb603a41178d1f00ae04d40158029131e090c02281511d0605a2014c29f17724644229822f0c621924241860b024e092401481ad09b208e42a887730231015e14f80e9045e347c2fa802b024200040b5898f1342090c68a82710992015a0d3c07911fe01844ec86c082d7000414f806306161d0c3c3822f0c6211f40b58eb1024d05ae32786490002018449b84fb0ee60674566823305f600a419a8a0d161a19fc3db4121853e018c18587430f0e1d14380873d0dce03a41178d1f0bea0e8410b816b0cee1824244842f03a2048491581a705f60cd406a819d09c23c249608f10834f4b7469281f1034d0486632812100ae090a0e8c07904224b04101902082d7085c1d0806301d208bc68f802b02d6263c061824311661714008801b01520c4a0b5c29f1772114c11780ed0c6219244238127049200a426c8239041d00a614a802904fa0742093c079042253a482740e9845e08fc031816b024e0004836860d06e20b340f481ed04c603a20f4c00103d2104a093c29f02c223e4147802b04fe07e46438d5f25ee080411b80930392084423c812720aa18e480f42378136128c5ba82c28403058447c802b199209c4049913703921904a05847902cd05ae117823f02d62e241d0820106e208dc0f6c04303da10b211bc22f047e0dc430682cd17120e84131823701d303a4207423780c608bc8c88b8906161d14380823f00b208dc214839d0cbe10cc06acf0f01aa40c211bcb89082508060b58b89051e07e614f8b8309be07e20b5c22f058e05ac131804303a6132446c416b82d60a7c11782c70bea08dc0e98201000241b42168285842e2322100c9a1040209c211bc16b00560a7c11782c9047e0a3c03185f5008609b411b800128a618341b8828514a20e9c207848907220f646aa428580020d8c1c94237812623e418587430ef60aac0e4807911fe407c09f89ad05c608dc16f41c9905a2c840e489b6849320b44db83e7171d05ae117823f02d609f418f416b853e08bc11f82c9051e05aa100c4c9119105ae0b5840f08fa10320b5c2190c9e16842cc860b0c120bb407482f905ba05ac0fccacd20ad07b612e81d283d73f3c81a95011cf507a6320840e83c7019c53083dd1359076e0e080411c3e050c6da41d385920b4a0e4c0af018a1b4414e41c1a2a251120dcce451e26540476d41b3a12618e484c41af98ba16d49dc4069964226dc41690490585008610a86e109020084305865310c601a43d0813d0816224208cc1191d6208420cbc34908dd062697b92e706bd05c65a783c88263170c126412b8482316a093ca7114662aac3bf8a5c82370c4422741178b6a306a084c1490255037e1b08160810f3d4c9fb82a5049a12cc12784530212090c68f87e30ad6037c17d84d7010e064408b4109854a0f140988114810f04d41e282a5049a3d4c9fb808709fa046a043c08704864ffc3f1856b03a1021e9ea862d024d00b627d82a51a0209343ee85f7035e06e437e837304ba021c46c8171021200b4244813102f3263c1214171835e06e437e8477064a2714441416f928212fc7748bf4824f5024093416d927e0c6c0928be2804b009420941698f2a01020afd3f7007a342412141518296211a0a6c1990e0a0f4a0a5c063042a1d44000898f05e609340ad8242827b34fc154413389ba1422066c0bf055a04dc0668734824b0c14a4e4123a73e4fd49348168822f0c540bb9213022d04861d082710fba343c26b8029055103f6371899481f711f464340f98002263a077c0010825036e291909281ab41dc71088e12129034e00094528187014c121408ba2161a0493f406980c645aa02ac0af0299000600082a5000201a427d85030dbe1a2c8d7808b004a1fd41a9913d00c60152045c069099a000495a91af00b2182400c84fb0a06074c045822f02e2293c296809a8117000403484fb099a4ad48d78407045e293403183c8800301a404584fb004e431c07c80c300021334077809b053632c417d824b0546016473182d50cee035407d8407024215040698f2726163bb2069c22d0e8a1c8439e876901a63abc83381990f09034e06980db0a4203f2090d3b51e6205048b281da81ab01a404584fb004e431c06a80fb80d2) (ReplayFast.packedGroup 6 0x3404d8267001f153c875805929b2004c97b83e307fa101c07e400d9a6600d41a682a3007e08a43a287210e7a1b9c3a98211048a0074036800d001e0fbc13381f7259642f47e48fe30b7e01341d6855d1a190036152834d054600fc108803504521d042a187450e4234cc03680770e16073c04b80b70282003205bc34d0e9a3cba04bc543042242f47f08f2b1a3a06ac33f878512d642d2036ceb31d6e0a943418e4a807f0a94699809b150e1cfc37587430f0e1d14380873d0e92150401a82a3048a398c036813529b20ea41f285ff070a209c060809d016e033c98c931d0a4a4d5c36892b30eae203c1d18667066e00fa036c01d054634cc04d8a870e7e1bac3a287010e421cf437387530a8200d4122813d001e0fb407b94d907ca0ea40368a3d007e4b2c04b81518282095a04bcf1519be3b72036c6e71f7e01b404b8221061a426c1c590a081ef026c09e83ed07de00740078d33150e1cfc37587450e021c8439e86e70a8200d4151824502a20ec451e80f7028221547358ca881ef3c8407b8f1882a342cc0a2ccdf069504f66998a870e7e1bac3a287010e7a1b9c2a08035048a0b54a6c83e50752510409e8a3d12b6391a09eca870e7e1bac3a287010e7a1b9c2a08035072e3a7209aceb51cda0f3c726411b838603dc78b40cf9dae3f0406883690eaa0e349d740b78e7e1bac39e87491cc60b5400e8eed1f46401c98c931d06d21d542f293af262e081405b80cf071903e61b483c681d3003c71f40b3876e251200ec29b0039008e0118a82816328dc2e583a3028a0cca050c4bf06c9015e05780b3014100fe1a680b10053088c03c4023830621241d18a9c803b00a418182a1004603e406c802900820d34126829f02c204242a7801d007e015c864827080af00ac4d680af046609fc12780eb04ee04843b091410a5209043ba878b00ae0c5c25886c70fce29c415f8a44807f00a497680290a9e09c401f8732803b00a414f854f0046010407c80d9021205841a6824d046604d400e90c9052a055413880e9049e09041d789630d8e037408d413580520d3407c916b0f420a7c2a78023008203640848161049a08cc163810f11460cf406e86c70236093c13891b30a91046e01589ad015e09dc8a0878b06ca299a07cc2a1053e00a46a88271049e008c020803504521d0c3c3873d0dce0d34126802b0a9e00bc3998677007e347c07581210a521c5c499805705f60cd41088e792042156c98d851f28b9015e95e813c807f19dc014854f008200d411487450e160d34126828f05920b1c19e8cc90b22168c3498933037a178c742853d208100be138827d0269008e14f8023005e0a84014834d049a05842a7803f00ae4324014854f069a09341388313062e048444780f90dc6056410140578052153c00e403f8052153c01f80010e6500fe014834d049a0b1c2a7833d059208f414782910bea058402b803f070e0a140e940578a9e05841388cc90b46169c36286e302b21a4c1bc840f187e0d44254809b0cbe1862017cd330051008e014834d049a08cc015829f0c6218240a8916b0c160a840b0802310be0a5412c8d1f219209c486380e904b608a42a88241075e1d144b186c70e0200bc477811b29b20ea465d801700ae06bc9dc8d75123626b202bd0a71e5634bc71a402f869a182c1268d1f2192431c114873d0dce182431894d9075232ec2078b8309be42f48558e3907ea0daa011c029069a0544150860b0f42093414f801d052208f4087802f070e33541388cc906f20edc0b8401d827a008c00e90c90fc609c2017c15100520d3415081610c160a7c3048631049a0aac11e82c9058e043c19e821700ae20ac01782290e861dec0d282e282a30a7c014834d049a3544138827d054204d61388537063e0c5c2d3823f2452008c09e41338b960b8436c87a30f164504221881304f207644e1898904a504ae069830e824f3edc718909081973c4476893191b6900a614d8028813f05b40334029854200a2039c9a711620f9c48040559502280402a836680530a7c031830b0e8a1c041178029095e027c0658127052208f4039838702ea0e82093c0ed1a3e0d743ca8041038235048154073853e00a41c084af045e062c148828f047a074c1c3817500e609c4664812706a2103a093c52d12063a4a065c09f053e08bc0318029032e182c3d080cb07421514136840d0462473466a92db0809032e014829f045e12bc093860b0702065c0c5875b0232347c1e4813d019600744b14127852a05ec0aa812b0765032e14f92dd027a0df4065820903b6441c78641198592046204fc5f50052065c09389a1024e00a4257829f045e065c099809f014a04d410980c3052a05ec37e8c5a8187084c2fa813d1a4a33b438b80c2826b00a40cb8127053e04cc04f80a504c612bc11785f5026a127c62d926d02f6260c3ac80530d72160a09ac01d02f1027e14f822f1a3e018c3ad845300520e0418587430f0e1cf43738233031600ac13881cf19aa23bc12780eb162a12cc38b92f7160e07ec121848d091205bc022801b075210bc0d3922905f60cc409a8277243202bc0598389013e209c6cf41358eca45043f6878b09ea22c467e413388a60a7c0148381095e08bc119819700560a4414782c7047a0b240e982db070e12f45838271039e33540fd8bb9091a12240b7824f0966)) (q (ReplayFast.packedGroup 6 0xaac16f84bf23be520c0c680cd0f1500de01585430006007411782290e8220143a2870b04660aa41938e7b1fce07ac7e78057006e0c2488b82c108861d7c8b440159a66004c001808d006a1a9c788879b19c2007476f8543000608bc1148741100a1d143858233055209a4130802b0372391476d830900ae445c22185d90bae1aaa009cd33011a004c00a86310752150c0018035003a08bc1148741100a0aa4193826904c200ac4a2895105a252ac4c4813f222e0efc0324015806a34cc009808d0752150c001801d045e08a43a088050e861dec3a2870b0e7a1d4c11982a9064e09a41a28261068e00ac4a282d112a208eca55805713124b249668037222e0c2418382c10eba07fc09986cb01e1004e1d48003003a02341178945126d003e1f381dc801b398c0a288188007398c00680031c4a00d400e8ffd049609143ad90991f7a08b4025873d0e8a1cfc3a986e70e921da438086eb26324c7415c82b70026003c049826904c6416c7ee935305fa09d4139908507e6047c15287af1e261ecc4ad83f721264c6c33e907a801f42643ad8e25006a35bc00e8ffd1d32003c653852526b2172c36885df018202fc1eb88150bd6035c0ef40139cc600340018e25048a3ef412580350eb608b439e82f3002609a41318fdd054a398c00e8ffd20b6389484c8749263a09cc13a82fd26320ae43b4804b006a35bc78980d10516145c28c85eb043e0014540889500fd004e152800d1cc6000c712824b0eb609147de804b1d3200747fe8f1301a230ec84282a30289000e1528002801f0ea4209840d01ca0fec08380b88007003400980031c4203b4a1e800f054601e4125801d1bce1cf43a982451bb2026c00a8e1b00fa098c6ef40159c46156400e8de70a86086c00a8531194e38742d7836c800700340098db5054601e400e8de70b3e067470d8003007100561d481a28027092c00a800d0a8600740098141007e3fec06892be807f0bcc00a8013028226b400680ed287a1d14380854312b6011c024804b00be0bcc0fe8015001e024c00682451a2e0a8c7d5818f0755004e0068013001e03b4a1e873d0ea600fc131801d1ff608447ed935304aa420c84585310bf6001484a8375000500fe00e8013002a003c00680ed287a1cf43a9803f20aa3fdc1318fd726a6095483f90870a620ed4847403f803a003c002800d048a0bcc17a803f09f60c04207848909aa079c05282e90176060462d403f8056003c131800d01da50f439e873f0dd6004c12282f5003a026c00284a5002a024c3a187870e8a1c0437385431cc60b5401f804d072e01447dc8ff91fb24d7c9ab935905fa04ec05840518a8619fc0ce83370206306c18d83bb26b23eca026c01d07520ef420684130c560fec200850708763a941f4819d1faa000c7f9403f801a024c73182d509d600fc1cb904f010a153201fc3a925e6018200ac00d003a004c1258f11002a3c341d88e6311fe3b7c007809301da50f439f86eb0e861e1c39e87490a860b5412280cb1da20adc98e935f26b24d5c0a3843f05fe02c404d4015801a004c47f801d0a860b541258f110ffe3c246708edf001e03b4a1e87430f0e1cf43b487490ea60bcc12280cb1da20adc15c931d0776098c6808edb1e1e000c2ca82fd0bd209d4139867f03fa064c0e68a370bd6107a009c269001f0034151800f00f2150c00e8db51bce004c6ce400f802a0a8c125800d01da0bcc0078141135a0914a1e87450e021c8400e803f009a08440a88ffa809b05042a183b112b602d402f81991f5500fe74b83cf1cc9003e151824b001a03b4a1e873d0f321d2416a8245001d005600a800d1b3a36d400e8de7054601e40cc851f1c36361c01cccdf1bbd005600e82a304960034076943d0e7a1e643a486e705aa09140078015007241548488ff7024e06646c3851f1fae41fca2e8cdb26360fec83a403985aa0034076943d0e7a1d243cc82a3003a092c122800f007208447fd81991b0e147c7ed8cdf210500e616a800d01da50f439e87490f320a8c00e824b048a003c37382f305ea00e427d92d9014612241dd842f2582413c7f890711b0e337c7e940398546003401c801d20ae3fe46c48d870a3e3f6466f908080730a8c259819b044d005616a800d01da50f439e87490f321d14151824b048a003c39f86eb0e861e1c38086e70a860bcc17a8e871d263a5c1a5801525b23a546ee867f0b3e0cd44b58e8e802b003474982d507520eec1cb8e8c801f150c00e88ff1dbe39147888d87001e1ffc76d80ff1e120f4c78583fb19b5003e98e8ed0801b4bb4152800d069a003c7318e3b054601e46d4801d1be6361c6f18dbb0a3e337c717400f854a00740068e63001e37d46d582a30a8201e46de801381a24caa007c2a50026398c151800d00f20bd400e80390136358c007801503322b7201cc01d0546004c01c800d11121d0c3c3854100f20bd48cc851f007e0d2c17d8cc91b6e2b746f5401385460034444873d0dce1d1412282f51b2a004c152801d1b2e086c8638d9101a253641f28d9f001e026c1d4836900a236846be9350802722243a088050a8201e46d3867f220236841528012807f007419a86770cfe3fb46f8401380f236448cc878512d60d2a006c2a3069a398c00e8035007e084411487450e42003480e8eb91a6643040a882a51e6100361a6803f05ea) (ReplayFast.packedGroup 6 0xbd447c82d5002600640148dd71baa37046df85950a7e156414d8dc305fa4c046e78fed1b9100a6001801900020bd400e8f3b1f2e3e647a185592892165414d8f4f05fa4c047c88fed1ef100760018d8d02823b3c75d8ebd0b2a14fc2ac829b1d7e0bf49808ec91fda3b1200cc00300523daa009c9ad150202bc06290e30f22028453983a314dd001e00185f7049e000420385bf000e396c6c98e531cc2004479f89ad150249a415a40078006001c00a80290022375c6d681cb002500560018f991ed63b2c5bb801383322bca008c0030282144c04d400b935a28cc5538aab14e202645474009935a2a0404e8a27146a16045174007935a2a0404e8a271462326c5154003801209b400a8019000608bc00580110ada016c03180090126001c00e826904c6090c01583df055201e409688e3220a45cc417801301ba01340e44019800608bc00e89450023018c00a80110017000c1178009003a002c01d82a8802b4bb400440118006001c020875b04561cfc7118e1f1c321bac128400b84d20026031800b0a8a000c126801d128a002c181854b00120052005c003049a001c00e800b002206ec39e8799036a0fd41fd8e25023a3672008c003049a0074059800b80160044988835d0006001c0208e1f1c321c8c7114011a35e000c00e854f0552431c005824d068a0d1c14394d9013600d400c90eb09be140400884070b4a258c30740358006001c0208e3b1c561c8c71b4019800600740b082a9000e010401f88f707de36e40a18e328017002c6998003000e010400e8191013619e44d984fb06f6103c1ff81b1094d002e699801d00060aa40dd87450e02001c1a2800b09f619e45798d9d1b6a066c06a400b9a66007400182a9068a00641a381bb0e7e1bac3a2870b26221d6c00384df0cf222546ce8e191c46002c93c40198752058c209400b8006001c1a28261005602446ef805713120a740634007800e0594003826d00060934003801d0a8a2514003800b0a8a47542a5801586ba019c1d0801925b6000c132824d04660e8400e826b055200540ea802a802b042c16c400b800e00261d0801916c5001e031803d001200d400382290e8a1f4c01c800b008e00540229093036648d40a4842f08d900f60018009001640d200ac063001600e400480350eb6005411687450e0200f483d8cc1212501163ad822d0e7a1da4001824d003a3ff4846804f11b900f6860841d2159005601a800304521cfc37587450e021cf4373800b209a15048269039147a0362005c009000e000c00e800b045e00e40228093007a20bc00a8049015244cc68a826300c64c3c0158037079215b41ef81b508023d1406e804d00a2072426f937480a3018c17b815e809b181430683a6806f03bc01b40498012002c01c8015008a000c1178007048e000c00e822f105e00f401a943d0e7a1da41318049079246941ef8d1f03ea48d415590011bc90126001801d045e00d4a1e87450e02251402680492065013601e8035287a1cfc37587450e021cf4373854322661f0c2f18677176a415451e904e802b000c11782470029011601c8003003a002c1178009006a50f43a1877b0a8609c403180150136337c29690d104ce18e40a48c6319760b8c022855112150126848841d20f100e6001822f000e00e401dc03d105e1de201cc007003a000c005808d045e0024138809b19be2064083802d19120c0455984d7081e1814306810118ca12642fe82ca806f045c03340158752000c00e824d128a0d72005c2a7000d00268d78007806a000c00e82a9064e08bc11487450e421c040038161001600544d680390076011c0378009006e012407a809d048e1022024c003001608bc01d82471e61011e03180da807700d4001801d0452001c0058015007215c406d854102c226b439f86eb0e861dec154832721263c4c81a803b0c7252cc2a9948705c900e600180070016005401a801d04521d14390834d0072407440b8f308073000c0038161001600544d68035003a08bc11487450e020aa42a08755006e09a405990a91d463c740f2895a806f000c003800b006e005608489248017007400182a9000e05840058015007200fe4d6832700060d1419c8347056a23e401583bf14622aa452d809d098e1b3c19640398006001c0058015006f05845404015821204fc06c40138a920862005c0070016004c001822f048e3c42009c0030d4e058401a82290e8a1c041a6854f1e56042420e8f1b010207dc540400b8006007415482690026001c04d80030d4e150c0b08035003a08a439f86eb05523c342658109076252cc9d189ad001616d41a2801480274bb4001801d000e0a1c04d86a70a86058401a82290e7e1bac154800b00260424a5989ad0b6a0d141a38015813a28d2009c3ef003a03a40e1811b1e520e2c07c85ed1e49002e00186a702c200d400e82290e7e1bac15483271c9223dc31c94b318c626b40a78064800f001c001801d011a00d411782290e8a1c046998f13213240d447082eb20f5001e0038d330a86000c00e82a904d20d141a381a100160344180834f00f5002e18084ca800f02346998013002a150c0018035003a08bc114873f0dd61d0440287430ef60aa4193821b04d209841a3802b006e04fc6988071000e002c022805f007218c403283bf222e142c7ed403983fe04fc1aa898f0486))) (q (q (ReplayFast.packedGroup 6 0x1a843388a6f14b60ca48ef40298006001401483c11ead00a60018005000e00a47ab8037803e46bc1124029800600140038009006e098c728824f1eaa00ac01491af1ead00a600188d10d4e0664014403780063d5c97685f68013001401c824d000e00dc01d815302ae0f0400488c906c208f43ca400982ae054c126838108fe17dc46c836100a6090400486050c1a0dc476a85a30b05002623f8008807700ac0028039000e0e0423f8453006e008c3ca885f00ce43341f38ee28073000c0028037007209343ca8359234a1fd40b087ab01be00ec29985e7246a0dbc489865f271e2e9c847403b8006071400385f71992097466e883d0c1a137c800817d20ad00e600291af02c100de00180051eae46bc0028538800f0d1c003403588b20efc9dc4007800e00d423e8453000a0c9c015800f8106003c0334035800e001414f82a7049a09a413080350792010c68f88db11c60cfa01ac0050c1600cc1348345053e0a9c001800511a20934059801389be000c3188b831f3a3e6c29f80128067212c07d861f0261001e003834504d20f04013c301003b026c005c00307b63dfa004c0030065001e00182a7000a23440b0829f049a09a400383c907be238c094400784d20d14153800502c20a7c193800b003a1e54001910f11a200240018006803b000c46880091ca1002e7f6802b04d20d14153829f064e000c002824d02c213c400e88d1046602cc203800b0136009c10383cb0a2602f4035863916ed009e4d680af151a1a3c548401d8006010406c86a71eb602540598f5880330644070401389be000c6e98e5d1f364d6c7c24011930a0004144400d800602aa003c2351cb5001600382f5000a0bcc96c800705ea00341528011039e35440028245000633bc48881cf0826103410982b300ba0fec1a040058006001c1e08f7f05aa001c17a800d05e60a9414d83bb07820ea4008824508a6004c27d848903ce10bc0568019081e243c00284d503020cea00cc75b04e2093c001802b062a03b46e48f371efa3d1c7628f731caa087400c80d1026e04e41ca80bf0976175c03a81d68027001c17a800d05e60f0415283bb002209140e7891119de01740098003054a33bc488805d039e0a6c17a8387000a12240c0827b1ef5004e10982b280230bd41a2800d8006009c003800d1aa2004c17982e705aa0a6c00881c7277a034c0018d5104c600ac034817f0a222a8c2bf83c2802300ac008802304c6024c47c812b1da60c8c00e897a804f09a4006c01305e6001c14d82a325b234cc006809a8027004c0138003000e354400280339706137c7bd401380660a8c14d82a5000639540e38ec5033209c40098af280670f040034027800e009c00092f70006354427d840717b6026a013c2a3000e09c41e0829b000613ec66f83408047000c0e34007854a001a00cc02b02ee15f409289ac8027337c66e4007800e0064009800325da3de2009c00700260064001802302824bb4762402380064bb46e4401985ea0b5409780270056006401140278002009a011c12f049e0d1404f4019963e04bc15e8023004e00642094023825e000401b899080330d144778cd5163e04bc01582bd004e0c54011840f072220dc1e4844b0d7a0e2c5a740138006001c15e802b05ea09141a282d5135a00d40498a81006600647cc84130002004c10582b480330d1401c8019002500e64d6820b14cd00ce0018007057a0b541228a81135a00ac1a2818b075200e479d8f971f3237447b58ecb2892012c019806f0afa1bfc2da831b20f900e616a824505ea00d401c800103e60f247a087768073024c01582f5068a0af416a8039062a004a01cc09300560bd41a282bd05aa539c54089ad080e004c10581a914e629941e68a6a806b2c7c09782bd150200dc013841300060af4097824f163e2a0401b802702ee431c4d6802b075200d479d8f971f323744a2481250af900de00181f326e2337201ac12f049e0af44d68027024605da013c21325ee061200ec09318360ac419789e916be2f04089808880330004939401180ce26ec18d8ad4800f001c179802b002209a400e8003013600640138f988033000c6c680191bae009e01b91fb08b5007617a88f90071004600382f305ce0bd416a82a304e2093c008800304e2026c0138f971f32396c00e8014804f000c6c680191bae072c00ec037190a2eb200cc0030762050401b8ece8023000c01589ad150200d40148001013a394c0018355135a00a48658f3f082e3b9c2ec85cb24d245845398a450ec619ec30a826e800f0a8c179802b048a001c0088263004e000c47c82f50072006400e8f99013600ec0ca8f8d07d2137c7ca403b80063de200ec003003a260419184db0472374a01cc09305aa009c009401180060a8c2fb824f000e0bcc16a80350022396c15d8e3c8023000c15182d505e6001c2fb824f006a103c1fa82f5007636340088677007a375c29f90f30072373201ec0031b1a0fd40a08ecf0a7e43cc01c8ec68023085c12282d50dc6004201dc01500730a6c66f4011800617dc12780350032103c1fa90c7005623e44c08023073e02ec1c883c9007200446eb8dad1b9a072c0a6403984be0ff466f83ff13320ddc1784035805626b4540817700520a0c4c38a6e805326b451392691461001e15182f30056091416a800704c6000c04980010056) (ReplayFast.packedGroup 5 0xfc7a991af079215b40da83fb02be0032001c545000e001415485f5049a00ac0048609007e182c001845308ee11f401783150126354400980a70232103c16785370cb20c640908241120a0e1c0f78023003e005c04d898d006600d401c81b702e60a0201cc3150fe60f9c55d403592462fec5f980af0d9a0832019c9ad14de1fcc539401786b6005c4d681b705ae0cac4e7401781c60e3c5c64013800615140048005002311f4229802b0c12003e007806701060f9c50a40038012151400380050c160aa4126800300220f2425781191a3d00460018545000a0024003860b00661e84322827119aa004442f8cc9169d00462a28005049a08cc015803f007226b405780070012182c001864504e2093c13b87650f621fb458f84b319aa00cc18a87a10552182468f80eb02e2048400b83cb075e0fc436384f70639000e01f8545000a00e44d68009000e182c0158033049a182400183c91a3e217c16180110bce00d2001c545000a0024003860b006600e41268609007e000c16182ef1a3e15d4009403f801200fc2418545000a04441178d1f0542468201fc00909061514002816080632444109839b01cd00262a280088007000c018403d8006116a01dc003192d00e600188d08053000c9de402780064e3a00fc0031ead00760018f5e8033000c7aa401580063d82008c0031ed500260028007001200a40088015049a08cc01583c10776079c00c85f7049e007401690d70016227411e8bd30426045200ec003003e12942298b1f09f6122418a8073011634141e88cdd187a171c27c91bd04f10066229802b105e029415481d300e613ec1cd80c2802b009c00a82630782132400c8087003900662038018804f005413183c10056009c13180430552114c12680010c1a01cc24481d304ba0a4a00ac5f7002a000c3ee83c10a660d0200ac5f708a600ac1548015000218342448073052619941dd840f055e355200ac24d046600ac04988f9002a04b40e48039006f323c03c40159202269c511839924ca026a008c003005200141268009000e00ec1318011006e0f243ca91a5002a0dcc04780aa802b000c4688b1f019204a2008c0050076098c0148009000e004400a8003000a09341e482a107be238c0554015800600443ca826312d23324055401184c609348d78003006223e412782330056234415489ad0bea153c05782770eca1fb438a80c5044a19dc000803d138a30fc76a8011002900f647c89011446067c458403b805200141268009000e17dc3ca803b105e029c05281d3055100ee001812d012600141268233005600e487288d0807323e44d680af018a1c3c8a088130886)) (q (ReplayFast.packedGroup 4 0x240098005046200ac0078007049a192400d800b003d006e11980f30dc2114c0018067042600b40f3882f23fe2f4c00d823d1812291c0ea810700a9002e009800727ee4444009800700124fdc7a980050056005c12682330462003c07984530006019c0ea800b032234241b34017854e004e00280130c0608bc00482a9001e000400180170046007475881e70061007627d800880270024002800f005609a400940158032007433f8014802f0014004800f0056004e00180011836019c27d8b1f13f22efc3728aea801f003c008c00329b1003e00780630079003e002801f000e000c00780050012122c009824d0052004427d857904da00ec04d40138de21e52008c003000a0024031824d005213ec2bc80270135003e0048005000608c4031824d239a00a2006c00904d609a404d800b89f6002a003c00700060092003c005000e018c0068021001100360a58008800f0014003802b068a0d1c0b084530902003a003c0070013000c2094007868e001410a815b1712263c1c140059cc6092c002400380c6000c2a28005049a001c004800d08ee11f491a8011105e00b413890cf04fa1a8c2c140118a8a00140048011001b000c2a28005049a001c004800d020a04344178271235e0f242b68d2104ba0862006c0030012151400282a1049a) (q (ReplayFast.packedGroup 2 0x64010848b116a08bc00b802d105e347c00a90d70a960622010c0f308a6019c60d86cb11f219ac6e58017158a2af200ec00b001e001c00dc0032021005e1508ac68027001400f80050016000c0068063049a0aa413f800f00120004003879512d2004c10981e7097a074a009c30f006e059a005c063002e) (ReplayFast.packedGroup 1 0x44002801f000a00040078009000e000c00d810f02b90006001800f0012000460d8007000a002c009800d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h34 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z7600,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2009 104),(R (R (R Z5754 u42 42) u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2992 122),(R Z6824 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4038 u72 72) u120 120),(R Z7744 u34 34),(R u65 Z225 65)⟩,⟨Z1247,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1247,Z1247⟩,⟨Z2287,Z5871,Z2287,Z2287⟩,⟨(R Z3198 u58 58),Z6978,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z486,Z4448,Z486,Z486⟩,⟨Z1454,Z5168,Z1454,Z1454⟩,⟨(R u104 Z2494 104),(R Z6198 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4672 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5624 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2672 u20 20),Z6610,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3594,(R Z7257 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7634,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4906 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,Z5779,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R (R Z6844 u34 34) u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4096 u42 42) u106 106),Z7782,(R Z270 u22 22)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5051 u120 120),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2338,(R Z5994 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z7006,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4500,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6274,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7148,Z3418,Z3418⟩⟩,⟨⟨Z692,Z4730,Z692,Z692⟩,⟨Z1813,(R Z5661 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R Z6723 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7322 u34 34),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7665,(R u65 Z70 65)⟩,⟨(R u84 Z953 84),(R Z4964 u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2225,(R (R Z5814 u102 102) u120 120),Z2225,Z2225⟩,⟨(R Z3095 u58 58),Z6889,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z364,(R Z4147 u96 96),Z7846,Z364⟩,⟨Z1364,(R (R Z5120 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2362,Z6066,Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R Z7041 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z580,(R Z4548 u96 96),Z580,Z580⟩,⟨(R u86 Z1535 86),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2545 49),Z6418,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R (R Z7192 u34 34) u82 82),Z3491,Z3491⟩⟩,⟨⟨Z715,(R Z4764 u72 72),Z715,Z715⟩,⟨(R u104 Z1855 104),(R Z5712 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u86 Z2788 86),(R (R Z6749 u68 68) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3701,Z7368,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z150,(R Z4004 u72 72),Z7703,Z150⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5002 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2259,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z6915 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4324 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5145 u96 96) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6129 u34 34),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7098,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4618 u102 102),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1629,(R (R Z5599 u96 96) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2622 113),(R Z6547 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3539,(R Z7236 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),(R Z4839 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5733 u42 42) u96 96) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6789 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3749,Z7480,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,Z7607,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4882 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5758 u102 102) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6829 u34 34) u68 68),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4047 u72 72),(R Z7755 u34 34),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R Z5028 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2291 u106 106),Z5935,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u122 Z3208 122),Z6987,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4458 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1465,(R (R Z5173 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2503,(R Z6214 u82 82),Z2503,Z2503⟩,⟨Z3375,(R Z7128 u34 34),Z3375,Z3375⟩⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨Z1787,(R (R Z5636 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u84 Z2688 84),Z6674,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3613,(R Z7263 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7641,(R u65 Z31 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4911,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2133 u106 106),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6853 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4108,Z7789,(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5055 u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2342,(R Z6010 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7013,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4510,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R (R Z5443 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z6310 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3446,Z7163,Z3446,Z3446⟩⟩,⟨⟨Z696,(R (R Z4740 u72 72) u96 96),Z696,Z696⟩,⟨Z1818,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2745 113),(R Z6728 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,Z7334,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,Z7682,(R u1 Z90 1)⟩,⟨(R u84 Z1005 84),(R Z4982 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2236,(R (R (R Z5820 u42 42) u106 106) u120 120),Z2236,Z2236⟩,⟨(R u122 Z3100 122),Z6896,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4158,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z5127 u96 96),Z1382,Z1382⟩,⟨(R Z2370 u42 42),Z6078,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3265 63),(R Z7047 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z585,Z4568,Z585,Z585⟩,⟨(R u90 Z1545 90),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2570 113),(R Z6455 u34 34),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R Z7218 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z719,(R (R (R Z4802 u72 72) u87 87) u96 96),Z719,Z719⟩,⟨(R Z1868 u68 68),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u63 Z2814 63),(R (R (R Z6754 u34 34) u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4012 u72 72),Z7723,(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5006 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2263 u42 42),(R (R Z5848 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3154 127),Z6927,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1423 90),Z5149,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6135,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z7103,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z619 15),Z4644,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6555 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7242 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4849 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1932,Z1932⟩,⟨(R u49 Z2929 49),(R Z6809 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3760,Z7573,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7620,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5768 u42 42) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3018,(R Z6834 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z244,Z4070,(R Z7760 u34 34),Z244⟩,⟨(R u90 Z1264 90),Z5035,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,(R Z5959 u68 68),Z2300,Z2300⟩,⟨(R u122 Z3215 122),(R Z6995 u34 34),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1471,(R (R Z5177 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7134 u34 34),Z3394,Z3394⟩⟩,⟨⟨Z679,(R Z4712 u120 120),Z679,Z679⟩,⟨Z1796,Z5649,Z1796,Z1796⟩,⟨Z2700,(R Z6713 u68 68),Z2700,Z2700⟩,⟨Z3617,(R Z7278 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7648 u34 34),(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4918 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2191,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2191,Z2191⟩,⟨Z3071,(R Z6870 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),Z4116,Z7806,(R u15 Z309 15)⟩,⟨Z1349,(R (R Z5093 u87 87) u102 102),Z1349,Z1349⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7027,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6326,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩,⟨⟨Z705,(R Z4747 u72 72),Z705,Z705⟩,⟨Z1838,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1838,Z1838⟩,⟨Z2764,(R Z6736 u68 68),Z2764,Z2764⟩,⟨Z3677,Z7349,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3974 u72 72),(R Z7689 u34 34),(R u1 Z104 1)⟩,⟨Z1037,(R Z4988 u120 120),Z1037,Z1037⟩,⟨Z2241,(R Z5829 u120 120),Z2241,Z2241⟩,⟨(R u122 Z3111 122),(R Z6905 u82 82),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5135 u120 120),Z1392,Z1392⟩,⟨Z2384,(R Z6102 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7058 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z590,(R Z4578 u120 120),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5497 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6494 u34 34),Z2594,Z2594⟩,⟨Z3506,(R Z7223 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z723,(R (R Z4827 u72 72) u96 96),Z723,Z723⟩,⟨Z1893,(R (R Z5723 u96 96) u102 102),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R (R Z6759 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,Z7429,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7733 u34 34),(R Z167 u20 20)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5010 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2273,(R (R Z5852 u42 42) u106 106),Z2273,Z2273⟩,⟨(R u127 Z3165 127),Z6943,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,(R Z4364 u87 87),Z455,Z455⟩,⟨Z1430,Z5156,Z1430,Z1430⟩,⟨Z2454,Z6151,Z2454,Z2454⟩,⟨Z3325,(R Z7108 u34 34),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4656 u42 42) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5608 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6562 u34 34),Z2647,Z2647⟩,⟨Z3561,(R Z7246 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5745 u96 96),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6814 u68 68),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3764,(R Z7588 u34 34),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7627,(R u65 Z23 65)⟩,⟨Z811,(R Z4892 u72 72),Z811,Z811⟩,⟨(R Z2105 u42 42),(R (R Z5772 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z6839 u34 34) u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z258,(R Z4078 u96 96),(R Z7766 u34 34),Z258⟩,⟨Z1287,(R (R Z5040 u42 42) u106 106),Z1287,Z1287⟩,⟨Z2327,(R Z5970 u68 68),Z2327,Z2327⟩,⟨(R u122 Z3222 122),(R Z6999 u34 34),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4482,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1492,(R Z5187 u120 120),Z1492,Z1492⟩,⟨(R u49 Z2521 49),(R Z6254 u34 34),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3403,Z7141,Z3403,Z3403⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨Z1808,(R Z5655 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z6719 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R Z7285 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7658,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4955 u87 87) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2218,(R Z5807 u102 102),Z2218,Z2218⟩,⟨Z3091,(R Z6878 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z341 79),Z4140,Z7835,(R u79 Z341 79)⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨Z2352,Z6042,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z7034,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,(R Z4534 u96 96),Z573,Z573⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5463 u87 87) u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2538 113),(R Z6410 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7180 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z710,(R (R Z4757 u72 72) u96 96),Z710,Z710⟩,⟨Z1846,(R Z5706 u120 120),Z1846,Z1846⟩,⟨(R Z2776 u22 22),(R Z6744 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3686,(R Z7358 u34 34),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3992 u72 72) u87 87),(R Z7694 u34 34),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z4995 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2249,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2249,Z2249⟩,⟨Z3124,(R Z6911 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z424 1),(R Z4180 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨(R Z2397 u106 106),Z6117,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),Z7069,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z610,(R Z4606 u102 102),Z610,Z610⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5588,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6535 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,(R Z7229 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4835 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R (R Z5729 u96 96) u120 120),Z1911,Z1911⟩,⟨Z2870,(R (R Z6769 u34 34) u68 68),Z2870,Z2870⟩,⟨Z3735,(R Z7449 u34 34),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4030 u72 72),(R Z7738 u34 34),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z5015,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2277,(R Z5860 u120 120),Z2277,Z2277⟩,⟨Z3185,Z6971,Z3185,Z3185⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4428 u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1440 84),(R (R Z5162 u102 102) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2479 u40 40),(R Z6174 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3341,(R Z7118 u34 34),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5616,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2668,Z6582,Z2668,Z2668⟩,⟨Z3582,(R (R Z7252 u34 34) u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2002 u40 40),(R (R Z5750 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6819 u34 34) u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,(R Z7593 u34 34),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,Z7601,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2010 104),(R Z5755 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6825 u68 68),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4040 u72 72) u120 120),(R Z7745 u34 34),(R u65 Z226 65)⟩,⟨Z1248,(R Z5023 u102 102),Z1248,Z1248⟩,⟨Z2288,(R Z5872 u120 120),Z2288,Z2288⟩,⟨(R Z3199 u58 58),Z6979,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u90 Z488 90),Z4452,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1455,(R Z5169 u120 120),Z1455,Z1455⟩,⟨(R u104 Z2495 104),(R Z6199 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3359,Z7124,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),Z4674,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R Z2673 u20 20),Z6654,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3598,(R Z7260 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7638,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z6845 u34 34) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4098,Z7784,(R Z272 u22 22)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5052,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2339,(R Z5995 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4502 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6278,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7149,Z3420,Z3420⟩⟩,⟨⟨Z693,(R Z4733 u72 72),Z693,Z693⟩,⟨Z1814,(R Z5662 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2739 113),(R Z6725 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,Z7330,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3894 u72 72),Z7678,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z969 u87 87),(R Z4965 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2229,(R (R Z5815 u102 102) u120 120),Z2229,Z2229⟩,⟨Z3096,Z6890,Z3096,Z3096⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4152,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z5124 u120 120),Z1366,Z1366⟩,⟨Z2363,Z6067,Z2363,Z2363⟩,⟨(R u127 Z3261 127),(R Z7042 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z581,(R Z4550 u96 96),Z581,Z581⟩,⟨Z1536,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2548 49),Z6426,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7197 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z716,(R Z4766 u72 72),Z716,Z716⟩,⟨(R u104 Z1856 104),(R (R Z5714 u96 96) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u86 Z2797 86),(R (R Z6751 u68 68) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3703,Z7374,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4006 u72 72) u96 96),Z7707,Z152⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5003 u96 96) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2260,(R (R Z5845 u42 42) u106 106),Z2260,Z2260⟩,⟨(R u127 Z3151 127),Z6921,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5146 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6130 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7099,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4624 u42 42) u106 106),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1630 u24 24),(R Z5600 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6550 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,(R (R Z7238 u34 34) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6790 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3756,Z7483,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,Z7609,(R u1 Z11 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5760 u102 102),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6830 u68 68),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4048 u72 72),(R Z7756 u34 34),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R (R Z5029 u42 42) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2292 u106 106),(R Z5954 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u122 Z3209 122),Z6989,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4460 u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1466,(R (R Z5174 u42 42) u106 106),Z1466,Z1466⟩,⟨(R u49 Z2509 49),(R Z6215 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7129 u34 34),Z3378,Z3378⟩⟩,⟨⟨Z671,Z4690,Z671,Z671⟩,⟨Z1788,(R (R Z5637 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u84 Z2689 84),Z6679,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3614,(R Z7266 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7643 u34 34),(R u65 Z32 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4913,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2134 u106 106),(R (R (R Z5797 u42 42) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6854 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R Z4110 u120 120),Z7791,Z300⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2343,(R Z6011 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z7022,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4518 u96 96) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6311 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7164,Z3452,Z3452⟩⟩,⟨⟨Z697,(R Z4741 u72 72),Z697,Z697⟩,⟨Z1826,(R Z5678 u102 102),Z1826,Z1826⟩,⟨Z2750,(R Z6729 u68 68),Z2750,Z2750⟩,⟨Z3665,(R Z7343 u34 34),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3946 u42 42) u106 106),Z7683,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4983,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2237,(R (R Z5821 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3107,Z6898,Z3107,Z3107⟩⟩,⟨⟨Z406,(R (R Z4162 u42 42) u106 106),Z406,Z406⟩,⟨Z1388,Z5128,Z1388,Z1388⟩,⟨Z2372,Z6082,Z2372,Z2372⟩,⟨(R u63 Z3266 63),(R Z7048 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,Z4572,Z586,Z586⟩,⟨(R u86 Z1546 86),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6473,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3500,(R Z7219 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z720,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z720,Z720⟩,⟨Z1871,(R (R Z5719 u96 96) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3721,Z7395,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4014 u72 72) u102 102),Z7724,Z163⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5007 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2264 u42 42),(R (R Z5849 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3162 127),Z6928,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),(R (R Z5150 u42 42) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6138,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),Z4646,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6558 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R Z7243 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1933,(R Z5739 u96 96),Z1933,Z1933⟩,⟨(R u49 Z2930 49),(R Z6810 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3761,(R Z7578 u34 34),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7623,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5769 u42 42) u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3024 63),(R Z6835 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,Z4072,(R Z7761 u34 34),Z247⟩,⟨(R u90 Z1265 90),(R (R Z5036 u42 42) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R (R Z5962 u68 68) u82 82),Z2318,Z2318⟩,⟨(R u122 Z3216 122),(R Z6996 u34 34),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4470 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z5179,Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6246,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7135 u34 34),Z3395,Z3395⟩⟩,⟨⟨Z681,Z4714,Z681,Z681⟩,⟨Z1797,(R Z5650 u120 120),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R Z7281 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7649 u34 34),(R u1 Z37 1)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨Z2212,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2212,Z2212⟩,⟨Z3079,(R Z6874 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z314 15),Z4118,Z7808,(R u15 Z314 15)⟩,⟨Z1350,(R Z5094 u87 87),Z1350,Z1350⟩,⟨Z2348,Z6031,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7028,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z562,(R (R (R Z4527 u42 42) u96 96) u106 106),Z562,Z562⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5460 u87 87) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),Z6330,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7176 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z706,(R Z4749 u72 72),Z706,Z706⟩,⟨(R (R Z1841 u34 34) u40 40),(R (R Z5691 u42 42) u106 106),(R (R Z1841 u34 34) u40 40),(R (R Z1841 u34 34) u40 40)⟩,⟨Z2765,(R Z6737 u68 68),Z2765,Z2765⟩,⟨Z3680,(R Z7353 u34 34),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u72 72),(R Z7691 u34 34),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),Z4990,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨(R u122 Z3113 122),(R Z6906 u82 82),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨Z2390,(R Z6103 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z7063,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z595,(R Z4580 u120 120),Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5504 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6495 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R Z7224 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z726 15),(R Z4828 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,(R (R Z5724 u96 96) u102 102),Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R (R Z6760 u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,(R Z7444 u34 34),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7735 u34 34),Z194⟩,⟨Z1141,(R Z5011 u96 96),Z1141,Z1141⟩,⟨Z2274,Z5853,Z2274,Z2274⟩,⟨(R u127 Z3166 127),(R Z6961 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2475 u40 40),Z6158,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3327,Z7109,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4660 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5610 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2653,(R Z6563 u34 34),Z2653,Z2653⟩,⟨Z3572,(R (R Z7248 u34 34) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4857 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1947 u34 34) u40 40),(R (R Z5747 u96 96) u120 120),(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6815 u68 68),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3765,(R Z7589 u34 34),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z7628,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4898 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2107 u42 42),(R (R Z5773 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z6840 u34 34) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z260,(R Z4079 u96 96),Z7771,Z260⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5041 u42 42) u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2328,(R Z5978 u68 68),Z2328,Z2328⟩,⟨Z3227,Z7001,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4486 u42 42) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1493,Z5189,Z1493,Z1493⟩,⟨(R u49 Z2522 49),(R Z6255 u34 34),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,Z7142,Z3412,Z3412⟩⟩,⟨⟨Z689,(R Z4722 u120 120),Z689,Z689⟩,⟨Z1809,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2731 113),(R Z6720 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,(R Z7287 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7662,(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2219,(R Z5810 u102 102),Z2219,Z2219⟩,⟨(R Z3092 u58 58),(R Z6881 u68 68),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,Z7840,(R u79 Z344 79)⟩,⟨Z1357,(R Z5116 u96 96),Z1357,Z1357⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R u127 Z3256 127),(R Z7037 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,(R Z4538 u96 96),Z576,Z576⟩,⟨(R u90 Z1532 90),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2540 113),(R Z6411 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7183 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z712,(R Z4758 u72 72),Z712,Z712⟩,⟨(R u104 Z1849 104),Z5707,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2777 u22 22),(R Z6745 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3688,(R Z7359 u34 34),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u72 72),(R Z7695 u34 34),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z4999 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2250,(R (R Z5841 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3127 63),(R Z6912 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1404,Z1404⟩,⟨(R Z2398 u102 102),Z6118,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),(R Z7072 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4610 u102 102) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1619,(R (R Z5591 u42 42) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2609 49),(R Z6538 u34 34),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3525,(R Z7232 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z734 15),(R Z4836 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,(R Z5730 u96 96),Z1912,Z1912⟩,⟨(R Z2880 u40 40),(R Z6781 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3739,(R Z7450 u34 34),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u72 72),(R Z7739 u34 34),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),Z5016,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2278,Z5862,Z2278,Z2278⟩,⟨Z3186,(R Z6972 u34 34),Z3186,Z3186⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4432,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1447,(R (R Z5165 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2491 104),(R Z6182 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3351,Z7119,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2669 u20 20),Z6583,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3585,(R (R Z7253 u34 34) u82 82),Z3585,Z3585⟩⟩,⟨⟨Z758,(R Z4862 u72 72),Z758,Z758⟩,⟨(R u104 Z2004 104),(R (R Z5751 u96 96) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),(R Z6820 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,(R Z7594 u34 34),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z7602,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4877 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R Z5756 u102 102),Z2029,Z2029⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6826 u68 68),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u72 72),(R Z7746 u34 34),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R Z5025 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2289 u106 106),Z5891,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3200 u58 58),Z6980,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u90 Z491 90),Z4454,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1457,Z5171,Z1457,Z1457⟩,⟨(R u104 Z2497 104),(R Z6202 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3372,Z7125,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),Z4678,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R (R Z5634 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u84 Z2682 84),Z6655,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3601,(R Z7261 u82 82),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7639,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4909,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2130 u106 106),(R Z5790 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6846 u34 34) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4100,Z7787,(R u86 Z281 86)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5053,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2340,(R Z5998 u68 68),Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z7010,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4504 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,(R Z5439 u87 87),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6282,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨Z694,(R (R Z4736 u72 72) u87 87),Z694,Z694⟩,⟨Z1815,(R (R Z5665 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2743 113),(R Z6726 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3654,Z7332,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R Z3895 u72 72),Z7679,Z88⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4980 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2230,(R Z5816 u102 102),Z2230,Z2230⟩,⟨(R Z3097 u58 58),(R Z6891 u34 34),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4154 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1377,Z5125,Z1377,Z1377⟩,⟨Z2364,Z6069,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R (R Z7043 u34 34) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z582,(R Z4554 u102 102),Z582,Z582⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2568 113),Z6430,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,(R Z7216 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z717,(R Z4767 u72 72),Z717,Z717⟩,⟨Z1858,(R Z5715 u96 96),Z1858,Z1858⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6752 u68 68) u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3704,Z7389,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4007 u72 72) u96 96),Z7718,Z156⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5004 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2261,(R (R Z5846 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R Z6922 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4336 u87 87) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5147 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6131 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩,⟨⟨(R Z617 u68 68),(R Z4638 u120 120),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1631 u24 24),(R (R (R Z5601 u42 42) u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6551 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7239 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4846 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R Z6807 u68 68),Z2912,Z2912⟩,⟨Z3758,Z7567,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7618,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z5763,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6831 u68 68),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4052,(R Z7757 u34 34),(R u65 Z238 65)⟩,⟨Z1261,(R Z5033 u120 120),Z1261,Z1261⟩,⟨(R Z2294 u106 106),(R Z5955 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u122 Z3210 122),(R Z6992 u34 34),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4462,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1467,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2510 49),(R Z6222 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z7132 u34 34),Z3380,Z3380⟩⟩,⟨⟨Z676,Z4704,Z676,Z676⟩,⟨Z1789,(R Z5647 u120 120),Z1789,Z1789⟩,⟨(R u84 Z2693 84),Z6682,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3615,(R Z7267 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7644 u34 34),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4914 u42 42) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2135,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6859 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4112 u120 120),Z7794,(R u15 Z305 15)⟩,⟨Z1343,(R Z5090 u87 87),Z1343,Z1343⟩,⟨Z2344,(R Z6018 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7024,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4520 u96 96) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5452 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6314,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨Z702,(R (R (R Z4744 u42 42) u72 72) u106 106),Z702,Z702⟩,⟨Z1827,(R (R Z5688 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2753,(R (R Z6731 u68 68) u82 82),Z2753,Z2753⟩,⟨Z3670,Z7344,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3963 u120 120),Z7685,(R u1 Z92 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4984 u42 42) u106 106),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨(R u122 Z3108 122),Z6899,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4164 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R (R Z5131 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2377,Z6083,Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R Z7050 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z587,Z4574,Z587,Z587⟩,⟨Z1553,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6474,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3501,(R Z7221 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z721,(R (R Z4811 u72 72) u87 87),Z721,Z721⟩,⟨Z1873,(R (R Z5721 u96 96) u102 102),Z1873,Z1873⟩,⟨(R u63 Z2821 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3722,(R Z7413 u34 34),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4016 u72 72) u102 102),Z7727,(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5008 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2266 u42 42),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3163 127),Z6930,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4348 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),Z5151,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6146,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,Z7105,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4652 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5605 u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6559 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z7244 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1934,(R Z5742 u96 96),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R Z6812 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,Z7585,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7624,(R u65 Z21 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,(R (R Z5770 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6836 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z249,Z4074,(R Z7763 u34 34),Z249⟩,⟨(R u90 Z1267 90),(R (R Z5038 u42 42) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z5963 u68 68) u82 82),Z2319,Z2319⟩,⟨(R u122 Z3220 122),(R Z6997 u34 34),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4474,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5180 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2516 49),Z6250,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3397,Z7137,Z3397,Z3397⟩⟩,⟨⟨Z682,Z4716,Z682,Z682⟩,⟨Z1798,Z5652,Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R Z6715 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7283 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7650 u34 34),(R u1 Z38 1)⟩,⟨Z934,Z4920,Z934,Z934⟩,⟨Z2214,(R Z5803 u102 102),Z2214,Z2214⟩,⟨Z3080,(R Z6875 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z317 15),(R Z4132 u87 87),Z7809,(R u15 Z317 15)⟩,⟨Z1351,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1351,Z1351⟩,⟨Z2350,(R Z6034 u82 82),Z2350,Z2350⟩,⟨(R u127 Z3252 127),Z7029,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,(R (R (R Z4528 u42 42) u96 96) u106 106),Z565,Z565⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),Z6403,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z7177 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z707,(R Z4750 u72 72),Z707,Z707⟩,⟨(R (R Z1844 u34 34) u40 40),(R (R Z5692 u42 42) u106 106),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2767,(R (R Z6738 u34 34) u68 68),Z2767,Z2767⟩,⟨Z3682,(R Z7354 u34 34),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3978 u72 72),(R Z7692 u34 34),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z4991 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2247,Z5834,Z2247,Z2247⟩,⟨Z3116,(R (R Z6907 u34 34) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z420 1),(R Z4178 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R Z5138 u96 96),Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u106 106),Z6106,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z7064,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z601,(R (R (R Z4594 u42 42) u102 102) u106 106),Z601,Z601⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5508 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6514,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,(R Z7227 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1896,Z1896⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6761 u68 68) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3732,(R Z7445 u34 34),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4026 u72 72),(R Z7736 u34 34),(R u1 Z199 1)⟩,⟨Z1142,(R Z5012 u102 102),Z1142,Z1142⟩,⟨Z2275,(R Z5857 u120 120),Z2275,Z2275⟩,⟨Z3175,Z6966,Z3175,Z3175⟩⟩,⟨⟨(R Z480 u26 26),Z4424,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5159 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2477,Z6159,Z2477,Z2477⟩,⟨Z3328,Z7114,Z3328,Z3328⟩⟩,⟨⟨Z643,(R (R (R Z4661 u42 42) u106 106) u120 120),Z643,Z643⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5611,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2659,Z6570,Z2659,Z2659⟩,⟨Z3575,(R (R Z7249 u34 34) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4858 u72 72) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z5748 u96 96),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6816 u68 68),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3769,(R Z7591 u34 34),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7630,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4899 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u42 42),Z5774,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),(R (R Z6842 u34 34) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z262,(R Z4080 u96 96),Z7773,Z262⟩,⟨(R u90 Z1320 90),(R Z5044 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2329,(R (R Z5990 u34 34) u68 68),Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7004,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4488 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1494,(R Z5190 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z6262,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩,⟨⟨Z690,(R Z4724 u120 120),Z690,Z690⟩,⟨Z1810,(R Z5659 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2732 113),(R (R Z6721 u34 34) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3645,(R Z7288 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z7663,(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R Z4960 u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2223,(R Z5812 u102 102),Z2223,Z2223⟩,⟨(R Z3093 u58 58),(R Z6884 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4144,Z7843,(R (R Z349 u72 72) u87 87)⟩,⟨Z1361,Z5117,Z1361,Z1361⟩,⟨Z2357,(R Z6062 u34 34),Z2357,Z2357⟩,⟨(R u127 Z3257 127),(R Z7038 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z577,(R (R Z4542 u96 96) u120 120),Z577,Z577⟩,⟨(R u90 Z1533 90),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2541,(R Z6412 u34 34),Z2541,Z2541⟩,⟨Z3488,(R Z7186 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z713,(R (R Z4759 u72 72) u102 102),Z713,Z713⟩,⟨(R u104 Z1850 104),(R (R Z5708 u96 96) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2778 u22 22),(R Z6746 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3697,(R Z7360 u34 34),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4000 u72 72),Z7701,(R Z139 u68 68)⟩,⟨(R u86 Z1059 86),Z5000,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2251,(R (R Z5842 u42 42) u106 106),Z2251,Z2251⟩,⟨(R u63 Z3128 63),(R Z6913 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z429,Z4187,Z429,Z429⟩,⟨Z1413,(R Z5142 u96 96),Z1413,Z1413⟩,⟨(R (R Z2399 u102 102) u106 106),Z6119,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z7073,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4614 u102 102),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1627 u24 24),Z5597,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6539 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7233 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),(R Z4837 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,(R Z5731 u96 96),Z1913,Z1913⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6782 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3742,(R Z7451 u34 34),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4034 u72 72),(R Z7742 u34 34),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),Z5019,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2285,Z5865,Z2285,Z2285⟩,⟨Z3192,Z6974,Z3192,Z3192⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4438,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1452,Z5166,Z1452,Z1452⟩,⟨Z2492,(R (R Z6194 u34 34) u82 82),Z2492,Z2492⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4668 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1761 u102 102),(R Z5621 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2670 u20 20),Z6590,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,(R (R Z7254 u34 34) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z759 15),(R Z4866 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),(R Z5752 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z6821 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,(R Z7595 u34 34),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,Z7603,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4880 u72 72) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2061 104),(R Z5757 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 Z3002 122),(R Z6827 u68 68),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4046 u72 72),(R Z7754 u34 34),(R u65 Z232 65)⟩,⟨(R Z1257 u26 26),(R Z5027 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2290 u106 106),(R Z5915 u34 34),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3201,(R Z6982 u34 34),Z3201,Z3201⟩⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨Z1464,(R (R Z5172 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u104 Z2498 104),(R Z6210 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3373,Z7126,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z660 79),(R Z4682 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1786,Z1786⟩,⟨(R u84 Z2683 84),Z6662,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3602,(R Z7262 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7640,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2131 u106 106),(R Z5791 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6851 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4106,Z7788,(R u86 Z290 86)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5054 u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2341,(R Z6006 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3239 63),Z7011,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4506,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,(R Z5441 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7161,Z3437,Z3437⟩⟩,⟨⟨Z695,(R Z4738 u72 72),Z695,Z695⟩,⟨Z1817,Z5671,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6727 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,(R Z7333 u34 34),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3902,Z7680,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4981,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2235,(R (R Z5817 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u122 Z3099 122),Z6892,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4156 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨Z2368,Z6070,Z2368,Z2368⟩,⟨Z3264,(R Z7045 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z583,(R (R Z4564 u42 42) u106 106),Z583,Z583⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6454 u34 34),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3496,(R (R Z7217 u34 34) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z718,(R (R Z4801 u72 72) u87 87),Z718,Z718⟩,⟨(R u104 Z1861 104),(R Z5716 u96 96),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2806,(R (R Z6753 u68 68) u82 82),Z2806,Z2806⟩,⟨Z3706,Z7390,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,(R Z4010 u72 72),Z7721,Z159⟩,⟨(R u86 Z1110 86),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2262,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2262,Z2262⟩,⟨(R u127 Z3153 127),Z6923,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5148 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7102,Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z4640 u120 120),Z618,Z618⟩,⟨Z1659,(R Z5602 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6554 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7240 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z745 79),(R Z4848 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R (R Z6808 u34 34) u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,(R Z7568 u34 34),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z7619,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z5764,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6833 u68 68),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4064 u87 87),(R Z7759 u34 34),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),Z5034,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R Z5958 u68 68),Z2295,Z2295⟩,⟨(R u122 Z3214 122),(R Z6993 u34 34),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R Z507 u106 106),Z4464,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1470,(R (R Z5176 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6234,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7133 u34 34),Z3392,Z3392⟩⟩,⟨⟨Z677,(R Z4710 u120 120),Z677,Z677⟩,⟨Z1791,Z5648,Z1791,Z1791⟩,⟨(R Z2694 u120 120),Z6702,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3616,(R Z7269 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7647 u34 34),Z35⟩,⟨(R (R Z888 u20 20) u26 26),Z4917,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2189,(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),Z2189,Z2189⟩,⟨Z3068,(R Z6860 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),Z4114,Z7803,(R u15 Z308 15)⟩,⟨Z1344,(R (R Z5091 u87 87) u96 96),Z1344,Z1344⟩,⟨Z2345,(R Z6019 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7025,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4522 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6318,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7167,Z3458,Z3458⟩⟩,⟨⟨Z704,(R Z4745 u72 72),Z704,Z704⟩,⟨Z1828,(R (R Z5689 u42 42) u106 106),Z1828,Z1828⟩,⟨Z2756,(R Z6735 u68 68),Z2756,Z2756⟩,⟨Z3671,Z7348,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3971,(R Z7688 u34 34),(R u1 Z102 1)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨Z2240,Z5824,Z2240,Z2240⟩,⟨(R u122 Z3109 122),(R Z6901 u82 82),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨Z2378,Z6090,Z2378,Z2378⟩,⟨(R u63 Z3268 63),(R Z7051 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,Z4576,Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5495 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6476,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3505,(R Z7222 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z722,(R Z4826 u72 72),Z722,Z722⟩,⟨Z1875,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1875,Z1875⟩,⟨(R u63 Z2826 63),(R (R Z6758 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3725,(R Z7424 u34 34),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4018 u72 72),Z7730,(R Z165 u20 20)⟩,⟨(R u86 Z1122 86),(R (R Z5009 u96 96) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2267,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2267,Z2267⟩,⟨(R u127 Z3164 127),Z6941,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4356 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z5155,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6150,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7107,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4654 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z6561 u34 34),Z2645,Z2645⟩,⟨Z3559,(R Z7245 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4855 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1944,(R Z5743 u96 96),Z1944,Z1944⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6813 u68 68),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3763,Z7586,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7625,(R u65 Z22 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4890 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2099,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2099,Z2099⟩,⟨(R u63 Z3030 63),(R Z6837 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z251,(R Z4077 u96 96),(R Z7764 u34 34),Z251⟩,⟨(R u90 Z1268 90),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,(R Z5966 u68 68),Z2326,Z2326⟩,⟨(R u122 Z3221 122),(R Z6998 u34 34),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4476,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,Z5183,Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6253 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,Z7140,Z3399,Z3399⟩⟩,⟨⟨Z683,Z4718,Z683,Z683⟩,⟨Z1799,(R Z5653 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6718 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7284 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7655,(R u1 Z40 1)⟩,⟨Z935,(R Z4953 u87 87),Z935,Z935⟩,⟨Z2217,(R Z5805 u102 102),Z2217,Z2217⟩,⟨Z3089,(R Z6876 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z320 15),Z4138,Z7812,(R u15 Z320 15)⟩,⟨Z1355,(R Z5100 u87 87),Z1355,Z1355⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7031,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,(R Z4530 u96 96),Z567,Z567⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6409 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R (R Z7178 u34 34) u82 82),Z3464,Z3464⟩⟩,⟨⟨Z708,(R Z4756 u72 72),Z708,Z708⟩,⟨(R u104 Z1845 104),Z5704,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2775 u22 22),(R Z6740 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,(R Z7357 u34 34),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u72 72),(R Z7693 u34 34),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),Z4992,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2248,(R (R Z5839 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3122,(R Z6908 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u1 Z423 1),(R Z4179 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,(R (R Z5139 u96 96) u102 102),Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u106 106),Z6110,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z7066,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z604,(R (R (R Z4596 u42 42) u102 102) u106 106),Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5587 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6534 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3522,(R (R Z7228 u34 34) u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z731 15),(R Z4834 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R Z5728 u96 96),Z1897,Z1897⟩,⟨Z2860,(R (R Z6762 u68 68) u82 82),Z2860,Z2860⟩,⟨Z3733,(R Z7448 u34 34),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4028 u72 72),(R Z7737 u34 34),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R (R Z5014 u42 42) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2276,Z5859,Z2276,Z2276⟩,⟨Z3177,Z6969,Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R Z4426 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 Z1436 90),(R Z5161 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2478 u40 40),(R Z6170 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3335,Z7115,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨Z2664,Z6578,Z2664,Z2664⟩,⟨Z3578,(R (R Z7251 u34 34) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),(R Z4860 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),(R Z5749 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6818 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3773,(R Z7592 u34 34),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7633 u34 34),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,Z5775,Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R (R Z6843 u34 34) u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4084,Z7774,(R Z268 u22 22)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5046,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2330,(R (R Z5991 u34 34) u68 68),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7005,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4498,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R Z5191 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6270,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7147,Z3417,Z3417⟩⟩,⟨⟨Z691,(R Z4726 u120 120),Z691,Z691⟩,⟨Z1812,(R (R Z5660 u96 96) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2733 113),(R Z6722 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3647,(R Z7290 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7664,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z4962 u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2224,(R Z5813 u102 102),Z2224,Z2224⟩,⟨(R Z3094 u58 58),Z6888,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z354,(R Z4146 u96 96),Z7844,Z354⟩,⟨Z1363,(R Z5118 u102 102),Z1363,Z1363⟩,⟨Z2358,(R Z6063 u34 34),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7040 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R Z4546 u96 96),Z579,Z579⟩,⟨(R u86 Z1534 86),(R (R Z5479 u87 87) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),Z6414,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7191 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z714,(R (R (R Z4761 u42 42) u72 72) u106 106),Z714,Z714⟩,⟨Z1852,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1852,Z1852⟩,⟨(R Z2779 u22 22),(R (R Z6748 u68 68) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3699,Z7365,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z146,(R Z4002 u72 72),Z7702,Z146⟩,⟨(R Z1075 u87 87),Z5001,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2252,(R (R Z5843 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u63 Z3137 63),(R Z6914 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4320 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5144 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6122,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),(R Z7097 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z614,(R Z4616 u102 102),Z614,Z614⟩,⟨(R Z1628 u24 24),(R Z5598 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6546 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3538,(R Z7234 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4838 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6783 u34 34) u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3747,Z7463,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4036 u72 72),(R Z7743 u34 34),(R u65 Z221 65)⟩,⟨Z1235,Z5020,Z1235,Z1235⟩,⟨Z2286,(R Z5869 u120 120),Z2286,Z2286⟩,⟨Z3197,Z6977,Z3197,Z3197⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4444 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1453,Z5167,Z1453,Z1453⟩,⟨Z2493,(R (R Z6195 u34 34) u82 82),Z2493,Z2493⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4670 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),(R Z5623 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),Z6591,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,(R (R Z7255 u34 34) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z760 15),(R Z4867 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),(R Z5753 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z6823 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3799,Z7597,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
