import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s17399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855247886883911794712) (lf 90117) (lf 90117)) (node (lf 11289920813158069854226) (lf 945830694914506760) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 14832853197) (lf 3195173)) (node (node (lf 42333143965709) (lf 8043681221830785957916) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279119897) (lf 666607514460258312) (lf 66524279119897) (lf 66524279119897)) (lf 1925227) (lf 3318163)) (node (node (lf 14429905047) (lf 1117024657037197352) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 6789149498030877360148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980582645) (lf 963865988708352046)) (node (node (lf 1237135) (lf 8043681241621995257920) (lf 1237135) (lf 1237135)) (node (lf 5302231057) (lf 9002956961756329164850) (lf 5302231057) (lf 5302231057)) (lf 17249050845) (lf 9150395787665754980368))) (node (node (node (lf 1409392645) (lf 9150449835259330035736) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864371) (lf 891794096455729172) (lf 64325255864371) (lf 64325255864371)) (lf 2097312) (lf 3424567)) (node (node (lf 13892706439) (lf 864786790262095912) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 9002812823478508863496) (lf 33539064487979) (lf 33539064487979)) (lf 1957999) (lf 3252619)) (node (node (lf 828750302635278484) (lf 7527136372163099492404) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 57730333745223) (lf 891794094777925652) (lf 57730333745223) (lf 57730333745223)) (lf 16577781943) (lf 918839888039215168)) (node (node (lf 1319057) (lf 9298276011418640646208) (lf 1319057) (lf 1319057)) (node (lf 102158438020456222074355730) (lf 1098979471933505592) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056383) (lf 8855337954478412857360))) (node (node (node (lf 13355835527) (lf 864776894657396764) (lf 13355835527) (lf 13355835527)) (node (lf 101167217918100) (lf 1098983324385181746) (lf 101167217918100) (lf 101167217918100)) (lf 1892455) (lf 3227975)) (node (node (lf 12013707411) (lf 918836583665713192) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 9002920909869565952008) (lf 68723839311901) (lf 68723839311901)) (lf 16175194345) (lf 3506559)) (node (node (lf 14698373275) (lf 9150666023434607001652) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 6789203551122010554406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 141303956185273) (lf 1135020366734786638)) (node (node (lf 1035927981531652258) (lf 9150666034429723279432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426915254343) (lf 9003056058540317540434) (lf 65426915254343) (lf 65426915254343)) (lf 2105537) (lf 8855419019271705673744))) (node (node (node (lf 110510650499205) (lf 9297969746852769595420) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653868811560468630) (lf 990907373118521426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66528037642341) (lf 3195219)) (node (node (lf 12147957909) (lf 1117002666804314152) (lf 12147957909) (lf 12147957909)) (node (lf 96718788228421268288241696) (lf 127550328487948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577880275) (lf 864780749122306076)) (node (node (lf 120957017759892) (lf 8855301948771138011194) (lf 120957017759892) (lf 120957017759892)) (node (lf 6241755149) (lf 1098969576328626214) (lf 6241755149) (lf 6241755149)) (lf 16846315707) (lf 6862891436130552741904)) (node (node (lf 1433647) (lf 8855419053356566134862) (lf 1433647) (lf 1433647)) (lf 104576584825608357357961242) (lf 3293453) (lf 837753097467265048)))) (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 133602945179827) (lf 1044909887320743944) (lf 133602945179827) (lf 133602945179827)) (lf 1810637) (lf 3326245)) (node (node (lf 9887797112474035109892) (lf 7600977378459460927516) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279021593) (lf 7305577260705321746440) (lf 66524279021593) (lf 66524279021593)) (lf 1958123) (lf 3178857)) (node (node (lf 48932092846101) (lf 7084387489496965791790) (lf 48932092846101) (lf 48932092846101)) (node (lf 118211393167559) (lf 81367887331348) (lf 118211393167559) (lf 118211393167559)) (lf 1135043461982863540) (lf 1135002774548742190)) (node (node (lf 1318945) (lf 8855355995265201438784) (lf 1318945) (lf 1318945)) (node (lf 7583932489) (lf 909828284765143096) (lf 7583932489) (lf 7583932489)) (lf 1007727) (lf 8043618164838932889616))) (node (node (node (lf 1122437) (lf 9150485864056349065240) (lf 1122437) (lf 1122437)) (node (lf 64324987412501) (lf 990873288258060308) (lf 64324987412501) (lf 64324987412501)) (lf 942187) (lf 3277117)) (node (node (lf 1140973577) (lf 864790088797028392) (lf 1140973577) (lf 1140973577)) (node (lf 104466155454618) (lf 8117396129536604045320) (lf 104466155454618) (lf 104466155454618)) (lf 16175194347) (lf 3506553)) (node (node (lf 1269787) (lf 7527172400960118521908) (lf 1269787) (lf 1269787)) (node (lf 5973286921) (lf 1044916484390223892) (lf 5973286921) (lf 5973286921)) (lf 66528306077753) (lf 1080969474624847936)) (node (node (lf 6778429481) (lf 8855355999663247949896) (lf 6778429481) (lf 6778429481)) (node (lf 1089990970954113170) (lf 111056580591676) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2105473) (lf 7896125277042280857616))) (node (node (node (lf 1122313) (lf 981870486713860124) (lf 1122313) (lf 1122313)) (node (lf 134152768102548) (lf 134148203995196) (lf 134152768102548) (lf 134152768102548)) (lf 6912794663) (lf 3162443)) (node (node (lf 14161240211) (lf 900825483422728232) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1098953083654438920) (lf 1564735) (lf 1564735)) (lf 1974505) (lf 783715955024183312)) (node (node (lf 18143888187405) (lf 7896044233139708969014) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410416455883) (lf 7305739406784581795878) (lf 120410416455883) (lf 120410416455883)) (lf 1121531563521933496) (lf 1080983768276009050)) (node (node (lf 3825541159) (lf 8855365009061525962828) (lf 3825541159) (lf 3825541159)) (lf 135254360342726) (lf 3285391) (lf 9298239956233342550032))) (node (node (node (lf 7379382255801213173892) (lf 8855274910680699322396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339772813337) (lf 134148203995224) (lf 31339772813337) (lf 31339772813337)) (lf 66527500509225) (lf 3342675)) (node (node (lf 3691192343) (lf 1080976068271767592) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 891813885987192844) (lf 581699) (lf 581699)) (lf 16309182643) (lf 105564055535656)) (node (node (lf 221207) (lf 8855355991966666555450) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 101159096746026) (lf 1695823) (lf 1695823)) (lf 9298289549712696230074) (lf 900799095143464976)) (node (node (lf 11745419407) (lf 9298239990318203011150) (lf 11745419407) (lf 11745419407)) (lf 1126020867820241098) (lf 3277077) (lf 927825091356852248)))) (node (node (node (node (lf 1204359) (lf 7084387477402337886232) (lf 1204359) (lf 1204359)) (node (lf 6863008549520194945170) (lf 6375686156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16980353181) (lf 3424553)) (node (node (lf 3154239499) (lf 9298077833243826683932) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297241) (lf 8559955857719852957704) (lf 136901614297241) (lf 136901614297241)) (lf 16846250187) (lf 3375473)) (node (node (lf 84628054252200188107210760) (lf 9298023799943902789678) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 963883583378350214) (lf 9002812830075578630164) (lf 963883583378350214) (lf 963883583378350214)) (lf 7986667575) (lf 1135007172595253302)) (node (node (lf 2214797329) (lf 8855365002464456196160) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052682756168) (lf 1098979471933276216) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 909407) (lf 7600923328666862616592))) (node (node (node (lf 4764803079) (lf 8043708241229526974488) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 860288695038050342) (lf 64325255864341) (lf 64325255864341)) (lf 1892515) (lf 3408193)) (node (node (lf 10805715081) (lf 1116991671687872552) (lf 10805715081) (lf 10805715081)) (node (lf 35738222026805) (lf 74772696760328) (lf 35738222026805) (lf 35738222026805)) (lf 16040943823) (lf 3391869)) (node (node (lf 10537361555) (lf 9298059832039456702516) (lf 10537361555) (lf 10537361555)) (node (lf 13490512009) (lf 8560199058696801173524) (lf 13490512009) (lf 13490512009)) (lf 113643749955258445950812216) (lf 918844286085726280)) (node (node (lf 1315106070263562244) (lf 8043708267617806041160) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1728661) (lf 120952453791804) (lf 1728661) (lf 1728661)) (lf 8658034801) (lf 7896134284241535614992))) (node (node (node (lf 40134926082057) (lf 7527055294175667142684) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 990900776048754758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257831) (lf 3293515)) (node (node (lf 29138736029715) (lf 1080969471201902632) (lf 29138736029715) (lf 29138736029715)) (node (lf 516143) (lf 81367887151116) (lf 516143) (lf 516143)) (lf 7852679251) (lf 927831143100301328)) (node (node (lf 51131384569877) (lf 7527136373262611120182) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173398221003) (lf 8117396146029278461990) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8389615707) (lf 6641512492847125954576)) (node (node (lf 3825541129) (lf 9298122895628379537484) (lf 3825541129) (lf 3825541129)) (lf 66526426882121) (lf 3211529) (lf 7084252369413516525592))) (node (node (node (lf 900803498022609028) (lf 7527136358968959959068) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339772715033) (lf 747672307484426248) (lf 31339772715033) (lf 31339772715033)) (lf 108807751488355205353373736) (lf 3227993)) (node (node (lf 10268893331) (lf 1080977167783411752) (lf 10268893331) (lf 10268893331)) (node (lf 1646725) (lf 1098979471933243404) (lf 1646725) (lf 1646725)) (lf 13724936103172250681444) (lf 131952334995496)) (node (node (lf 86441664369572614215221262) (lf 9298086856935755857978) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 828760191998033970) (lf 131405532717255) (lf 131405532717255)) (lf 14020102025499227619388) (lf 1080943082922639376)) (node (node (lf 1433745) (lf 9298140915524447191126) (lf 1433745) (lf 1433745)) (lf 1810525) (lf 3490073) (lf 1116976278524985368)))) (node (node (node (node (lf 1089541) (lf 7527136356769936703512) (lf 1089541) (lf 1089541)) (node (lf 8929061901273685835922) (lf 115455096930316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2097372) (lf 3506479)) (node (node (lf 9731956871) (lf 8043744272225569259548) (lf 9731956871) (lf 9731956871)) (node (lf 1116998273120780468) (lf 747672310840082440) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 2072817) (lf 3482023)) (node (node (lf 101715631349909) (lf 7084369478396991160372) (lf 101715631349909) (lf 101715631349909)) (node (lf 1646665) (lf 828743701202665492) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 981886984287633466)) (node (node (lf 10805813393) (lf 9150548936441364922432) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668972421186) (lf 9002902921859335503928) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105583) (lf 9298023783451228373008))) (node (node (node (lf 10134560903) (lf 9150566928849641881624) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740181) (lf 990896932522786854) (lf 101716973740181) (lf 101716973740181)) (lf 133056612319394) (lf 3522881)) (node (node (lf 5570207763) (lf 918834384642424872) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 7748524298456525225992) (lf 68723570860085) (lf 68723570860085)) (lf 16040714415) (lf 3539325)) (node (node (lf 12550627475) (lf 9298077846437966217268) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 9003001981259928535060) (lf 1663051) (lf 1663051)) (lf 136905775456441) (lf 981896879892283468)) (node (node (lf 10847144912192706764806) (lf 8043744296414825070664) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 2007189) (lf 1099005860212703292) (lf 2007189) (lf 2007189)) (lf 2105597) (lf 9298086833846011674640))) (node (node (node (lf 79791760605869319544422404) (lf 7527082315773431414812) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010591510958326464662) (lf 111057050468426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781927) (lf 3211601)) (node (node (lf 10268876947) (lf 927851479636181032) (lf 10268876947) (lf 10268876947)) (node (lf 1564847) (lf 828753594659684364) (lf 1564847) (lf 1564847)) (lf 16577896691) (lf 783715955561054232)) (node (node (lf 87971467575444) (lf 8043744286519220420662) (lf 87971467575444) (lf 87971467575444)) (node (lf 1679437) (lf 909818389160493094) (lf 1679437) (lf 1679437)) (lf 16980599019) (lf 8855121781696298680336)) (node (node (lf 58827831894059) (lf 9298239989218691383372) (lf 58827831894059) (lf 58827831894059)) (lf 1549287205854838808) (lf 3178765) (lf 9297861658262689251352))) (node (node (node (lf 5033517067) (lf 9298023790048298139676) (lf 5033517067) (lf 5033517067)) (node (lf 35737953542169) (lf 74772696367112) (lf 35737953542169) (lf 35737953542169)) (lf 136355549880550) (lf 3490139)) (node (node (lf 12282159251) (lf 1135024762163740712) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 127550328635404) (lf 47834058006599) (lf 47834058006599)) (lf 16712114419) (lf 837765199141748782)) (node (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 130855776862350) (lf 97862440943666) (lf 130855776862350) (lf 130855776862350)) (lf 139105067245789) (lf 7379508356586416799760)) (node (node (lf 1974417) (lf 666607515869544456) (lf 1974417) (lf 1974417)) (lf 68725718491165) (lf 3522845) (lf 9150368770466037219352))))) (node (node (node (node (node (lf 155659) (lf 9150395792063801491480) (lf 155659) (lf 155659)) (node (lf 11289920815357093109778) (lf 74772696784904) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 16980353243) (lf 3227941)) (node (node (lf 9887580933094851559428) (lf 8855337961075482624028) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953443865) (lf 6567707497755597504520) (lf 35737953443865) (lf 35737953443865)) (lf 7449960523) (lf 3514795)) (node (node (lf 1253401) (lf 1135039055815114792) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 747678906030800916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104933028021) (lf 981880387217866798)) (node (node (lf 1564823) (lf 9150485886046581620800) (lf 1564823) (lf 1564823)) (node (lf 7583948873) (lf 1098976173398622258) (lf 7583948873) (lf 7583948873)) (lf 16980549853) (lf 9297969740255699828752))) (node (node (node (lf 106501) (lf 9298023787849274884120) (lf 106501) (lf 106501)) (node (lf 4094074931) (lf 909808494965243924) (lf 4094074931) (lf 4094074931)) (lf 843877) (lf 3506487)) (node (node (lf 13892968591) (lf 1116988373152940072) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 828737102253850632) (lf 67623924949035) (lf 67623924949035)) (lf 7584211023) (lf 3375481)) (node (node (lf 828746454143238280) (lf 8855301945472603127860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964745) (lf 909808493555843092) (lf 48933166964745) (lf 48933166964745)) (lf 16577650871) (lf 927847087293972544)) (node (node (lf 1581217) (lf 7600977402648716738632) (lf 1581217) (lf 1581217)) (node (lf 14698602707) (lf 8560280143281303289912) (lf 14698602707) (lf 14698602707)) (lf 2023663) (lf 9150485859658302554128))) (node (node (node (lf 11208417415) (lf 900805692213231644) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102578) (lf 1098976173398679602) (lf 134152768102578) (lf 134152768102578)) (lf 7047274567) (lf 3260743)) (node (node (lf 12013723795) (lf 1080966172666970152) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 945830694444744712) (lf 68723570810909) (lf 68723570810909)) (lf 1974511) (lf 3539327)) (node (node (lf 1286173) (lf 9298239976024551850036) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 801731997163995174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1153058410315284712) (lf 981902377450422358)) (node (node (lf 1035923583015338118) (lf 9298239987019668127816) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 65426780905495) (lf 3162371) (lf 9150566924451595370512))) (node (node (node (lf 110511187370117) (lf 7084387479601361141788) (lf 110511187370117) (lf 110511187370117)) (node (lf 1515577) (lf 1098993765584724050) (lf 1515577) (lf 1515577)) (lf 66528037642313) (lf 3227987)) (node (node (lf 12147990677) (lf 1135017065582231592) (lf 12147990677) (lf 12147990677)) (node (lf 11806492703664705601568) (lf 828760191729549324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577880243) (lf 1134996726765027356)) (node (node (lf 270363) (lf 9150449853951027707962) (lf 270363) (lf 270363)) (node (lf 1679563) (lf 1044926379995103270) (lf 1679563) (lf 1679563)) (lf 16846250203) (lf 7084252365015470014480)) (node (node (lf 25841409253391) (lf 9150566958536455831630) (lf 25841409253391) (lf 25841409253391)) (lf 104576584825608357357895706) (lf 3457297) (lf 864774695634141208)))) (node (node (node (node (lf 1204357) (lf 7527091320773662916632) (lf 1204357) (lf 1204357)) (node (lf 102816485367955) (lf 1098953083654496264) (lf 102816485367955) (lf 102816485367955)) (lf 2072797) (lf 3162407)) (node (node (lf 9887797112474236461060) (lf 7896125283639350624284) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 106115288719541) (lf 7453151213295266594824) (lf 106115288719541) (lf 106115288719541)) (lf 2056427) (lf 3211625)) (node (node (lf 48932092846089) (lf 7527109347266800336942) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007486189767) (lf 1044916484390076436) (lf 127007486189767) (lf 127007486189767)) (lf 2023543) (lf 864791194952532022)) (node (node (lf 2214830105) (lf 9150503900445091135552) (lf 2214830105) (lf 2214830105)) (node (lf 5167980561) (lf 101160975827000) (lf 5167980561) (lf 5167980561)) (lf 1007711) (lf 9297996761853464100880))) (node (node (node (lf 1220741) (lf 7600977376260437671960) (lf 1220741) (lf 1220741)) (node (lf 4094107701) (lf 1098959680724262932) (lf 4094107701) (lf 4094107701)) (lf 13060808272824844976194) (lf 3309885)) (node (node (lf 1140957193) (lf 900818886352863272) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688242) (lf 8560117987306438590472) (lf 137451705688242) (lf 137451705688242)) (lf 16175194343) (lf 3187075)) (node (node (lf 3959660571) (lf 7600959377255090946100) (lf 3959660571) (lf 3959660571)) (node (lf 7047028745) (lf 1098959680723976212) (lf 7047028745) (lf 7047028745)) (lf 66528305946681) (lf 1116998271643877440)) (node (node (lf 160532187643908) (lf 9150503904843137646664) (lf 160532187643908) (lf 160532187643908)) (node (lf 1810643) (lf 1044946171204288572) (lf 1810643) (lf 1810643)) (lf 8658067577) (lf 8043699229632225706000))) (node (node (node (lf 22541666230281) (lf 1080949679992406044) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 909835982755938374) (lf 1499191) (lf 1499191)) (lf 16040927463) (lf 3195211)) (node (node (lf 14161436819) (lf 918839882200645672) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 8560280116893024223240) (lf 532543) (lf 532543)) (lf 2105585) (lf 837759150552727568)) (node (node (lf 33537319477261) (lf 8855274924974350483510) (lf 33537319477261) (lf 33537319477261)) (node (lf 129206509478091) (lf 7453313359374526644262) (lf 129206509478091) (lf 129206509478091)) (lf 1153058410315186360) (lf 1135026963804553306)) (node (node (lf 2751782921) (lf 9150512914241415659596) (lf 2751782921) (lf 2751782921)) (lf 118211594469526) (lf 3293443) (lf 9298275985030361579536))) (node (node (node (lf 900799099506311300) (lf 9150422815860589019164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558569) (lf 1098999263142862940) (lf 35737953558569) (lf 35737953558569)) (lf 108807751488355205487820840) (lf 3359063)) (node (node (lf 5838675991) (lf 1117004865827602472) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 101160975794188) (lf 614467) (lf 614467)) (lf 9224480056519836713138) (lf 112161125400616)) (node (node (lf 221199) (lf 9150503897146556252218) (lf 221199) (lf 221199)) (node (lf 5302214727) (lf 101160975794218) (lf 5302214727) (lf 5302214727)) (lf 2072701) (lf 918813493921382416)) (node (node (lf 16040452263) (lf 9298276019115222040654) (lf 16040452263) (lf 16040452263)) (lf 1126020867820241050) (lf 3293461) (lf 963853888912687128)))) (node (node (node (node (lf 1335431) (lf 9150422813661565763608) (lf 1335431) (lf 1335431)) (node (lf 8929061901273753084066) (lf 105015708942348) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 778331) (lf 3162411)) (node (node (lf 3154239495) (lf 7896134290838605381660) (lf 3154239495) (lf 3154239495)) (node (lf 136902151184565) (lf 9002677715489687502856) (lf 136902151184565) (lf 136902151184565)) (lf 1974507) (lf 3408241)) (node (node (lf 84122774184073) (lf 7527172397661583638574) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035941177416278150) (lf 828743699323617300) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712130803) (lf 864793393975787578)) (node (node (lf 4362346521) (lf 9150512907644345892928) (lf 4362346521) (lf 4362346521)) (node (lf 1513252360850833424) (lf 891813887195267128) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 115457138689183988937637950) (lf 8043645186436697161744))) (node (node (node (lf 4764852231) (lf 9150512885654113337368) (lf 4764852231) (lf 4764852231)) (node (lf 4094074901) (lf 105014501015590) (lf 4094074901) (lf 4094074901)) (lf 1990891) (lf 3440961)) (node (node (lf 87970662170760) (lf 1135006070465789992) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222026781) (lf 990866690986704904) (lf 35738222026781) (lf 35738222026781)) (lf 16040943791) (lf 3416479)) (node (node (lf 10537361547) (lf 7600977391653600460852) (lf 10537361547) (lf 10537361547)) (node (lf 128106595147913) (lf 9002920916466635718676) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955258445145505848) (lf 981894680869027912)) (node (node (lf 160535408967684) (lf 8855365006862502707272) (lf 160535408967684) (lf 160535408967684)) (node (lf 2007261) (lf 127550328864828) (lf 2007261) (lf 2007261)) (lf 8658034753) (lf 8043708236831480463376))) (node (node (node (lf 79790579942186610048679940) (lf 6862999529118679597084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 1044943972181205062) (lf 101717107957927) (lf 101717107957927)) (lf 16040911047) (lf 3359055)) (node (node (lf 29139004497941) (lf 1116998268757737512) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581247) (lf 81369766199308) (lf 1581247) (lf 1581247)) (lf 7852679219) (lf 981874338628845584)) (node (node (lf 51131384569869) (lf 9150449851752004452406) (lf 51131384569869) (lf 51131384569869)) (node (lf 981897982156300426) (lf 8560118003799113007142) (lf 981897982156300426) (lf 981897982156300426)) (lf 8389615675) (lf 7084234350616960499728)) (node (node (lf 7046897705) (lf 8855419052257054507084) (lf 7046897705) (lf 7046897705)) (lf 66526426882073) (lf 3227913) (lf 7379400274593406222360))) (node (node (node (lf 1138699) (lf 7600923335263932383260) (lf 1138699) (lf 1138699)) (node (lf 66524279136297) (lf 828737101985054728) (lf 66524279136297) (lf 66524279136297)) (lf 136904835915977) (lf 3277145)) (node (node (lf 10268893319) (lf 1117005965339246632) (lf 10268893319) (lf 10268893319)) (node (lf 1679493) (lf 108856349261836) (lf 1679493) (lf 1679493)) (lf 13724918087124272316468) (lf 138549404860456)) (node (node (lf 1319067) (lf 8043744288718243676218) (lf 1319067) (lf 1319067)) (node (lf 130855776895174) (lf 7305739413381651562546) (lf 130855776895174) (lf 130855776895174)) (lf 114852675792889672658288700) (lf 1116971880478474256)) (node (node (lf 1974447) (lf 9150666044325327929434) (lf 1974447) (lf 1974447)) (lf 68725718605901) (lf 3391773) (lf 1134990677302902808)))) (node (node (node (node (lf 872488965) (lf 7600923333064909127704) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 6376062988) (lf 1482805) (lf 1482805)) (lf 1802400) (lf 3522863)) (node (node (lf 13892722831) (lf 9298239962830412316700) (lf 13892722831) (lf 13892722831)) (node (lf 1116998273120780440) (lf 8560036922513145774088) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1974477) (lf 3539313)) (node (node (lf 101715094446217) (lf 7084387492795500675124) (lf 101715094446217) (lf 101715094446217)) (node (lf 5973286983) (lf 8117396136133673811988) (lf 5973286983) (lf 5973286983)) (lf 16577880279) (lf 1080966176089964602)) (node (node (lf 1319069) (lf 9150566950839874437184) (lf 1319069) (lf 1319069)) (node (lf 12470404365078690807826) (lf 909828285704781880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105535) (lf 7527172381168909221904))) (node (node (node (lf 11208302727) (lf 9150666008041444212760) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 1044940128051331110) (lf 134702591025331) (lf 134702591025331)) (lf 7852597349) (lf 3547567)) (node (node (lf 5570453523) (lf 1116992771199516712) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 891787498916200456) (lf 68723570860061) (lf 68723570860061)) (lf 8855513644349823500462) (lf 3359103)) (node (node (lf 14698111123) (lf 8855364995867386429492) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 9003056024455457079316) (lf 50033081294923) (lf 50033081294923)) (lf 141303956283625) (lf 1080976071694614604)) (node (node (lf 100617059360903) (lf 8855419050058031251528) (lf 100617059360903) (lf 100617059360903)) (node (lf 134155184259220) (lf 8560235114981610897478) (lf 134155184259220) (lf 134155184259220)) (lf 17249018097) (lf 8043744265628499492880))) (node (node (node (lf 79791760605869320014209028) (lf 7600869292068403839004) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 9076653869361651925158) (lf 990902975072010314) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503777959) (lf 3244369)) (node (node (lf 12147925139) (lf 963880277192015912) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 91263491948556) (lf 1581121) (lf 1581121)) (lf 16846332147) (lf 89620666974236)) (node (node (lf 990879889489084564) (lf 7379562422871689527354) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6241755211) (lf 91265371176998) (lf 6241755211) (lf 6241755211)) (lf 16980599003) (lf 9150269686876188377104)) (node (node (lf 1342104577880973322) (lf 9298276018015710412876) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 1794139) (lf 3195149) (lf 783709901133512728))) (node (node (node (lf 13624369291) (lf 7527172387765978988572) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023605) (lf 990866690986311688) (lf 66524816023605) (lf 66524816023605)) (lf 131957033582792) (lf 3178845)) (node (node (lf 14429642899) (lf 1080983764853276712) (lf 14429642899) (lf 14429642899)) (node (lf 56630687899719) (lf 134148203708428) (lf 56630687899719) (lf 56630687899719)) (lf 136905641320629) (lf 864786796906020910)) (node (node (lf 1269911) (lf 9298276008120105762874) (lf 1269911) (lf 1269911)) (node (lf 1071970524325265550) (lf 1098976173398392882) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980599005) (lf 7527082309176361648144)) (node (node (lf 131954281660560) (lf 860268901815189512) (lf 131954281660560) (lf 131954281660560)) (lf 1567320846287716428) (lf 3359007) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 6863008534118911098904) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 102816619602099) (lf 74773166751752) (lf 102816619602099) (lf 102816619602099)) (lf 14832853149) (lf 3260709)) (node (node (lf 9887797105876965343236) (lf 9150485866255372320796) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023593) (lf 6789068426640514777096) (lf 66524816023593) (lf 66524816023593)) (lf 8255266891) (lf 3162467)) (node (node (lf 31337759285257) (lf 1135043453861691432) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217785703672605851654) (lf 9002758786880050085908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114357) (lf 1080959579020197934)) (node (node (lf 1564815) (lf 9298059838636526469184) (lf 1564815) (lf 1564815)) (node (lf 5302198289) (lf 9003056040948131495986) (lf 5302198289) (lf 5302198289)) (lf 1153060609606975708) (lf 9297978747454954586128))) (node (node (node (lf 172037) (lf 7527172385566955733016) (lf 172037) (lf 172037)) (node (lf 3557187605) (lf 945837291984273428) (lf 3557187605) (lf 3557187605)) (lf 876645) (lf 3359035)) (node (node (lf 1187857) (lf 819754091852234792) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 7305739390291907379208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584210991) (lf 3424633)) (node (node (lf 828750302635278472) (lf 9150449850652492824628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729259986953) (lf 81369766526996) (lf 57729259986953) (lf 57729259986953)) (lf 2039929) (lf 963875884313002048)) (node (node (lf 1368227) (lf 7896125307828606435400) (lf 1368227) (lf 1368227)) (node (lf 16309215443) (lf 108857557303356) (lf 16309215443) (lf 16309215443)) (lf 2023615) (lf 9298059812248247402512))) (node (node (node (lf 13355901063) (lf 918820090991149084) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319124) (lf 105015708975160) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7047274535) (lf 3293511)) (node (node (lf 14161207443) (lf 1116994970222805032) (lf 14161207443) (lf 14161207443)) (node (lf 11658900736126696767540) (lf 8560235080896750436360) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16175194345) (lf 10939293736)) (node (node (lf 15944730714125) (lf 9298276004821570879540) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 9002812839971183280166) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 9445854497302812360888) (lf 1080981569252753494)) (node (node (lf 1035927981061849222) (lf 7896134317226884448332) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 103367511432038939215052822) (lf 3187075) (lf 9298140877041540218896))) (node (node (node (lf 110511187435657) (lf 7379535384781250838556) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737953558581) (lf 120952655151192) (lf 35737953558581) (lf 35737953558581)) (lf 66528037642281) (lf 3277139)) (node (node (lf 6641530511650192507012) (lf 927853678659469352) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11806492703664705568800) (lf 1098976173398310924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846315731) (lf 95668450738216)) (node (node (lf 516129) (lf 9298023806540972556346) (lf 516129) (lf 516129)) (node (lf 14832738507) (lf 828760191729549354) (lf 14832738507) (lf 14832738507)) (lf 16846250171) (lf 7379400270195359711248)) (node (node (lf 61026049810471) (lf 9298140911126400680014) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825607806998102042) (lf 3490065) (lf 900803493189976088)))) (node (node (node (node (lf 1335429) (lf 9150404799263056248856) (lf 1335429) (lf 1335429)) (node (lf 133603213615283) (lf 81370235961356) (lf 133603213615283) (lf 133603213615283)) (lf 1810589) (lf 3309863)) (node (node (lf 1140973575) (lf 8855355975473992138780) (lf 1140973575) (lf 1140973575)) (node (lf 101717107974297) (lf 666607517547266056) (lf 101717107974297) (lf 101717107974297)) (lf 1925323) (lf 3309929)) (node (node (lf 84626873552489231146975240) (lf 8855274920576303972398) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127008023060679) (lf 1098959680723828756) (lf 127008023060679) (lf 127008023060679)) (lf 8121147479) (lf 1080963977066709046)) (node (node (lf 2214830097) (lf 9298077853035035983936) (lf 2214830097) (lf 2214830097)) (node (lf 7583932433) (lf 990893079265771576) (lf 7583932433) (lf 7583932433)) (lf 974959) (lf 7379562399781945344016))) (node (node (node (lf 1105927) (lf 9150503878454858579992) (lf 1105927) (lf 1105927)) (node (lf 3825639445) (lf 105014500868134) (lf 3825639445) (lf 3825639445)) (lf 1925351) (lf 3350935)) (node (node (lf 10035172900632860393480) (lf 918833285130780712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1126004372998078618) (lf 891787497708158984) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175194319) (lf 3219847)) (node (node (lf 6107144219) (lf 8855337974269622157364) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745161) (lf 8560181044298291658772) (lf 57730333745161) (lf 57730333745161)) (lf 66527500640313) (lf 1135012670153392192)) (node (node (lf 160535408967720) (lf 9298077857433082495048) (lf 160535408967720) (lf 160535408967720)) (node (lf 16443482323) (lf 1098989367538040892) (lf 16443482323) (lf 16443482323)) (lf 8658067569) (lf 8855355968876922372112))) (node (node (node (lf 40133852274697) (lf 1116978477548240924) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 945864779774967878) (lf 65424633258023) (lf 65424633258023)) (lf 16577798375) (lf 3244363)) (node (node (lf 7748434236364146507923) (lf 927847081589604392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 9003056017858387312648) (lf 516155) (lf 516155)) (lf 17248952553) (lf 864780748316999696)) (node (node (lf 33537050976269) (lf 9150422830154240180278) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410282221707) (lf 7748461264554416341030) (lf 120410282221707) (lf 120410282221707)) (lf 1153058410180968632) (lf 1135039058432458864)) (node (node (lf 7046766631) (lf 9298086866831360507980) (lf 7046766631) (lf 7046766631)) (lf 135254360342678) (lf 3350935) (lf 702645107438092312))) (node (node (node (lf 900803497552822404) (lf 9297996768450533867548) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737953558553) (lf 1099005860212703327) (lf 35737953558553) (lf 35737953558553)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 5838659591) (lf 1135019264605519912) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 990893079265738764) (lf 680003) (lf 680003)) (lf 2007157) (lf 113260637044776)) (node (node (lf 778267) (lf 9298077849736501100602) (lf 778267) (lf 778267)) (node (lf 7449731143) (lf 1044936275599491114) (lf 7449731143) (lf 7449731143)) (lf 70926889558077) (lf 927820693310341136)) (node (node (lf 1071961176664227982) (lf 8855419057754612645974) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1126020867820175514) (lf 3375385) (lf 981868287690604568)))) (node (node (node (node (lf 1335435) (lf 9297996766251510611992) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 108858027065356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778327) (lf 3326251)) (node (node (lf 5301985295) (lf 8043708243428550230044) (lf 5301985295) (lf 5301985295)) (node (lf 136901614280857) (lf 6789149491433807593480) (lf 136901614280857) (lf 136901614280857)) (lf 2072811) (lf 3441009)) (node (node (lf 101715094462613) (lf 9298077843139431333934) (lf 101715094462613) (lf 101715094462613)) (node (lf 1035945575462789254) (lf 7305739396888977145876) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16712130791) (lf 918836589504331834)) (node (node (lf 4362346513) (lf 9298086860234290741312) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052682756112) (lf 8117459206319666413624) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 2105595) (lf 8855301925681393827856))) (node (node (node (lf 4764917767) (lf 8043744270026546003992) (lf 4764917767) (lf 4764917767)) (node (lf 7852236853) (lf 945860936248999974) (lf 7852236853) (lf 7852236853)) (lf 1925283) (lf 3473729)) (node (node (lf 1204243) (lf 864791188308672552) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 1044909887320457224) (lf 68723839311931) (lf 68723839311931)) (lf 16040911055) (lf 3441021)) (node (node (lf 12550643867) (lf 8855355988668131672116) (lf 12550643867) (lf 12550643867)) (node (lf 15638012041) (lf 9002956945263654748180) (lf 15638012041) (lf 15638012041)) (lf 136905775554793) (lf 927853684363739212)) (node (node (lf 1368103) (lf 9150512912042392404040) (lf 1368103) (lf 1368103)) (node (lf 1810581) (lf 134148203937852) (lf 1810581) (lf 1810581)) (lf 8657969217) (lf 8855364976076177129488))) (node (node (node (lf 79791760533807327459983364) (lf 7084360458003596869660) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802102669491) (lf 1098987168514957382) (lf 135802102669491) (lf 135802102669491)) (lf 16040911015) (lf 3490127)) (node (node (lf 10182836929063844724740) (lf 1135012667535654952) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564859) (lf 1044916484389896204) (lf 1564859) (lf 1564859)) (lf 7986896947) (lf 1080953530431176720)) (node (node (lf 85837127663781805736280084) (lf 9298023804341949300790) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053955576194228362) (lf 9002839861568947552294) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8255135803) (lf 7379382255796850196496)) (node (node (lf 7046766601) (lf 9150566957436944203852) (lf 7046766601) (lf 7046766601)) (lf 66526426767385) (lf 3293449) (lf 7526974227183351070744))) (node (node (node (lf 2885787659) (lf 8855301932278463594524) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 74770817318920) (lf 66524279136281) (lf 66524279136281)) (lf 136905372803273) (lf 3342681)) (node (node (lf 12282175639) (lf 1080981565829988392) (lf 12282175639) (lf 12282175639)) (node (lf 13691846788) (lf 111055640952844) (lf 13691846788) (lf 13691846788)) (lf 13724936101522781798452) (lf 810743601377476654)) (node (node (lf 1319063) (lf 8855419042361449857082) (lf 1319063) (lf 1319063)) (node (lf 113813011087502) (lf 8560118010396182773810) (lf 113813011087502) (lf 113813011087502)) (lf 14020102025499227422780) (lf 1134986279256391696)) (node (node (lf 1581201) (lf 105014501302310) (lf 1581201) (lf 1581201)) (lf 51133398229021) (lf 3473693) (lf 6862972505321892069400)))) (node (node (node (node (lf 1409359877) (lf 7896071238244798824472) (lf 1409359877) (lf 1409359877)) (node (lf 3825639475) (lf 134148203995148) (lf 3825639475) (lf 3825639475)) (lf 17181671584) (lf 3162419)) (node (node (lf 11745222795) (lf 9298275991627431346204) (lf 11745222795) (lf 11745222795)) (node (lf 1116998273120764056) (lf 9002758780282980319240) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 2072781) (lf 3277173)) (node (node (lf 101715631349897) (lf 9297996781644673400884) (lf 101715631349897) (lf 101715631349897)) (node (lf 7047028807) (lf 8560117993903508357140) (lf 7047028807) (lf 7047028807)) (lf 16577880247) (lf 1116994973108994106)) (node (node (lf 10805780625) (lf 9150666030031676768320) (lf 10805780625) (lf 10805780625)) (node (lf 12470512451469747699730) (lf 8560199078488010473528) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056439) (lf 7600959357463881646096))) (node (node (node (lf 13355786375) (lf 9298275989428408090648) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1098983323579875366) (lf 134702322573461) (lf 134702322573461)) (lf 860261) (lf 3162439)) (node (node (lf 10134659219) (lf 1135007169977434152) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 9002902895471056437256) (lf 35738221977629) (lf 35738221977629)) (lf 1974385) (lf 3383707)) (node (node (lf 12550627467) (lf 9298086853637220974644) (lf 12550627467) (lf 12550627467)) (node (lf 58829979623499) (lf 828753594659717158) (lf 58829979623499) (lf 58829979623499)) (lf 141303956283577) (lf 1135019267223158860)) (node (node (lf 127005875364007) (lf 9150566955237920948296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1044943972181147718) (lf 1761367) (lf 1761367)) (lf 2105593) (lf 8855401004873196158992))) (node (node (node (lf 110510650499207) (lf 8043591149838238384156) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361651925142) (lf 1098989367538212938) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266164902) (lf 3260753)) (node (node (lf 10537345173) (lf 981894675969933352) (lf 10537345173) (lf 10537345173)) (node (lf 11806208975238779568160) (lf 1044926379994693644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443662547) (lf 783715955829489692)) (node (node (lf 120957017759898) (lf 7527136375461634375738) (lf 120957017759898) (lf 120957017759898)) (node (lf 5167996941) (lf 990883183661121574) (lf 5167996941) (lf 5167996941)) (lf 16980598971) (lf 702640709391581200)) (node (node (lf 1342130966160039946) (lf 8043744299713359953998) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 51133398278219) (lf 3244301) (lf 810731499300388888))) (node (node (node (lf 111061010333835) (lf 7600959364060951412764) (lf 111061010333835) (lf 111061010333835)) (node (lf 31339638497305) (lf 1044909887320064008) (lf 31339638497305) (lf 31339638497305)) (lf 136355080093896) (lf 3244381)) (node (node (lf 12282159239) (lf 1117012562409111592) (lf 12282159239) (lf 12282159239)) (node (lf 56630687948871) (lf 1044943972181000204) (lf 56630687948871) (lf 56630687948871)) (lf 16980549875) (lf 918829992434565166)) (node (node (lf 1269903) (lf 7527172407557188288576) (lf 1269903) (lf 1269903)) (node (lf 5302231113) (lf 9002902918560800620594) (lf 5302231113) (lf 5302231113)) (lf 17249050869) (lf 7600869285471334072336)) (node (node (lf 1466419) (lf 666607518017028104) (lf 1466419) (lf 1466419)) (lf 1567303803656044572) (lf 3490079) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 1106053) (lf 7084369463003828371480) (lf 1106053) (lf 1106053)) (node (lf 100617462112403) (lf 990866691188293640) (lf 100617462112403) (lf 100617462112403)) (lf 14832853149) (lf 3309861)) (node (node (lf 9887797112474236461066) (lf 9298059818845317169180) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 66524816023577) (lf 666607515668217864) (lf 66524816023577) (lf 66524816023577)) (lf 7181262891) (lf 3342691)) (node (node (lf 48929945329673) (lf 6863008546213539004462) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821732469624815622) (lf 828743699055067156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980549813) (lf 1116988376039227438)) (node (node (lf 855771900466610318) (lf 7600977398250670227520) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7583948817) (lf 891813885987225656) (lf 7583948817) (lf 7583948817)) (lf 1056863) (lf 7084387473004291375120))) (node (node (node (lf 10000343173) (lf 8855337958876459368472) (lf 10000343173) (lf 10000343173)) (node (lf 7852171315) (lf 81370236518420) (lf 7852171315) (lf 7852171315)) (lf 942181) (lf 3391803)) (node (node (lf 1140973581) (lf 837768490630152232) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550600218) (lf 828737104132898824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449731119) (lf 3449251)) (node (node (lf 828750302635262088) (lf 9298023803242437673012) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7047159881) (lf 990873288056471572) (lf 7047159881) (lf 7047159881)) (lf 66528306077785) (lf 981890282822516800)) (node (node (lf 1466531) (lf 8043699260418551283784) (lf 1466531) (lf 1466531)) (node (lf 16309248211) (lf 1044943972181000252) (lf 16309248211) (lf 16309248211)) (lf 1153058960071049406) (lf 7600977371862391160848))) (node (node (node (lf 13356032135) (lf 927827290380107804) (lf 13356032135) (lf 13356032135)) (node (lf 134152566751380) (lf 1044940129259290680) (lf 134152566751380) (lf 134152566751380)) (lf 7986798631) (lf 3342663)) (node (node (lf 12013756563) (lf 1135009369000722472) (lf 12013756563) (lf 12013756563)) (node (lf 11658900736126696718364) (lf 1044909887320686600) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 17248952553) (lf 89619861667856)) (node (node (lf 33537051025421) (lf 7084387493895012302902) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291233317385788735498) (lf 828753594928267302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153058410315284664) (lf 1135024764781297750)) (node (node (lf 8486322024707295297670) (lf 8043708269816829296716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 135804116164807) (lf 3219847) (lf 9150666003643397701648))) (node (node (node (lf 684626317392527492) (lf 7527109337371195686940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339772813353) (lf 127550328922200) (lf 31339772813353) (lf 31339772813353)) (lf 62129453998121) (lf 3293523)) (node (node (lf 1237015) (lf 963882476215304232) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 101159096745996) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846315699) (lf 102265520603176)) (node (node (lf 778273) (lf 9298059835337991585850) (lf 778273) (lf 778273)) (node (lf 1810637) (lf 1098976173398310954) (lf 1810637) (lf 1810637)) (lf 16846119099) (lf 9297861653864642740240)) (node (node (lf 11142328850567594819598) (lf 9150666037728258162766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 121510733439179) (lf 3178773) (lf 918817891967893528)))) (node (node (node (node (lf 1138823) (lf 9297978751853001097240) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 105014500835340) (lf 102816619585683) (lf 102816619585683)) (lf 14832738461) (lf 3326247)) (node (node (lf 3154255887) (lf 9150503880653881835548) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297269) (lf 8117233999950018412552) (lf 136901614297269) (lf 136901614297269)) (lf 16040943819) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 9150449847353957941294) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023109831) (lf 801722101559345172) (lf 127008023109831) (lf 127008023109831)) (lf 8121147447) (lf 1116992774085738550)) (node (node (lf 4362346525) (lf 8043708263219759530048) (lf 4362346525) (lf 4362346525)) (node (lf 7583899665) (lf 1044936275599523896) (lf 7583899665) (lf 7583899665)) (lf 974943) (lf 7527136352371890192400))) (node (node (node (lf 2617319431) (lf 9298077831044803428376) (lf 2617319431) (lf 2617319431)) (node (lf 7852204085) (lf 860285396503117862) (lf 7852204085) (lf 7852204085)) (lf 1990887) (lf 3375425)) (node (node (lf 9731956873) (lf 1080962874132037672) (lf 9731956873) (lf 9731956873)) (node (lf 137451705688218) (lf 909801896486076424) (lf 137451705688218) (lf 137451705688218)) (lf 16175194287) (lf 3375485)) (node (node (lf 6107389979) (lf 9150485879449511854132) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 9002902902068126203924) (lf 15638012103) (lf 15638012103)) (lf 113643749955258445950943288) (lf 1135012667535679552)) (node (node (lf 160535408869380) (lf 7896134315027861192776) (lf 160535408869380) (lf 160535408869380)) (node (lf 2007251) (lf 115454627168316) (lf 2007251) (lf 2007251)) (lf 8658067521) (lf 9298077826646756917264))) (node (node (node (lf 40134926016521) (lf 1134992876326158364) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 108858027212870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638257863) (lf 3260747)) (node (node (lf 1220629) (lf 963875879145439272) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 828743699054886924) (lf 516151) (lf 516151)) (lf 1990771) (lf 918823943845543952)) (node (node (lf 51129237020685) (lf 7379562420672666271798) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 828753596807315494) (lf 120410416439435) (lf 120410416439435)) (lf 2056315) (lf 1135043456478969976)) (node (node (lf 57727112241161) (lf 8043744298613848326220) (lf 57727112241161) (lf 57727112241161)) (lf 135254360244374) (lf 3178761) (lf 6862891440528599253016))) (node (node (node (lf 900803498022609030) (lf 7379562406379015110684) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 66524816023607) (lf 666607512983797768) (lf 66524816023607) (lf 66524816023607)) (lf 108807751456828358694338600) (lf 3178841)) (node (node (lf 5838921751) (lf 963883575726948392) (lf 5838921751) (lf 5838921751)) (node (lf 1679561) (lf 1044936275599491084) (lf 1679561) (lf 1679561)) (lf 68727597867061) (lf 119857706909736)) (node (node (lf 778263) (lf 8855364999165921312826) (lf 778263) (lf 778263)) (node (lf 100949364644899552838074382) (lf 111055640952874) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 14020102025499227619420) (lf 981863889644093456)) (node (node (lf 1581231) (lf 9150566962934502342742) (lf 1581231) (lf 1581231)) (lf 1126020317460381850) (lf 3424537) (lf 1080947480969150488)))) (node (node (node (node (lf 729663413244969092) (lf 7379562404179991855128) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8929061900174174208146) (lf 111057050353676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 778319) (lf 3359023)) (node (node (lf 9731956875) (lf 9150512887853136592924) (lf 9731956875) (lf 9731956875)) (node (lf 864792845495992472) (lf 747672308961034248) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925325) (lf 3457393)) (node (node (lf 88520954912905) (lf 6863008549512073887796) (lf 88520954912905) (lf 88520954912905)) (node (lf 1035945575865442438) (lf 7453313349478921994260) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712130775) (lf 927843788759089210)) (node (node (lf 10805813401) (lf 8043744292016778559552) (lf 10805813401) (lf 10805813401)) (node (lf 1728595) (lf 8560181064089500958776) (lf 1728595) (lf 1728595)) (lf 2105591) (lf 9150449830861283524624))) (node (node (node (lf 4765048839) (lf 9150548914451132366872) (lf 4765048839) (lf 4765048839)) (node (lf 7852171285) (lf 105014501244966) (lf 7852171285) (lf 7852171285)) (lf 1990819) (lf 3506497)) (node (node (lf 3422724115) (lf 900819985864507432) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 1098953083654209544) (lf 33539064504349) (lf 33539064504349)) (lf 16040911023) (lf 3506557)) (node (node (lf 14698127515) (lf 9150503893848021368884) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 1098959680724205588) (lf 127556839325832) (lf 127556839325832)) (lf 136905775554745) (lf 963882481382768716)) (node (node (lf 30239724216359) (lf 9298086864632337252424) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443482261) (lf 1044956066809086012) (lf 16443482261) (lf 16443482261)) (lf 17249050873) (lf 9150512881256066826256))) (node (node (node (lf 79791760605864921497911300) (lf 7379508363183486566428) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107859607) (lf 945866978798223434) (lf 101717107859607) (lf 101717107859607)) (lf 16577781959) (lf 3178833)) (node (node (lf 10182836931262867980292) (lf 918844280247222312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564855) (lf 1098959680723648524) (lf 1564855) (lf 1564855)) (lf 7718199347) (lf 1134996725959720976)) (node (node (lf 85837127663781805736280076) (lf 8855364996966898057270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173263995018) (lf 891803990382575654) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16980599027) (lf 7526956208386795044880)) (node (node (lf 10920940896786378440712) (lf 9150666036628746534988) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1549304248486510664) (lf 3326217) (lf 9150287705672744402968))) (node (node (node (lf 5033271307) (lf 9150449837458353291292) (lf 5033271307) (lf 5033271307)) (node (lf 35737953542185) (lf 891787497707765768) (lf 35737953542185) (lf 35737953542185)) (lf 1117024664621465800) (lf 3391835)) (node (node (lf 14429659287) (lf 1117010363385823272) (lf 14429659287) (lf 14429659287)) (node (lf 1630279) (lf 5906071564) (lf 1630279) (lf 1630279)) (lf 139104933028083) (lf 819750800632234030)) (node (node (lf 1319055) (lf 9150566947541339553850) (lf 1319055) (lf 1319055)) (node (lf 130855776895118) (lf 9002839868166017318962) (lf 130855776895118) (lf 130855776895118)) (lf 16980599029) (lf 7084360451406527102992)) (node (node (lf 1974465) (lf 74773166129160) (lf 1974465) (lf 1974465)) (lf 68725718605853) (lf 3490077) (lf 7084333434206809341976)))) (node (node (node (node (lf 73733) (lf 8855301930079440338968) (lf 73733) (lf 73733)) (node (lf 31339638579221) (lf 860278798225293332) (lf 31339638579221) (lf 31339638579221)) (lf 17181671584) (lf 3359031)) (node (node (lf 11745222791) (lf 837765192095219752) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 1044909887320309768) (lf 1531963) (lf 1531963)) (lf 138554573144268) (lf 3342709)) (node (node (lf 720660063086346376) (lf 7379562419573154644020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4899528713) (lf 9002839851673342902292) (lf 4899528713) (lf 4899528713)) (lf 16577781975) (lf 1135009371618508858)) (node (node (lf 1319065) (lf 9298239982621621616704) (lf 1319065) (lf 1319065)) (node (lf 12470512453668770955282) (lf 1044936275599753272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056431) (lf 8043681215233716191248))) (node (node (node (lf 11208351879) (lf 837755296490520604) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 105015708942378) (lf 134702591025301) (lf 134702591025301)) (lf 958565) (lf 3211591)) (node (node (lf 10403094675) (lf 864793387331960872) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 8560199052099731406856) (lf 68723839311925) (lf 68723839311925)) (lf 1657395039200723048) (lf 3408255)) (node (node (lf 14698111115) (lf 9150566944242804670516) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 91263491981350) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 136905641238713) (lf 1080977171206242382)) (node (node (lf 819750800901554310) (lf 9298140907827865796680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106587207) (lf 9003056051943247773766) (lf 48934106587207) (lf 48934106587207)) (lf 2105585) (lf 9298122862643030704144))) (node (node (node (lf 110511187370119) (lf 9150395794262824747036) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653869361651826838) (lf 115455096979538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908841) (lf 3162451)) (node (node (lf 10268876933) (lf 1080973869248479272) (lf 10268876933) (lf 10268876933)) (node (lf 11806492703664705601592) (lf 101158828195852) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16443662515) (lf 837759151358033948)) (node (node (lf 120956816408724) (lf 7600923351756606799930) (lf 120956816408724) (lf 120956816408724)) (node (lf 51132458688525) (lf 1044926379994873894) (lf 51132458688525) (lf 51132458688525)) (lf 16846315739) (lf 6641530507245635469328)) (node (node (lf 1342130966965346314) (lf 8855401038958056620110) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 50033349713947) (lf 3260685) (lf 819738698689347608))) (node (node (node (lf 42333143932939) (lf 7896107269240841109532) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524279119913) (lf 6124985639985762959368) (lf 66524279119913) (lf 66524279119913)) (lf 136355549880520) (lf 3277149)) (node (node (lf 14429642887) (lf 1135026961187029032) (lf 14429642887) (lf 14429642887)) (node (lf 56630687883271) (lf 1044946171204288524) (lf 56630687883271) (lf 56630687883271)) (lf 16443662517) (lf 927837191689322542)) (node (node (lf 1564827) (lf 7600959383852160712768) (lf 1564827) (lf 1564827)) (node (lf 7583948877) (lf 9002920932959310135346) (lf 7583948877) (lf 7583948877)) (lf 141304224719069) (lf 8855247882485865283600)) (node (node (lf 32439284441139) (lf 860278797419986952) (lf 32439284441139) (lf 32439284441139)) (lf 1810651) (lf 3178789) (lf 7527082313574408159256))))))
set_option maxRecDepth 524288 in
private def p17399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108234dc6390d352f761f8841897ab068420f4a8f83421072406c19b083d17c62f886368d8707d403746c1894e079a35fc18102491af60cf84208c2b18542fd46bb895a0de2359c16b02ad1ac600780668d5b0c241e746818aa21a02355c0cb09d2085a353c1a5183d1a8600f8bdc8c3f0f4c30f407184ea01c234cca8f10191a2e0d28c0a8d070b2c60341dd890e0772340c41317e919e6012868a8c7710fc5ea43478b6e2f9a172c2cb05c90c1e175834686030ba418042cf85d20c1a128c2cf04a1079e16881e686870bac1a142e185960b8216fc2cb05bd0b7616582dc873b0bb41ce430385d20c0a182c2e906090e66176839887430bb41d0439b85da0e6a1f1c41307c518e631d86388c3718ec30d41718d0605c22fbc6830bed195634186548c5b1a0c33c45e58d0617922f8c6830be1182631686088baf18b42eb40058d0200122f0c6810bc1199e34086668d2f1a6434b466d8d4e19b234ec6b30d6119de35986768c4f1acc31345fd8d7a17f22e5c6bd0b95194e35e86528c4b1af4312468f8d1e1a7233fc68f0cfd19ce34786728c531a3c314467d8d4219f232dc6a10cb51936350864c8bbb1a842ee46598d5a1962215c6ab0855170e35585c28cbf1aac32f45938d86164a343c6bf0b251a1636085928bfb1aec2c9442b8d0a10aa2fdc687085505c62fe81708b9717ec0b840058b9600122e1c5c300090a9616682a4854f0b3415343e588260f921f0c41307c10f1620a83c486df105c1b7434185d60d021a2c2eb06890cfe175833e873f0bb41cf44ab85aa12aa4b5c1a512d52fe622d8bf897fb121c6074bef89d22ff25f0c19b17d52f361668bee97970ba45f040bf85aa02fa0f6c2d903d918860d38bcc84b70b5c12d425f85ae097a130c2d704c10aae16a82aa85530b5415441c5834a07120e0c1a50381071e0d281c68423069c1084215834e08520dfc1a5037d096616b825884bb0b5c12e4219834e0862109c1a70425085e0d3821682c3069c0b0411785ae045a08cc1a5023117be35385ee8387116c0e146118d4e18422aec6a70c41155e023845b062d027e0d3855d0aae086204ec09f013a005a20ec40b083922de09e8bca8bab30c42ea87e504da22da2eac2830ba930c640b894f04e22322617c18f056604ac0aa4097827e025c0c345f98c7617e2255c55d055512a625584a9087130b616b80f504b11a9635386a4951f2a3c61687e304de1f7a616c28704ea22d2547c28904e60a144034a7b956a29f40a68a9094eb29d453d815102a629ba53dca8f029a29ea615c45108f129d65438a75029e2aca45dc03b004e019a406c8bb101930a628f830d079d309e28f83ce984b067c0904c23833e16e420e42ad85aa0ab2610c03b00cd254e0cf841c8c2b18b430a48bb92a60a0c13688ba92a7234c1388952901b20343f8826b1041307e404896a983b0044033496b80760712404c45908aa169a346c98b111e0acc4b545d5901209ac40b45cd8d1a135634085d4888f069422881c0849b111c26a824d085606e42e68686855f0b541574c1b85aa15741574c198b5613bc2b944b7896e12cc21c41df80ea077a60bc5bf08412b4e569810b020e2b3a569caeb020a2b4a60ac59d0b2a152a609c0f7079930460b9817b023d303e03c81de8c9302e401282370d16192406a45eb8d0217aa606c42d085e15a25e7c45b179d302e22885589813026c1bb42e785a617040d182e68d271ac43598692980f16bc1704c058c2617fa100c4d3016e0354100861d0bcd300e2ac85b70b4d2ffe2e08bfe980314e42a085a68ca3121c03c843f004619445ea86810c0d194617585e10ca230020eec07903b930061a1838701091876355861c97ff068c21044f7813602ca093c43909ee127a091c12302ea049a5fec0cb0751093e167824e97f7010405183168387069402381eb03852fe61298bce8c2f1af430b418582f2061405945f38d6617ca2acc5590aae10e25fbc1a503852f3e0d28bce97eb04b41f14bf3894a06dc0f34645814619125f8c49108712fbe2aa812f05492fb616a85650952169a5f5c40d08392fa601582f497cf14042c2416189d2032c10a415f82be05cc0b04be5850609c44a84be3887a06c25f0c449006e0c1a5efc139002d2f760e58bdb835e19ae02b85d18c02153635685d08a9315342cb85488bdb19ac35e85ec97b307540d74bd7804606ca5eac2350365045e291810104b9044e08b8113030d1aa626384c10b4d1a8e05c80d68d1710fc11b81b28ccb148c08083cc8c9706cc06b86498c0a17a634785e88a77192435585d88a6b14d429d85a68c3f03ac28681110a66095e2f886830d5101c616780e90a1e0944299861f0d7a1a8a037c071000e01ba08cc45104ae010c0e24115822a04640724115817a061c08a80e4817f159415540bd817e02f40c3464589720dda307c4b906f517362e6860e8c7f1a04322463d8d5619222e2c5c50c79184e35586128c17182c32545c98b9219922e3c5c70d15182e2e3863e8bc71aac30540ff8d32178a07dc0fb01fe005a5e9c0fd01f2005a5e8c0f301e2005a5e7c04703890b8e16582e2979b08e40608214978f05dc0be815c978b2f1c5e2822f043a2dea5e5c59b0b2a0aba5e3c22b178d2f262cd8595026a0ab25e2cbc5178f08d41118b76978b2dc41138b909787007c012802314dd) (ReplayFast.packedGroup 6 0x24760d48bc7004a016c10d82d705a613cc06a891d12a20bbc51b83d5129d2f1e05c80b7146a28b4517491d80b6086c279802501aa2f1c13a8a3080e3016c10d81a9004a06cc302868f0c0e17ac48e8071145e02dc2698bc7804a016c10d82d705a613cc06a852502060a6a038c05b043606a401281b30c0a1a3c30385eb0bfe197c22f82d505ae0b4c31d8a2d146628d43518649017213d4279839d0ada0aec1e98071128d2476276805b0352033c5188245145a28d43248105123a27fa516c2d505ae032c2748218923b0d6442a4861891a127a42ac33510a700a417a463b85aa0b5c26784d10432032c51a41a9943e016c10d82d505ae06a45178239047a03045188a3d043210fc267885303661814347863b09e5214e0118a0e8c7714ac51b42c5843a02120d4ca33145a0a845168a3300b6086c16c82d3141e008c03a84c903f602940d481df084a12040d986070c0a17843148085058a0d6430dc56b093d06a601186130bfe18ec0d44603876e28ca2c9c61b0b251046159891c84e701d4044421d8bba180a108c85510a60ad44304201864a110c01882ce83530ee451e4161889e0c5202dc2d505ae0b4c108805b145e084c0b08bc7193e137c51a8a1f1232229451e864902060a0c139405b8422166c16b85a505a6016c51e8227123222940d48a31050a151c0cb41a985ae0844169805b147a089c26981a9052e0a64081821d0236287c0128200843b14944ff801f08e1016e0d482d705a61044112821d194e287c51882970532040c08d85250a7e27fc51d801f194606bc16c82d300b5104610884111465245e1d98a3888230b5c16a8917076f0a845164273852e28c20d4c1a9087e28f20d4c1a90772287a0d4c27313fe084451b80cf030605e416b8107023e1f7c0d487fa84e710f451d859b02f200a419a8c0f05e9084613983b7042210f421f8ca084230b5c16983b7052e104408d8a1f042200940818ca501aa17a430281b284230b5416b80b5016e0844517441185ae0b4c1db829704e61494652818305aa05e44ff811f003e2f1c5178411147614fc51e843f09a611c6279869f0c1206ca208c01f146e0b5c16983b7052e040c1398525194a0b6421e832d03aa2f8c02dc6070c0213542e3805b08e2029420843b784e6166c2d28547195a166c0bc83b7083d32b665282d3146232ac0c18179024132ae655826b04e21ff2655c7dd04da22a2139cca505ae0b4c0cb8299146209bc13988a89953166c2d28542994f327c51782d705a6087411282271462287c51e82970532046c29f8a3713fe0cb451d4ca5993e28bc1118a32993f0b5416b8c9e994707541138ca1947614fc51e4c9f84262f1c26f8a1f046e28f264ec2d705b2326e01d81be99330b342a985fc89c7139c2714c978aa615d264ac0250355324e040818d02ad324627e84b6991f1084646c17706ed322e0cc815c8ba3007c0e8843f045e01642e881b0991305042b383ea990f16dc2808546990b16f42a3480d881a16f44064c838256154c1524c73834631ca288c52104c109462de842081df1444077825099032f4c00b820704b914c613a80e90a1e0942064c50d0a61031606480c5030d31fe071815892eb154c2a889749383064c15f85af04f20b824dac5af0aa20fcc62d47a38f4631fc4e08387136931fe1c2838f13cd1e8e3e387b707061e8a63dc4b901460de24a0c0ef12810a9e15386278c4e18c206fc0d901be005a63cc3a3079931be2f7810c98bf034c0c58154989f15442ba4bc7818208424bbc101079d251607b83ce92831444127493f8b2a16641f6817d06ed24de2a9855112ed17e62fc815690bf057c5e3815d10be02ca0cdc19b18bd217e013805d0261065e42f8c3b032d249662782e490bf10340cb45e585aa31ba0cbc197186a102c42f8c79124a063c4a285af05820fc462d8551127d065e0cb85e50f0316e420c45e58816065e3c08c79124a217c4a282c1032e24dc1c685e51281065e3c08c7b032e250463ec5bf08310d261a4841b083205cc2ca83ec832f0e3c0cb4c7b90be31e4492818f100618dc2fb82c107e2102449b808102ae04b449fc3ff127d31e60fa878118f207dc4a04c79871a24dc0d185c1181d2a3e2dc8a8e97d7066c2df8bea98ef18b41f14c7585c6055c630c5f70c6d104625e81fa841f16e420841bb8376083c00b413382563182098c1310266005a630c2bb18c131ce2e0841e98e3146c2d34c6f8ac20ab4271c4e30b4d31b62378c6b8b8e1802034c03d00d131a62b282ae98cf068c632c5b90839200e160880298c7168c0f64c618aa60a9a62fc5bf083d31762d78c5b85c631662ba8c578d3a18c262ac1fd0549314e2aa833b07c531461708c4f8be20442626cbd304bd312e07a825c925f16b41fc812d0aa20cec2ba892f07c517e62fc86b8989304bc1f14c4782ee060408f4c4581ea097a621c03b17ed31062288bf6916303ac08848038b5e0b8a208c19b0822107a359c5bf1815179649289450b5e217c0c782e30c6e17dc2f283f90b7e22c435e880303f21e04040804b0d6602b261fc45b062930f62078c3b8336106a61cc17d016530de2048c358342106a619c12d07ee15441f14c3187e2106a60fc19b081a106a497c62d0d6d065e177892e82b7065c06e815a981f102420f4c0b88121062603c18f17eb16d41714be78342)) (q (ReplayFast.packedGroup 6 0x120e08785f105c1120601786a081cb0304072442b86d60d7a213c43d17b10f7e21e81ae8237009c08d839f807601b21cec43d17ad0d7e01b844906090cf662b857085ff140414e42fd8a0e161217dc5dd0ba50b7e2da82de85db315c2b94161891a0d420a5c50d01d616cc14382e50c6617bc33686a502220f1419285328293159c0a082ae828b0b0415d881081db16bc2a88c5a81ab011c61f40898b76152a03fc173187100ce2de8bd4800b006417e8427087e01fc325823709a200a417686790c9217fc30386050cbe17ac347839f073a1a8c27a84f3082603ac0a48145029e16ac2a880890a1a15d435a86b70cda18b41e283e300ee00140198a0302e102262f5866701aa0f4c1ce407f85fa109c21f84d105e200a40158019000e01fc2f481b30bfe181432f868f073a13cc1de8a8d077e149c5448161152101fe213843f09a200a4015801900fe2a1411781b30c0a1a3c24084f280ff0024015802900fe0bf4213843f09a20bcc1788019001a002c0038089035e17fc30286010cbe1a3c2e3839d077a2a341df8a89062a11042278a910a4e11ac278808d897a186a044c9fb011210e427381c505f629fa044c9f913fa10fc26882ed08820bfc1ab8a8b00ee0d7c10d81b3150e17fc30386050cbe170c21585e10d1e0e7c1ce8483090a13d4279833d07be03b42b6850d01120214342814b011a05c21afc441085e085c14f861515010bfe21f84d107b60e7c334860905fd0bf6015802900fe02e421382fd005600a405c843f09a20bcc00c81b3087e181434784f506be13ca240c52b15190d7e2b5849f151a149c2648a9080ff109c26882f1005200ac00c842d00fe02e421f835f0c0a1a3c54682fd09e61494293847d15210d7e21f82fe85f70734548847d08f61314600407f884e123426882f1005200ac00c800700fe2a2c21f807705f617fc17fc1b305fb08d454342fb885a1204176865f0856170c1ce83bd05fe28e203fc42713fe10fc11b848d085a120426882f305e2006400382ed0cd21a7c2fd839d09e60ef418a835f05fe0bf417d867900fe268c258837286bf0bc4003842d077a0c540148abb07a619221a2c07706be0d122f4c227046e2a0a213c0290bd22b040158a9301720bcc00c8009091a0d5c1ed8a2f0cbe0e7c2138a9c945f00a40158a930172006451d8a2e8bd300a40158a9301720bc400c8007147a2af45648acd0bd228be2f380d7029a2ada2f4c07701720bb432f85c30bd22f8c2138a2e97c702e454e4bc788520e7a55ec0b9087a2a763258ab6947b00a40158a3b152528be1ce83bd077e28ba51dc233156d17a6228844f153a00dc55e45df81ae17a42ef4a39862a2a22044c43f046a02240d94a378a4e0f5a325c233029a192a1aac48d06a928d663581ae9467110c1928031060906a622183250351071612981c49463110c192846e945f0c5455e461d84a60852101c13d055102ee05d8223040606cc30e85fe945b200c2e5862e943f063c63a4a0f8176135c1cf4059820e01624ffc6090cf10d161ee8344922f0cac221803108da015c1c38304835300c448b405b8352016c64e818505b20b4c4fac49b03f5254602b85cd08d90d0e03c848706d60d0a4a7c44308d9182e30583428ba30b64169818503f5042e08585d08c2b121c30a8bfc923b10b424f491786d60c12488c2d505ae22960608218819303ac064872f84ae043a31dccab1149188e21985088c071764041453180ea0212269c00705e911d62438342838f086c14b41a980b6071c17a8c9d03510ede2e48642875b10f46368be2835306a416b82d9088e0cda164c417012a05c211ec0590a9a18040d741c785ae0b6400381be80ff17fc30385c30bd601fc06b41a985ae0b6422d8047038d05fe23a854280b7166c0bc841f00b60ed450f409380ee022630385e101110246221830080e300f418a405b978e024451c80930c0a1a3c02d821b004a181c2f580d7035201c40bf8a3c80e301c402d821b09a613d41608a3282ff00945e3805b0436024451c80930c0e17ac06a80d70bfe18740388a37021228c411d8a33145e0acc10184d7075a28d2049c02500b6086c0d98679087a28f451d809306ce2152049c9ff004a033c02d821b030605e416b82d3012610f451d8c9503a228c429f811f0535024e02d821b036502461f8809280e328cc11e80cf05aa05e40bf82d300e228bc5078159029a0edc4314071859201c451d843d00b6086c11e80250366181c2f58bc701ae14c451e8071147610f402d821b047a00940d9860705760242164c2d50a6228f40388a3b00b608ec51881d3059114c60388a3b087a016c10d823d004a06cc30385eb019e13b41238a2d146a1a8c0a68a0e847b01c402d8a1f047a08fc51d8531147a134c21e821b141e008c238453180b608fc51e8527146d08f611e8071147628c40e982d505930b4c45f423d80b60b2411e8603145d0b260388a3b1462074c2cd85a505a628f42a2852911a501c603881a9887e28f41d980938b3605e420f40918bd6016c10d8025178e035c06a818b13ea0b5416482d705b20b4c282850713421cbc4b28955122214c409580e90c4605c40498091000901c60388a3d00b6086c0d480250366181c2f58bc701ae28cc0a8891680e3134c02d821b035200940d986050d1e181c2f580711239134e269863b145d) (ReplayFast.packedGroup 6 0x2d65358cb308261054246836317d20c641d88a63143a02341cc8a0f099e290c0d384390432322405a80e319690866209841506a2273c187851f079102d62098a63141e290c20a8399099e0e6c05a8219149219940a9888a811b105c20986610cc6196433e8391011a0fea65ac413082a0e6c1cc8a0f016a133c10b8a42996728741b083b514d532c608183d914d10c0e20b8415005a00f41818a54995f0ca45344cad8036015a4a9c5bd12a5325616b85190b4d116e2498438808f011c22d4c8d991a106a602c19f083527460bb837888b7116c18941dd957e29f454f843f0046077460281b290bb138c1094471887e11c2272c3f907e62172270c4e107f20fcc44c44e1939e27441fb888a81a3139427085a680a7014c0688c9489b720943cd804b11ad136626d84d90b4d1b0604a86c0995714542898438988b125421c45338a1a0f4c299429185223112653c40b0831329628b85428d5b0c24356818106f1005600a83569947145c1e74ca18b7a106222bc4570b4d22be23188ae92ef06940f6492b92ee24ac3bc83830ef924ae1c78387125525de4bb892c98c7318c1304593832a0b8a0f3c41705a2129c2c981e6849f00f403541698c6618bc2ae862502d2093a64fc5950b3a151a64ec19f04a10cce227833308f52ff6216848b180211e24fcc17b030201f24cac2b5107d257e1b3849e90e721cc4af82bb1329226e42088d5057622fa1e2c2b5113509d613a83c4883b067c20e41b1803e06c24b4c5bd17cd230629189f88c7f116c31f444b8982112a416cbfd118220b44c548c1850a0a2440c482d850620b2422c8c1108922364c4896905662232460c8c10566232a641c00d002601b25adc4650d3517c65d981cd16b5044608885f105b931de0bd83ea98eb04f41574b61977207345b04c6d834213da34dc69b1779232646488e1050e1f9262dcbe9023d314e3f388cb04da22e2628c0e1024530fe56381cd153130e6553832b173d1a6e34d8b708297064c0a5447580f211d256ec1cb15b929c653881cd14f92a6e54d829a981f19245624bfd8fce23ac14388ca97eb092454dc253048d2a565fa8a9503a6072454d4a95952a2aaa5fac1d103aa072c5a9445588aa2fda0f5c45503d62fda54ac1cd15292fce22281cd07592a5e5f98ab5039a2a5a5f9c1cb03aa2d7a5f1c8d711be0dfc46c4bdb954e072c5a74bd785662f5a5ecc97d050620924ebc38311c9119e234846713ad2f5e0958a1e87c715541f14bc7887a1ada5dec5b505c92dc62da84be8a07140c2a24ac98b6a12fc34d8bf492f705d40c080b2913b0864123486b913a0ad4160886a913b2274159897a8f331d843cc4ac182f6060403e8bd082d305a415247778f320b0c3bb41b9806e06e23c3c0e302bd120e1e984828ec31d843b182bb0f0d2af61ff8c7290f305d420f47978816161215cc2b7057221e23b0c2b505821d8217ec59f0b32102c17e475b8912127a3a9cb13044a2dc23a8c7510eb61e5c14087528eb709e413d875a8ea3065c3bb82870ea12226630899e8f072224210475f8f060afc160875e8f071d9c15e878295770e144394ab782e6107a258c5a309620be22fcc2c10bf12a761028202933f16cc1704867856a219a4b8c2b312e1219615a886492c3026c1ba466b803e2f6a0d5c01f0cd606aa491c92306560c7455d4923958e0c7c5de46a18d42248a43ac99f10ea0aec4b04a8d97222c4c1148b7090db0ac415e82bf10d9120e07584828e5f1cbc299444b889611ea545c18f057a0b82544c42f086612ea097c417025e155433b4a8384f2065a540c175079929fe09582c881fb097412d80fd17ed291e10282ac8d0f06940d3825a8cef19dc3434a3d889611e251dc01f0cd6109a258c30914750be625a84b084af0f4c0c882f8841b0834156410f84ae043a241c19301a60af424144e9834e13a421c4a3b874a0f2251cc3a50cc928be0cf8c168d1f03ac34742f9809a0be2501c10104c117b62cc85a30a8512160188201090a015a2b6c17307d50be607582f90bda044217cc3d501d60be21e2c0e90ad90be617c850d0789022e018808b129d27fe063818693f7007c2138325006219aa4fcc10104bd25de3bf8385127522260ba83ce90bf063c40fc2c10d051ade01186b70a61200e01180010d6f08740d745f9825a17e462746b5804a06ba353c5ef01d20432351c82512fa0a1c4d546a1903e0a044ce469f8512207a347c19318a119463f7890107a623d231fc04717ed1836004800f00d900e601d803904c11736306863f1795022e2e68056810f038412440018116000404344d7833205621eec5af07b902ee26b80ba81930f4c06441bb834e06ea1e8c35d0ca1052e1e8814a8d0b327435344f5889613d20d8c43d036119b601181ae85930b44164412f825e314a333c2d117e5192e15d8c828c37102420d4615831e200a2fdc5fb0c2a1c7c15986e28c2b0ad416086de8bf71c4c39682bb0dc10f9e1f383568bd3066442f45d78a4625da2bac44b089a169a2b6c50f049d066e202819a89eb122421c40418082061a04cc1990132061a279c05b039a0724523410f8326043a278c1a508b61562258c4b108710d26200834887bb0fcc2a88c4f136a1adc0b18c76868b0f745e3834489cf2224177887c898b19e460281dc884f007c21341b183aa06c2242c5d70c8d))) (q (q (ReplayFast.packedGroup 6 0x123400a416d882e104c0b681670b0e263c44a87b3138e20c44f189e5050e0b046498c6105c1005600a843881230a1c1ea809080d3104c20a806906960cfc4f8434b97fe10542098069132e000c2c88167061e16fc4f68c1f11320b045644333882a104c60f88990582162c0b38c5c861f2ffc20a8413132e10645f38be107e21eec44c82c1061e17cc3188614861f104c20a816d1926302c4e7406980d20c3c184841708260ccc4f2833f8b72329a199c41700d20c3c184841306660bbc4e34333882e01a418783090826307c44a8bff131e0b0419981a10f6605b42c3808107f2287a199c4170612104c60f889517fe263c2c58167083631941f8839b13c90c3e1838c1f17fe105c209816d02ce05d40bb81a1033e0f3c65185970b4610646538c0b06f20fc44f289c7131e278c41888950f660b0414388891925086621682ef18ca127a068c417082610540ba81771852277418584b506f101a620b8413082a08640688409180a106420d85970b3216f42df817503420c3c0348477089e309c1ca40698006299c194831b05e628240348a52861f105c2098415137226c439983a5079e0ddc18781b081a3104c06885bf06060684183c3ab0835034610c8bff0826105420c8be717c2108465383f1060605e41998307095a03441bb837906960e2c4e78739067d0d2e0688413082a1b4c3dd833f878e0c3c5f885a68667104c0b68587130226fc4d388810f3e0b040408a1e860f105c20989c707161eca181c30313760c1c4d3430386061f041c487aa86070e2c1c789d2843305dc20d84210b7e102420b841304320c0c4d889a701360c1e1c6879e8607105c2098389071e271c04d87aa8433105c20989e11376274c04d838b0f8106c61a5843882df157c2b18438816b12b41bb40918b1e059c0b785870e5d023604d837880e3113428d8438803307c431f400380320d64001841300e20d9c1b18a1b14ca2964181864f0b9219fc1fe80b5029e297c1d88a2680e3006419383590006104c1b38363067e19bc338863d0cbe19f405a80710606296c52b83fd0762053c5114071860e285a00cc3b70032286c001807110a60cc419f866f0b8a024450a40718006286c19f866f0cbe02d450c800314360cfc33a8609076228340d889f680330edc00c800310a60cc4038808d04320eac199866f067e293c1e58a5e8667171432f8091016a293210cca5104322992046c417082610541f883610776023439c89c7139e12c44e8841a811b105c20a83a707461cdc4e2841b05f22742038c8530662000c1da83b100e20d841998341011a02d45268a5f0433024410c833e80330edc001841700320ed41d8807106c20ccc1a0808d016a280452f80ab067e0e4c32d86708683122c24683e880e32994530833f074202d200cc3b70032000c1c8807107b20cfc5328a27075606c41a08a5e87b319bc33a865f0c1202d41ec83ab036228a21ecc1b1144901c65028a07067e0eac337807114010e6e1608c5c87230fc41b08417082610541dd839107361cdc4e289cf08320c2c1d3893f07af123421c439b882e104c18483a3138d0e4620984150721006622f80030826105419b82f517d2002400c83d707b20e6c1f8836107220eea1ecc005016a19a430481b08737104c20a839b134a269c1d183ff14c10f5e20a89fd14420754055848487370f5c1ae80910c8e182433c8a29144a0e6c51143d794a22854526835d0736292a183ca11082e104c03c8487060d0f2e04886430b9202d21dbc31906560c9c4298a04873300f4198806c872326941d189a6868301c42ff433f882a28da0d8c23703610c0e20b8413068102d62688413082a0e62038c4d10826105432f83988007000c18c807106b2214c19f400380e20d640018a2b0606215405a8a0a86070c0c5058003145602d61c88a6314d2105408383d9016a0e8632f866e87230e441d58a6a873712341f34391872201c2181ca6d00e20d640018a2b10a60c0c53183ab14d60e461b08a1c86070cc452a8091076e02d210cc6730c8501c610c8003145601c450583030cba19cc20a8a69020e0f62181c0711416086420b83a1072501c610c8415005201c432b865d0b8a19cc181839b14da0cd41c8439b843201c432b85c5060619743398029082a024452a8331072332c40364091882e105404840718432105c1c88393097a02940388a6d066a01bc64e847e80e3086420b83910052000c515841500e20cc45348a5508860c0432386430c1219cc1cd846507ad0e6e21e86b4868301dc1a0421984320cfe6578a0a843328740018a2b067e197453483190052105c193831b14da086452a433f8826172433f80b514c60eac535814f07f902d6209841501720e6a038c41708260bd450e836706c629ac52e814f00ee0ff41a0863d0cf5000e015833f14da29a4038833f14da29a465980b514ba000c3378657082e10541c980a507b2040c1d08a0b066a01ba1d0c0ab143901c618c8caf0636282c52a83b100e10cfe65980b514ba000c33786570bfe105c20a8a69064e0f5c1c8846108ca19b450e4003882e104c20a863d0cbe0cfc1a0842900060e841d88a62816b0ed405a42018b8a08021cac37913b90cce20b8413082a271c4e78be908360c240ba83ca80e3113c038803d08fa01b4127c5171825086610c8395014a093a10cc4bd0665) (ReplayFast.packedGroup 6 0x1be4048870307ee198216fcbff0df630bc1fc83f70dfa1c0c1a486ff070e12cc364426f83fe2ffc37d81a7034a098c12280e10db20a1c13682ed0e0d04d60ff81a7026a098c09d82430de904ee5ff86ad0df504d616f86350d2e18c434e87050e1209bc37a8bff0df604d437c82b50b6a1b9409d844c85bf1c245ff86fb026a1be415a82df0e091136406870684df07fc0d384ee83ff2ffc37d86a70e1207fc16082b50dba04d437c41ff8e0a1a9c0ff870909da2ffc37d85b504de1b7409a86f90aa615c435c863905be069c13180e304810bb622686f684df1a9c38484ed17fe1bec13787030ac615ca137cbff0df61c1435381ff0e1213b42da80910df2154c13782ec8ac71ae431c861484df024437c855317fe1bec0c785b505960fe437e83490a0a1bfc38384170946158c37b850f04de17f4317881e8ac72ffc37d82cb034e069426887010a1a17f4317885f0cde098c61686d883ff1c242768bff0df610dc0d381a50dea142415f85bd101a1b740c786830c5e18c4312869d0ae61c0c04883ff0df2107c32581ff02ea158c37b457387ee15ca341cbff0df60afc0d381a50d06270413182650db230b437b4135834e04d2356c2770dc91a9e35385830afa107a353cbff034207ea277c0e3048d12c60d384b08123050404844b3834230c21a3c4b303d904ee27784650275027e1a3809f048d1a7e222843d039a11ba349c02900d519fe15f88908cfb0aec493467b96b20d7456d4091834e02422ddc18f031a1b320bfc5bb02fd140e2db85028ceb0b2c0968a2c825f0b342d8812e8ce7064c5de412f894604ba338c27d0512065a176c2ed0c2919be143885e8cd305cc15745f9831e16d42fc4429858210a2331c2c118be31844e04661831e04b40aa45738aa216bc2b9465d8a32321232cc6270c95113628c825a826b04d415444118cb21042224c20504b609642ce844c837311240dc44b5896a12c232dc1d515b910762dc841c8c1f028c307465985820842208c21110da104232bc289050a208a2bdc5810af6169a327c2050539190e15a8c9684d309e413488b48be71a9c31945c98912122c2d34281850222a22c8c22f04562ed22c7c49708710ede32283b6878b21d41e28869058225e21e2c2b30789162e16189648b13171c1c845878daa0e0439f45638a3209822afc07701090c361868a390871152e5a7852716a914ce1b288608a37160c24f451792d2327403344e18a2e0f3226ec693097d13462918a02876f0edc2ab44b5844e08d411b8b0e896312c4112823316f512c6595822316210a4628c8290895b0acc603448582560aec0ab446d83aa27ea108c21110da0ae443141e983d22fda230c1790306047a226c17b055910a62d7812d07ee287a201c51d04be0984104829c854f0acc603812b054d08362b0820c87fb16b464b43fb8a32152a1f5c2390539087624683568367008c0d9821d01050f9e1e5849e87b30a1434f43d790760a0c4ce43cf850620f21e5c42d08f10f265d2836b17510f1e21a849e876f19945e743a18a3209721cdc20704b10e56227832f08f9043e2d980eb021e14ca0acc13102b10e4e15d895c872311142364055820e0152187c0750b85059e05586b6827f10f40ea842718d628c209dc5710b1212fa068c4f90871000e00180d10276106c0b983af027d034600183b3082e03442098bff131e000c276858b02ce161c6028c3b083220c444a85bd0b72278c18789e4867b16e42018418827f0fac2ca841880d304fc034433382de0f5c1f6430f850e0b0419e899e81a303441c9859500060ffc20d8173072903461c9859700060e8406885b90b820c3c1c883330363102460240d187420e4c2c8841302ce10542df85c1076e265c4f680d11372118c34d40d1876e10542098743072616e41cd85990666186c20480d1036232321dbc3930b2e000c187c3af07660c3c1e643a783420e961d9841a87430e4c1d08413082a16f44f743a18726104c2de85bf13e605b44de8389071e275461b87c287370e4c2e085b90b7e16f41cd800309be165c276858b0826059c2c38415074227c44cb89ef074a30141f883b7074e098c1378c4b12b10ede209841505820ad444c8bc912e50e9e2b98c57133d0e9620a8413085e20d41d282ef06650e9620a841313da27bc4dc847707aa118c53343a18726000c26e8597079a05d409d841a8737000c26e83930b2a04ec1f5817308350e561d783ea872704ec20c4391882610544cb8287106904ee1d980028123159c15640038006024409d80030b2e0ffc63c830f82ea106a0b6c5990b2e1ab209dc003082e105409d83ff0832106c2df81a113be1ec41c7838d135e0bbc4e2413b80060d241ff833f083224fc2df886081230ffc20c40698276005a001c413082a0cfc0b689f1000627bc2de830e80071054209833f02da2ffc4cb806900060ccc2048c05077620d417780cf012226e2199c415082627c45ff8997183e1384199430384a2145c540416d867e2ffc034858b082e104c0b3858702da0f346098175083609441f8840d0606263c44a883113c6279414382c106973164170430382da0d2c03483cd02ea10842df83c908260c24181885318d90d2e03483cd02ea186a0b6c33f17fe165c2d1851708322f9c5f0842107e205dc0cf834b06ee10240b6434b8b2e106428f851b0812)) (q (ReplayFast.packedGroup 6 0x1a2c24f43459956151a181c03b18810bfe162839c85db05340d942e1885e11ea16fc6010b8e253a16ec63d0cbe0d1215cc45108f50ac62648478854f0efc5e542918522221a151c3bf06d60f041b6867707c90a46432886e828b05143e782b50fa109be2d78bd6849f0f4c347424d8b7a323a074c1770841016607480eb00b108a60cf811e83ff02042144041808a01020eec473087105060a08567148d01c61b1848d089e0cbc17a800700120c4c18a835706e201c40b786a90b4e11dc2db809c83b316b462741ad845606b20cdc3ff083e05d463c40598b9a06e200ec01d00b10626229845682c30d940b0411181d60f4c088415b8b2e2f9a0aac1cd163904460c9811082772b640e68aee826f16bc0ff413385b61042069c5b301a503fe2de8c0a81df03e41cd409d86c62182048c1e101220272069c287090502b60ea8a3a811f0ac415c40138122078400980ad011e07ea009ca8f002502b624c8012811f319c00940358a0e0bfa00ac64d08e9004e07f801302aa02440f089f480270b7c0aa8013006a1ba437986ef011e1bac00a86c7032a26d201ac2df002a0554077809103c20b740fd401385be004c0aa86e90122078400a81fb033617ec16e4015886a07e424f4013886a127c16f801503f200d419c81550026003426480ad06ba08a403380d30bf604dc203815a81a70694069867a815b02b40ee82e0806b1bcc37386eb0d8e16bc0ff86310d3a0d6c321401585be055404881e1006a00540c486e0802b00540aa80ef8bf604cc04881e1027500560ec80ef0dce1b7c07f81550122078421b8435034a10c40fd81dd0936066c00a8b5903962aba0ecc155012207843718189826604ee5f581fa826710d40fc813281df03fc0774133987a127a07fc1f9186e0f1a077c155012207840fd80ef05ba1b6a077c1dd0aa616bc21b8435034a10c424d819b002a2d6455781cb0dde1b1c375859307e618dc3168c48815b1cf415a8714811f1bcc15a86e6806b03bc0aa82df028617ec048808f015a00d41e3813307ee03fc38c87130e360d240c784a515921c5c1c384650d9600cc38e4133812207840d2843116ba07345db81fb006611e207fc12b0122069c0d283f701fe1ca439385ad06921c8c04a81d90d22185c0998667027504ce04880950b5a129416881330312186a0ecc091094a12fc1c384650d9a00cc3954133882e194c64c85cb07860dba07fc3f7025602440c786150c6e18bc31a86250d2e04cc12681b703ca078c0ec80ff06921d22126c1a506c62d620ecc6550b5e02440d381a5036e07940f180ff0e1a1cfc268841705920dbc3a283c3193103fe04885af05a207840d381a5097e000c2328c990b9607ec28580e700660984387403581221b1437486e70de216bc0c786150aa604ac25282a7054618dc317863103b20fe41fb86550c2e189434e86eb0dde192c1a486ed082e0254164836f0d822b242b88c99006a10ec12640ad811e05540a185fb07e202b42a980ff05461ba207fc3f102aa02440d283c7080214cc1378b5916de1ca439381e5039a16b412740ad87e205540a185fb0e261c6c60386370c5a1a0438c8401078d023e0aa81430bf6023c37381f905b9023e2df815505da02b407f808f07f2302c390408f811e1ba207fc15509360a42056c15503f216ea047c4850bea03fc04881a503f21b3404780ad03962b6a176c5bf17ba0a8a170c1a50992126c54b86ea85471854318869d0b5e190a077c15505be050c2fd871f01de0a8c17081f90256055439684350e9a301c31b862d093e0d241f1874a85c302440aa81e103f61bcc16ec1a503ba132454b42a38de61d0415186d7070e0e043a686b30e790a8e04881550e5a1d04253818f03f21d344b4874f050a2d6a077c3f101de1c440d381a5083605d41308597083103be09581550e5a063c3798091034e069412581b704d62cfc5a18b4705ba0a8c31986370aba18b4077874718620b843a583e5072e067c181829a85c305d40cf83a309c20a6a16fc1a7055205cc155859508410a4621a8721093e02040fc86cc84df063c62e424f89ba313a0eec013001a04d20aac5c103ee302c1e3413b8e161344392412d83ba2b32048c13b034a02442cc81ed02ee186c096413b981604b6048813b03e607c409681550b0d08a60d2865b14e1037640680dd053907fe15a859282ab0dfc1c686d0827702440f886cf0122069409d873b095e07b40bb8c168277024409683870e6904b605184b912ed034e0e68af88123034c36e8bff0df604b438482c10122004c0d2800d03f21b942648a97026b28bc033412d89320242069cbeb01230244069820f0db9034e048813b0df207fc5ff86fb0e0a16d40d3818f01a60acc1238243019e098c09640d381221bd409a80d3083a1b6209ac091027604d437c413b834e12aa09acbff0df61bd415e818f0e0a16d409d812d85c218dc2fb8c2f07e202440ff849d0dfa0fd438185b90ab61612048c1ff0e0a2ffc37d8709026a1b740c7826f0dea1a0c31b862f0bee1894096870301221be432582df019e08a4258412d97fe1bec0c786830c621a7431b862d0bee18cc2ae813b0582069409683f70aa215cc60c866302aa0f8438386d904520e5c148824f0dee2504380426f8e122ffc37d81350dba0b040c781ff0e0a069c137881f0c6e17dc12380cf05be) (ReplayFast.packedGroup 6 0xbbc17e8379084230d41ff833f0b520fc41da83ab02c22fd40f88a9d00020f2416284e1022219440e6867a82230dfc08884650696225a270c4f715f10d2e4f58993126e0d2a1e3cad106ba2c8a162c4e116c20f4430583c700420b1433c460b939627141e9882a87a32c245818b2100f22c8a000c1f9014a01242d783c5000221cc43581b308ca12c430f889280030f141bf800083af21cc43581b309620f4c44941b3858225c2000c3c50b5e193430584a5097e1a5430881d707a21b540a681b3000210fc5e046d595fa2b8403c8afe87a32cec5858ad507a22cc21e4c5f1079119fe33f892110b20b0449c46d3817a030c123467f8cfe263416188708cff0af433f46d190d621da0c4cc0d0311199e2be857708ed0ede1db863e8187030c4ff41278aee016c09343fb8b7a0fea2a1c29d052e16f413ec5190a8509963ef82650fc509a613e826888d31b4423444918b921b3a234c7ff05062482233c19708ce22ac232892c88cf11a445744638cce119c474846311d509de28d85830c45099e13e827704ce201a247c48f092230041e546d184fa09dc40c46cf8a02127a366c9d711d11b2e311849e8d931b241c6837f0ef91b263bf838112751a7e47288e9070e1daa277c69f087a28d2263c4ef098e0a0614086c7850e2a0a140c28111a51b16252869a8d6b00e414b46b18bda16f42a48681192a0a5a29ec2d70a321722068c53d01a11ab620687868d530e241be88f08d4f1a1c24f461f8326187a347c5b7080d1a2e20b857a88ef0b5c23b4661850609ac40742fd85fa1d6a1ecc495082e0bf42bd426d84da13d21ebc3d70fde198446843d787b20f5a343c42d08f51a0e5ec88d6879f0f3c4d046818b3a16542a142f98b3e13ac17c467d8fc20ad43f94677887a200a33ac2c112b512be2578c528cdf0be41bc466791ae26ac23289a88cc716742cf845c8cc30a1c480465f890e232232dc36310a5137610282ad0b3a13722d9cc0d00b5093e2d9824e8cab23ac3f383d311cd194e4ed898b0582223a219c433093d193e0058c1c879316bc1e481108c9b1a34446846510890fae45d83ea89c7094c27184a881a314dc2e480d08983081415543eb8bbe009c03383ef07d600e2176c23305d9093e143824e81bb038c06e4413831e104a0acc01302b1022e192808a87c313041f0435b89160d6a0ecc3f303b1043e143810e80b706d402d4413882619d22fcc3f70bf1043e1e9810e891312245fe45e9802617a2321c687190112a6009845b09521172305c91510a20aec48544e9822e06f427445fb846608d458f45df80121ac22c9c139055d12be5f285de83cf00e40f34353895e069412c427f86a609fc13d859311d509fe465827f13150d4e45685931241003e1a88353085a003c5fb45f5850a0a0c3fc45e7850a0a0c41943ef8d0e31321b8c3ef07560dc22ddc283028a16ea2efc81904d6202a2eacbe9163116be2ea85ae89eb13d441145bb850616ec40a426d84da1fca2eac89b05820acc46345af909e2654420434b831e16bc1a5458b8cfa246a047c08f0b1503ee07d83cc8b9b0acc4b345cb90ae247c16089308b770acc258444d889a169a2c9c277050a065a2c3c507053915ce61f81d503962d8a2b3c5b3032603ac492456380fe322a2b0cab106562eca28fc51f03a6074455a451f971e075455141c98a3e074c0e48b5e8abf2a1c0e58b028a8f2ad41908aac86370c6c194831f174915165cf81d5154d0bfe01182fe8a5707440e48a9880b7016c4044045866e011408f4487890e205c14288288a430684059451f968e07345c7415d802605740af802702610b7620b84dc844b2c945d88b79175e2bdc5d4822505b905ee0bd807d17a5140e20885d487370abc09c839b0555079e16b8bd3002e061c0638260812b02540f344f786ba2eaa27ac8d504e225520c2caa903aa2e8a020c07f030a13dc02040f781ee316a277c67109de09dc13f882089df13bc0cb439980520e62277c289050a1ff2088c7e9119a23cc08888ee89c323b446588eb0fce239c2d5824e862f1f343f987e308521fb2022c04501ee0c5a1f1c43d07c5137612f864f04c1022e21e801f011513465e98bd105350f8e0e783e281170754045431b955a0c6c558448785120a0c4c14079890e01e41b5860b0855131e3ee87e304f61fc2258c1450fb112be20b825c886f105c6254109821210da255c5a30b32151a229c44f184d0b5616a85a717da114a253ccab0a85121626c85088083010418b448380820c521b2c365037d11de20b85a688e71464147850284db09b445e44578916114e2b08438889b31c428f843888770b640c48bfa82132b4c537810914f110de5698a72886b2bac2938aee882f148428e84388803100420b8bb90a562eca20bc5290a5a2ed2208c41708222ad220bc411063e2e9a208c31d06562ab2203ccab0a8910065c88b8f0a4e2e2a105c20b002d0fb62a084c718550fa65c8823716250f966558c0287c700bc222895087c32a2427a43c795ea0dac579408999560222066c17d030203321e1c16f07d10f06011855e872f21542048396800302e40a680210bbe00021cec23717690e6e2718214872f30d419a8c0500dd0dc60b783ec85bb02e40a7802105ba179c06b434d80d20d3403e436f827a2f7a07cc0f901990db604881ec86cb010c01f818686b7)))) (q (q (q (ReplayFast.packedGroup 6 0x4de54d847f000e0c5414d823103f604dc18d8574826f0844099412d855e0512022c2ef025a3274022829905e20cfc48e8479025a067c24f848b0eb602740228319002607ec09b860b066219140b2825306da164c0478545073a05a434f83d1046e2d820b4c29315f60d745d64165896a151209bc3b5180904b619f849f008a04b42de853d052d04be30f84e50a7d04b614e8045867e027418c801304c604b414a828d033e1af460284170b52165c2ca83f106ce0ed448e83e7048e01140fe8029066225ac02f894507fe082c0c4812f02ca04dc2e5828b032a03b209bc5570a1e0e341c0850d12de25d44c8895702d204da0b2c2fd071a0e044f4412f80060dcc10385f116c2058c0b2852b025e0a4c2e587a70f52154415142938aae149c270412f8f5e04bc3e5412d85de0cfc24f848b0eb6027409682930b7a09340fd85d109ce0cdc652834685fb27641c389cc840f081c2e587af01da1e3a103c557025e081c30841898c9a0f1417e8387071a062443942fd89621d84097428b85fa2622103c0ed18ba154c3c44145801600ac44e40fb85e20ed41d884190b2e03ec4fc83cc825b04b412382f1067e1d6c54d8206825b0bc419f875b013a0ec406d864f05ae0a2c27381fb058a0db2087c1450b5e06cc08d810f009604b2327c3b519420a6a326c5570d1918ee32281fa8c430c9c1948ab4840f07ec14d820706d90e761ce8b24837b06f41b6461f8a7e250c1bf893c8c231d8c3ca8793125e1e42307c5af06e6212c1c388468b1700ec34940a18c8a18fc05045658eca220c1c3887c8aaf155c1c6838113cd155e3e3837f0f6d143e287838d0702277a287c7bd06fe1ec2284c35d00f10dd61ba81328717187421781c486fb0e241be838b0f6911562dc8bd486eb05141ea811a821f1e643b0810f0f7d0dce3ae876d0eea1dc43b5892f0edd04be3c287c90f721e2c09787c48577160c611429f909a02043b942918b7a129a0edc2a103b50346219891d01a102861ba83730142115206ec40d01ba057a108c145023606cc2d783d500a22b1a068c0d10a1104ce14885650cea0a7c15d8290825f143c097408f8aae0844099808e8aaf04cc2c58210861b2f3c18685568bd317a42d3460d883a0a7215ec97d057a21ea305cac1023d016e02d8c44889b11341e64575814615d22f6c92d0ef20e3449445e980b612ea1ecc2d707b1179e2938bf28b0b2f3c0e184768ab3004c2ac85848b9b1e944e18387136d172e4e389d3070e1eaa2d9c5b317ed0aae15582a90b2a2ada2d2cc6d014607ea2c8c36d03f515d654b84b88acb17344c24417882e07ea078c621042a03c408f45458d9214fe3bd8935070e24ca29bc4951922199a295cba7039a2d5a28ac6c300010a4e14982950001139e244849e892314dc248444d8b3a168c2d2844c898331ec5e780a285170a341458000882f028c5e7860e8463159426042218bce264c14484e6843f087c1188221161d087e595821f16f50d2e2f2834a84b31d7c3bb8762807300e42e5417b84b6096420b8181091a05ea22ec18102f50b5622e82d48a27132424980888a231d4c522885c841731d410582aa89f707cc31f44f98cfa1f8a27bc0ff05e913d647087e507a6236a273c5e710350c5e3e68081062d12c63b087ae84cf090c452824884cb099c132863a828b051425888230566205208dc86b0235138e1d98c7289a30ecc650426d89ea198413644b98ed223641c388de8953238c49788dc88b7030c10a42358b2208d221dc1770d7d10d653981d515dd0d1e2ab843b068d0fae31f8b4e879315d421c43b78a562f6a12fc41704bd028e25c80a2874f02ac3b442698a8a074c13440a3814607b21a5cc6908710cd607e8446858b0edc19b427182fa07b2135c43515e109a60e88ac684cb09a4132426784ce09c43fe826b0ff509c6141827112310b0e227847a84ab031c1574235971608d45d041b38b5e0f141628465023506260d984e682371b444b182bb134100e60c48985058621ba000c00105ae0a5c14d850500020b5c14d839719510006000860d190600e414d829d023608ec27f802910a613441cf85110b1d079e4d6897d058221ea08dc039053a0a6c000806f016202bc3068c8304aa009c11c811b02b6079a12ac039053a091c01c829d0536000412a820904a60e6403781f908fe320c42983670b1e11742cc8bd4857f25b44c682b31121062615f82bd110d05fe0c48314807300044b4806e800300041cc817f066a0a7411d829b03f2004c24984170072019e0148066866b07e429f85370052019c01d84f9095105fe00083a702fd0b162d783c508ca21aa0bfc00103f605fc00985df0c9e07ec14e823b053600a403384d1012200ec631417f8a6e00a4033817f09f6137c35a417f80ce00ec327809100260b12000c001053a0cd43584001866a0d2c0bf80010732132c261829b0026124c20b83eb09c6091a1a5c00103f605fc14d864f0bbe004c014806717a6024401d8403058b12dc0f6417f858a004c0bf85130a2a116a162c001051e07ec19a82c485fb1e3c1c38986858b09440bb85bd0bda1a0434281ec82c302441a34111876a30d2071c0e302b10006030805d016200040ac83b50bd100061cc89690536175c19a806100ba004c05780b112d20a74369801700e6086c14d81f9014a0e6418c82630092) (ReplayFast.packedGroup 6 0x1c0168011007e02642ed81150a9a01545884181814a009a036c0ab0632007c1978b7d006201b402b84230b9e174c2e285dd060a0f04042836916fe01cc1b1835480db1adc5b3406b80d60194036417d865a2e0a070c18102fa03820c0c51502fb054401341278b6e049c34741598332018402e815882d715fc2bc84d90791055e026876a8127008c049866c814f05ac053815682df019414e827d052d03a60b780e882db0a0c17240e9861205b4074837882df0c242cc85a30f05059616982d70d31058623488cb0fce09e4456415180ca053e0fa8000828b196430a413d87fe0e8c0cd841f0b3a15b209bc01f047904be4d4879b070e268a092c12503cd04b63c682c10f49049632983d510321f54160882e82430eac1e6411f910a21fc1e987d2822311fc343811108961a9c655857a82270af44944111886211ea031c01300c503060608184821f32ac6434109986e214a059c43f0cd50196088819d00ca311c05940f18026083460d8c69123a10e206ec00501ba0c8c5668c0f15210016190832d1572001453b406580ca0386602840910a503765df8bbb0c922cb2068c8d911be210c25488d6819b151c1968323174d02fe2d5856e811f0aa41018bde804f0bbc0134035950e0754594402797fe02fc07880bf004e004c0fd83b905e20ebc01a808f0a0e140429b8298811f0b6448e875b10c20344560823b051a023c4b58228806b02fc0138035017e009c1dc800103f60b641d782f10026139c3ad886101a208ec162808e817f009c02284cb0932124c26184c9017e28bc00984a703e6000414d833708ee18fc60b841902e605d41ff84dd080615a205fc027008a124c00984cb0992129c517829c804f0bbc05f802701c209242838a2f0026037205fc2ef05ce033405f80f1876631f205fc0cd004e02fc12440cd819a009c00980f103f613fc28384b710c2127c1f3848b0d5a0bc41dc83b3075e0d04322841b083205cc0ba81770b2e0abc1e681ed1842042428f8269078a047c1c381d682131a7c2d7860f06e60204084831681bf12541f240cd804e141412483b5194103060e881d31595023e0f680cd06d9009e177808f145e023c01380c105761b2a060c0270a02023c00988610182254a047c027011e043c17380de821f132c24c84c3090a05e460b40df811e009c00982770d9607ec2be841f02ee016c64881ec811f004c28982e7011d02262648088811f009c28081fb05b2127c3ad848b021e037c2de853d04ca0e6c288880d011d043e013875b03f60b6424f848b0a6a2184219891d0026037c087815f0b7a0fec126841f04ca0e6c0b9808f066604bc5c6410f8766009a06fc3b9004f009c2658499092607dc26184c9145e004c20384c7017e017c0cb840104d62f84210808f04b219fc0b981770bca0d2c1c0808110b6036e185866e817f0ed463e402785ce009c00980bf092a16dc1a240bf804e328400980bf0a6603061da80da817f10cc01380130a92327c0ee8533076a030405f865d01bd03060fd81e10cba09940608c1f011d03f65948b09150e2b4421e816680b713f42bb857d00b503ee338828081eb05bc1b840f389d22302078c2ef004d039606c815302a22b3a06fc21504aa084a06ccb13171a053c57340c78b721e5a048c42f0a3a03f2013cc1f004d017e02f85fb07d1021e3ed88a3050e2282031c457055d017e116822b045e2caa013cbff01220cfc1f38027008a018c19f805f004e02440fd81e1010e131c022809d093e1d6c060808f18d205f409e81ed05e206ea060cb1316d22e442628b88810f024419f83e7004e0114060806380c6021c4af40c18866085410980c718d2127a048c027008a0922043c0bf011e10040cb821f1519009e02f833f07ce0ed4013806300560392031c045178a065c15580f0804f0ed4022805f067e086c0fd824303c203040318205010e177c01388bb07de168c1b6408787ce033c48e8013013a0ec407d83c3021e147c20088eb120a234c4268901053e17e447e4063808a090c06081fb076a017c19f843304ce018c01388bb06da16642cf8669083d018e19f8433008a099c0a483b500c6087412180c103f60f9c01583b1093e0b140b04063916e106202fcbff067e0f9c0cf84330026011435e859b01b2017c0318091008a021a06ec86101b503660cf81230876049405e80f501e6314406f821501b902460098091024206040c180f517a2116c06e40918026037c06c80dd042e244409e809081bb2f1410180dc81e3023c20040dd811e10040cb4091822602440fd40db984a048c0318ac081972ccc1ae8ad6808b037407880ff01e206c402280f106c60d9c06d80ca823f1e643b0878b05661d9a065c41b083205cc0bb85950b320abc1bb82f30776032c35584b51255032e1238a9b0196164206dc0f103620a74078836700560ec420c85970b3216540d880130472036c275858f03f606f414d40f78c421582078c04505ea2fa407885bd067e1d6c24f891d086614f407b8c9d052d03de0038247028a07ec0e2827118d103c6022885317d204b4306809d0eb624742198137033e03dc08f8c1108c2311c24180f506f603c40b24137853a04b602282f510a62fa419f849f0866122c09b828d182204b209bc04517d20bd419f849f123a001c4298a9b026e0a6c2eb85a5062505a6561800514f1)) (q (ReplayFast.packedGroup 6 0x7e41eb869902ca098c04a87e3010e1fac29181170202190c0fe8187012e04a409887ed0f9a02462aa82b3095a189c152408783e2019403b80950fe2143420a81f907ae16c43f1806100ba02bc0588043013206d400984c70d32098c03880871886116406d86430fd20244360820f0c2e1f3431784ac812b0194030805d015e02c403b8043013206d400984c703f20f5c34c816504c602d446985b103e201c40438c430c7e10b422c80db119a175c467850d012a153c2a985e90b72235205ac06500c2017405780b100ee026400981f907ae1a641318287032602fc0948069026223f44268555056612b43178625054a07f408b88f701d602d205fc193050e019405780b100ee05940c380e7016b07e4032807707ae16d4030805d015e02c40218099036a004c263869904c607c403880871886036c47986c10c32185c164862f02560b8c42682b5041e241204cc065013202d446288bf050e1f8205ac0650026131c34c816506de061c54e8bd28133019400984c70d32059405a82050132005c05e80c5027203e204cc065098e2a7434c404380ca01dc00984c70d32098c02e806101de005c54e8099008602d605a82830512258a05ac813050a2042021c09904c6019403b8699008623040fc83d7059a02d42d8846505120a1432b8003103a154c28680bf0bfa037634884be817f0a1414484a3094a088405187f6816b0264021807700ca0f3c0f8806500ee1a64263806104c603bc02e8013002e2a7402180b1016a038c08d40b583f2019403b83d7017e243c252805d016202d406e861b105903761fe83f107f2057443b40cd869a01b61a7806c816b098c03286991182266420a81f907ae16b405886af0c4a3264285825b03fa192c5e68877016a266a05fc0650aa607e403b83d70b5a0264131869911820a0c2fa82b5106e129420a80bf0d5e1ae43128c990c72142c171825b02c6315205fc06500ee026414181f907ae0ad40588c1f0c361f5c41683f907f9026603280770d32131c030826301de01740098017153a010c04c8905118a07c446981f900ca0f5c2d687f103260ad4171862f0c4a098c34c88c111ee10540588087094a3264285825b03fa05145e6884d11fa02d6202815c81330184131806500ee1a6426380ef00ba004c00b8043118207e41eb80b10b62026446788d5082a14340f88a9d010e22fc252855319321a4435780b5097e16bc294815d07e202fa05ac5530b62326434886af097e14a42b8409983f2019403b83d70b6201841318699098e03bc02e8013002e010c46082870fd61054286809180ca1fcc26381f907ae1a6405881f1153a021c27c87e1094a326431786af095a1f340ae83f107f9010e009806500ee131c021869880ef018402e851680e30824048406d80ca07e441683d706fe0884479406786560e9a021c3d908a90026004833f057d0026004886710e100261608392800b0014264801309260ecc14840058b7e10840ba8013000a124c1d5844c800b0ffc19f85bf084205dc0b98be1145e2ffc26481f9092607cc02184c300de179415482af0b3a001408f84f50012147c14d8253152d002632f806f024a00e40968081040a0a6c21a400597de07e403784c900262fa417a83b3000e00240058357016a0c4416a80cd000a03740df8bf50c3a096402684c71555010e26485bf067e10840bc8be1145e2ffc1ba804306ea07cc0fc84f500de2a5c26985b2808707e403782f5000e05fc18d4011891614d2006c011168a00345c2804315420cac0178ae500a702ac0564043801a2e1402183271705010e021802315c9010e0708bc501c22ddc0088b45001a2e1422281cd00da0eb2012c44f065e11ea006c00d008600945be400d80560032021c011168a0e5c550802f0396007c006831f1706010c02b85cf0b8a0a9c1d88b8080870e5c55080ab15c900961978042801b2c440088b45001a2dfc1cb8aa1039600bc57280ab06ba0092021c4f70729007626482c2801b0d8c00e8a41065e0bd40068070804b0bac0128077078217642ed85e10b8615343038052803b13240218b7d16220e5c550801d16ee0914082822d02461f7200ec31f00222d1401b8b1114822e0c00e85cf0b8a10ac1af8b7f06d2123c1b1809d067a0d42021c011168a072c1cb8aa08023010c5c28451002207cc0f8802708f5010e03380431542075400881f102fa009c1218bc51155019e00881f303e207bc022404388be00440f981f101c2009c1218bc50a92119a008c011170a010c0338aa10076310c220843d01c22ddc5bd8243178a074c0d687dd0c02171c04c802900d5026618c802708de07d429280fa80cf019c0088b850132109c2ff85c508da0e1c519406780222e140338aa100aa026631f8b7c80cf00445c2806716ee074c21e8c4308822b9433686010b8e11ac036c52d1705019e0218011170a18fc5be8055154200ec00081f500cd015621e81d5084e0c9416f404380222e140d281030c7e2df40218aa11886326c21680e1086d010e21e81d5064a00c409b401195ca31040218303154211440e081a514820154008835909920ac41ad83a10a3230041f6848909ce12ec17c83ab0ab10156620804308a20704158828f074100462288049099211ec013807f14821144264847b00da07445bb802703022e0c08c8319003e07c45b38c410a62) (ReplayFast.packedGroup 6 0x83c43d818f05c618d434b8731092a235c03481270391020e5ff897d041e21ec0c78499010601940f886a308c601e2041cbff0f3610743518ae7015601f60378aa280f72ffc1078017022501e64be89a90d8a244a034c9a908be12fc25281f11225005e5ff897d093226a42da82f517d2083c283800b10f609240c7804500ca209446b816d0c6a1a5c0f88913094a2dc422f8463002e0a3c04f402d86520c9c555400d801a0e5c549802d06320cbc597803100f201ec0348b0515ae02ac65685cf0bc606e4013824b035601940fa81c680f72b5c006802d065e2cbc03c8397152600c418c80ab00be06aa03cc00d072e01e2029c4750a76010a016c00d072e2a4c0168329166d00b60068397152601f40168053005e01ea03ec00d072e2a4c01681cb00f70ae45824053801a0e5c5498ad701562f0c02b85cf0ba6153430985dd0c0219b421281ab161a01d40ef8083056e2caa006cad7001a2a4c010800d152600a459d805300ca01ec0e6839f160901ee02980a500f6032c59d843d0d6e2c32029c00d1526214c1b38b3900f6032c5998b3b087a014c5958153012501ee0068a9300e70d8c010885280a700345498b3b039a162c582400d9676014c0d28ad7001a098c01680731666123404e868f00be09240cb852d166d01ce58683391676109c30385e115ae02ac0658042801b2c7c029843d084e2cac58685ff00ea184c0068b2f064a01ca006c63f17f207840ed800c80f32a4c03481cb160900b60168a9300f213240ea8b3a80f32b5c0168a9303f2009c2648067167500b601680778936214a016c077007a2cbc25e8319005a2cdc1df8c7d07562cd203bc1f9005204d2016c3971676110c21e802d00760b3c58285c5039a1a241c84069899230ac4b4806880e70754018801f026e06bc335813f00aa06442ff85b101920802038c03b00d501a62648061804e0ae202ec32b087a007c0e7802f015a01741ef405386562c14017805315ad0176300838d0b11016663281a3008900de2cd8179084100860078026802f12540fa80130b0201940b784a707b20a6a007c065029e003c03280b1072e0c64034801700420e645cb8b7315d22e4c0118037074a2e62021c0230a6100de11385e68043005c0328043001e0e645a4401780d2010c0078397014a005c56c8b53168210f40118b47167a0a8403a80bb05da2d341d88b00802f01a4021800f00ba01841cb80490632005c09d8ae300ca07e40fa801315ce2b7c04782a10446230c3f088bf114e01640c98673048218cc0678c6e802f0bdc034800f072e029418c801716ea073403e8b6500e22f1a00bc2f7001e02c4057805d00c20e5c05283190026008451f8b6d16d201f411181cd00e20bfc33b8073029a005c05e8b0680430bdc021800f072e029418c8021171e072421e807d00e21ada010c03705d20bdc05282a1004201e400980690006017403081f103ea023c44f82d100ed01e603080690086004c0bd800f00ba0124009806503f207c40fa808f00f201ec48487f5120e064c2f9867280f706dc0f28947100a064c339869b0c6611942f7894d021a039c0758ca3129101e648681b71295008603a8021016e0534187860280ef003c032804903f20c64461889f0fc222fc0f18059032619cc31986370bde05c40868147019e056441f406980ca0e64021800f00ba01841cb831900d201e403b813a80f30bbc030805d001e010c034806503fa01240fc88e90fce07d44658673032618cc2f7855d0a2e1f9c47582751172230432a88b111cd01de1cb80b1015e13cc0d380c3002e01cc1cb81f9014a008c03b8b5316922d3c22180850bb217141838b4d077e0c041b5806d169501de0fc81cd16da2e5c03c806d173901a600781a7016202bc02e806100ee284c0618017001e0e5c5778ae703ea25a45f388b700d101de03b807a80fb008c0e684ee80f702c41d280b1072e152420d83b50492017c0cb407786ba0d64007839703f201c45ce8a8f10c101c60078361008601dc0e6807080ef2d441d9854a80e3003c1b0807100920c6403b86470c1210f433640778a4a01940fc835f17960dfc1de87ef0ca207d42b388d080e32e541d98b990a4e2e4a036ca8f013901a60fc8c1f151e06ca021c0b103e2310c0fc8218801f07d403280b1015e017403080770d32131c0098043036a0264043800f00d20a24036822103e2243c31f86c10c32175c4cc80eb00e221dc0988c7e80e3062c53f4069810e07e4032807707ae003c41084650b6202bc02181b50026131c34c826303e201c43fb8c43094a036c11086c10c2e0372007c08700ca018402e80af016201dc009869902ca0a1414180690fae04c40c38bd300fa003c0668838801f0f6c0328077016201740438285050601a43eb804300da07c40ae840f001d01b6057805d008607ac00c837880d3019403b806100ba02c41318699098e01a43218597084101a60fc806500ee0f5c030805d015e02c40218099095a18dc316862f0566021c142828304c6059434c84c70026024441b85b500f620e40348285069a01b403e407b8c4a105416686990aaa2f340fe807b08ba0ce4619833f107901ee34c816504c6061c12e807b0a1602842fe84a3044102460328523022e040432181fd030e025c0948131107202443eb408780ca018402e80af016201dc04c8013098e))) (q (q (ReplayFast.packedGroup 6 0x23f4160818f07ee03b201ec04300ca2404482803d1099010e4808773071a0bbc475403d91a6185431b85f70fe20b040c7803d0ee60e341c388eb11e603a41a488f711fa03ac1fb80a7082500f646982c10c2a18c434e8c35186e23ac0ec83ff11f900763f78771009a237a005c00518f9002600481f9004e002417a885303f231f4517800507660eac028816880130024013800b013a2ffc0fd86450039002e5ff84950012009c0058be910a6004c0fd803d00b60114347809500be118c13f877b115a02d4555403d81460072004c01303ea07c400d885317d201fc26b803d1836002c048800901ed00f617a800710a61a9c3ad891d013a302403180f517ee0c4c0048411152e034201dc6a10d8e200413d883a803b04bc00e89c9070a1eb2012c057093d00662688548801f2bac5b5800f154e00945cf8019008601ac01e803b17262d3c18e85090cb62e6a021c00f00522a9a018c00f154e215400c8852804b003c1cb8aa6801f00945cf8049001d0096575845f00320124055826916d62e2c21e8bc700ea0bb41ac85d480330064013400f8992003c01280270766328423f4025954e2bac055800f099200945c9803100862e840598061076d010e5538c39063e2e4c2648024801f07c455380a5001e010c5cf8c3908da10f45c9848107d5010e0fc801792d211fa007c0a506320064007832f172600c40d58b8b046608d41dc8016801f003c00c81f9002607c40128043011a0edc2d18a3d009e02ba021c00f03e2004c575801903f202945c983b708a230ac1f0808716d602740218b9a80332e7c0078aa70632029421e846d09022e4c00c8b4e80a70214439403587fe00d2028c4db00a2055c3f3404192fe0e043c6402f805e1e743cf87a50eca0cec16083dc805f0e0443e89b103fe26da010c37d01061e741bf80b08037009c00d81f9001e2f9c54781a10b2e0cdc61a895f085a25ec09080408037006c61b80268037006c5f38026803713242de85b907cd005e567801700422a1200bc017163a02ac264801b00a60ae40058b01013a00bc0e58b17195a0d7417d83c080a72c1c00b8b1d099202ac1978027162a010c0368b1680870d74021401b86522c6200bc017065602ac00d81d501160f8c58a8b010c7e13ec0f88770802f0cac05584bd00e22c5c1b1809d091a005c1b0805d08da2c6c5808b150b02014a038c1d5087a0d740b38b06804300841cb802900f201c405640798042214c1ac8397163a10f40108acf0cb62c5c429836700f2024a00ac1a906d60054320407780ee248a034c3ff18f9013e04d808d0cde137c255404b81fe1e8a011c4650a4a12f4052802708fe01bc0348bff00962a7c011838f090d008e052802700de12f423f8a7d00462aac022829d047e29ec1c680b704e5012e5ff84bd0a4a0294013847f08ca16c4025804f090e205c0ca869b177a163431986a50a5e13b4055804504d502de2ec863d097a0e1c23a809d157d01a6052802700de12f4292847f08ca15ac24e8069017607ec16d8a7d156a008c5f48a7b152208cc163862b0c5217ac30280d70cf202e456683af158901a624e80a5004e02dc107849d014a009c03784bd0a4a11fc23281ef14fa02f45558285051201a404087d0817b161c02240bb814a02de1c68050816b02ac0e88aee8007000c0b84035827a165c2ca803481631e843e387590f7a052c3ca4037806e05aa04cc0370221021e01b80de80fb00dc2484073806e0d9202bc0370b91014e2788086806b31e41d18c76803f0a1c4cf401d871e0e0c3d3401180520262006c037001a2ca40088a87084e18042e3860709aa17fc2e28035087a2b44011801301fa245c1b083c700ba2c84593848d16062f3c0e184fb0d1614ca008c00d165210f45688023161200a404c8b21002206bc2ff863d00e62c8c1e383428023003459481d3039a2c4c5818151004e162a006c0370992004c1cb801d003e2a1c1978ad117862c8459280ab002200c4006810b1626122401381f10166157c2288c2b088e10e42928253099e12d42384011803e0e5c54380ab065e2c842648027161200441ac83631646010e1b58052802300dc2598b2700fa146c1f3875b0021007e26480b107662c9c1cb8a8705722c0c017855f15a2007400f80ab06c2015c2e985dd00862c22058c397150e132415c8b03005e157c568801d001a2c940858b1308fe15045f383a6803b0e5c5438319164a0c8c00e8b20812f025c5f140af88a20cd2056c1551601014626d804f00a21d5a050c1f900ca1fba04fc001023a108204cc03d066201aa04bc6a90d99002e23f8013092a043c24e8495012e026417a800b17d211fc29c85b7089611ec17081110b4e0eec2ad83a910f2114a04cc5a1018d025e367847e812b2fa4124405b834a016a048c49d002d00fe01f81e8811f06941864087834a1612042c2db0b75020e1c68381136501f62c18b2680f701ec5cb831f155501ee18e832b154901e607280d915da053458d406982c220b423984ae802f005c5478026802f005c03d8068802f126417a8be910a601ec00b8007001624a403c845f11ae118c54b8501071612d203ccbff12fa098c24c89a90b6a083c43d801712522a2c31a8697031e1cc424a807916e207c42508045025e199c260406997fe020c0348c9d0d06136c03e406997fe25f424c89a90b6a) (ReplayFast.packedGroup 5 0x5d40bb8261055a0ddc06a800d06360dd4491400d80de00740998565001a08940838a74805f0014000802597fe0112002c1f709921264012849b0b7e12f40038001013e07cc20c842117c218fc00281770d7601dc0178ab1176601545d2402f83ce04cc0208149005d009624d85bf000e000400984990926027c20c8a2f08422f84002817302ea15cc01a803d0b5e0aa4157802504761a0201ecaf71562019c5d940358766150a012c2dd0535001e0138001986a006c0fa8065000207e463681f106ce0ecc04c82f50a86102c2068007123a2fdc0ad80250b7a01fc0788097152e0dd42b940238c7e2f3c06a80f30cc9007641487550fca008c4134003803a0fc43c0801d000623a4481803511ea00f4478834911f60fdc0294035920600741f8803511f630ec1fb884a807b00741f88c050fde31cc00188e901fe0f5c01e80490ee2095c026401d803a307c425401d803a0cfc028401d803a014e61e884a803b102402481b100a6015c55982ef0039015e177806e80a72ffc46882c1093a240a028c90317fe014c02888fa80a701243b888e901022344214890280a301244748bff11a21dc4028814911850146040826e8093012461a8c1f109602840c9840908160ffc474890311f60b044da404983ea2342019c38d0ea1005e00d8109003607e400b801b03e207d40fc804900660bd40038bf700732a3c48e403383ea01244bd807f003607c40328359092e12741b383630ac6258402883530072015c02984110066197a029c06503f216bc099805307060f1202bc205055e3054263403980f600540998205007101460d08072809325ec03f8013003601940248a9500a20d6424b849d06ce0d8c12f85630b5e140c00a405183f22a54027cc6d012d0126157866300c5007e0e981d114f9000e60f83f1186a0cfc00f884f07e6000c424401f867e0fe41fa88ff0007000c3ae838d00d2212a001c33f07e20fe400188b318e6007c60287f2803f23541ed804f01a6015a001cabd067e0fe41f88c0511aa1dd41ed804f07e21fcc0288049000604ac4638141003d01263f988d50eea007c02d80490079016e054824e803f1fcc1368ca1007a0a6c1e9800e800703ac165818d000618dc00f8057994200f2028c1490b5d013e47f803511f1013617788de80931464282828f1909011e34c829b001d00565518b8916d22e3c00a8b86803f064c00f4043811e011a01ec03d008600f40d185c11816305c475838d120100f60248c1f067e00f2024c04917d62132024c33f120a1acc47581f902860a7c469842900d223f2021c1f50ee500f648288d3109a240401e88e1070623cc1c488eb0692)) (q (ReplayFast.packedGroup 4 0x102401c4007801230dc00d80068013001454a81f90342094400d847e800f00140fc804e800b054400880168007000c00d84c9000e004c00084930112132c0fb80050d7a01dc32f800e800f006c2498001004607e4009808903ee126c2648a2f00de2a54005800f008e00f426384490049000e19f8027013a00045ff8003005600a4179812300121d6c24f80070032003401783b3075e106c20c817502ee165c1bb83cd00410036311801f00be00c401685ec800f000c179875b004e00ac04e8001000e0074124805f049a24aa001c02705ea00d402580ff0362125c1b3835917fe307c04e800100de11fc001800d0182147c0a98033050a2a5402180148007000c25c8383071e1db200ac01500f617341608564806b2ffc04e863a806721bc55d8762805f0004124402583ee2fac24c85ae803f00cc01d401d803611f4264833f1239003600f8434800f004c006800709a228f41e580370f010036006800700361a9a006c2ef09a211fc003c4cd07661062002c49b0036002a000c001000a001c02c8007093a001400685b900fa138c2c3400d883a001e0028007033e000420d8bff07660112003c0070b7a000400280ff00fa0092003c02f000a0ebc04e800707660ee423f800100de31cc14e829b02be08ec33284190836165c2ca859902e6) (ReplayFast.packedGroup 0 0x600040d0841b000e0014290803f03f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17399 : (runProg 6 (evenMask 217) (s17399,get4 s17399 0) p17399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h18 h40 h82 h84 h86 h88 h98 h104 h106 h108 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4976,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1259 u17 17),Z6007,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u112 Z2376 112),Z3489⟩,⟨⟨Z262,Z5152,Z262,Z262⟩,⟨Z1410,(R Z6733 u85 85),Z1410,Z1410⟩,Z2700,Z3756⟩,⟨⟨(R u79 Z557 79),(R Z5310 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,Z7056,Z1786,Z1786⟩,(R u106 Z3003 106),Z4346⟩,⟨⟨(R u79 Z751 79),Z5712,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2034 40),Z7622,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u118 Z3217 118),Z4824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1292,Z6135,Z1292,Z1292⟩,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z3575⟩,⟨⟨(R u79 Z344 79),(R Z5211 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,Z6817,Z1452,Z1452⟩,Z2806,Z3854⟩,⟨⟨(R Z614 u108 108),Z5533,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1826,(R Z7119 u94 94),Z1826,Z1826⟩,(R u127 Z3062 127),Z4518⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5752,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2109,(R Z7681 u108 108),Z2109,Z2109⟩,(R u127 Z3256 127),Z4865⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5062 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6446,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,Z2594,Z3645⟩,⟨⟨(R u65 Z440 65),(R Z5249 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,Z6862,Z1516,Z1516⟩,(R u118 Z2886 118),Z3885⟩,⟨⟨(R u79 Z660 79),Z5584,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,Z7320,Z1893,Z1893⟩,Z3115,Z4646⟩,⟨⟨(R Z965 u84 84),Z5786,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2197,Z7841,Z2197,Z2197⟩,(R u127 (R u112 Z3300 112) 127),Z4895⟩⟩,⟨⟨⟨Z180,Z5114,Z180,Z180⟩,⟨Z1393,Z6659,Z1393,Z1393⟩,Z2658,Z3699⟩,⟨⟨(R u106 Z501 106),(R Z5275 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1629,(R (R Z6943 u70 70) u85 85),Z1629,Z1629⟩,(R u113 Z2952 113),Z4146⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5660,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1939 40),(R Z7352 u94 94),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u127 Z3163 127),Z4756⟩,⟨⟨Z1129,Z5829,Z1129,Z1129⟩,Z2318,Z3378,(R Z4925 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1265,Z6019,Z1265,Z1265⟩,(R u112 (R u106 Z2385 106) 112),Z3496⟩,⟨⟨(R Z272 u22 22),Z5157,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1414,Z6739,Z1414,Z1414⟩,(R u118 (R u113 Z2727 113) 118),Z3793⟩,⟨⟨Z581,Z5443,Z581,Z581⟩,⟨Z1796,(R (R Z7071 u85 85) u94 94),Z1796,Z1796⟩,(R Z3013 u114 114),Z4366⟩,⟨⟨Z758,Z5722,Z758,Z758⟩,⟨(R u40 Z2042 40),(R Z7635 u94 94),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u63 Z3238 63),Z4844⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5019,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1298,Z6155,Z1298,Z1298⟩,(R u49 Z2518 49),Z3602⟩,⟨⟨(R u40 Z360 40),(R Z5224 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6825,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u127 Z2834 127),Z3863⟩,⟨⟨Z618,Z5542,Z618,Z618⟩,⟨(R u40 Z1836 40),(R Z7125 u94 94),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z3086,Z4542⟩,⟨⟨(R u18 Z879 18),Z5758,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z2135 u97 97),(R (R Z7707 u94 94) u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3264,Z4870⟩⟩,⟨⟨⟨Z141,(R Z5068 u84 84),Z141,Z141⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6531 u94 94),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R u49 Z2610 49),Z3661⟩,⟨⟨(R u65 Z450 65),(R Z5258 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1553,(R Z6877 u108 108),Z1553,Z1553⟩,(R u118 (R u88 Z2898 88) 118),Z3990⟩,⟨⟨Z682,Z5592,Z682,Z682⟩,⟨Z1899,Z7334,Z1899,Z1899⟩,(R Z3121 u108 108),Z4698⟩,⟨⟨(R u18 Z972 18),Z5793,(R u18 Z972 18),(R u18 Z972 18)⟩,(R (R Z2236 u108 108) u111 111),Z3324,Z4902⟩⟩,⟨⟨⟨Z189,Z5135,Z189,Z189⟩,⟨Z1397,(R Z6687 u108 108),Z1397,Z1397⟩,Z2667,Z3706⟩,⟨⟨(R u15 Z518 15),(R Z5282 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6973 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2958 113),(R Z4210 u84 84)⟩,⟨⟨(R u15 Z731 15),Z5677,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R Z7423 u85 85) u94 94),Z1977,Z1977⟩,Z3175,(R Z4774 u84 84)⟩,⟨⟨(R u88 Z1161 88),Z5836,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2342 u111 111),Z3417,(R Z4929 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4991,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1282,(R (R Z6043 u70 70) u85 85),Z1282,Z1282⟩,(R u112 Z2390 112),Z3510⟩,⟨⟨(R u15 Z314 15),Z5164,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1430,Z6745,Z1430,Z1430⟩,(R u113 Z2743 113),Z3826⟩,⟨⟨Z590,Z5463,Z590,Z590⟩,⟨(R Z1813 u97 97),Z7106,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z3037 63),Z4466⟩,⟨⟨(R u15 Z763 15),Z5729,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z7642 u94 94),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,(R u63 Z3244 63),Z4851⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5031,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,Z6246,Z1304,Z1304⟩,(R u113 Z2533 113),Z3615⟩,⟨⟨(R u88 Z396 88),(R Z5233 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1501,(R (R Z6834 u94 94) u108 108),Z1501,Z1501⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨(R u79 Z645 79),Z5550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u98 Z1848 98),Z7149,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3094,Z4554⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5763,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z7723 u94 94) u108 108),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u63 Z3269 63),Z4877⟩⟩,⟨⟨⟨Z161,Z5093,Z161,Z161⟩,⟨Z1366,Z6587,Z1366,Z1366⟩,(R u113 Z2624 113),Z3668⟩,⟨⟨Z462,(R Z5265 u84 84),Z462,Z462⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6890 u70 70) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2920 49),Z4018⟩,⟨⟨Z690,Z5599,Z690,Z690⟩,⟨(R Z1918 u97 97),Z7339,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u63 Z3127 63),Z4737⟩,⟨⟨(R u18 Z984 18),Z5806,(R u18 Z984 18),(R u18 Z984 18)⟩,Z2250,Z3352,Z4910⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5139,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1402,(R Z6715 u70 70),Z1402,Z1402⟩,Z2673,Z3727⟩,⟨⟨(R u79 Z539 79),(R Z5289 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6981 u70 70),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R Z2986 u42 42),(R Z4242 u84 84)⟩,⟨⟨(R u15 Z741 15),Z5686,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z7567 u94 94),Z2015,Z2015⟩,(R Z3199 u54 54),(R Z4781 u84 84)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5856,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,Z2348,Z3437,(R Z4935 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5003,Z35,Z35⟩,⟨Z1287,(R Z6079 u70 70),Z1287,Z1287⟩,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z3542⟩,⟨⟨(R u79 Z331 79),Z5178,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1442 u84 84),(R Z6774 u108 108),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u118 (R u86 Z2794 86) 118),Z3830⟩,⟨⟨Z603,Z5510,Z603,Z603⟩,⟨Z1818,(R Z7113 u108 108),Z1818,Z1818⟩,(R u127 Z3051 127),Z4494⟩,⟨⟨(R u79 Z786 79),Z5741,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2104 u42 42),Z7659,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3250 127),Z4858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5049,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,Z6278,Z1317,Z1317⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3619⟩,⟨⟨(R u1 Z415 1),(R Z5238 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,Z6850,Z1507,Z1507⟩,(R u127 Z2852 127),Z3879⟩,⟨⟨(R u79 Z656 79),Z5558,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z7169,Z1871,Z1871⟩,Z3106,Z4602⟩,⟨⟨(R Z941 u17 17),Z5774,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z7731 u94 94),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 (R u112 Z3293 112) 127),Z4882⟩⟩,⟨⟨⟨Z165,Z5106,Z165,Z165⟩,⟨Z1388,(R Z6611 u108 108),Z1388,Z1388⟩,(R u113 Z2635 113),Z3690⟩,⟨⟨(R u106 Z489 106),(R Z5269 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6920 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2940 113),Z4062⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5638,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1924,(R Z7345 u94 94),Z1924,Z1924⟩,(R u127 Z3152 127),Z4748⟩,⟨⟨Z1038,Z5815,Z1038,Z1038⟩,(R (R Z2264 u42 42) u48 48),Z3372,Z4920⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5147,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1406,(R (R Z6726 u70 70) u108 108),Z1406,Z1406⟩,(R (R Z2695 u84 84) u114 114),Z3739⟩,⟨⟨(R u79 Z550 79),(R Z5302 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,(R (R Z6989 u70 70) u94 94),Z1770,Z1770⟩,(R u106 Z2994 106),Z4322⟩,⟨⟨(R u79 Z745 79),Z5706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7583 u94 94) u108 108),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3209,Z4816⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5957,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,Z2368,Z3458,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4977,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1260 u17 17),(R Z6009 u108 108),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u112 Z2377 112),Z3491⟩,⟨⟨(R Z268 u22 22),Z5154,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1411,Z6735,Z1411,Z1411⟩,(R u49 Z2712 49),Z3763⟩,⟨⟨Z565,(R Z5311 u84 84),Z565,Z565⟩,⟨Z1787,(R Z7057 u94 94),Z1787,Z1787⟩,Z3004,Z4350⟩,⟨⟨(R u79 Z752 79),Z5715,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2036 40),(R Z7626 u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u118 Z3220 118),Z4825⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5011,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1293 18),Z6139,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R u49 Z2509 49),Z3578⟩,⟨⟨(R u79 Z346 79),(R Z5220 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R Z6818 u94 94),Z1465,Z1465⟩,(R u63 Z2814 63),Z3858⟩,⟨⟨(R Z615 u108 108),Z5539,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1827,(R Z7120 u94 94),Z1827,Z1827⟩,(R u127 Z3063 127),Z4522⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5753,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u106 Z2110 106),Z7682,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3257 127),Z4866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5063 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6447,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u49 Z2597 49),Z3647⟩,⟨⟨(R u65 Z446 65),(R Z5255 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R Z6869 u108 108),Z1519,Z1519⟩,(R u118 (R u88 Z2889 88) 118),Z3886⟩,⟨⟨Z671,Z5585,Z671,Z671⟩,⟨Z1894,(R Z7321 u94 94),Z1894,Z1894⟩,(R Z3118 u108 108),Z4674⟩,⟨⟨(R Z966 u84 84),Z5787,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2209,Z3317,Z4896⟩⟩,⟨⟨⟨Z182,Z5127,Z182,Z182⟩,⟨Z1394,Z6671,Z1394,Z1394⟩,Z2664,Z3701⟩,⟨⟨(R u106 Z504 106),(R Z5276 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1630 u24 24),(R Z6959 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2953 113),Z4186⟩,⟨⟨(R u15 Z726 15),Z5661,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z7389 u108 108),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u127 Z3164 127),Z4757⟩,⟨⟨Z1141,Z5830,Z1141,Z1141⟩,Z2319,Z3395,(R Z4926 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1267,Z6027,Z1267,Z1267⟩,(R u112 (R u106 Z2386 106) 112),Z3498⟩,⟨⟨(R Z273 u22 22),Z5159,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1421,Z6740,Z1421,Z1421⟩,(R u118 (R u113 Z2731 113) 118),Z3794⟩,⟨⟨Z585,Z5445,Z585,Z585⟩,⟨Z1797,(R Z7079 u85 85),Z1797,Z1797⟩,Z3018,Z4426⟩,⟨⟨(R u15 Z759 15),Z5723,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2043 40),(R (R Z7638 u94 94) u108 108),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u63 Z3239 63),Z4848⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5021,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 Z1299 18),Z6167,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u49 (R Z2524 u17 17) 49),Z3603⟩,⟨⟨(R u40 Z366 40),(R Z5225 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6826,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨(R u15 Z621 15),Z5543,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1837 40),(R Z7127 u94 94),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z3087,Z4546⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z5759,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7709 u94 94),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u63 Z3265 63),Z4871⟩⟩,⟨⟨⟨Z158,(R Z5070 u84 84),Z158,Z158⟩,⟨Z1341,Z6571,Z1341,Z1341⟩,(R u113 Z2621 113),Z3663⟩,⟨⟨(R u65 Z452 65),(R Z5259 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6878,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u118 (R u88 Z2900 88) 118),Z4002⟩,⟨⟨Z685,Z5595,Z685,Z685⟩,⟨Z1900,Z7335,Z1900,Z1900⟩,(R Z3122 u108 108),Z4706⟩,⟨⟨(R u18 Z973 18),Z5794,(R u18 Z973 18),(R u18 Z973 18)⟩,(R (R Z2237 u108 108) u111 111),Z3325,Z4903⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5136,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1399,Z6699,Z1399,Z1399⟩,Z2669,Z3716⟩,⟨⟨(R u15 Z519 15),(R Z5283 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6977 u70 70) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2961,(R Z4218 u84 84)⟩,⟨⟨(R u15 Z732 15),Z5678,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1978 40),(R (R Z7429 u85 85) u108 108),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3177,(R Z4775 u84 84)⟩,⟨⟨(R u88 Z1162 88),Z5837,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2344 u111 111),Z3418,(R Z4931 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5000,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1283,(R Z6054 u70 70),Z1283,Z1283⟩,(R u63 (R u15 Z2417 15) 63),Z3517⟩,⟨⟨(R u15 Z317 15),Z5166,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1433,Z6747,Z1433,Z1433⟩,(R u118 (R u86 Z2783 86) 118),Z3827⟩,⟨⟨Z593,Z5464,Z593,Z593⟩,⟨(R Z1814 u97 97),(R Z7107 u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 Z3045 127),Z4470⟩,⟨⟨(R u15 Z764 15),Z5730,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z7655 u108 108),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R u63 Z3247 63),Z4854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5034,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1305 18),(R Z6250 u94 94),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R u113 Z2534 113),Z3616⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5234 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1503,(R Z6835 u94 94),Z1503,Z1503⟩,(R u127 Z2847 127),Z3875⟩,⟨⟨(R u79 Z646 79),Z5551,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1854,Z7151,Z1854,Z1854⟩,Z3096,Z4570⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5765,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z7724 u94 94) u108 108),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u63 Z3271 63),Z4878⟩⟩,⟨⟨⟨Z162,Z5103,Z162,Z162⟩,⟨Z1369,Z6591,Z1369,Z1369⟩,(R u113 Z2632 113),Z3680⟩,⟨⟨Z471,(R Z5266 u84 84),Z471,Z471⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6896 u70 70) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2921 49),Z4030⟩,⟨⟨Z691,Z5606,Z691,Z691⟩,⟨(R Z1919 u97 97),Z7340,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u63 Z3128 63),Z4740⟩,⟨⟨(R u18 Z985 18),Z5808,(R u18 Z985 18),(R u18 Z985 18)⟩,Z2252,Z3353,Z4911⟩⟩,⟨⟨⟨Z194,Z5140,Z194,Z194⟩,⟨Z1403,(R Z6719 u70 70),Z1403,Z1403⟩,Z2681,Z3729⟩,⟨⟨(R u79 Z543 79),(R Z5290 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z6983 u70 70) u94 94),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R Z2989 u42 42),(R Z4250 u84 84)⟩,⟨⟨(R u79 Z742 79),Z5693,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7569,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3200,(R Z4782 u84 84)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5866,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,Z2356,Z3452,(R Z4936 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5004,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,(R (R Z6083 u70 70) u108 108),Z1288,Z1288⟩,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z3543⟩,⟨⟨(R u79 Z335 79),Z5191,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1445 u84 84),Z6776,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u118 (R u86 Z2795 86) 118),Z3832⟩,⟨⟨Z605,Z5521,Z605,Z605⟩,⟨(R u40 Z1823 40),Z7114,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u127 Z3056 127),Z4502⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5745,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2105 u42 42),(R Z7662 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3252 127),Z4859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1318,Z6282,Z1318,Z1318⟩,(R u49 Z2543 49),Z3620⟩,⟨⟨(R u1 Z426 1),(R Z5245 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R Z6851 u108 108),Z1510,Z1510⟩,Z2855,Z3880⟩,⟨⟨(R u79 Z657 79),Z5563,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z7171,Z1873,Z1873⟩,Z3108,Z4610⟩,⟨⟨Z960,Z5780,Z960,Z960⟩,⟨(R (R u106 Z2185 106) u108 108),Z7784,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3295 127),Z4889⟩⟩,⟨⟨⟨Z167,Z5107,Z167,Z167⟩,⟨Z1389,Z6615,Z1389,Z1389⟩,(R u113 Z2636 113),Z3691⟩,⟨⟨(R u106 Z495 106),(R Z5271 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1606,(R (R Z6921 u70 70) u94 94),Z1606,Z1606⟩,(R u113 Z2943 113),(R Z4122 u84 84)⟩,⟨⟨(R Z719 u70 70),Z5653,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z1926 40),(R (R Z7348 u94 94) u108 108),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u127 Z3153 127),Z4749⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z5816,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,Z2295,Z3373,(R Z4922 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5148,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,(R Z6727 u70 70),Z1407,Z1407⟩,(R (R Z2696 u84 84) u114 114),Z3742⟩,⟨⟨(R u79 Z551 79),(R Z5304 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1773,(R (R Z6991 u70 70) u94 94),Z1773,Z1773⟩,Z2995,Z4326⟩,⟨⟨(R u79 Z747 79),Z5707,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2029 u111 111),(R Z7587 u94 94),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u118 Z3211 118),Z4817⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5958,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R (R Z2369 u42 42) u48 48),Z3460,Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4979,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1262,(R Z6011 u108 108),Z1262,Z1262⟩,(R u112 Z2378 112),Z3493⟩,⟨⟨(R Z270 u22 22),Z5155,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1412,Z6736,Z1412,Z1412⟩,(R u49 Z2717 49),Z3765⟩,⟨⟨Z579,(R Z5312 u84 84),Z579,Z579⟩,⟨Z1788,Z7067,Z1788,Z1788⟩,(R u106 Z3007 106),Z4358⟩,⟨⟨(R u79 Z754 79),Z5716,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2037 40),Z7631,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R Z3226 u94 94),Z4837⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5012,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1296 18),Z6147,(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u49 Z2510 49),Z3589⟩,⟨⟨Z353,(R Z5222 u84 84),Z353,Z353⟩,⟨Z1470,Z6820,Z1470,Z1470⟩,(R u63 Z2815 63),Z3860⟩,⟨⟨(R Z616 u108 108),Z5540,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1828,(R (R Z7123 u94 94) u108 108),Z1828,Z1828⟩,Z3071,Z4530⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5755,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2112 106),(R (R Z7700 u94 94) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3259 127),Z4867⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5064 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1338 u82 82),(R Z6450 u94 94),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u49 Z2598 49),Z3649⟩,⟨⟨(R u65 Z447 65),(R Z5256 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1522 u22 22),Z6871,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u88 Z2892 88),(R Z3907 u84 84)⟩,⟨⟨Z676,Z5586,Z676,Z676⟩,⟨Z1896,Z7331,Z1896,Z1896⟩,Z3119,Z4682⟩,⟨⟨(R Z967 u84 84),Z5790,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2214,Z3318,Z4897⟩⟩,⟨⟨⟨Z185,Z5128,Z185,Z185⟩,⟨Z1395,(R Z6675 u108 108),Z1395,Z1395⟩,Z2665,Z3703⟩,⟨⟨Z506,(R Z5277 u84 84),Z506,Z506⟩,⟨(R Z1631 u24 24),(R Z6970 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2955 113),(R Z4194 u84 84)⟩,⟨⟨(R u15 Z729 15),Z5662,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u118 Z1958 118),(R Z7411 u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u127 Z3165 127),Z4758⟩,⟨⟨Z1142,Z5831,Z1142,Z1142⟩,Z2321,Z3397,(R Z4927 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1268,(R Z6031 u70 70),Z1268,Z1268⟩,(R u112 (R u106 Z2387 106) 112),Z3505⟩,⟨⟨(R u15 Z305 15),Z5162,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1423,(R Z6743 u108 108),Z1423,Z1423⟩,(R u118 (R u113 Z2732 113) 118),Z3799⟩,⟨⟨Z586,Z5451,Z586,Z586⟩,⟨Z1799,(R Z7081 u85 85),Z1799,Z1799⟩,(R u63 Z3024 63),Z4458⟩,⟨⟨(R u15 Z760 15),Z5724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2046 40),(R Z7639 u94 94),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u63 Z3241 63),Z4849⟩⟩,⟨⟨⟨Z88,Z5027,Z88,Z88⟩,⟨(R u18 Z1302 18),(R Z6234 u85 85),(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u113 Z2530 113),Z3613⟩,⟨⟨(R Z374 u24 24),(R Z5226 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1496 u94 94),(R Z6830 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨(R u15 Z622 15),Z5548,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1838,Z7142,Z1838,Z1838⟩,Z3091,Z4550⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z5760,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u106 Z2168 106),(R Z7711 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3266 63),Z4873⟩⟩,⟨⟨⟨Z159,(R Z5071 u84 84),Z159,Z159⟩,⟨Z1356,Z6579,Z1356,Z1356⟩,(R u113 Z2622 113),Z3665⟩,⟨⟨Z455,(R Z5260 u84 84),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6882,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u88 Z2903 88),Z4006⟩,⟨⟨Z688,Z5596,Z688,Z688⟩,⟨Z1906,Z7337,Z1906,Z1906⟩,(R Z3123 u108 108),Z4726⟩,⟨⟨(R u18 Z974 18),Z5795,(R u18 Z974 18),(R u18 Z974 18)⟩,(R (R Z2238 u108 108) u111 111),Z3328,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5137,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1400,Z6707,Z1400,Z1400⟩,Z2670,Z3719⟩,⟨⟨(R u15 Z530 15),(R Z5284 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6978 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2965,(R Z4222 u84 84)⟩,⟨⟨(R u15 Z734 15),Z5679,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1983 40),(R Z7431 u85 85),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3190,(R Z4776 u84 84)⟩,⟨⟨(R Z1181 u85 85),Z5854,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R Z2345 u111 111),Z3432,(R Z4932 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5001,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1285,(R Z6067 u70 70),Z1285,Z1285⟩,(R u63 (R u15 Z2420 15) 63),Z3525⟩,⟨⟨(R u15 Z320 15),Z5167,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1436,Z6767,Z1436,Z1436⟩,(R u118 (R u86 Z2788 86) 118),Z3828⟩,⟨⟨Z594,Z5480,Z594,Z594⟩,⟨(R Z1815 u97 97),Z7109,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z3049 127),Z4478⟩,⟨⟨(R u15 Z766 15),Z5731,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u40 Z2054 40) u48 48),Z7656,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,(R u127 Z3248 127),Z4856⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5042,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1306 18),Z6270,(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R u113 Z2536 113),Z3617⟩,⟨⟨Z406,(R Z5236 u84 84),Z406,Z406⟩,⟨Z1504,(R Z6836 u94 94),Z1504,Z1504⟩,(R u127 Z2849 127),Z3876⟩,⟨⟨(R u79 Z647 79),Z5556,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u98 Z1860 98),Z7162,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3099,Z4590⟩,⟨⟨Z917,Z5766,Z917,Z917⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z7726 u94 94) u108 108),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u63 Z3273 63),Z4880⟩⟩,⟨⟨⟨Z163,Z5104,Z163,Z163⟩,⟨Z1371,Z6599,Z1371,Z1371⟩,(R u113 Z2633 113),Z3686⟩,⟨⟨(R Z483 u42 42),(R Z5267 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6898 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2927 49),Z4038⟩,⟨⟨Z694,Z5607,Z694,Z694⟩,⟨(R Z1920 u97 97),Z7342,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u63 Z3140 63),Z4741⟩,⟨⟨(R u18 Z986 18),Z5809,(R u18 Z986 18),(R u18 Z986 18)⟩,Z2262,Z3357,Z4912⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5145,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,(R (R Z6720 u70 70) u94 94),Z1404,Z1404⟩,Z2690,Z3732⟩,⟨⟨(R u79 Z544 79),(R Z5300 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R Z6984 u70 70) u94 94),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,(R Z2990 u42 42),Z4314⟩,⟨⟨(R u79 Z743 79),Z5699,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7575,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3201 u54 54),(R Z4783 u84 84)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5891,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,Z2357,Z3455,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1290 18),(R Z6099 u70 70),(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u112 (R (R Z2503 u108 108) u111 111) 112),Z3553⟩,⟨⟨(R u79 Z340 79),Z5192,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1446 u84 84),Z6778,(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R u118 (R u86 Z2799 86) 118),Z3847⟩,⟨⟨Z608,Z5531,Z608,Z608⟩,⟨(R u40 Z1824 40),Z7115,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u127 Z3057 127),Z4506⟩,⟨⟨(R u79 Z789 79),Z5750,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2107 u42 42),Z7664,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3253 127),Z4860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1324,Z6290,Z1324,Z1324⟩,(R u49 (R u18 Z2545 18) 49),Z3642⟩,⟨⟨(R u65 Z434 65),(R Z5246 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1512,Z6855,Z1512,Z1512⟩,Z2859,Z3881⟩,⟨⟨(R u79 Z658 79),Z5565,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1879,(R Z7295 u85 85),Z1879,Z1879⟩,Z3110,Z4618⟩,⟨⟨Z961,Z5781,Z961,Z961⟩,⟨Z2189,(R Z7788 u108 108),Z2189,Z2189⟩,(R u127 (R u112 Z3296 112) 127),Z4891⟩⟩,⟨⟨⟨Z174,Z5110,Z174,Z174⟩,⟨Z1390,Z6627,Z1390,Z1390⟩,Z2645,Z3692⟩,⟨⟨(R u106 Z498 106),(R Z5272 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1627 u24 24),(R Z6929 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2946 113),Z4130⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5654,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 Z1928 40),(R Z7349 u94 94),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3154 127),(R Z4751 u84 84)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z5823,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2300,Z3375,(R Z4923 u84 84)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5149,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1408,(R Z6728 u70 70),Z1408,Z1408⟩,(R (R Z2697 u84 84) u114 114),Z3745⟩,⟨⟨(R u79 Z555 79),(R Z5305 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1782,(R Z7006 u70 70),Z1782,Z1782⟩,(R u106 Z2997 106),Z4334⟩,⟨⟨(R u79 Z748 79),Z5708,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z2031 40),Z7604,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u118 Z3214 118),Z4818⟩,⟨⟨Z1235,Z5959,Z1235,Z1235⟩,(R (R Z2370 u42 42) u48 48),Z3465,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4980,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1264,Z6015,Z1264,Z1264⟩,(R u106 Z2381 106),Z3495⟩,⟨⟨(R Z271 u22 22),Z5156,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1413,(R Z6737 u94 94),Z1413,Z1413⟩,(R u49 Z2719 49),Z3774⟩,⟨⟨Z580,Z5431,Z580,Z580⟩,⟨Z1789,(R Z7070 u85 85),Z1789,Z1789⟩,(R u106 Z3010 106),Z4362⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5717,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 Z2040 40),(R Z7634 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3235 63),Z4838⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5018,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1297 18),(R Z6151 u108 108),(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u49 Z2511 49),Z3591⟩,⟨⟨(R u40 Z357 40),(R Z5223 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1471,(R Z6824 u108 108),Z1471,Z1471⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨(R Z617 u108 108),Z5541,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u40 Z1835 40),(R Z7124 u94 94),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z3085,Z4534⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2115 106),(R Z7702 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 (R Z3263 u111 111) 127),Z4868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5065 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6482,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u49 Z2609 49),Z3651⟩,⟨⟨(R u65 Z449 65),(R Z5257 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1526 u22 22),(R Z6875 u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u118 Z2896 118),(R Z3982 u84 84)⟩,⟨⟨Z679,Z5587,Z679,Z679⟩,⟨Z1897,(R Z7332 u94 94),Z1897,Z1897⟩,(R Z3120 u108 108),Z4690⟩,⟨⟨Z969,Z5791,Z969,Z969⟩,Z2229,Z3320,Z4901⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5129,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1396,(R Z6679 u108 108),Z1396,Z1396⟩,Z2666,Z3704⟩,⟨⟨Z512,(R Z5279 u84 84),Z512,Z512⟩,⟨(R Z1655 u94 94),(R (R Z6971 u70 70) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u113 Z2956 113),(R Z4206 u84 84)⟩,⟨⟨(R u15 Z730 15),Z5671,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z7422 u85 85),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u127 Z3166 127),Z4767⟩,⟨⟨(R Z1154 u24 24),Z5835,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2326,Z3412,(R Z4928 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4990,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,(R Z6038 u70 70),Z1273,Z1273⟩,(R u112 Z2389 112),Z3506⟩,⟨⟨(R u15 Z308 15),Z5163,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1424,Z6744,Z1424,Z1424⟩,(R u113 Z2738 113),Z3823⟩,⟨⟨Z588,Z5462,Z588,Z588⟩,⟨Z1808,(R Z7096 u94 94),Z1808,Z1808⟩,(R u63 Z3025 63),Z4462⟩,⟨⟨(R u15 Z761 15),Z5727,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2049 40),(R Z7640 u94 94),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u63 Z3242 63),Z4850⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1303 18),Z6242,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u113 Z2531 113),Z3614⟩,⟨⟨(R u88 Z385 88),(R Z5232 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6831 u94 94),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u127 Z2841 127),Z3873⟩,⟨⟨(R u15 Z634 15),Z5549,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u98 Z1847 98),Z7144,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3093,Z4551⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5762,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z7718 u94 94) u108 108),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u63 Z3268 63),Z4875⟩⟩,⟨⟨⟨Z160,(R Z5072 u84 84),Z160,Z160⟩,⟨Z1364,(R Z6583 u108 108),Z1364,Z1364⟩,(R u113 Z2623 113),Z3666⟩,⟨⟨Z459,(R Z5262 u84 84),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6889 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2912,Z4014⟩,⟨⟨Z689,Z5598,Z689,Z689⟩,⟨Z1912,(R Z7338 u108 108),Z1912,Z1912⟩,Z3124,Z4730⟩,⟨⟨Z980,Z5802,Z980,Z980⟩,(R (R Z2240 u108 108) u111 111),Z3351,Z4909⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5138,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1401,(R Z6713 u70 70),Z1401,Z1401⟩,Z2671,Z3725⟩,⟨⟨(R u15 Z531 15),(R Z5286 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6979 u70 70),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2978,(R Z4234 u84 84)⟩,⟨⟨(R u15 Z737 15),Z5684,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2003,(R (R Z7436 u85 85) u94 94),Z2003,Z2003⟩,(R Z3198 u54 54),(R Z4779 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5855,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R Z2347 u111 111),Z3434,(R Z4934 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5002,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1286,(R Z6071 u70 70),Z1286,Z1286⟩,(R u63 (R u15 Z2421 15) 63),Z3536⟩,⟨⟨(R u79 Z328 79),Z5170,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1441 u84 84),(R Z6768 u94 94),(R Z1441 u84 84),(R Z1441 u84 84)⟩,(R u118 (R u86 Z2789 86) 118),Z3829⟩,⟨⟨Z602,Z5509,Z602,Z602⟩,⟨(R Z1817 u97 97),Z7110,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3050 127),Z4482⟩,⟨⟨(R u79 Z785 79),Z5738,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2083,Z7657,Z2083,Z2083⟩,(R u127 Z3249 127),Z4857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5045,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1308 18),(R Z6274 u108 108),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u113 Z2538 113),Z3618⟩,⟨⟨(R u1 Z414 1),(R Z5237 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,(R Z6838 u94 94),Z1506,Z1506⟩,(R u127 Z2850 127),Z3878⟩,⟨⟨(R u79 Z648 79),Z5557,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7166 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3101,Z4598⟩,⟨⟨Z922,Z5767,Z922,Z922⟩,⟨(R u106 Z2181 106),(R Z7727 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3291 127),Z4881⟩⟩,⟨⟨⟨Z164,Z5105,Z164,Z164⟩,⟨Z1375,Z6607,Z1375,Z1375⟩,(R u113 Z2634 113),Z3689⟩,⟨⟨(R Z484 u42 42),(R Z5268 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6900 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2932 49),Z4046⟩,⟨⟨Z695,Z5629,Z695,Z695⟩,⟨(R Z1922 u97 97),(R Z7344 u94 94),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z3151 127),Z4742⟩,⟨⟨(R Z995 u24 24),Z5814,(R Z995 u24 24),(R Z995 u24 24)⟩,(R (R Z2263 u42 42) u48 48),Z3359,Z4919⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5146,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1405,(R Z6722 u70 70),Z1405,Z1405⟩,(R Z2694 u114 114),Z3735⟩,⟨⟨(R u79 Z545 79),(R Z5301 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1765,(R (R (R Z6987 u70 70) u94 94) u108 108),Z1765,Z1765⟩,Z2992,Z4318⟩,⟨⟨(R u79 Z744 79),Z5700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7577,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u118 Z3208 118),Z4815⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5955 u70 70),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,Z2358,Z3456,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5009,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1291,Z6106,Z1291,Z1291⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3572⟩,⟨⟨(R u79 Z343 79),(R Z5210 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z6790 u85 85),Z1447,Z1447⟩,(R u118 (R Z2800 u114 114) 118),Z3849⟩,⟨⟨(R Z613 u108 108),Z5532,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u40 Z1825 40),Z7117,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u127 Z3061 127),Z4510⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5751,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z2108 u42 42),(R Z7679 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3254 127),Z4863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5061 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,(R Z6302 u85 85),Z1330,Z1330⟩,(R u49 (R u18 Z2550 18) 49),Z3644⟩,⟨⟨(R u65 Z437 65),(R Z5247 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1513,Z6860,Z1513,Z1513⟩,(R (R Z2881 u24 24) u54 54),Z3882⟩,⟨⟨(R u79 Z659 79),Z5579,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,(R (R Z7296 u85 85) u94 94),Z1892,Z1892⟩,Z3112,Z4638⟩,⟨⟨(R Z964 u84 84),Z5782,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2191,Z7795,Z2191,Z2191⟩,(R u127 (R u112 Z3298 112) 127),Z4893⟩⟩,⟨⟨⟨Z176,Z5113,Z176,Z176⟩,⟨Z1392,(R Z6655 u108 108),Z1392,Z1392⟩,Z2647,Z3697⟩,⟨⟨(R u106 Z500 106),(R Z5274 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1628 u24 24),(R (R Z6934 u70 70) u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2947 113),Z4142⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5655,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1933,(R Z7350 u94 94),Z1933,Z1933⟩,(R u127 Z3162 127),Z4754⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5825,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2313,Z3376,(R Z4924 u84 84)⟩⟩,⟨⟨⟨Z256,Z5151,Z256,Z256⟩,⟨Z1409,Z6732,Z1409,Z1409⟩,(R (R Z2699 u84 84) u114 114),Z3746⟩,⟨⟨(R u79 Z556 79),(R Z5306 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1785,(R Z7013 u70 70),Z1785,Z1785⟩,(R u106 Z3001 106),Z4338⟩,⟨⟨(R u79 Z749 79),Z5709,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z2033 40),Z7611,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3215,Z4823⟩,⟨⟨Z1236,Z5966,Z1236,Z1236⟩,(R u112 (R u106 Z2375 106) 112),Z3488,Z4970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17399 ok17399)
